import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed24000 (r : Model) : Yes (asgn r) (seeds 24000) :=
  moveClause r 24000 (sparseMask 0x14501ab051505db062506c107bb084b086508d508ef09fd0b8130bf30c130f53171317932c532c732db32dd3369336b35d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7192 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6540 r) rfl
  let h16 := neg h (eq6539 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 8 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 4 0 h21)
    (cut0_8_z_5s r 4 h14)
    (cut0_7_z_8s r 4 h13)
    (cut0_4_z_7s r 4 h16)
    (cut5_0_z_us r 0 4 h24)
    (cut5_8_z_us r 0 5 h18)
    (cut5_7_z_8s r 0 h7)
    (cut5_4_z_7s r 0 h10)
    (cut8_0_z_us r 5 4 h23)
    (cut8_5_z_us r 5 0 h20)
    (cut8_7_z_us r 5 8 h19)
    (cut8_4_z_us r 5 7 h22)
    (cut7_0_8_us r 4 h12)
    (cut7_5_8_us r 0 h6)
    (cut7_8_z_us r 8 5 h17)
    (cut7_4_8_us r 7 h8)
    (cut4_0_7_us r 4 h15)
    (cut4_5_7_us r 0 h11)
    (cut4_8_7_5s r h5)
    (cut4_7_z_8s r 7 h9)

theorem seed24001 (r : Model) : Yes (asgn r) (seeds 24001) :=
  moveClause r 24001 (sparseMask 0x3d01ab06c106ed079107bb084b086508d508ef0b8130df30e73129313131793351335333613369336b33dd33df33eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6938 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6876 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6632 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6559 r) rfl
  let h18 := neg h (eq6555 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1132 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq866 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 5 8 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_6_us r 0 h18)
    (cut0_8_6_5s r h11)
    (cut0_7_6_8s r h8)
    (cut0_6_z_7s r 6 h16)
    (cut5_0_z_6s r 0 h17)
    (cut5_8_z_us r 0 5 h20)
    (cut5_7_z_8s r 0 h10)
    (cut5_6_z_7s r 0 h13)
    (cut8_0_z_us r 5 6 h24)
    (cut8_5_z_us r 5 0 h23)
    (cut8_7_z_us r 5 8 h21)
    (cut8_6_z_us r 5 7 h22)
    (cut7_0_8_us r 6 h14)
    (cut7_5_8_us r 0 h9)
    (cut7_8_z_us r 8 5 h19)
    (cut7_6_8_us r 7 h5)
    (cut6_0_7_us r 6 h15)
    (cut6_5_7_us r 0 h12)
    (cut6_8_7_us r 5 h7)
    (cut6_7_z_8s r 7 h6)

theorem seed24002 (r : Model) : Yes (asgn r) (seeds 24002) :=
  moveClause r 24002 (sparseMask 0x65018a01a606c107bb084b086508d508ef097909cc09d00b813107310f3187335f3369336b33713485) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6884 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h12)
    (cut0_8_10_5s r h6)
    (cut0_7_10_8s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut5_0_z_10s r 0 h11)
    (cut5_8_z_us r 0 5 h14)
    (cut5_7_z_8s r 0 h8)
    (cut5_10_z_7s r 0 h9)
    (cut8_0_z_10p r 5 h18)
    (cut8_5_z_us r 5 0 h16)
    (cut8_7_z_us r 5 8 h15)
    (cut8_10_z_up r 5 7 h20)
    (cut7_0_8_10p r h17)
    (cut7_5_8_us r 0 h7)
    (cut7_8_z_us r 8 5 h13)
    (cut7_10_8_up r 7 h19)
    (cut10_0_z_up r 7 10)
    (cut10_5_z_up r 7 0)
    (cut10_8_z_up r 7 5)
    (cut10_7_z_up r 7 8)

theorem seed24003 (r : Model) : Yes (asgn r) (seeds 24003) :=
  moveClause r 24003 (sparseMask 0x14501ab01c0041904d804ea062506c106d0086508d508f60909096e09e90b8130a330a930f531b9327b32873289336f35bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7179 r) rfl
  let h6 := neg h (eq6883 r) rfl
  let h7 := neg h (eq6768 r) rfl
  let h8 := neg h (eq6767 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq164 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 5 8 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h16)
    (cut0_8_z_5s r 3 h11)
    (cut0_9_z_8s r 3 h10)
    (cut0_3_z_9s r 3 h13)
    (cut5_0_z_us r 0 3 h18)
    (cut5_8_z_us r 0 5 h14)
    (cut5_9_z_8s r 0 h6)
    (cut5_3_z_9s r 0 h7)
    (cut8_0_z_us r 5 3 h17)
    (cut8_5_z_us r 5 0 h15)
    (cut8_9_z_up r 5 8 h24)
    (cut8_3_z_9p r 5 h20)
    (cut9_0_z_up r 8 3 h19)
    (cut9_5_z_up r 8 0 h22)
    (cut9_8_z_up r 8 5 h23)
    (cut9_3_z_up r 8 9 h21)
    (cut3_0_9_us r 3 h12)
    (cut3_5_9_us r 0 h8)
    (cut3_8_9_5s r h5)
    (cut3_9_z_8s r 9 h9)

theorem seed24004 (r : Model) : Yes (asgn r) (seeds 24004) :=
  moveClause r 24004 (sparseMask 0x14501ab031103ce062506c1086508d5097d09d009d10b8130ad30b330f531c131c5320d32113373358f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7155 r) rfl
  let h6 := neg h (eq6885 r) rfl
  let h7 := neg h (eq6708 r) rfl
  let h8 := neg h (eq6706 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq164 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 8 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h16)
    (cut0_8_z_5s r 2 h11)
    (cut0_10_z_8s r 2 h10)
    (cut0_2_z_10s r 2 h13)
    (cut5_0_z_us r 0 2 h18)
    (cut5_8_z_us r 0 5 h14)
    (cut5_10_z_8s r 0 h6)
    (cut5_2_z_10s r 0 h7)
    (cut8_0_z_us r 5 2 h17)
    (cut8_5_z_us r 5 0 h15)
    (cut8_10_z_up r 5 8 h20)
    (cut8_2_z_10p r 5 h19)
    (cut10_0_z_up r 8 2)
    (cut10_5_z_up r 8 0)
    (cut10_8_z_up r 8 5)
    (cut10_2_z_up r 8 10)
    (cut2_0_10_us r 2 h12)
    (cut2_5_10_us r 0 h8)
    (cut2_8_10_5s r h5)
    (cut2_10_z_8s r 10 h9)

theorem seed24005 (r : Model) : Yes (asgn r) (seeds 24005) :=
  moveClause r 24005 (sparseMask 0x14501ab041f04d6062506c1086508d5097d09d009e90b8130af30b530f531c1327d329f32a1337335cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7185 r) rfl
  let h6 := neg h (eq6885 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq164 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 8 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h16)
    (cut0_8_z_5s r 3 h11)
    (cut0_10_z_8s r 3 h10)
    (cut0_3_z_10s r 3 h13)
    (cut5_0_z_us r 0 3 h18)
    (cut5_8_z_us r 0 5 h14)
    (cut5_10_z_8s r 0 h6)
    (cut5_3_z_10s r 0 h7)
    (cut8_0_z_us r 5 3 h17)
    (cut8_5_z_us r 5 0 h15)
    (cut8_10_z_up r 5 8 h20)
    (cut8_3_z_10p r 5 h19)
    (cut10_0_z_up r 8 3)
    (cut10_5_z_up r 8 0)
    (cut10_8_z_up r 8 5)
    (cut10_3_z_up r 8 10)
    (cut3_0_10_us r 3 h12)
    (cut3_5_10_us r 0 h8)
    (cut3_8_10_5s r h5)
    (cut3_10_z_8s r 10 h9)

theorem seed24006 (r : Model) : Yes (asgn r) (seeds 24006) :=
  moveClause r 24006 (sparseMask 0x3d01ab06c106ff078e086508d5097d09d00b8130df30e73147314f33613373338b338d33f5340b340d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6962 r) rfl
  let h6 := neg h (eq6961 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6898 r) rfl
  let h9 := neg h (eq6897 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq6876 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6559 r) rfl
  let h15 := neg h (eq6555 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 8 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_6_us r 0 h15)
    (cut0_8_6_5s r h11)
    (cut0_10_6_8s r h6)
    (cut0_6_z_10s r 6 h13)
    (cut5_0_z_6s r 0 h14)
    (cut5_8_z_us r 0 5 h16)
    (cut5_10_z_8s r 0 h10)
    (cut5_6_z_10s r 0 h9)
    (cut8_0_z_us r 5 6 h18)
    (cut8_5_z_us r 5 0 h17)
    (cut8_10_z_up r 5 8 h20)
    (cut8_6_z_10p r 5 h19)
    (cut10_0_z_up r 8 6)
    (cut10_5_z_up r 8 0)
    (cut10_8_z_up r 8 5)
    (cut10_6_z_up r 8 10)
    (cut6_0_10_us r 6 h12)
    (cut6_5_10_us r 0 h8)
    (cut6_8_10_us r 5 h5)
    (cut6_10_z_8s r 10 h7)

theorem seed24007 (r : Model) : Yes (asgn r) (seeds 24007) :=
  moveClause r 24007 (sparseMask 0x4701ab06c107c70848086508d508ec097d09cc09d00b8130e930f13185318d33673373339133933457) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6999 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6879 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_7_us r 0 h13)
    (cut0_8_7_5s r h9)
    (cut0_10_7_8s r h5)
    (cut0_7_z_10s r 7 h11)
    (cut5_0_z_7s r 0 h12)
    (cut5_8_z_us r 0 5 h14)
    (cut5_10_z_8s r 0 h8)
    (cut5_7_z_10s r 0 h7)
    (cut8_0_z_us r 5 7 h16)
    (cut8_5_z_us r 5 0 h15)
    (cut8_10_z_up r 5 8 h20)
    (cut8_7_z_10p r 5 h17)
    (cut10_0_z_up r 8 7)
    (cut10_5_z_up r 8 0)
    (cut10_8_z_up r 8 5)
    (cut10_7_z_up r 8 10)
    (cut7_0_10_us r 7 h10)
    (cut7_5_10_us r 0 h6)
    (cut7_8_10_up r 5 h18)
    (cut7_10_z_8p r 10 h19)

theorem seed24008 (r : Model) : Yes (asgn r) (seeds 24008) :=
  moveClause r 24008 (sparseMask 0x5b01aa06c1086508d5090f097d09d00b8130fd310531f3336d3373339b3489) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6882 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq214 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_9_us r 0 h11)
    (cut0_8_9_5s r h8)
    (cut0_10_9_8s r h5)
    (cut0_9_z_10s r 9 h9)
    (cut5_0_z_9s r 0 h10)
    (cut5_8_z_us r 0 5 h12)
    (cut5_10_z_8s r 0 h7)
    (cut5_9_z_10s r 0 h6)
    (cut8_0_z_9p r 5 h14)
    (cut8_5_z_us r 5 0 h13)
    (cut8_10_z_up r 5 8 h15)
    (cut8_9_z_10p r 5)
    (cut10_0_z_up r 8 9)
    (cut10_5_z_up r 8 0)
    (cut10_8_z_up r 8 5)
    (cut10_9_z_up r 8 10)
    (cut9_0_10_up r 9)
    (cut9_5_10_up r 0)
    (cut9_8_10_up r 5)
    (cut9_10_z_up r 10 8)

theorem seed24009 (r : Model) : Yes (asgn r) (seeds 24009) :=
  moveClause r 24009 (sparseMask 0xdd014501c001f702d40423049704ea0625066d06d008fd095709e909f90b81309f30a530ff310131c731cb31d731db3239) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1278 r) rfl
  let h5 := neg h (eq6728 r) rfl
  let h6 := neg h (eq6681 r) rfl
  let h7 := neg h (eq6679 r) rfl
  let h8 := neg h (eq6673 r) rfl
  let h9 := neg h (eq6671 r) rfl
  let h10 := neg h (eq6572 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 5 9 1 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 3 0 h16)
    (cut0_9_z_5s r 3 h11)
    (cut0_1_z_9s r 3 h13)
    (cut0_3_z_us r 3 1 h18)
    (cut5_0_z_us r 0 3 h19)
    (cut5_9_z_us r 0 5 h14)
    (cut5_1_z_9s r 0 h6)
    (cut5_3_z_us r 0 1 h17)
    (cut9_0_z_up r 5 3 h21)
    (cut9_5_z_up r 5 0 h24)
    (cut9_1_z_up r 5 9 h22)
    (cut9_3_z_up r 5 1 h23)
    (cut1_0_9_us r 3 h12)
    (cut1_5_9_us r 0 h7)
    (cut1_9_z_5s r 9 h10)
    (cut1_3_9_us r 1 h9)
    (cut3_0_z_us r 1 3 h20)
    (cut3_5_z_us r 1 0 h15)
    (cut3_9_z_5s r 1 h5)
    (cut3_1_z_9s r 1 h8)

theorem seed24010 (r : Model) : Yes (asgn r) (seeds 24010) :=
  moveClause r 24010 (sparseMask 0x117014501c001f702d4052b059905ec0625068506d008fd095709fd0a0d0b81309f30a530ff310131cf31d331d731db32b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6790 r) rfl
  let h6 := neg h (eq6681 r) rfl
  let h7 := neg h (eq6679 r) rfl
  let h8 := neg h (eq6677 r) rfl
  let h9 := neg h (eq6675 r) rfl
  let h10 := neg h (eq6572 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq663 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 5 9 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 4 0 h16)
    (cut0_9_z_5s r 4 h11)
    (cut0_1_z_9s r 4 h13)
    (cut0_4_z_us r 4 1 h18)
    (cut5_0_z_us r 0 4 h19)
    (cut5_9_z_us r 0 5 h14)
    (cut5_1_z_9s r 0 h6)
    (cut5_4_z_us r 0 1 h17)
    (cut9_0_z_up r 5 4 h21)
    (cut9_5_z_up r 5 0 h24)
    (cut9_1_z_up r 5 9 h22)
    (cut9_4_z_up r 5 1 h23)
    (cut1_0_9_us r 4 h12)
    (cut1_5_9_us r 0 h7)
    (cut1_9_z_5s r 9 h10)
    (cut1_4_9_us r 1 h9)
    (cut4_0_z_us r 1 4 h20)
    (cut4_5_z_us r 1 0 h15)
    (cut4_9_z_5s r 1 h5)
    (cut4_1_z_9s r 1 h8)

theorem seed24011 (r : Model) : Yes (asgn r) (seeds 24011) :=
  moveClause r 24011 (sparseMask 0x47018f01c001f702d406af06d007cb082d085608fd095709690a370b8130e930f1310131d731db31e731eb337b34cb34cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7058 r) rfl
  let h6 := neg h (eq7057 r) rfl
  let h7 := neg h (eq6889 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6572 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 5 9 1 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_7_us r 0 h14)
    (cut0_9_7_5s r h7)
    (cut0_1_7_9s r h6)
    (cut0_7_z_us r 7 1 h18)
    (cut5_0_z_7s r 0 h13)
    (cut5_9_z_us r 0 5 h16)
    (cut5_1_z_9s r 0 h10)
    (cut5_7_z_us r 0 1 h17)
    (cut9_0_z_up r 5 7 h21)
    (cut9_5_z_up r 5 0 h23)
    (cut9_1_z_up r 5 9 h22)
    (cut9_7_z_up r 5 1 h24)
    (cut1_0_9_7s r h5)
    (cut1_5_9_us r 0 h11)
    (cut1_9_z_5s r 9 h12)
    (cut1_7_9_us r 1 h9)
    (cut7_0_z_us r 1 7 h20)
    (cut7_5_z_us r 1 0 h19)
    (cut7_9_z_us r 1 5 h15)
    (cut7_1_z_9s r 1 h8)

theorem seed24012 (r : Model) : Yes (asgn r) (seeds 24012) :=
  moveClause r 24012 (sparseMask 0x69014501c00201028102d4041904ea0625063d06d008fd09570a4f0ac30b8130a330a930ff310131c731cb323932873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6673 r) rfl
  let h9 := neg h (eq6671 r) rfl
  let h10 := neg h (eq6572 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq322 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 5 9 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h16)
    (cut0_9_z_5s r 1 h11)
    (cut0_3_z_9s r 1 h13)
    (cut0_1_z_us r 1 3 h18)
    (cut5_0_z_us r 0 1 h19)
    (cut5_9_z_us r 0 5 h14)
    (cut5_3_z_9s r 0 h5)
    (cut5_1_z_us r 0 3 h17)
    (cut9_0_z_up r 5 1 h21)
    (cut9_5_z_up r 5 0 h24)
    (cut9_3_z_up r 5 9 h23)
    (cut9_1_z_up r 5 3 h22)
    (cut3_0_9_us r 1 h12)
    (cut3_5_9_us r 0 h6)
    (cut3_9_z_5s r 9 h7)
    (cut3_1_9_us r 3 h8)
    (cut1_0_z_us r 3 1 h20)
    (cut1_5_z_us r 3 0 h15)
    (cut1_9_z_5s r 3 h10)
    (cut1_3_z_9s r 3 h9)

theorem seed24013 (r : Model) : Yes (asgn r) (seeds 24013) :=
  moveClause r 24013 (sparseMask 0xa3014501c00315038f03e2041904ea0625065506d008fd095709d10ad10b8130a330a930ff310331c931cd323932873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6674 r) rfl
  let h9 := neg h (eq6672 r) rfl
  let h10 := neg h (eq6573 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 5 9 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h16)
    (cut0_9_z_5s r 2 h11)
    (cut0_3_z_9s r 2 h13)
    (cut0_2_z_us r 2 3 h18)
    (cut5_0_z_us r 0 2 h19)
    (cut5_9_z_us r 0 5 h14)
    (cut5_3_z_9s r 0 h5)
    (cut5_2_z_us r 0 3 h17)
    (cut9_0_z_up r 5 2 h21)
    (cut9_5_z_up r 5 0 h24)
    (cut9_3_z_up r 5 9 h23)
    (cut9_2_z_up r 5 3 h22)
    (cut3_0_9_us r 2 h12)
    (cut3_5_9_us r 0 h6)
    (cut3_9_z_5s r 9 h7)
    (cut3_2_9_us r 3 h8)
    (cut2_0_z_us r 3 2 h20)
    (cut2_5_z_us r 3 0 h15)
    (cut2_9_z_5s r 3 h10)
    (cut2_3_z_9s r 3 h9)

theorem seed24014 (r : Model) : Yes (asgn r) (seeds 24014) :=
  moveClause r 24014 (sparseMask 0x117014501c0041904ea052b059905ec0625068506d008fd095709fd0adf0b8130a330a930ff3239328332853287328932b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6790 r) rfl
  let h6 := neg h (eq6768 r) rfl
  let h7 := neg h (eq6767 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq663 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 5 9 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 4 0 h16)
    (cut0_9_z_5s r 4 h11)
    (cut0_3_z_9s r 4 h13)
    (cut0_4_z_us r 4 3 h18)
    (cut5_0_z_us r 0 4 h19)
    (cut5_9_z_us r 0 5 h14)
    (cut5_3_z_9s r 0 h6)
    (cut5_4_z_us r 0 3 h17)
    (cut9_0_z_up r 5 4 h21)
    (cut9_5_z_up r 5 0 h24)
    (cut9_3_z_up r 5 9 h22)
    (cut9_4_z_up r 5 3 h23)
    (cut3_0_9_us r 4 h12)
    (cut3_5_9_us r 0 h7)
    (cut3_9_z_5s r 9 h10)
    (cut3_4_9_us r 3 h9)
    (cut4_0_z_us r 3 4 h20)
    (cut4_5_z_us r 3 0 h15)
    (cut4_9_z_5s r 3 h5)
    (cut4_3_z_9s r 3 h8)

theorem seed24015 (r : Model) : Yes (asgn r) (seeds 24015) :=
  moveClause r 24015 (sparseMask 0x69014501c00201028102d4052105ec0625063d06d008fd09570a4f0b250b8130c730c930ff310131cf31d332b532e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6677 r) rfl
  let h9 := neg h (eq6675 r) rfl
  let h10 := neg h (eq6572 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq322 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 5 9 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h16)
    (cut0_9_z_5s r 1 h11)
    (cut0_4_z_9s r 1 h13)
    (cut0_1_z_us r 1 4 h18)
    (cut5_0_z_us r 0 1 h19)
    (cut5_9_z_us r 0 5 h14)
    (cut5_4_z_9s r 0 h5)
    (cut5_1_z_us r 0 4 h17)
    (cut9_0_z_up r 5 1 h21)
    (cut9_5_z_up r 5 0 h24)
    (cut9_4_z_up r 5 9 h23)
    (cut9_1_z_up r 5 4 h22)
    (cut4_0_9_us r 1 h12)
    (cut4_5_9_us r 0 h6)
    (cut4_9_z_5s r 9 h7)
    (cut4_1_9_us r 4 h8)
    (cut1_0_z_us r 4 1 h20)
    (cut1_5_z_us r 4 0 h15)
    (cut1_9_z_5s r 4 h10)
    (cut1_4_z_9s r 4 h9)

theorem seed24016 (r : Model) : Yes (asgn r) (seeds 24016) :=
  moveClause r 24016 (sparseMask 0x5101ab01c0052105da05ec06c106d0087d08d508f608fd0957096e0b6b0b8130f330fb32b532e332e532ef3381346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6892 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq1197 r) rfl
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
  fiveTest r.q 0 5 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_8_us r 0 h13)
    (cut0_9_8_5s r h7)
    (cut0_4_8_9s r h6)
    (cut0_8_z_us r 8 4 h16)
    (cut5_0_z_8s r 0 h12)
    (cut5_9_z_us r 0 5 h14)
    (cut5_4_z_9s r 0 h9)
    (cut5_8_z_us r 0 4 h15)
    (cut9_0_z_up r 5 8 h19)
    (cut9_5_z_up r 5 0 h22)
    (cut9_4_z_up r 5 9 h21)
    (cut9_8_z_up r 5 4 h23)
    (cut4_0_9_8s r h5)
    (cut4_5_9_us r 0 h10)
    (cut4_9_z_5s r 9 h11)
    (cut4_8_9_us r 4 h8)
    (cut8_0_z_us r 4 8 h18)
    (cut8_5_z_us r 4 0 h17)
    (cut8_9_z_up r 4 5 h24)
    (cut8_4_z_9p r 4 h20)

theorem seed24017 (r : Model) : Yes (asgn r) (seeds 24017) :=
  moveClause r 24017 (sparseMask 0x14501c002f903e2062506d006f9079e08fd0957096109d10b81307d308330ff31233127313d314531e131e533773379354f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7123 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6686 r) rfl
  let h9 := neg h (eq6684 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6571 r) rfl
  let h15 := neg h (eq6509 r) rfl
  let h16 := neg h (eq6506 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 5 9 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h19)
    (cut0_9_z_5s r 2 h14)
    (cut0_6_z_9s r 2 h11)
    (cut0_2_z_6s r 2 h16)
    (cut5_0_z_us r 0 2 h20)
    (cut5_9_z_us r 0 5 h18)
    (cut5_6_z_9s r 0 h7)
    (cut5_2_z_6s r 0 h12)
    (cut9_0_z_up r 5 2 h21)
    (cut9_5_z_up r 5 0 h23)
    (cut9_6_z_up r 5 9 h24)
    (cut9_2_z_up r 5 6 h22)
    (cut6_0_9_us r 2 h10)
    (cut6_5_9_us r 0 h6)
    (cut6_9_z_us r 9 5 h17)
    (cut6_2_9_us r 6 h8)
    (cut2_0_6_us r 2 h15)
    (cut2_5_6_us r 0 h13)
    (cut2_9_6_5s r h5)
    (cut2_6_z_9s r 6 h9)

theorem seed24018 (r : Model) : Yes (asgn r) (seeds 24018) :=
  moveClause r 24018 (sparseMask 0x14501c0040704ea062506d006f9079e08fd0957096109e90b81307f308530ff313d314532453247328b328d33773379359b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7161 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6571 r) rfl
  let h15 := neg h (eq6510 r) rfl
  let h16 := neg h (eq6507 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 5 9 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h19)
    (cut0_9_z_5s r 3 h14)
    (cut0_6_z_9s r 3 h13)
    (cut0_3_z_6s r 3 h16)
    (cut5_0_z_us r 0 3 h20)
    (cut5_9_z_us r 0 5 h18)
    (cut5_6_z_9s r 0 h7)
    (cut5_3_z_6s r 0 h10)
    (cut9_0_z_up r 5 3 h21)
    (cut9_5_z_up r 5 0 h23)
    (cut9_6_z_up r 5 9 h24)
    (cut9_3_z_up r 5 6 h22)
    (cut6_0_9_us r 3 h12)
    (cut6_5_9_us r 0 h6)
    (cut6_9_z_us r 9 5 h17)
    (cut6_3_9_us r 6 h8)
    (cut3_0_6_us r 3 h15)
    (cut3_5_6_us r 0 h11)
    (cut3_9_6_5s r h5)
    (cut3_6_z_9s r 6 h9)

theorem seed24019 (r : Model) : Yes (asgn r) (seeds 24019) :=
  moveClause r 24019 (sparseMask 0x47018f01c006af06d006f9079e07b5085608fd0957096109690b8130e930f1312b334133773379337b33f933fb34473449) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6992 r) rfl
  let h6 := neg h (eq6991 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6889 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6564 r) rfl
  let h15 := neg h (eq6560 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 5 9 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_7_us r 0 h15)
    (cut0_9_7_5s r h9)
    (cut0_6_7_9s r h6)
    (cut0_7_z_6s r 7 h13)
    (cut5_0_z_7s r 0 h14)
    (cut5_9_z_us r 0 5 h18)
    (cut5_6_z_9s r 0 h11)
    (cut5_7_z_6s r 0 h12)
    (cut9_0_z_up r 5 7 h21)
    (cut9_5_z_up r 5 0 h22)
    (cut9_6_z_up r 5 9 h23)
    (cut9_7_z_up r 5 6 h24)
    (cut6_0_9_7s r h5)
    (cut6_5_9_us r 0 h10)
    (cut6_9_z_us r 9 5 h17)
    (cut6_7_9_us r 6 h8)
    (cut7_0_z_us r 6 7 h20)
    (cut7_5_z_us r 6 0 h19)
    (cut7_9_z_us r 6 5 h16)
    (cut7_6_z_9s r 6 h7)

theorem seed24020 (r : Model) : Yes (asgn r) (seeds 24020) :=
  moveClause r 24020 (sparseMask 0x5101ab01c006c106d006f90790079e086908f608fd09570961096e0b8130f330fb3135334533773379338133ff347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6892 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6569 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 5 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_8_us r 0 h14)
    (cut0_9_8_5s r h8)
    (cut0_6_8_9s r h6)
    (cut0_8_z_6s r 8 h12)
    (cut5_0_z_8s r 0 h13)
    (cut5_9_z_us r 0 5 h16)
    (cut5_6_z_9s r 0 h10)
    (cut5_8_z_6s r 0 h11)
    (cut9_0_z_up r 5 8 h19)
    (cut9_5_z_up r 5 0 h20)
    (cut9_6_z_up r 5 9 h22)
    (cut9_8_z_up r 5 6 h23)
    (cut6_0_9_8s r h5)
    (cut6_5_9_us r 0 h9)
    (cut6_9_z_us r 9 5 h15)
    (cut6_8_9_us r 6 h7)
    (cut8_0_z_us r 6 8 h18)
    (cut8_5_z_us r 6 0 h17)
    (cut8_9_z_up r 6 5 h24)
    (cut8_6_z_9p r 6 h21)

theorem seed24021 (r : Model) : Yes (asgn r) (seeds 24021) :=
  moveClause r 24021 (sparseMask 0x6506d006f9079e08fd0957096109750b813107310f3149334d3377337933853403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6894 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6579 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 5 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h14)
    (cut0_9_10_5s r h8)
    (cut0_6_10_9s r h6)
    (cut0_10_z_6s r 10 h12)
    (cut5_0_z_10s r 0 h13)
    (cut5_9_z_us r 0 5 h16)
    (cut5_6_z_9s r 0 h10)
    (cut5_10_z_6s r 0 h11)
    (cut9_0_z_10p r 5)
    (cut9_5_z_up r 5 0 h17)
    (cut9_6_z_up r 5 9 h18)
    (cut9_10_z_up r 5 6)
    (cut6_0_9_10s r h5)
    (cut6_5_9_us r 0 h9)
    (cut6_9_z_us r 9 5 h15)
    (cut6_10_9_us r 6 h7)
    (cut10_0_z_up r 6 10)
    (cut10_5_z_up r 6 0)
    (cut10_9_z_up r 6 5)
    (cut10_6_z_up r 6 9)

theorem seed24022 (r : Model) : Yes (asgn r) (seeds 24022) :=
  moveClause r 24022 (sparseMask 0x14501c002ff03e2062506d007c1085608fd0957096909d10b813089308f30ff31633167317b318331e931ed337d337f355f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7131 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6571 r) rfl
  let h15 := neg h (eq6515 r) rfl
  let h16 := neg h (eq6512 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 5 9 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h19)
    (cut0_9_z_5s r 2 h14)
    (cut0_7_z_9s r 2 h11)
    (cut0_2_z_7s r 2 h16)
    (cut5_0_z_us r 0 2 h20)
    (cut5_9_z_us r 0 5 h18)
    (cut5_7_z_9s r 0 h7)
    (cut5_2_z_7s r 0 h12)
    (cut9_0_z_up r 5 2 h21)
    (cut9_5_z_up r 5 0 h23)
    (cut9_7_z_up r 5 9 h24)
    (cut9_2_z_up r 5 7 h22)
    (cut7_0_9_us r 2 h10)
    (cut7_5_9_us r 0 h6)
    (cut7_9_z_us r 9 5 h17)
    (cut7_2_9_us r 7 h8)
    (cut2_0_7_us r 2 h15)
    (cut2_5_7_us r 0 h13)
    (cut2_9_7_5s r h5)
    (cut2_7_z_9s r 7 h9)

theorem seed24023 (r : Model) : Yes (asgn r) (seeds 24023) :=
  moveClause r 24023 (sparseMask 0x14501c0040d04ea062506d007c1085608fd0957096909e90b81308b309130ff317b31833259325b328f3291337d337f35a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7167 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq6571 r) rfl
  let h15 := neg h (eq6516 r) rfl
  let h16 := neg h (eq6513 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 5 9 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h19)
    (cut0_9_z_5s r 3 h14)
    (cut0_7_z_9s r 3 h13)
    (cut0_3_z_7s r 3 h16)
    (cut5_0_z_us r 0 3 h20)
    (cut5_9_z_us r 0 5 h18)
    (cut5_7_z_9s r 0 h7)
    (cut5_3_z_7s r 0 h10)
    (cut9_0_z_up r 5 3 h21)
    (cut9_5_z_up r 5 0 h23)
    (cut9_7_z_up r 5 9 h24)
    (cut9_3_z_up r 5 7 h22)
    (cut7_0_9_us r 3 h12)
    (cut7_5_9_us r 0 h6)
    (cut7_9_z_us r 9 5 h17)
    (cut7_3_9_us r 7 h8)
    (cut3_0_7_us r 3 h15)
    (cut3_5_7_us r 0 h11)
    (cut3_9_7_5s r h5)
    (cut3_7_z_9s r 7 h9)

theorem seed24024 (r : Model) : Yes (asgn r) (seeds 24024) :=
  moveClause r 24024 (sparseMask 0x3d01c006d006ed079e07c1085608fd095709690b8130df30e7312931313183335133533375337d337f33e133e333f933fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6953 r) rfl
  let h6 := neg h (eq6952 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6940 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6886 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6637 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6559 r) rfl
  let h18 := neg h (eq6555 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1197 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 5 9 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_6_us r 0 h18)
    (cut0_9_6_5s r h11)
    (cut0_7_6_9s r h8)
    (cut0_6_z_7s r 6 h16)
    (cut5_0_z_6s r 0 h17)
    (cut5_9_z_us r 0 5 h20)
    (cut5_7_z_9s r 0 h10)
    (cut5_6_z_7s r 0 h13)
    (cut9_0_z_up r 5 6 h21)
    (cut9_5_z_up r 5 0 h22)
    (cut9_7_z_up r 5 9 h24)
    (cut9_6_z_up r 5 7 h23)
    (cut7_0_9_us r 6 h14)
    (cut7_5_9_us r 0 h9)
    (cut7_9_z_us r 9 5 h19)
    (cut7_6_9_us r 7 h5)
    (cut6_0_7_us r 6 h15)
    (cut6_5_7_us r 0 h12)
    (cut6_9_7_us r 5 h7)
    (cut6_7_z_9s r 7 h6)

theorem seed24025 (r : Model) : Yes (asgn r) (seeds 24025) :=
  moveClause r 24025 (sparseMask 0x51018e01ab01c006c106d007c1084a0856086d08ee08f608fd09570969096e0b8130f330fb31733357337d337f33813483) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6892 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 5 9 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_8_us r 0 h12)
    (cut0_9_8_5s r h6)
    (cut0_7_8_9s r h5)
    (cut0_8_z_7s r 8 h10)
    (cut5_0_z_8s r 0 h11)
    (cut5_9_z_us r 0 5 h14)
    (cut5_7_z_9s r 0 h8)
    (cut5_8_z_7s r 0 h9)
    (cut9_0_z_up r 5 8 h18)
    (cut9_5_z_up r 5 0 h19)
    (cut9_7_z_up r 5 9 h21)
    (cut9_8_z_up r 5 7 h23)
    (cut7_0_9_8p r h17)
    (cut7_5_9_us r 0 h7)
    (cut7_9_z_us r 9 5 h13)
    (cut7_8_9_up r 7 h22)
    (cut8_0_z_us r 7 8 h16)
    (cut8_5_z_us r 7 0 h15)
    (cut8_9_z_up r 7 5 h24)
    (cut8_7_z_9p r 7 h20)

theorem seed24026 (r : Model) : Yes (asgn r) (seeds 24026) :=
  moveClause r 24026 (sparseMask 0x14501aa01c0041304d804ea062506c006d0087308f608fd0957096e09e90b813097309d30ff31b7326f32713293338335b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7173 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq788 r) rfl
  let h16 := neg h (eq164 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 5 9 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h15)
    (cut0_9_z_5s r 3 h11)
    (cut0_8_z_9s r 3 h10)
    (cut0_3_z_8s r 3 h13)
    (cut5_0_z_us r 0 3 h16)
    (cut5_9_z_us r 0 5 h14)
    (cut5_8_z_9s r 0 h6)
    (cut5_3_z_8s r 0 h8)
    (cut9_0_z_up r 5 3 h18)
    (cut9_5_z_up r 5 0 h22)
    (cut9_8_z_up r 5 9 h23)
    (cut9_3_z_up r 5 8 h20)
    (cut8_0_9_up r 3 h17)
    (cut8_5_9_up r 0 h21)
    (cut8_9_z_up r 9 5 h24)
    (cut8_3_9_up r 8 h19)
    (cut3_0_8_us r 3 h12)
    (cut3_5_8_us r 0 h9)
    (cut3_9_8_5s r h5)
    (cut3_8_z_9s r 8 h7)

theorem seed24027 (r : Model) : Yes (asgn r) (seeds 24027) :=
  moveClause r 24027 (sparseMask 0x6506c006d0087308f608fd0957096e097d0b813107310f31c133733383338534a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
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
  fiveTest r.q 0 5 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_10_us r 0 h11)
    (cut0_9_10_5s r h6)
    (cut0_8_10_9s r h5)
    (cut0_10_z_8s r 10 h9)
    (cut5_0_z_10s r 0 h10)
    (cut5_9_z_us r 0 5 h12)
    (cut5_8_z_9s r 0 h7)
    (cut5_10_z_8s r 0 h8)
    (cut9_0_z_10p r 5)
    (cut9_5_z_up r 5 0 h14)
    (cut9_8_z_up r 5 9 h15)
    (cut9_10_z_up r 5 8)
    (cut8_0_9_10p r )
    (cut8_5_9_up r 0 h13)
    (cut8_9_z_up r 9 5 h16)
    (cut8_10_9_up r 8)
    (cut10_0_z_up r 8 10)
    (cut10_5_z_up r 8 0)
    (cut10_9_z_up r 8 5)
    (cut10_8_z_up r 8 9)

theorem seed24028 (r : Model) : Yes (asgn r) (seeds 24028) :=
  moveClause r 24028 (sparseMask 0x14501c0041f062506d008fd0957098109e90b8130af30b530ff31f53295329f32a1338735cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7186 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq788 r) rfl
  let h16 := neg h (eq164 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 0 5 9 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h15)
    (cut0_9_z_5s r 3 h11)
    (cut0_10_z_9s r 3 h10)
    (cut0_3_z_10s r 3 h13)
    (cut5_0_z_us r 0 3 h16)
    (cut5_9_z_us r 0 5 h14)
    (cut5_10_z_9s r 0 h6)
    (cut5_3_z_10s r 0 h7)
    (cut9_0_z_up r 5 3 h17)
    (cut9_5_z_up r 5 0 h18)
    (cut9_10_z_up r 5 9)
    (cut9_3_z_10p r 5)
    (cut10_0_z_up r 9 3)
    (cut10_5_z_up r 9 0)
    (cut10_9_z_up r 9 5)
    (cut10_3_z_up r 9 10)
    (cut3_0_10_us r 3 h12)
    (cut3_5_10_us r 0 h8)
    (cut3_9_10_5s r h5)
    (cut3_10_z_9s r 10 h9)

theorem seed24029 (r : Model) : Yes (asgn r) (seeds 24029) :=
  moveClause r 24029 (sparseMask 0x4701c006d007c708fd09570966098109ca0b8130e930f13185318d337b3387339133933459) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7000 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6889 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 5 9 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_7_us r 0 h13)
    (cut0_9_7_5s r h9)
    (cut0_10_7_9s r h5)
    (cut0_7_z_10s r 7 h11)
    (cut5_0_z_7s r 0 h12)
    (cut5_9_z_us r 0 5 h14)
    (cut5_10_z_9s r 0 h8)
    (cut5_7_z_10s r 0 h7)
    (cut9_0_z_up r 5 7 h15)
    (cut9_5_z_up r 5 0 h16)
    (cut9_10_z_up r 5 9)
    (cut9_7_z_10p r 5)
    (cut10_0_z_up r 9 7)
    (cut10_5_z_up r 9 0)
    (cut10_9_z_up r 9 5)
    (cut10_7_z_up r 9 10)
    (cut7_0_10_us r 7 h10)
    (cut7_5_10_us r 0 h6)
    (cut7_9_10_up r 5 h17)
    (cut7_10_z_9p r 10 h18)

theorem seed24030 (r : Model) : Yes (asgn r) (seeds 24030) :=
  moveClause r 24030 (sparseMask 0x5101a601c006be06d0087908fd095709810b8130f330fb31bf3381338733973489) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6892 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq1197 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq873 r) rfl
  fiveTest r.q 0 5 9 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_8_us r 0 h11)
    (cut0_9_8_5s r h8)
    (cut0_10_8_9s r h5)
    (cut0_8_z_10s r 8 h9)
    (cut5_0_z_8s r 0 h10)
    (cut5_9_z_us r 0 5 h12)
    (cut5_10_z_9s r 0 h7)
    (cut5_8_z_10s r 0 h6)
    (cut9_0_z_up r 5 8 h14)
    (cut9_5_z_up r 5 0 h16)
    (cut9_10_z_up r 5 9)
    (cut9_8_z_10p r 5)
    (cut10_0_z_up r 9 8)
    (cut10_5_z_up r 9 0)
    (cut10_9_z_up r 9 5)
    (cut10_8_z_up r 9 10)
    (cut8_0_10_up r 8 h13)
    (cut8_5_10_up r 0 h15)
    (cut8_9_10_up r 5)
    (cut8_10_z_9p r 10)

theorem seed24031 (r : Model) : Yes (asgn r) (seeds 24031) :=
  moveClause r 24031 (sparseMask 0xa3014501fd0315038f06250655097109bf09d109e30b8130ab30b13109310b310d320b320f32973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1267 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6707 r) rfl
  let h8 := neg h (eq6705 r) rfl
  let h9 := neg h (eq6578 r) rfl
  let h10 := neg h (eq6577 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 5 10 1 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 2 0 h16)
    (cut0_10_z_5s r 2 h11)
    (cut0_1_z_10s r 2 h13)
    (cut0_2_z_us r 2 1 h18)
    (cut5_0_z_us r 0 2 h19)
    (cut5_10_z_us r 0 5 h14)
    (cut5_1_z_10s r 0 h7)
    (cut5_2_z_us r 0 1 h17)
    (cut10_0_z_up r 5 2)
    (cut10_5_z_up r 5 0)
    (cut10_1_z_up r 5 10)
    (cut10_2_z_up r 5 1)
    (cut1_0_10_us r 2 h12)
    (cut1_5_10_us r 0 h8)
    (cut1_10_z_5s r 10 h10)
    (cut1_2_10_us r 1 h6)
    (cut2_0_z_us r 1 2 h20)
    (cut2_5_z_us r 1 0 h15)
    (cut2_10_z_5s r 1 h9)
    (cut2_1_z_10s r 1 h5)

theorem seed24032 (r : Model) : Yes (asgn r) (seeds 24032) :=
  moveClause r 24032 (sparseMask 0xdd014501fd042304970625066d097109bf09e909f90b8130ab30b13109310b31fb31ff320b320f323b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1278 r) rfl
  let h5 := neg h (eq6729 r) rfl
  let h6 := neg h (eq6707 r) rfl
  let h7 := neg h (eq6705 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6577 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 5 10 1 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 3 0 h16)
    (cut0_10_z_5s r 3 h11)
    (cut0_1_z_10s r 3 h13)
    (cut0_3_z_us r 3 1 h18)
    (cut5_0_z_us r 0 3 h19)
    (cut5_10_z_us r 0 5 h14)
    (cut5_1_z_10s r 0 h6)
    (cut5_3_z_us r 0 1 h17)
    (cut10_0_z_up r 5 3)
    (cut10_5_z_up r 5 0)
    (cut10_1_z_up r 5 10)
    (cut10_3_z_up r 5 1)
    (cut1_0_10_us r 3 h12)
    (cut1_5_10_us r 0 h7)
    (cut1_10_z_5s r 10 h10)
    (cut1_3_10_us r 1 h9)
    (cut3_0_z_us r 1 3 h20)
    (cut3_5_z_us r 1 0 h15)
    (cut3_10_z_5s r 1 h5)
    (cut3_1_z_10s r 1 h8)

theorem seed24033 (r : Model) : Yes (asgn r) (seeds 24033) :=
  moveClause r 24033 (sparseMask 0x117014501fd052b059906250685097109bf09fd0a0d0b8130ab30b13109310b32033207320b320f32b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6791 r) rfl
  let h6 := neg h (eq6707 r) rfl
  let h7 := neg h (eq6705 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6577 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq663 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq141 r) rfl
  fiveTest r.q 0 5 10 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 4 0 h16)
    (cut0_10_z_5s r 4 h11)
    (cut0_1_z_10s r 4 h13)
    (cut0_4_z_us r 4 1 h18)
    (cut5_0_z_us r 0 4 h19)
    (cut5_10_z_us r 0 5 h14)
    (cut5_1_z_10s r 0 h6)
    (cut5_4_z_us r 0 1 h17)
    (cut10_0_z_up r 5 4)
    (cut10_5_z_up r 5 0)
    (cut10_1_z_up r 5 10)
    (cut10_4_z_up r 5 1)
    (cut1_0_10_us r 4 h12)
    (cut1_5_10_us r 0 h7)
    (cut1_10_z_5s r 10 h10)
    (cut1_4_10_us r 1 h9)
    (cut4_0_z_us r 1 4 h20)
    (cut4_5_z_us r 1 0 h15)
    (cut4_10_z_5s r 1 h5)
    (cut4_1_z_10s r 1 h8)

theorem seed24034 (r : Model) : Yes (asgn r) (seeds 24034) :=
  moveClause r 24034 (sparseMask 0x3d016d01fd069b0703076f097109bf09c70a2b0b8130df30e7310b320b320f32133217338934c334c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7054 r) rfl
  let h6 := neg h (eq7053 r) rfl
  let h7 := neg h (eq6896 r) rfl
  let h8 := neg h (eq6711 r) rfl
  let h9 := neg h (eq6709 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6577 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 5 10 1 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_6_us r 0 h14)
    (cut0_10_6_5s r h7)
    (cut0_1_6_10s r h6)
    (cut0_6_z_us r 6 1 h18)
    (cut5_0_z_6s r 0 h13)
    (cut5_10_z_us r 0 5 h16)
    (cut5_1_z_10s r 0 h10)
    (cut5_6_z_us r 0 1 h17)
    (cut10_0_z_up r 5 6)
    (cut10_5_z_up r 5 0)
    (cut10_1_z_up r 5 10)
    (cut10_6_z_up r 5 1)
    (cut1_0_10_6s r h5)
    (cut1_5_10_us r 0 h11)
    (cut1_10_z_5s r 10 h12)
    (cut1_6_10_us r 1 h9)
    (cut6_0_z_us r 1 6 h20)
    (cut6_5_z_us r 1 0 h19)
    (cut6_10_z_us r 1 5 h15)
    (cut6_1_z_10s r 1 h8)

theorem seed24035 (r : Model) : Yes (asgn r) (seeds 24035) :=
  moveClause r 24035 (sparseMask 0x6901450201028103110625063d097109bf0a4f0a5f0b8130ad30b33109310b310d320d321132973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6708 r) rfl
  let h8 := neg h (eq6706 r) rfl
  let h9 := neg h (eq6578 r) rfl
  let h10 := neg h (eq6577 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq322 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 5 10 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h16)
    (cut0_10_z_5s r 1 h11)
    (cut0_2_z_10s r 1 h13)
    (cut0_1_z_us r 1 2 h18)
    (cut5_0_z_us r 0 1 h19)
    (cut5_10_z_us r 0 5 h14)
    (cut5_2_z_10s r 0 h7)
    (cut5_1_z_us r 0 2 h17)
    (cut10_0_z_up r 5 1)
    (cut10_5_z_up r 5 0)
    (cut10_2_z_up r 5 10)
    (cut10_1_z_up r 5 2)
    (cut2_0_10_us r 1 h12)
    (cut2_5_10_us r 0 h8)
    (cut2_10_z_5s r 10 h9)
    (cut2_1_10_us r 2 h5)
    (cut1_0_z_us r 2 1 h20)
    (cut1_5_z_us r 2 0 h15)
    (cut1_10_z_5s r 2 h10)
    (cut1_2_z_10s r 2 h6)

theorem seed24036 (r : Model) : Yes (asgn r) (seeds 24036) :=
  moveClause r 24036 (sparseMask 0xdd01450311042304970625066d097109bf09e90a6d0b8130ad30b33109310d31fd3201320d3211323b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6729 r) rfl
  let h6 := neg h (eq6708 r) rfl
  let h7 := neg h (eq6706 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6578 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 5 10 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_z_us r 3 0 h16)
    (cut0_10_z_5s r 3 h11)
    (cut0_2_z_10s r 3 h13)
    (cut0_3_z_us r 3 2 h18)
    (cut5_0_z_us r 0 3 h19)
    (cut5_10_z_us r 0 5 h14)
    (cut5_2_z_10s r 0 h6)
    (cut5_3_z_us r 0 2 h17)
    (cut10_0_z_up r 5 3)
    (cut10_5_z_up r 5 0)
    (cut10_2_z_up r 5 10)
    (cut10_3_z_up r 5 2)
    (cut2_0_10_us r 3 h12)
    (cut2_5_10_us r 0 h7)
    (cut2_10_z_5s r 10 h10)
    (cut2_3_10_us r 2 h9)
    (cut3_0_z_us r 2 3 h20)
    (cut3_5_z_us r 2 0 h15)
    (cut3_10_z_5s r 2 h5)
    (cut3_2_z_10s r 2 h8)

theorem seed24037 (r : Model) : Yes (asgn r) (seeds 24037) :=
  moveClause r 24037 (sparseMask 0x3d016d0311069b0703076f097109bf09c70a970b8130df30e7310d320d321132153219338933a933ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6913 r) rfl
  let h6 := neg h (eq6912 r) rfl
  let h7 := neg h (eq6896 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 5 10 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_6_us r 0 h14)
    (cut0_10_6_5s r h7)
    (cut0_2_6_10s r h6)
    (cut0_6_z_us r 6 2 h18)
    (cut5_0_z_6s r 0 h13)
    (cut5_10_z_us r 0 5 h16)
    (cut5_2_z_10s r 0 h10)
    (cut5_6_z_us r 0 2 h17)
    (cut10_0_z_up r 5 6)
    (cut10_5_z_up r 5 0)
    (cut10_2_z_up r 5 10)
    (cut10_6_z_up r 5 2)
    (cut2_0_10_6s r h5)
    (cut2_5_10_us r 0 h11)
    (cut2_10_z_5s r 10 h12)
    (cut2_6_10_us r 2 h9)
    (cut6_0_z_us r 2 6 h20)
    (cut6_5_z_us r 2 0 h19)
    (cut6_10_z_us r 2 5 h15)
    (cut6_2_z_10s r 2 h8)

theorem seed24038 (r : Model) : Yes (asgn r) (seeds 24038) :=
  moveClause r 24038 (sparseMask 0x69014502010281041f0625063d097109bf0a4f0ac30b8130af30b53109310b31fb31ff323b329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6780 r) rfl
  let h6 := neg h (eq6779 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6577 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq322 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 5 10 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h16)
    (cut0_10_z_5s r 1 h11)
    (cut0_3_z_10s r 1 h13)
    (cut0_1_z_us r 1 3 h18)
    (cut5_0_z_us r 0 1 h19)
    (cut5_10_z_us r 0 5 h14)
    (cut5_3_z_10s r 0 h5)
    (cut5_1_z_us r 0 3 h17)
    (cut10_0_z_up r 5 1)
    (cut10_5_z_up r 5 0)
    (cut10_3_z_up r 5 10)
    (cut10_1_z_up r 5 3)
    (cut3_0_10_us r 1 h12)
    (cut3_5_10_us r 0 h6)
    (cut3_10_z_5s r 10 h7)
    (cut3_1_10_us r 3 h8)
    (cut1_0_z_us r 3 1 h20)
    (cut1_5_z_us r 3 0 h15)
    (cut1_10_z_5s r 3 h10)
    (cut1_3_z_10s r 3 h9)

theorem seed24039 (r : Model) : Yes (asgn r) (seeds 24039) :=
  moveClause r 24039 (sparseMask 0xa301450315038f041f06250655097109bf09d10ad10b8130af30b53109310d31fd3201323b329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6780 r) rfl
  let h6 := neg h (eq6779 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6578 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq457 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 5 10 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h16)
    (cut0_10_z_5s r 2 h11)
    (cut0_3_z_10s r 2 h13)
    (cut0_2_z_us r 2 3 h18)
    (cut5_0_z_us r 0 2 h19)
    (cut5_10_z_us r 0 5 h14)
    (cut5_3_z_10s r 0 h5)
    (cut5_2_z_us r 0 3 h17)
    (cut10_0_z_up r 5 2)
    (cut10_5_z_up r 5 0)
    (cut10_3_z_up r 5 10)
    (cut10_2_z_up r 5 3)
    (cut3_0_10_us r 2 h12)
    (cut3_5_10_us r 0 h6)
    (cut3_10_z_5s r 10 h7)
    (cut3_2_10_us r 3 h8)
    (cut2_0_z_us r 3 2 h20)
    (cut2_5_z_us r 3 0 h15)
    (cut2_10_z_5s r 3 h10)
    (cut2_3_z_10s r 3 h9)

theorem seed24040 (r : Model) : Yes (asgn r) (seeds 24040) :=
  moveClause r 24040 (sparseMask 0x3d016d041f069b0703076f097109bf09c70af90b8130df30e7323b329f32a132a332a5338933b933bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6921 r) rfl
  let h6 := neg h (eq6920 r) rfl
  let h7 := neg h (eq6896 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6555 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 5 10 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_6_us r 0 h14)
    (cut0_10_6_5s r h7)
    (cut0_3_6_10s r h6)
    (cut0_6_z_us r 6 3 h18)
    (cut5_0_z_6s r 0 h13)
    (cut5_10_z_us r 0 5 h16)
    (cut5_3_z_10s r 0 h10)
    (cut5_6_z_us r 0 3 h17)
    (cut10_0_z_up r 5 6)
    (cut10_5_z_up r 5 0)
    (cut10_3_z_up r 5 10)
    (cut10_6_z_up r 5 3)
    (cut3_0_10_6s r h5)
    (cut3_5_10_us r 0 h11)
    (cut3_10_z_5s r 10 h12)
    (cut3_6_10_us r 3 h9)
    (cut6_0_z_us r 3 6 h20)
    (cut6_5_z_us r 3 0 h19)
    (cut6_10_z_us r 3 5 h15)
    (cut6_3_z_10s r 3 h8)

theorem seed24041 (r : Model) : Yes (asgn r) (seeds 24041) :=
  moveClause r 24041 (sparseMask 0x6901450201028105270625063d097109bf0a4f0b250b8130cb30cd3109310b3203320732b732f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6577 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq788 r) rfl
  let h17 := neg h (eq322 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq164 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 5 10 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h16)
    (cut0_10_z_5s r 1 h11)
    (cut0_4_z_10s r 1 h13)
    (cut0_1_z_us r 1 4 h18)
    (cut5_0_z_us r 0 1 h19)
    (cut5_10_z_us r 0 5 h14)
    (cut5_4_z_10s r 0 h5)
    (cut5_1_z_us r 0 4 h17)
    (cut10_0_z_up r 5 1)
    (cut10_5_z_up r 5 0)
    (cut10_4_z_up r 5 10)
    (cut10_1_z_up r 5 4)
    (cut4_0_10_us r 1 h12)
    (cut4_5_10_us r 0 h6)
    (cut4_10_z_5s r 10 h7)
    (cut4_1_10_us r 4 h8)
    (cut1_0_z_us r 4 1 h20)
    (cut1_5_z_us r 4 0 h15)
    (cut1_10_z_5s r 4 h10)
    (cut1_4_z_10s r 4 h9)

theorem seed24042 (r : Model) : Yes (asgn r) (seeds 24042) :=
  moveClause r 24042 (sparseMask 0x47018f052706af07cb082d097109bf09cd0b630b8130e930f132b732f332f532fb32fd338f34333435) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6982 r) rfl
  let h6 := neg h (eq6981 r) rfl
  let h7 := neg h (eq6899 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 5 10 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_7_us r 0 h14)
    (cut0_10_7_5s r h7)
    (cut0_4_7_10s r h6)
    (cut0_7_z_us r 7 4 h18)
    (cut5_0_z_7s r 0 h13)
    (cut5_10_z_us r 0 5 h16)
    (cut5_4_z_10s r 0 h10)
    (cut5_7_z_us r 0 4 h17)
    (cut10_0_z_up r 5 7)
    (cut10_5_z_up r 5 0)
    (cut10_4_z_up r 5 10)
    (cut10_7_z_up r 5 4)
    (cut4_0_10_7s r h5)
    (cut4_5_10_us r 0 h11)
    (cut4_10_z_5s r 10 h12)
    (cut4_7_10_us r 4 h9)
    (cut7_0_z_us r 4 7 h20)
    (cut7_5_z_us r 4 0 h19)
    (cut7_10_z_us r 4 5 h15)
    (cut7_4_z_10s r 4 h8)

theorem seed24043 (r : Model) : Yes (asgn r) (seeds 24043) :=
  moveClause r 24043 (sparseMask 0x14501e5062506ff097109bf09c70a4f0b81307b30813109312131253147314f32133217338b338d34f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7076 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6711 r) rfl
  let h9 := neg h (eq6709 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6576 r) rfl
  let h15 := neg h (eq6508 r) rfl
  let h16 := neg h (eq6505 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 10 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h19)
    (cut0_10_z_5s r 1 h14)
    (cut0_6_z_10s r 1 h11)
    (cut0_1_z_6s r 1 h16)
    (cut5_0_z_us r 0 1 h20)
    (cut5_10_z_us r 0 5 h18)
    (cut5_6_z_10s r 0 h7)
    (cut5_1_z_6s r 0 h12)
    (cut10_0_z_up r 5 1)
    (cut10_5_z_up r 5 0)
    (cut10_6_z_up r 5 10)
    (cut10_1_z_up r 5 6)
    (cut6_0_10_us r 1 h10)
    (cut6_5_10_us r 0 h6)
    (cut6_10_z_us r 10 5 h17)
    (cut6_1_10_us r 6 h8)
    (cut1_0_6_us r 1 h15)
    (cut1_5_6_us r 0 h13)
    (cut1_10_6_5s r h5)
    (cut1_6_z_10s r 6 h9)

theorem seed24044 (r : Model) : Yes (asgn r) (seeds 24044) :=
  moveClause r 24044 (sparseMask 0x14502f9062506ff097109bf09c709d10b81307d30833109312331273147314f32153219338b338d3551) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7124 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6576 r) rfl
  let h15 := neg h (eq6509 r) rfl
  let h16 := neg h (eq6506 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 10 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h19)
    (cut0_10_z_5s r 2 h14)
    (cut0_6_z_10s r 2 h11)
    (cut0_2_z_6s r 2 h16)
    (cut5_0_z_us r 0 2 h20)
    (cut5_10_z_us r 0 5 h18)
    (cut5_6_z_10s r 0 h7)
    (cut5_2_z_6s r 0 h12)
    (cut10_0_z_up r 5 2)
    (cut10_5_z_up r 5 0)
    (cut10_6_z_up r 5 10)
    (cut10_2_z_up r 5 6)
    (cut6_0_10_us r 2 h10)
    (cut6_5_10_us r 0 h6)
    (cut6_10_z_us r 10 5 h17)
    (cut6_2_10_us r 6 h8)
    (cut2_0_6_us r 2 h15)
    (cut2_5_6_us r 0 h13)
    (cut2_10_6_5s r h5)
    (cut2_6_z_10s r 6 h9)

theorem seed24045 (r : Model) : Yes (asgn r) (seeds 24045) :=
  moveClause r 24045 (sparseMask 0x1450407062506ff097109bf09c709e90b81307f308531093147314f3245324732a332a5338b338d359d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7162 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6576 r) rfl
  let h15 := neg h (eq6510 r) rfl
  let h16 := neg h (eq6507 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 10 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h19)
    (cut0_10_z_5s r 3 h14)
    (cut0_6_z_10s r 3 h13)
    (cut0_3_z_6s r 3 h16)
    (cut5_0_z_us r 0 3 h20)
    (cut5_10_z_us r 0 5 h18)
    (cut5_6_z_10s r 0 h7)
    (cut5_3_z_6s r 0 h10)
    (cut10_0_z_up r 5 3)
    (cut10_5_z_up r 5 0)
    (cut10_6_z_up r 5 10)
    (cut10_3_z_up r 5 6)
    (cut6_0_10_us r 3 h12)
    (cut6_5_10_us r 0 h6)
    (cut6_10_z_us r 10 5 h17)
    (cut6_3_10_us r 6 h8)
    (cut3_0_6_us r 3 h15)
    (cut3_5_6_us r 0 h11)
    (cut3_10_6_5s r h5)
    (cut3_6_z_10s r 6 h9)

theorem seed24046 (r : Model) : Yes (asgn r) (seeds 24046) :=
  moveClause r 24046 (sparseMask 0x47018f06af06ff07b5097109bf09c709cd0b8130e930f1312b3341338b338d338f34073409344b344d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6994 r) rfl
  let h6 := neg h (eq6993 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6899 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6564 r) rfl
  let h15 := neg h (eq6560 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 5 10 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_7_us r 0 h15)
    (cut0_10_7_5s r h9)
    (cut0_6_7_10s r h6)
    (cut0_7_z_6s r 7 h13)
    (cut5_0_z_7s r 0 h14)
    (cut5_10_z_us r 0 5 h18)
    (cut5_6_z_10s r 0 h11)
    (cut5_7_z_6s r 0 h12)
    (cut10_0_z_up r 5 7)
    (cut10_5_z_up r 5 0)
    (cut10_6_z_up r 5 10)
    (cut10_7_z_up r 5 6)
    (cut6_0_10_7s r h5)
    (cut6_5_10_us r 0 h10)
    (cut6_10_z_us r 10 5 h17)
    (cut6_7_10_us r 6 h8)
    (cut7_0_z_us r 6 7 h20)
    (cut7_5_z_us r 6 0 h19)
    (cut7_10_z_us r 6 5 h16)
    (cut7_6_z_10s r 6 h7)

theorem seed24047 (r : Model) : Yes (asgn r) (seeds 24047) :=
  moveClause r 24047 (sparseMask 0x5101ab06c106ff078e0869097109bf09c709d00b8130f330fb31353345338b338d3395340d347f3481) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7020 r) rfl
  let h6 := neg h (eq7019 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6902 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6569 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 10 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_8_us r 0 h14)
    (cut0_10_8_5s r h8)
    (cut0_6_8_10s r h6)
    (cut0_8_z_6s r 8 h12)
    (cut5_0_z_8s r 0 h13)
    (cut5_10_z_us r 0 5 h16)
    (cut5_6_z_10s r 0 h10)
    (cut5_8_z_6s r 0 h11)
    (cut10_0_z_up r 5 8)
    (cut10_5_z_up r 5 0)
    (cut10_6_z_up r 5 10)
    (cut10_8_z_up r 5 6)
    (cut6_0_10_8s r h5)
    (cut6_5_10_us r 0 h9)
    (cut6_10_z_us r 10 5 h15)
    (cut6_8_10_us r 6 h7)
    (cut8_0_z_us r 6 8 h18)
    (cut8_5_z_us r 6 0 h17)
    (cut8_10_z_up r 6 5 h20)
    (cut8_6_z_10p r 6 h19)

theorem seed24048 (r : Model) : Yes (asgn r) (seeds 24048) :=
  moveClause r 24048 (sparseMask 0x5b01c006d006ff0901097109bf09c70b8130fd3105313f3349338b338d33993411349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6904 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6574 r) rfl
  let h14 := neg h (eq6570 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 0 5 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h14)
    (cut0_10_9_5s r h8)
    (cut0_6_9_10s r h6)
    (cut0_9_z_6s r 9 h12)
    (cut5_0_z_9s r 0 h13)
    (cut5_10_z_us r 0 5 h16)
    (cut5_6_z_10s r 0 h10)
    (cut5_9_z_6s r 0 h11)
    (cut10_0_z_up r 5 9)
    (cut10_5_z_up r 5 0)
    (cut10_6_z_up r 5 10)
    (cut10_9_z_up r 5 6)
    (cut6_0_10_9s r h5)
    (cut6_5_10_us r 0 h9)
    (cut6_10_z_us r 10 5 h15)
    (cut6_9_10_us r 6 h7)
    (cut9_0_z_up r 6 9 h17)
    (cut9_5_z_up r 6 0 h18)
    (cut9_10_z_up r 6 5)
    (cut9_6_z_10p r 6)

theorem seed24049 (r : Model) : Yes (asgn r) (seeds 24049) :=
  moveClause r 24049 (sparseMask 0x14501eb062507c7097109bf09cd0a4f0b813087308d3109316131653185318d321b321f339133933505) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7086 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6576 r) rfl
  let h15 := neg h (eq6514 r) rfl
  let h16 := neg h (eq6511 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 10 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h19)
    (cut0_10_z_5s r 1 h14)
    (cut0_7_z_10s r 1 h11)
    (cut0_1_z_7s r 1 h16)
    (cut5_0_z_us r 0 1 h20)
    (cut5_10_z_us r 0 5 h18)
    (cut5_7_z_10s r 0 h7)
    (cut5_1_z_7s r 0 h12)
    (cut10_0_z_up r 5 1)
    (cut10_5_z_up r 5 0)
    (cut10_7_z_up r 5 10)
    (cut10_1_z_up r 5 7)
    (cut7_0_10_us r 1 h10)
    (cut7_5_10_us r 0 h6)
    (cut7_10_z_us r 10 5 h17)
    (cut7_1_10_us r 7 h8)
    (cut1_0_7_us r 1 h15)
    (cut1_5_7_us r 0 h13)
    (cut1_10_7_5s r h5)
    (cut1_7_z_10s r 7 h9)

theorem seed24050 (r : Model) : Yes (asgn r) (seeds 24050) :=
  moveClause r 24050 (sparseMask 0x14502ff062507c7097109bf09cd09d10b813089308f3109316331673185318d321d3221339133933561) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7132 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6576 r) rfl
  let h15 := neg h (eq6515 r) rfl
  let h16 := neg h (eq6512 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 10 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h19)
    (cut0_10_z_5s r 2 h14)
    (cut0_7_z_10s r 2 h11)
    (cut0_2_z_7s r 2 h16)
    (cut5_0_z_us r 0 2 h20)
    (cut5_10_z_us r 0 5 h18)
    (cut5_7_z_10s r 0 h7)
    (cut5_2_z_7s r 0 h12)
    (cut10_0_z_up r 5 2)
    (cut10_5_z_up r 5 0)
    (cut10_7_z_up r 5 10)
    (cut10_2_z_up r 5 7)
    (cut7_0_10_us r 2 h10)
    (cut7_5_10_us r 0 h6)
    (cut7_10_z_us r 10 5 h17)
    (cut7_2_10_us r 7 h8)
    (cut2_0_7_us r 2 h15)
    (cut2_5_7_us r 0 h13)
    (cut2_10_7_5s r h5)
    (cut2_7_z_10s r 7 h9)

theorem seed24051 (r : Model) : Yes (asgn r) (seeds 24051) :=
  moveClause r 24051 (sparseMask 0x145040d062507c7097109bf09cd09e90b81308b309131093185318d3259325b32a732a93391339335a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7168 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6576 r) rfl
  let h15 := neg h (eq6516 r) rfl
  let h16 := neg h (eq6513 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 10 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h19)
    (cut0_10_z_5s r 3 h14)
    (cut0_7_z_10s r 3 h13)
    (cut0_3_z_7s r 3 h16)
    (cut5_0_z_us r 0 3 h20)
    (cut5_10_z_us r 0 5 h18)
    (cut5_7_z_10s r 0 h7)
    (cut5_3_z_7s r 0 h10)
    (cut10_0_z_up r 5 3)
    (cut10_5_z_up r 5 0)
    (cut10_7_z_up r 5 10)
    (cut10_3_z_up r 5 7)
    (cut7_0_10_us r 3 h12)
    (cut7_5_10_us r 0 h6)
    (cut7_10_z_us r 10 5 h17)
    (cut7_3_10_us r 7 h8)
    (cut3_0_7_us r 3 h15)
    (cut3_5_7_us r 0 h11)
    (cut3_10_7_5s r h5)
    (cut3_7_z_10s r 7 h9)

theorem seed24052 (r : Model) : Yes (asgn r) (seeds 24052) :=
  moveClause r 24052 (sparseMask 0x51018a01ab06c107c70848086d08ec097109bf09cd09d00b8130f330fb317333573391339333953485) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6902 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_8_us r 0 h12)
    (cut0_10_8_5s r h6)
    (cut0_7_8_10s r h5)
    (cut0_8_z_7s r 8 h10)
    (cut5_0_z_8s r 0 h11)
    (cut5_10_z_us r 0 5 h14)
    (cut5_7_z_10s r 0 h8)
    (cut5_8_z_7s r 0 h9)
    (cut10_0_z_up r 5 8)
    (cut10_5_z_up r 5 0)
    (cut10_7_z_up r 5 10)
    (cut10_8_z_up r 5 7)
    (cut7_0_10_8p r h17)
    (cut7_5_10_us r 0 h7)
    (cut7_10_z_us r 10 5 h13)
    (cut7_8_10_up r 7 h19)
    (cut8_0_z_us r 7 8 h16)
    (cut8_5_z_us r 7 0 h15)
    (cut8_10_z_up r 7 5 h20)
    (cut8_7_z_10p r 7 h18)

theorem seed24053 (r : Model) : Yes (asgn r) (seeds 24053) :=
  moveClause r 24053 (sparseMask 0x5b018601c006d007c709050966097109bf09cd0b8130fd3105317d335b339133933399349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6904 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 0 5 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h12)
    (cut0_10_9_5s r h6)
    (cut0_7_9_10s r h5)
    (cut0_9_z_7s r 9 h10)
    (cut5_0_z_9s r 0 h11)
    (cut5_10_z_us r 0 5 h14)
    (cut5_7_z_10s r 0 h8)
    (cut5_9_z_7s r 0 h9)
    (cut10_0_z_up r 5 9)
    (cut10_5_z_up r 5 0)
    (cut10_7_z_up r 5 10)
    (cut10_9_z_up r 5 7)
    (cut7_0_10_9p r h15)
    (cut7_5_10_us r 0 h7)
    (cut7_10_z_us r 10 5 h13)
    (cut7_9_10_up r 7 h18)
    (cut9_0_z_up r 7 9 h16)
    (cut9_5_z_up r 7 0 h17)
    (cut9_10_z_up r 7 5)
    (cut9_7_z_10p r 7)

theorem seed24054 (r : Model) : Yes (asgn r) (seeds 24054) :=
  moveClause r 24054 (sparseMask 0x14501a601f102c0062506be0879097109bf09d00a4f0b81309330993109319f31a331bf322333973519) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq7096 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq788 r) rfl
  let h16 := neg h (eq164 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 10 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h15)
    (cut0_10_z_5s r 1 h11)
    (cut0_8_z_10s r 1 h8)
    (cut0_1_z_8s r 1 h13)
    (cut5_0_z_us r 0 1 h16)
    (cut5_10_z_us r 0 5 h14)
    (cut5_8_z_10s r 0 h6)
    (cut5_1_z_8s r 0 h9)
    (cut10_0_z_up r 5 1)
    (cut10_5_z_up r 5 0)
    (cut10_8_z_up r 5 10)
    (cut10_1_z_up r 5 8)
    (cut8_0_10_up r 1 h17)
    (cut8_5_10_up r 0 h19)
    (cut8_10_z_up r 10 5 h20)
    (cut8_1_10_up r 8 h18)
    (cut1_0_8_us r 1 h12)
    (cut1_5_8_us r 0 h10)
    (cut1_10_8_5s r h5)
    (cut1_8_z_10s r 8 h7)

theorem seed24055 (r : Model) : Yes (asgn r) (seeds 24055) :=
  moveClause r 24055 (sparseMask 0x14501a6041304d6062506be0879097109bf09d009e90b813097309d310931bf326f327132ab339735b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7174 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq788 r) rfl
  let h16 := neg h (eq164 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 10 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h15)
    (cut0_10_z_5s r 3 h11)
    (cut0_8_z_10s r 3 h10)
    (cut0_3_z_8s r 3 h13)
    (cut5_0_z_us r 0 3 h16)
    (cut5_10_z_us r 0 5 h14)
    (cut5_8_z_10s r 0 h6)
    (cut5_3_z_8s r 0 h8)
    (cut10_0_z_up r 5 3)
    (cut10_5_z_up r 5 0)
    (cut10_8_z_up r 5 10)
    (cut10_3_z_up r 5 8)
    (cut8_0_10_up r 3 h17)
    (cut8_5_10_up r 0 h19)
    (cut8_10_z_up r 10 5 h20)
    (cut8_3_10_up r 8 h18)
    (cut3_0_8_us r 3 h12)
    (cut3_5_8_us r 0 h9)
    (cut3_10_8_5s r h5)
    (cut3_8_z_10s r 8 h7)

theorem seed24056 (r : Model) : Yes (asgn r) (seeds 24056) :=
  moveClause r 24056 (sparseMask 0x3d01a606be06f3078e0879097109bf09d00b8130df30e73133313b336333653389339733f333f5340d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6962 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6949 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6896 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6559 r) rfl
  let h15 := neg h (eq6555 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 10 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_6_us r 0 h15)
    (cut0_10_6_5s r h9)
    (cut0_8_6_10s r h7)
    (cut0_6_z_8s r 6 h13)
    (cut5_0_z_6s r 0 h14)
    (cut5_10_z_us r 0 5 h16)
    (cut5_8_z_10s r 0 h8)
    (cut5_6_z_8s r 0 h11)
    (cut10_0_z_up r 5 6)
    (cut10_5_z_up r 5 0)
    (cut10_8_z_up r 5 10)
    (cut10_6_z_up r 5 8)
    (cut8_0_10_up r 6 h17)
    (cut8_5_10_up r 0 h18)
    (cut8_10_z_up r 10 5 h20)
    (cut8_6_10_up r 8 h19)
    (cut6_0_8_us r 6 h12)
    (cut6_5_8_us r 0 h10)
    (cut6_10_8_us r 5 h6)
    (cut6_8_z_10s r 8 h5)

theorem seed24057 (r : Model) : Yes (asgn r) (seeds 24057) :=
  moveClause r 24057 (sparseMask 0x4701a606be07bb0848087908ec097109bf09cc09d00b8130e930f1317131793369336b338f33973451) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6996 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6899 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq212 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_7_us r 0 h13)
    (cut0_10_7_5s r h7)
    (cut0_8_7_10s r h5)
    (cut0_7_z_8s r 7 h11)
    (cut5_0_z_7s r 0 h12)
    (cut5_10_z_us r 0 5 h14)
    (cut5_8_z_10s r 0 h6)
    (cut5_7_z_8s r 0 h9)
    (cut10_0_z_up r 5 7)
    (cut10_5_z_up r 5 0)
    (cut10_8_z_up r 5 10)
    (cut10_7_z_up r 5 8)
    (cut8_0_10_up r 7 h15)
    (cut8_5_10_up r 0 h16)
    (cut8_10_z_up r 10 5 h20)
    (cut8_7_10_up r 8 h17)
    (cut7_0_8_us r 7 h10)
    (cut7_5_8_us r 0 h8)
    (cut7_10_8_up r 5 h19)
    (cut7_8_z_10p r 8 h18)

theorem seed24058 (r : Model) : Yes (asgn r) (seeds 24058) :=
  moveClause r 24058 (sparseMask 0x5b01c006be06d008790909097109bf09d00b8130fd310531b9336f3397339934a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq6904 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq225 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 5 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_5_9_us r 0 h11)
    (cut0_10_9_5s r h6)
    (cut0_8_9_10s r h5)
    (cut0_9_z_8s r 9 h9)
    (cut5_0_z_9s r 0 h10)
    (cut5_10_z_us r 0 5 h12)
    (cut5_8_z_10s r 0 h7)
    (cut5_9_z_8s r 0 h8)
    (cut10_0_z_up r 5 9)
    (cut10_5_z_up r 5 0)
    (cut10_8_z_up r 5 10)
    (cut10_9_z_up r 5 8)
    (cut8_0_10_9p r )
    (cut8_5_10_up r 0 h14)
    (cut8_10_z_up r 10 5 h16)
    (cut8_9_10_up r 8)
    (cut9_0_z_up r 8 9 h13)
    (cut9_5_z_up r 8 0 h15)
    (cut9_10_z_up r 8 5)
    (cut9_8_z_10p r 8)

theorem seed24059 (r : Model) : Yes (asgn r) (seeds 24059) :=
  moveClause r 24059 (sparseMask 0x14501f70625090f097109bf0a4f0b81309f30a5310931d731db31f33227339b352d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq253 r) rfl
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
  fiveTest r.q 0 5 10 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 1 0 h15)
    (cut0_10_z_5s r 1 h11)
    (cut0_9_z_10s r 1 h8)
    (cut0_1_z_9s r 1 h13)
    (cut5_0_z_us r 0 1 h16)
    (cut5_10_z_us r 0 5 h14)
    (cut5_9_z_10s r 0 h6)
    (cut5_1_z_9s r 0 h9)
    (cut10_0_z_up r 5 1)
    (cut10_5_z_up r 5 0)
    (cut10_9_z_up r 5 10)
    (cut10_1_z_up r 5 9)
    (cut9_0_10_up r 1)
    (cut9_5_10_up r 0)
    (cut9_10_z_up r 10 5)
    (cut9_1_10_up r 9)
    (cut1_0_9_us r 1 h12)
    (cut1_5_9_us r 0 h10)
    (cut1_10_9_5s r h5)
    (cut1_9_z_10s r 9 h7)

theorem seed24060 (r : Model) : Yes (asgn r) (seeds 24060) :=
  moveClause r 24060 (sparseMask 0x145030b0625090f097109bf09d10b8130a130a7310931d931dd31f33229339b3581) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq391 r) rfl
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
  fiveTest r.q 0 5 10 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 2 0 h15)
    (cut0_10_z_5s r 2 h11)
    (cut0_9_z_10s r 2 h8)
    (cut0_2_z_9s r 2 h13)
    (cut5_0_z_us r 0 2 h16)
    (cut5_10_z_us r 0 5 h14)
    (cut5_9_z_10s r 0 h6)
    (cut5_2_z_9s r 0 h9)
    (cut10_0_z_up r 5 2)
    (cut10_5_z_up r 5 0)
    (cut10_9_z_up r 5 10)
    (cut10_2_z_up r 5 9)
    (cut9_0_10_up r 2)
    (cut9_5_10_up r 0)
    (cut9_10_z_up r 10 5)
    (cut9_2_10_up r 9)
    (cut2_0_9_us r 2 h12)
    (cut2_5_9_us r 0 h10)
    (cut2_10_9_5s r h5)
    (cut2_9_z_10s r 9 h7)

theorem seed24061 (r : Model) : Yes (asgn r) (seeds 24061) :=
  moveClause r 24061 (sparseMask 0x14504190625090f097109bf09e90b8130a330a9310931f33287328932ad339b35c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7180 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq788 r) rfl
  let h16 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 10 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 3 0 h15)
    (cut0_10_z_5s r 3 h11)
    (cut0_9_z_10s r 3 h10)
    (cut0_3_z_9s r 3 h13)
    (cut5_0_z_us r 0 3 h16)
    (cut5_10_z_us r 0 5 h14)
    (cut5_9_z_10s r 0 h6)
    (cut5_3_z_9s r 0 h8)
    (cut10_0_z_up r 5 3)
    (cut10_5_z_up r 5 0)
    (cut10_9_z_up r 5 10)
    (cut10_3_z_up r 5 9)
    (cut9_0_10_up r 3)
    (cut9_5_10_up r 0)
    (cut9_10_z_up r 10 5)
    (cut9_3_10_up r 9)
    (cut3_0_9_us r 3 h12)
    (cut3_5_9_us r 0 h9)
    (cut3_10_9_5s r h5)
    (cut3_9_z_10s r 9 h7)

theorem seed24062 (r : Model) : Yes (asgn r) (seeds 24062) :=
  moveClause r 24062 (sparseMask 0x14505210625090f097109bf09fd0b8130c730c9310931f332e332e53301339b35ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7202 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq788 r) rfl
  let h16 := neg h (eq164 r) rfl
  fiveTest r.q 0 5 10 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_z_us r 4 0 h15)
    (cut0_10_z_5s r 4 h11)
    (cut0_9_z_10s r 4 h10)
    (cut0_4_z_9s r 4 h13)
    (cut5_0_z_us r 0 4 h16)
    (cut5_10_z_us r 0 5 h14)
    (cut5_9_z_10s r 0 h6)
    (cut5_4_z_9s r 0 h8)
    (cut10_0_z_up r 5 4)
    (cut10_5_z_up r 5 0)
    (cut10_9_z_up r 5 10)
    (cut10_4_z_up r 5 9)
    (cut9_0_10_up r 4)
    (cut9_5_10_up r 0)
    (cut9_10_z_up r 10 5)
    (cut9_4_10_up r 9)
    (cut4_0_9_us r 4 h12)
    (cut4_5_9_us r 0 h9)
    (cut4_10_9_5s r h5)
    (cut4_9_z_10s r 9 h7)

theorem seed24063 (r : Model) : Yes (asgn r) (seeds 24063) :=
  moveClause r 24063 (sparseMask 0x5101aa06c00873090f097109bf0b8130f330fb31b733833395339b3487) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1474 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7023 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6902 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq865 r) rfl
  fiveTest r.q 0 5 10 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_5_8_us r 0 h11)
    (cut0_10_8_5s r h7)
    (cut0_9_8_10s r h5)
    (cut0_8_z_9s r 8 h9)
    (cut5_0_z_8s r 0 h10)
    (cut5_10_z_us r 0 5 h12)
    (cut5_9_z_10s r 0 h6)
    (cut5_8_z_9s r 0 h8)
    (cut10_0_z_up r 5 8)
    (cut10_5_z_up r 5 0)
    (cut10_9_z_up r 5 10)
    (cut10_8_z_up r 5 9)
    (cut9_0_10_up r 8)
    (cut9_5_10_up r 0)
    (cut9_10_z_up r 10 5)
    (cut9_8_10_up r 9)
    (cut8_0_9_up r 8 h13)
    (cut8_5_9_up r 0 h14)
    (cut8_10_9_up r 5)
    (cut8_9_z_10p r 9)

theorem seed24064 (r : Model) : Yes (asgn r) (seeds 24064) :=
  moveClause r 24064 (sparseMask 0x250037029904af07190745098509a909c709f90b150bc730af30b5311131153147314b314f34c334c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq29 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7054 r) rfl
  let h6 := neg h (eq7053 r) rfl
  let h7 := neg h (eq6611 r) rfl
  let h8 := neg h (eq6609 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6582 r) rfl
  let h11 := neg h (eq6580 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 0 6 1 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h9)
    (cut0_1_10_6s r h6)
    (cut0_3_10_us r 1 h13)
    (cut0_10_z_us r 10 3 h16)
    (cut6_0_z_10s r 0 h7)
    (cut6_1_z_us r 0 6 h20)
    (cut6_3_z_us r 0 1 h19)
    (cut6_10_z_us r 0 3 h14)
    (cut1_0_6_10s r h5)
    (cut1_6_z_us r 6 0 h18)
    (cut1_3_6_us r 1 h11)
    (cut1_10_6_us r 3 h8)
    (cut3_0_z_10s r 1 h12)
    (cut3_6_z_us r 1 0 h17)
    (cut3_1_z_6s r 1 h10)
    (cut3_10_z_us r 1 3 h15)
    (cut10_0_z_up r 3 10)
    (cut10_6_z_up r 3 0)
    (cut10_1_z_up r 3 6)
    (cut10_3_z_up r 3 1)

theorem seed24065 (r : Model) : Yes (asgn r) (seeds 24065) :=
  moveClause r 24065 (sparseMask 0x47018f01e5029902af05b105c70719075b078107cb081b083d0a0d0b630bc730bf30c13119311d3129312d313134b734b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7048 r) rfl
  let h6 := neg h (eq7047 r) rfl
  let h7 := neg h (eq6596 r) rfl
  let h8 := neg h (eq6594 r) rfl
  let h9 := neg h (eq6592 r) rfl
  let h10 := neg h (eq6586 r) rfl
  let h11 := neg h (eq6584 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 6 1 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_7_us r 0 h9)
    (cut0_1_7_6s r h6)
    (cut0_4_7_us r 1 h13)
    (cut0_7_z_us r 7 4 h16)
    (cut6_0_z_7s r 0 h7)
    (cut6_1_z_us r 0 6 h23)
    (cut6_4_z_us r 0 1 h21)
    (cut6_7_z_us r 0 4 h14)
    (cut1_0_6_7s r h5)
    (cut1_6_z_us r 6 0 h19)
    (cut1_4_6_us r 1 h11)
    (cut1_7_6_us r 4 h8)
    (cut4_0_z_7s r 1 h12)
    (cut4_6_z_us r 1 0 h18)
    (cut4_1_z_6s r 1 h10)
    (cut4_7_z_us r 1 4 h15)
    (cut7_0_z_us r 4 7 h24)
    (cut7_6_z_us r 4 0 h17)
    (cut7_1_z_us r 4 6 h22)
    (cut7_4_z_us r 4 1 h20)

theorem seed24066 (r : Model) : Yes (asgn r) (seeds 24066) :=
  moveClause r 24066 (sparseMask 0x250037029905b10719075b098509b509c70a0d0b750bc730cb30cd3119311d3147314b314f34c334c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq29 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7054 r) rfl
  let h6 := neg h (eq7053 r) rfl
  let h7 := neg h (eq6611 r) rfl
  let h8 := neg h (eq6609 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6586 r) rfl
  let h11 := neg h (eq6584 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 0 6 1 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h9)
    (cut0_1_10_6s r h6)
    (cut0_4_10_us r 1 h13)
    (cut0_10_z_us r 10 4 h16)
    (cut6_0_z_10s r 0 h7)
    (cut6_1_z_us r 0 6 h20)
    (cut6_4_z_us r 0 1 h19)
    (cut6_10_z_us r 0 4 h14)
    (cut1_0_6_10s r h5)
    (cut1_6_z_us r 6 0 h18)
    (cut1_4_6_us r 1 h11)
    (cut1_10_6_us r 4 h8)
    (cut4_0_z_10s r 1 h12)
    (cut4_6_z_us r 1 0 h17)
    (cut4_1_z_6s r 1 h10)
    (cut4_10_z_us r 1 4 h15)
    (cut10_0_z_up r 4 10)
    (cut10_6_z_up r 4 0)
    (cut10_1_z_up r 4 6)
    (cut10_4_z_up r 4 1)

theorem seed24067 (r : Model) : Yes (asgn r) (seeds 24067) :=
  moveClause r 24067 (sparseMask 0x47018f01e5029902af069b06af0719076f078107b1082d083d0a1d0bc730e930eb30f1312131253129313134b734b934eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7073 r) rfl
  let h6 := neg h (eq7048 r) rfl
  let h7 := neg h (eq7047 r) rfl
  let h8 := neg h (eq6596 r) rfl
  let h9 := neg h (eq6592 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6588 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 6 1 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_7_us r 0 h9)
    (cut0_1_7_6s r h7)
    (cut0_5_7_us r 1 h14)
    (cut0_7_z_5s r 7 h13)
    (cut6_0_z_7s r 0 h8)
    (cut6_1_z_us r 0 6 h23)
    (cut6_5_z_us r 0 1 h21)
    (cut6_7_z_us r 0 5 h15)
    (cut1_0_6_7s r h6)
    (cut1_6_z_us r 6 0 h19)
    (cut1_5_6_us r 1 h11)
    (cut1_7_6_5s r h5)
    (cut5_0_z_7s r 1 h12)
    (cut5_6_z_us r 1 0 h18)
    (cut5_1_z_6s r 1 h10)
    (cut5_7_z_us r 1 5 h16)
    (cut7_0_z_us r 5 7 h24)
    (cut7_6_z_us r 5 0 h17)
    (cut7_1_z_us r 5 6 h22)
    (cut7_5_z_us r 5 1 h20)

theorem seed24068 (r : Model) : Yes (asgn r) (seeds 24068) :=
  moveClause r 24068 (sparseMask 0x5101ab01e5029902c3069b06c10719076f0791086508d508e30a1d0bc730f330f530fb312131253133313b34bb34bd34ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7074 r) rfl
  let h6 := neg h (eq7050 r) rfl
  let h7 := neg h (eq7049 r) rfl
  let h8 := neg h (eq6601 r) rfl
  let h9 := neg h (eq6597 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6588 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 6 1 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_8_us r 0 h9)
    (cut0_1_8_6s r h7)
    (cut0_5_8_us r 1 h14)
    (cut0_8_z_5s r 8 h13)
    (cut6_0_z_8s r 0 h8)
    (cut6_1_z_us r 0 6 h23)
    (cut6_5_z_us r 0 1 h21)
    (cut6_8_z_us r 0 5 h15)
    (cut1_0_6_8s r h6)
    (cut1_6_z_us r 6 0 h19)
    (cut1_5_6_us r 1 h11)
    (cut1_8_6_5s r h5)
    (cut5_0_z_8s r 1 h12)
    (cut5_6_z_us r 1 0 h18)
    (cut5_1_z_6s r 1 h10)
    (cut5_8_z_us r 1 5 h16)
    (cut8_0_z_us r 5 8 h24)
    (cut8_6_z_us r 5 0 h17)
    (cut8_1_z_us r 5 6 h22)
    (cut8_5_z_us r 5 1 h20)

theorem seed24069 (r : Model) : Yes (asgn r) (seeds 24069) :=
  moveClause r 24069 (sparseMask 0x1f003701c0029902d4069b06d00719076f079e08fd095709610a1d0bc730fd30ff310531213125313d314534bf34c134ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq29 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7075 r) rfl
  let h6 := neg h (eq7052 r) rfl
  let h7 := neg h (eq7051 r) rfl
  let h8 := neg h (eq6606 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6588 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6570 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 1 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h9)
    (cut0_1_9_6s r h7)
    (cut0_5_9_us r 1 h14)
    (cut0_9_z_5s r 9 h13)
    (cut6_0_z_9s r 0 h8)
    (cut6_1_z_us r 0 6 h20)
    (cut6_5_z_us r 0 1 h19)
    (cut6_9_z_us r 0 5 h15)
    (cut1_0_6_9s r h6)
    (cut1_6_z_us r 6 0 h18)
    (cut1_5_6_us r 1 h11)
    (cut1_9_6_5s r h5)
    (cut5_0_z_9s r 1 h12)
    (cut5_6_z_us r 1 0 h17)
    (cut5_1_z_6s r 1 h10)
    (cut5_9_z_us r 1 5 h16)
    (cut9_0_z_up r 5 9 h21)
    (cut9_6_z_up r 5 0 h24)
    (cut9_1_z_up r 5 6 h22)
    (cut9_5_z_up r 5 1 h23)

theorem seed24078 (r : Model) : Yes (asgn r) (seeds 24078) :=
  moveClause r 24078 (sparseMask 0x33016d018f01e5029902af060f06af07190781082d083d0a370bc730e130e930eb30f1312d3351335334a334a536033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7214 r) rfl
  let h6 := neg h (eq7213 r) rfl
  let h7 := neg h (eq7038 r) rfl
  let h8 := neg h (eq7037 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6594 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6556 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 1 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_5_us r 0 h15)
    (cut0_1_5_6s r h8)
    (cut0_7_5_us r 1 h13)
    (cut0_5_z_7s r 5 h14)
    (cut6_0_z_us r 0 5 h24)
    (cut6_1_z_us r 0 6 h22)
    (cut6_7_z_us r 0 1 h16)
    (cut6_5_z_7s r 0 h9)
    (cut1_0_6_5s r h7)
    (cut1_6_z_us r 6 0 h19)
    (cut1_7_6_us r 1 h11)
    (cut1_5_6_7s r h6)
    (cut7_0_z_us r 1 5 h23)
    (cut7_6_z_us r 1 0 h18)
    (cut7_1_z_us r 1 6 h21)
    (cut7_5_z_us r 1 7 h20)
    (cut5_0_7_us r 5 h12)
    (cut5_6_7_us r 0 h10)
    (cut5_1_7_6s r h5)
    (cut5_7_z_us r 7 1 h17)

theorem seed24081 (r : Model) : Yes (asgn r) (seeds 24081) :=
  moveClause r 24081 (sparseMask 0x5b01c001e5029902af02d407190781079e083d0856090509690a370bc7312d313d3145317b317d318333e334bf34c13609) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7216 r) rfl
  let h6 := neg h (eq7052 r) rfl
  let h7 := neg h (eq7051 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 6 1 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h13)
    (cut0_1_9_6s r h7)
    (cut0_7_9_us r 1 h11)
    (cut0_9_z_7s r 9 h10)
    (cut6_0_z_9s r 0 h12)
    (cut6_1_z_us r 0 6 h20)
    (cut6_7_z_us r 0 1 h16)
    (cut6_9_z_7s r 0 h8)
    (cut1_0_6_9s r h6)
    (cut1_6_z_us r 6 0 h18)
    (cut1_7_6_us r 1 h14)
    (cut1_9_6_7s r h5)
    (cut7_0_z_9s r 1 h9)
    (cut7_6_z_us r 1 0 h17)
    (cut7_1_z_us r 1 6 h19)
    (cut7_9_z_us r 1 7 h15)
    (cut9_0_z_up r 7 9 h21)
    (cut9_6_z_up r 7 0 h23)
    (cut9_1_z_up r 7 6 h22)
    (cut9_7_z_up r 7 1 h24)

theorem seed24083 (r : Model) : Yes (asgn r) (seeds 24083) :=
  moveClause r 24083 (sparseMask 0x6501e5029902af07190781083d097909cd0a370bc7312d3147314f31853187318d33e734c334c5360b) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7217 r) rfl
  let h6 := neg h (eq7054 r) rfl
  let h7 := neg h (eq7053 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 0 6 1 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h13)
    (cut0_1_10_6s r h7)
    (cut0_7_10_us r 1 h11)
    (cut0_10_z_7s r 10 h10)
    (cut6_0_z_10s r 0 h12)
    (cut6_1_z_us r 0 6 h20)
    (cut6_7_z_us r 0 1 h16)
    (cut6_10_z_7s r 0 h8)
    (cut1_0_6_10s r h6)
    (cut1_6_z_us r 6 0 h18)
    (cut1_7_6_us r 1 h14)
    (cut1_10_6_7s r h5)
    (cut7_0_z_10s r 1 h9)
    (cut7_6_z_us r 1 0 h17)
    (cut7_1_z_us r 1 6 h19)
    (cut7_10_z_us r 1 7 h15)
    (cut10_0_z_up r 7 10)
    (cut10_6_z_up r 7 0)
    (cut10_1_z_up r 7 6)
    (cut10_7_z_up r 7 1)

theorem seed24092 (r : Model) : Yes (asgn r) (seeds 24092) :=
  moveClause r 24092 (sparseMask 0x33016d01ab01e5029902c3061506c10719079108d508e30a410bc730e130f330f530fb31373363336534a334a53619361b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7225 r) rfl
  let h6 := neg h (eq7224 r) rfl
  let h7 := neg h (eq7038 r) rfl
  let h8 := neg h (eq7037 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6599 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq6556 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 1 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_5_us r 0 h15)
    (cut0_1_5_6s r h8)
    (cut0_8_5_us r 1 h13)
    (cut0_5_z_8s r 5 h14)
    (cut6_0_z_us r 0 5 h24)
    (cut6_1_z_us r 0 6 h22)
    (cut6_8_z_us r 0 1 h16)
    (cut6_5_z_8s r 0 h9)
    (cut1_0_6_5s r h7)
    (cut1_6_z_us r 6 0 h19)
    (cut1_8_6_us r 1 h11)
    (cut1_5_6_8s r h6)
    (cut8_0_z_us r 1 5 h23)
    (cut8_6_z_us r 1 0 h18)
    (cut8_1_z_us r 1 6 h21)
    (cut8_5_z_us r 1 8 h20)
    (cut5_0_8_us r 5 h12)
    (cut5_6_8_us r 0 h10)
    (cut5_1_8_6s r h5)
    (cut5_8_z_us r 8 1 h17)

theorem seed24094 (r : Model) : Yes (asgn r) (seeds 24094) :=
  moveClause r 24094 (sparseMask 0x4701ab01e5029902c30719079107bb084b08e308ef0a410bc731293131313731713173317931b333eb33ed34b734b9361d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7226 r) rfl
  let h6 := neg h (eq7048 r) rfl
  let h7 := neg h (eq7047 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq910 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 6 1 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_7_us r 0 h16)
    (cut0_1_7_6s r h7)
    (cut0_8_7_us r 1 h12)
    (cut0_7_z_8s r 7 h13)
    (cut6_0_z_7s r 0 h15)
    (cut6_1_z_us r 0 6 h23)
    (cut6_8_z_us r 0 1 h18)
    (cut6_7_z_8s r 0 h9)
    (cut1_0_6_7s r h6)
    (cut1_6_z_us r 6 0 h21)
    (cut1_8_6_us r 1 h14)
    (cut1_7_6_8s r h5)
    (cut8_0_z_us r 1 7 h24)
    (cut8_6_z_us r 1 0 h20)
    (cut8_1_z_us r 1 6 h22)
    (cut8_7_z_us r 1 8 h19)
    (cut7_0_8_us r 7 h11)
    (cut7_6_8_us r 0 h8)
    (cut7_1_8_us r 6 h10)
    (cut7_8_z_us r 8 1 h17)

theorem seed24117 (r : Model) : Yes (asgn r) (seeds 24117) :=
  moveClause r 24117 (sparseMask 0x4701e50299071907c709c709cd0a4d0bc731293131314b31853187318d321f3407340934b734b93649) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7248 r) rfl
  let h6 := neg h (eq7048 r) rfl
  let h7 := neg h (eq7047 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 0 6 1 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_7_us r 0 h16)
    (cut0_1_7_6s r h7)
    (cut0_10_7_us r 1 h12)
    (cut0_7_z_10s r 7 h13)
    (cut6_0_z_7s r 0 h15)
    (cut6_1_z_us r 0 6 h20)
    (cut6_10_z_us r 0 1 h18)
    (cut6_7_z_10s r 0 h9)
    (cut1_0_6_7s r h6)
    (cut1_6_z_us r 6 0 h19)
    (cut1_10_6_us r 1 h14)
    (cut1_7_6_10s r h5)
    (cut10_0_z_up r 1 7)
    (cut10_6_z_up r 1 0)
    (cut10_1_z_up r 1 6)
    (cut10_7_z_up r 1 10)
    (cut7_0_10_us r 7 h11)
    (cut7_6_10_us r 0 h8)
    (cut7_1_10_us r 6 h10)
    (cut7_10_z_us r 10 1 h17)

theorem seed24119 (r : Model) : Yes (asgn r) (seeds 24119) :=
  moveClause r 24119 (sparseMask 0x5101a601e5029902c00719078e087909c709d00a4d0bc73133313b314b31bf31c1340d34bb34bd364b) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7249 r) rfl
  let h6 := neg h (eq7050 r) rfl
  let h7 := neg h (eq7049 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6609 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 1 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_8_us r 0 h13)
    (cut0_1_8_6s r h7)
    (cut0_10_8_us r 1 h9)
    (cut0_8_z_10s r 8 h10)
    (cut6_0_z_8s r 0 h12)
    (cut6_1_z_us r 0 6 h16)
    (cut6_10_z_us r 0 1 h14)
    (cut6_8_z_10s r 0 h8)
    (cut1_0_6_8s r h6)
    (cut1_6_z_us r 6 0 h15)
    (cut1_10_6_us r 1 h11)
    (cut1_8_6_10s r h5)
    (cut10_0_z_up r 1 8)
    (cut10_6_z_up r 1 0)
    (cut10_1_z_up r 1 6)
    (cut10_8_z_up r 1 10)
    (cut8_0_10_up r 8 h17)
    (cut8_6_10_up r 0 h19)
    (cut8_1_10_up r 6 h18)
    (cut8_10_z_up r 10 1 h20)

theorem seed24121 (r : Model) : Yes (asgn r) (seeds 24121) :=
  moveClause r 24121 (sparseMask 0x5b01e502990719090f09c70a4d0bc7313d3145314b31f331f5341134bf34c1364d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7250 r) rfl
  let h6 := neg h (eq7052 r) rfl
  let h7 := neg h (eq7051 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6609 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  fiveTest r.q 0 6 1 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_9_us r 0 h13)
    (cut0_1_9_6s r h7)
    (cut0_10_9_us r 1 h9)
    (cut0_9_z_10s r 9 h10)
    (cut6_0_z_9s r 0 h12)
    (cut6_1_z_us r 0 6 h16)
    (cut6_10_z_us r 0 1 h14)
    (cut6_9_z_10s r 0 h8)
    (cut1_0_6_9s r h6)
    (cut1_6_z_us r 6 0 h15)
    (cut1_10_6_us r 1 h11)
    (cut1_9_6_10s r h5)
    (cut10_0_z_up r 1 9)
    (cut10_6_z_up r 1 0)
    (cut10_1_z_up r 1 6)
    (cut10_9_z_up r 1 10)
    (cut9_0_10_up r 9)
    (cut9_6_10_up r 0)
    (cut9_1_10_up r 6)
    (cut9_10_z_up r 10 1)

theorem seed24122 (r : Model) : Yes (asgn r) (seeds 24122) :=
  moveClause r 24122 (sparseMask 0x1f008f01c0029902d403a703e20719072f079e0913092109610a490a5f0bc7309f30a5313d31433145323d323f33a533a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq6911 r) rfl
  let h6 := neg h (eq6910 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6605 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 2 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h11)
    (cut0_2_9_6s r h6)
    (cut0_1_9_us r 2 h13)
    (cut0_9_z_us r 9 1 h16)
    (cut6_0_z_9s r 0 h9)
    (cut6_2_z_us r 0 6 h19)
    (cut6_1_z_us r 0 2 h20)
    (cut6_9_z_us r 0 1 h14)
    (cut2_0_6_9s r h5)
    (cut2_6_z_us r 6 0 h17)
    (cut2_1_6_us r 2 h7)
    (cut2_9_6_us r 1 h10)
    (cut1_0_z_9s r 2 h12)
    (cut1_6_z_us r 2 0 h18)
    (cut1_2_z_6s r 2 h8)
    (cut1_9_z_us r 2 1 h15)
    (cut9_0_z_up r 1 9 h21)
    (cut9_6_z_up r 1 0 h24)
    (cut9_2_z_up r 1 6 h23)
    (cut9_1_z_up r 1 2 h22)

theorem seed24123 (r : Model) : Yes (asgn r) (seeds 24123) :=
  moveClause r 24123 (sparseMask 0x25008f029903a70719072f0985099109c70a4d0a5f0bc730ab30b13147314d314f323d323f33a933ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq6913 r) rfl
  let h6 := neg h (eq6912 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6610 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 0 6 2 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h11)
    (cut0_2_10_6s r h6)
    (cut0_1_10_us r 2 h13)
    (cut0_10_z_us r 10 1 h16)
    (cut6_0_z_10s r 0 h9)
    (cut6_2_z_us r 0 6 h19)
    (cut6_1_z_us r 0 2 h20)
    (cut6_10_z_us r 0 1 h14)
    (cut2_0_6_10s r h5)
    (cut2_6_z_us r 6 0 h17)
    (cut2_1_6_us r 2 h7)
    (cut2_10_6_us r 1 h10)
    (cut1_0_z_10s r 2 h12)
    (cut1_6_z_us r 2 0 h18)
    (cut1_2_z_6s r 2 h8)
    (cut1_10_z_us r 2 1 h15)
    (cut10_0_z_up r 1 10)
    (cut10_6_z_up r 1 0)
    (cut10_2_z_up r 1 6)
    (cut10_1_z_up r 1 2)

theorem seed24124 (r : Model) : Yes (asgn r) (seeds 24124) :=
  moveClause r 24124 (sparseMask 0x1f008f01c003a703e204af04ea072f0745079e0913093d09610a6d0b110bc730a330a931133117313d3143314533a533a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6911 r) rfl
  let h6 := neg h (eq6910 r) rfl
  let h7 := neg h (eq6606 r) rfl
  let h8 := neg h (eq6605 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6583 r) rfl
  let h11 := neg h (eq6581 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 2 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h9)
    (cut0_2_9_6s r h6)
    (cut0_3_9_us r 2 h13)
    (cut0_9_z_us r 9 3 h16)
    (cut6_0_z_9s r 0 h7)
    (cut6_2_z_us r 0 6 h20)
    (cut6_3_z_us r 0 2 h19)
    (cut6_9_z_us r 0 3 h14)
    (cut2_0_6_9s r h5)
    (cut2_6_z_us r 6 0 h18)
    (cut2_3_6_us r 2 h11)
    (cut2_9_6_us r 3 h8)
    (cut3_0_z_9s r 2 h12)
    (cut3_6_z_us r 2 0 h17)
    (cut3_2_z_6s r 2 h10)
    (cut3_9_z_us r 2 3 h15)
    (cut9_0_z_up r 3 9 h21)
    (cut9_6_z_up r 3 0 h24)
    (cut9_2_z_up r 3 6 h22)
    (cut9_3_z_up r 3 2 h23)

theorem seed24125 (r : Model) : Yes (asgn r) (seeds 24125) :=
  moveClause r 24125 (sparseMask 0x25008f03a704af072f0745098509a909c70a6d0b150bc730af30b5311331173147314d314f33a933ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq6913 r) rfl
  let h6 := neg h (eq6912 r) rfl
  let h7 := neg h (eq6611 r) rfl
  let h8 := neg h (eq6610 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6583 r) rfl
  let h11 := neg h (eq6581 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 0 6 2 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h9)
    (cut0_2_10_6s r h6)
    (cut0_3_10_us r 2 h13)
    (cut0_10_z_us r 10 3 h16)
    (cut6_0_z_10s r 0 h7)
    (cut6_2_z_us r 0 6 h20)
    (cut6_3_z_us r 0 2 h19)
    (cut6_10_z_us r 0 3 h14)
    (cut2_0_6_10s r h5)
    (cut2_6_z_us r 6 0 h18)
    (cut2_3_6_us r 2 h11)
    (cut2_10_6_us r 3 h8)
    (cut3_0_z_10s r 2 h12)
    (cut3_6_z_us r 2 0 h17)
    (cut3_2_z_6s r 2 h10)
    (cut3_10_z_us r 2 3 h15)
    (cut10_0_z_up r 3 10)
    (cut10_6_z_up r 3 0)
    (cut10_2_z_up r 3 6)
    (cut10_3_z_up r 3 2)

theorem seed24126 (r : Model) : Yes (asgn r) (seeds 24126) :=
  moveClause r 24126 (sparseMask 0x25008f03a705b1072f075b098509b509c70a7d0b750bc730cb30cd311b311f3147314d314f33a933ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq6913 r) rfl
  let h6 := neg h (eq6912 r) rfl
  let h7 := neg h (eq6611 r) rfl
  let h8 := neg h (eq6610 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6587 r) rfl
  let h11 := neg h (eq6585 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 0 6 2 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h9)
    (cut0_2_10_6s r h6)
    (cut0_4_10_us r 2 h13)
    (cut0_10_z_us r 10 4 h16)
    (cut6_0_z_10s r 0 h7)
    (cut6_2_z_us r 0 6 h20)
    (cut6_4_z_us r 0 2 h19)
    (cut6_10_z_us r 0 4 h14)
    (cut2_0_6_10s r h5)
    (cut2_6_z_us r 6 0 h18)
    (cut2_4_6_us r 2 h11)
    (cut2_10_6_us r 4 h8)
    (cut4_0_z_10s r 2 h12)
    (cut4_6_z_us r 2 0 h17)
    (cut4_2_z_6s r 2 h10)
    (cut4_10_z_us r 2 4 h15)
    (cut10_0_z_up r 4 10)
    (cut10_6_z_up r 4 0)
    (cut10_2_z_up r 4 6)
    (cut10_4_z_up r 4 2)

theorem seed24127 (r : Model) : Yes (asgn r) (seeds 24127) :=
  moveClause r 24127 (sparseMask 0x47018f02f903a703bd069b06af072f076f078107b1082d083d0a8b0bc730e930eb30f13123312731293131339d339f354b) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7121 r) rfl
  let h6 := neg h (eq6907 r) rfl
  let h7 := neg h (eq6906 r) rfl
  let h8 := neg h (eq6596 r) rfl
  let h9 := neg h (eq6592 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 6 2 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_7_us r 0 h9)
    (cut0_2_7_6s r h7)
    (cut0_5_7_us r 2 h14)
    (cut0_7_z_5s r 7 h13)
    (cut6_0_z_7s r 0 h8)
    (cut6_2_z_us r 0 6 h23)
    (cut6_5_z_us r 0 2 h21)
    (cut6_7_z_us r 0 5 h15)
    (cut2_0_6_7s r h6)
    (cut2_6_z_us r 6 0 h19)
    (cut2_5_6_us r 2 h11)
    (cut2_7_6_5s r h5)
    (cut5_0_z_7s r 2 h12)
    (cut5_6_z_us r 2 0 h18)
    (cut5_2_z_6s r 2 h10)
    (cut5_7_z_us r 2 5 h16)
    (cut7_0_z_us r 5 7 h24)
    (cut7_6_z_us r 5 0 h17)
    (cut7_2_z_us r 5 6 h22)
    (cut7_5_z_us r 5 2 h20)

theorem seed24128 (r : Model) : Yes (asgn r) (seeds 24128) :=
  moveClause r 24128 (sparseMask 0x5b01c002f903a703e2069b06d0072f076f079e08fd095709610a8b0bc730fd30ff310531233127313d314533a533a7354f) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7123 r) rfl
  let h6 := neg h (eq6911 r) rfl
  let h7 := neg h (eq6910 r) rfl
  let h8 := neg h (eq6606 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6570 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 2 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h9)
    (cut0_2_9_6s r h7)
    (cut0_5_9_us r 2 h14)
    (cut0_9_z_5s r 9 h13)
    (cut6_0_z_9s r 0 h8)
    (cut6_2_z_us r 0 6 h20)
    (cut6_5_z_us r 0 2 h19)
    (cut6_9_z_us r 0 5 h15)
    (cut2_0_6_9s r h6)
    (cut2_6_z_us r 6 0 h18)
    (cut2_5_6_us r 2 h11)
    (cut2_9_6_5s r h5)
    (cut5_0_z_9s r 2 h12)
    (cut5_6_z_us r 2 0 h17)
    (cut5_2_z_6s r 2 h10)
    (cut5_9_z_us r 2 5 h16)
    (cut9_0_z_up r 5 9 h21)
    (cut9_6_z_up r 5 0 h24)
    (cut9_2_z_up r 5 6 h22)
    (cut9_5_z_up r 5 2 h23)

theorem seed24129 (r : Model) : Yes (asgn r) (seeds 24129) :=
  moveClause r 24129 (sparseMask 0x1f008f01c003a703e2069b06d0072f076f079e08fd095709610a8b0bc730fd30ff310531233127313d314533a533a7354f) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7123 r) rfl
  let h6 := neg h (eq6911 r) rfl
  let h7 := neg h (eq6910 r) rfl
  let h8 := neg h (eq6606 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6570 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 2 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h9)
    (cut0_2_9_6s r h7)
    (cut0_5_9_us r 2 h14)
    (cut0_9_z_5s r 9 h13)
    (cut6_0_z_9s r 0 h8)
    (cut6_2_z_us r 0 6 h20)
    (cut6_5_z_us r 0 2 h19)
    (cut6_9_z_us r 0 5 h15)
    (cut2_0_6_9s r h6)
    (cut2_6_z_us r 6 0 h18)
    (cut2_5_6_us r 2 h11)
    (cut2_9_6_5s r h5)
    (cut5_0_z_9s r 2 h12)
    (cut5_6_z_us r 2 0 h17)
    (cut5_2_z_6s r 2 h10)
    (cut5_9_z_us r 2 5 h16)
    (cut9_0_z_up r 5 9 h21)
    (cut9_6_z_up r 5 0 h24)
    (cut9_2_z_up r 5 6 h22)
    (cut9_5_z_up r 5 2 h23)

theorem seed24130 (r : Model) : Yes (asgn r) (seeds 24130) :=
  moveClause r 24130 (sparseMask 0x25008f03a7069b072f076f097109bf09c70a8b0bc731073109310f312331273147314f33a933ab3551) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7124 r) rfl
  let h6 := neg h (eq6913 r) rfl
  let h7 := neg h (eq6912 r) rfl
  let h8 := neg h (eq6611 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 0 6 2 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h9)
    (cut0_2_10_6s r h7)
    (cut0_5_10_us r 2 h14)
    (cut0_10_z_5s r 10 h13)
    (cut6_0_z_10s r 0 h8)
    (cut6_2_z_us r 0 6 h20)
    (cut6_5_z_us r 0 2 h19)
    (cut6_10_z_us r 0 5 h15)
    (cut2_0_6_10s r h6)
    (cut2_6_z_us r 6 0 h18)
    (cut2_5_6_us r 2 h11)
    (cut2_10_6_5s r h5)
    (cut5_0_z_10s r 2 h12)
    (cut5_6_z_us r 2 0 h17)
    (cut5_2_z_6s r 2 h10)
    (cut5_10_z_us r 2 5 h16)
    (cut10_0_z_up r 5 10)
    (cut10_6_z_up r 5 0)
    (cut10_2_z_up r 5 6)
    (cut10_5_z_up r 5 2)

theorem seed24138 (r : Model) : Yes (asgn r) (seeds 24138) :=
  moveClause r 24138 (sparseMask 0x33016d018f02f903a703bd060f06af072f0781082d083d0aa10bc730e130e930eb30f1312f330333053351335336573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6830 r) rfl
  let h10 := neg h (eq6829 r) rfl
  let h11 := neg h (eq6595 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6556 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 2 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_5_us r 0 h15)
    (cut0_2_5_6s r h10)
    (cut0_7_5_us r 2 h13)
    (cut0_5_z_7s r 5 h14)
    (cut6_0_z_us r 0 5 h24)
    (cut6_2_z_us r 0 6 h22)
    (cut6_7_z_us r 0 2 h16)
    (cut6_5_z_7s r 0 h7)
    (cut2_0_6_5s r h9)
    (cut2_6_z_us r 6 0 h19)
    (cut2_7_6_us r 2 h11)
    (cut2_5_6_7s r h6)
    (cut7_0_z_us r 2 5 h23)
    (cut7_6_z_us r 2 0 h18)
    (cut7_2_z_us r 2 6 h21)
    (cut7_5_z_us r 2 7 h20)
    (cut5_0_7_us r 5 h12)
    (cut5_6_7_us r 0 h8)
    (cut5_2_7_6s r h5)
    (cut5_7_z_us r 7 2 h17)

theorem seed24140 (r : Model) : Yes (asgn r) (seeds 24140) :=
  moveClause r 24140 (sparseMask 0x19008f01ab03a703bd03d1072f07810791083d084b086d08ef0aa10bc7312f3133313b31713173317933a133a333df365b) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7257 r) rfl
  let h6 := neg h (eq6939 r) rfl
  let h7 := neg h (eq6909 r) rfl
  let h8 := neg h (eq6908 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq921 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 0 6 2 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_8_us r 0 h13)
    (cut0_2_8_6s r h8)
    (cut0_7_8_us r 2 h11)
    (cut0_8_z_7s r 8 h10)
    (cut6_0_z_8s r 0 h12)
    (cut6_2_z_us r 0 6 h23)
    (cut6_7_z_us r 0 2 h17)
    (cut6_8_z_7s r 0 h6)
    (cut2_0_6_8s r h7)
    (cut2_6_z_us r 6 0 h20)
    (cut2_7_6_us r 2 h14)
    (cut2_8_6_7s r h5)
    (cut7_0_z_8s r 2 h9)
    (cut7_6_z_us r 2 0 h19)
    (cut7_2_z_us r 2 6 h22)
    (cut7_8_z_us r 2 7 h15)
    (cut8_0_z_us r 7 8 h24)
    (cut8_6_z_us r 7 0 h18)
    (cut8_2_z_us r 7 6 h21)
    (cut8_7_z_us r 7 2 h16)

theorem seed24142 (r : Model) : Yes (asgn r) (seeds 24142) :=
  moveClause r 24142 (sparseMask 0x5b01c002f903a703bd03e2072f0781079e083d0856090509690aa10bc7312f313d3145317b317d318333a533a733e3365d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7258 r) rfl
  let h6 := neg h (eq6941 r) rfl
  let h7 := neg h (eq6911 r) rfl
  let h8 := neg h (eq6910 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 6 2 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h13)
    (cut0_2_9_6s r h8)
    (cut0_7_9_us r 2 h11)
    (cut0_9_z_7s r 9 h10)
    (cut6_0_z_9s r 0 h12)
    (cut6_2_z_us r 0 6 h20)
    (cut6_7_z_us r 0 2 h16)
    (cut6_9_z_7s r 0 h6)
    (cut2_0_6_9s r h7)
    (cut2_6_z_us r 6 0 h18)
    (cut2_7_6_us r 2 h14)
    (cut2_9_6_7s r h5)
    (cut7_0_z_9s r 2 h9)
    (cut7_6_z_us r 2 0 h17)
    (cut7_2_z_us r 2 6 h19)
    (cut7_9_z_us r 2 7 h15)
    (cut9_0_z_up r 7 9 h21)
    (cut9_6_z_up r 7 0 h23)
    (cut9_2_z_up r 7 6 h22)
    (cut9_7_z_up r 7 2 h24)

theorem seed24153 (r : Model) : Yes (asgn r) (seeds 24153) :=
  moveClause r 24153 (sparseMask 0x25008f01a603a703d1072f079108e3097d09d00aa90bc731393147314f31bf31c133a933ab33f53671) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7268 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6913 r) rfl
  let h8 := neg h (eq6912 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 6 2 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h12)
    (cut0_2_10_6s r h8)
    (cut0_8_10_us r 2 h10)
    (cut0_10_z_8s r 10 h9)
    (cut6_0_z_10s r 0 h11)
    (cut6_2_z_us r 0 6 h18)
    (cut6_8_z_us r 0 2 h14)
    (cut6_10_z_8s r 0 h6)
    (cut2_0_6_10s r h7)
    (cut2_6_z_us r 6 0 h16)
    (cut2_8_6_us r 2 h13)
    (cut2_10_6_8s r h5)
    (cut8_0_z_10p r 2 h19)
    (cut8_6_z_us r 2 0 h15)
    (cut8_2_z_us r 2 6 h17)
    (cut8_10_z_up r 2 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_6_z_up r 8 0)
    (cut10_2_z_up r 8 6)
    (cut10_8_z_up r 8 2)

theorem seed24158 (r : Model) : Yes (asgn r) (seeds 24158) :=
  moveClause r 24158 (sparseMask 0x16d01c002f903a703e2052105ec0703072f079e0913094b096109fd0aaf0bc7307d308330c730c9314332e732e936773679) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7272 r) rfl
  let h6 := neg h (eq7271 r) rfl
  let h7 := neg h (eq6816 r) rfl
  let h8 := neg h (eq6815 r) rfl
  let h9 := neg h (eq6605 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 2 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h18)
    (cut0_2_z_6s r 4 h13)
    (cut0_9_z_us r 4 2 h16)
    (cut0_4_z_9s r 4 h11)
    (cut6_0_z_us r 0 4 h20)
    (cut6_2_z_us r 0 6 h19)
    (cut6_9_z_us r 0 2 h14)
    (cut6_4_z_9s r 0 h7)
    (cut2_0_6_us r 4 h12)
    (cut2_6_z_us r 6 0 h17)
    (cut2_9_6_us r 2 h9)
    (cut2_4_6_9s r h6)
    (cut9_0_z_up r 2 4 h21)
    (cut9_6_z_up r 2 0 h24)
    (cut9_2_z_up r 2 6 h22)
    (cut9_4_z_up r 2 9 h23)
    (cut4_0_9_us r 4 h10)
    (cut4_6_9_us r 0 h8)
    (cut4_2_9_6s r h5)
    (cut4_9_z_us r 9 2 h15)

end ElevenFiveSAT
