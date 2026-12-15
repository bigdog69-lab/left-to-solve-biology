import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed24960 (r : Model) : Yes (asgn r) (seeds 24960) :=
  moveClause r 24960 (sparseMask 0xdd01ab042304d9050f05db06f30791087d08b308e309e90b410c4d30bb30bd3133313b324132433273327532bf32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 8 6 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h18)
    (cut0_6_z_8s r 3 h13)
    (cut0_4_z_6s r 3 h15)
    (cut0_3_z_us r 3 4 h22)
    (cut8_0_z_us r 0 3 h23)
    (cut8_6_z_us r 0 8 h19)
    (cut8_4_z_us r 0 6 h20)
    (cut8_3_z_us r 0 4 h21)
    (cut6_0_8_us r 3 h12)
    (cut6_8_z_us r 8 0 h16)
    (cut6_4_8_us r 6 h5)
    (cut6_3_8_us r 4 h8)
    (cut4_0_6_us r 3 h14)
    (cut4_8_6_us r 0 h7)
    (cut4_6_z_8s r 6 h6)
    (cut4_3_6_us r 4 h10)
    (cut3_0_z_us r 4 3 h24)
    (cut3_8_z_us r 4 0 h17)
    (cut3_6_z_8s r 4 h9)
    (cut3_4_z_6s r 4 h11)

theorem seed24961 (r : Model) : Yes (asgn r) (seeds 24961) :=
  moveClause r 24961 (sparseMask 0x33014501ab050f05db062506c106f3079108d508e30b4d0c4d30f5313b32b932bb32bf32d732d9332b332d334333633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6861 r) rfl
  let h8 := neg h (eq6850 r) rfl
  let h9 := neg h (eq6849 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq6793 r) rfl
  let h14 := neg h (eq6792 r) rfl
  let h15 := neg h (eq6601 r) rfl
  let h16 := neg h (eq6566 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 8 6 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_5_us r 0 h16)
    (cut0_6_5_8s r h7)
    (cut0_4_5_6s r h9)
    (cut0_5_z_us r 5 4 h21)
    (cut8_0_z_us r 0 5 h23)
    (cut8_6_z_us r 0 8 h19)
    (cut8_4_z_us r 0 6 h22)
    (cut8_5_z_us r 0 4 h20)
    (cut6_0_8_us r 5 h15)
    (cut6_8_z_us r 8 0 h17)
    (cut6_4_8_us r 6 h10)
    (cut6_5_8_us r 4 h5)
    (cut4_0_6_5s r h8)
    (cut4_8_6_us r 0 h12)
    (cut4_6_z_8s r 6 h11)
    (cut4_5_6_us r 4 h14)
    (cut5_0_z_us r 4 5 h24)
    (cut5_8_z_us r 4 0 h18)
    (cut5_6_z_8s r 4 h6)
    (cut5_4_z_6s r 4 h13)

theorem seed24962 (r : Model) : Yes (asgn r) (seeds 24962) :=
  moveClause r 24962 (sparseMask 0x47018f01ab050f05c705db06f3079107cb084b08e308ef0b630c4d317332bd32bf32d732d933bd33bf33eb33ed34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6923 r) rfl
  let h10 := neg h (eq6922 r) rfl
  let h11 := neg h (eq6808 r) rfl
  let h12 := neg h (eq6807 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq6794 r) rfl
  let h15 := neg h (eq6629 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 6 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_7_us r 0 h15)
    (cut0_6_7_8s r h6)
    (cut0_4_7_6s r h10)
    (cut0_7_z_us r 7 4 h19)
    (cut8_0_z_us r 0 7 h23)
    (cut8_6_z_us r 0 8 h20)
    (cut8_4_z_us r 0 6 h21)
    (cut8_7_z_us r 0 4 h18)
    (cut6_0_8_7s r h5)
    (cut6_8_z_us r 8 0 h17)
    (cut6_4_8_us r 6 h11)
    (cut6_7_8_us r 4 h8)
    (cut4_0_6_7s r h9)
    (cut4_8_6_us r 0 h13)
    (cut4_6_z_8s r 6 h12)
    (cut4_7_6_us r 4 h14)
    (cut7_0_z_us r 4 7 h24)
    (cut7_8_z_us r 4 0 h16)
    (cut7_6_z_8s r 4 h7)
    (cut7_4_z_us r 4 6 h22)

theorem seed24963 (r : Model) : Yes (asgn r) (seeds 24963) :=
  moveClause r 24963 (sparseMask 0x5b01aa01c0050f05db05ec06f30791079e08e308f60913096e0b710c4d31b732bf32c132d732d933c533c733f1347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6927 r) rfl
  let h9 := neg h (eq6926 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq6663 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 6 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h14)
    (cut0_6_9_8s r h6)
    (cut0_4_9_6s r h9)
    (cut0_9_z_us r 9 4 h15)
    (cut8_0_z_9p r 0 h19)
    (cut8_6_z_us r 0 8 h17)
    (cut8_4_z_us r 0 6 h18)
    (cut8_9_z_up r 0 4 h24)
    (cut6_0_8_9s r h5)
    (cut6_8_z_us r 8 0 h16)
    (cut6_4_8_us r 6 h10)
    (cut6_9_8_us r 4 h7)
    (cut4_0_6_9s r h8)
    (cut4_8_6_us r 0 h13)
    (cut4_6_z_8s r 6 h11)
    (cut4_9_6_us r 4 h12)
    (cut9_0_z_up r 4 9 h20)
    (cut9_8_z_up r 4 0 h23)
    (cut9_6_z_up r 4 8 h22)
    (cut9_4_z_up r 4 6 h21)

theorem seed24964 (r : Model) : Yes (asgn r) (seeds 24964) :=
  moveClause r 24964 (sparseMask 0x47018f01ab060906af06c106f3079107b1084b08e308ef0c4d30eb3173334133453363336533cd33cf33eb33ed34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6931 r) rfl
  let h10 := neg h (eq6930 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6860 r) rfl
  let h15 := neg h (eq6629 r) rfl
  let h16 := neg h (eq6561 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_7_us r 0 h15)
    (cut0_6_7_8s r h6)
    (cut0_5_7_6s r h10)
    (cut0_7_z_5s r 7 h16)
    (cut8_0_z_us r 0 7 h23)
    (cut8_6_z_us r 0 8 h20)
    (cut8_5_z_us r 0 6 h21)
    (cut8_7_z_us r 0 5 h19)
    (cut6_0_8_7s r h5)
    (cut6_8_z_us r 8 0 h18)
    (cut6_5_8_us r 6 h11)
    (cut6_7_8_us r 5 h8)
    (cut5_0_6_7s r h9)
    (cut5_8_6_us r 0 h13)
    (cut5_6_z_8s r 6 h12)
    (cut5_7_6_us r 5 h14)
    (cut7_0_z_us r 5 7 h24)
    (cut7_8_z_us r 5 0 h17)
    (cut7_6_z_8s r 5 h7)
    (cut7_5_z_us r 5 6 h22)

theorem seed24965 (r : Model) : Yes (asgn r) (seeds 24965) :=
  moveClause r 24965 (sparseMask 0x5b01aa01c0060906c106d006f30791079e08e308f608fd096e0c4d30ff31b7334533493363336533d533d733f1347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6935 r) rfl
  let h9 := neg h (eq6934 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6663 r) rfl
  let h15 := neg h (eq6571 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 6 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h14)
    (cut0_6_9_8s r h6)
    (cut0_5_9_6s r h9)
    (cut0_9_z_5s r 9 h15)
    (cut8_0_z_9p r 0 h19)
    (cut8_6_z_us r 0 8 h17)
    (cut8_5_z_us r 0 6 h18)
    (cut8_9_z_up r 0 5 h24)
    (cut6_0_8_9s r h5)
    (cut6_8_z_us r 8 0 h16)
    (cut6_5_8_us r 6 h10)
    (cut6_9_8_us r 5 h7)
    (cut5_0_6_9s r h8)
    (cut5_8_6_us r 0 h13)
    (cut5_6_z_8s r 6 h11)
    (cut5_9_6_us r 5 h12)
    (cut9_0_z_up r 5 9 h20)
    (cut9_8_z_up r 5 0 h23)
    (cut9_6_z_up r 5 8 h22)
    (cut9_5_z_up r 5 6 h21)

theorem seed24966 (r : Model) : Yes (asgn r) (seeds 24966) :=
  moveClause r 24966 (sparseMask 0x6501a6060906c106f3079108e3097109d00c4d310931bf3345334d3363336533d933db33f5347f3481) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7020 r) rfl
  let h6 := neg h (eq7019 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6937 r) rfl
  let h9 := neg h (eq6936 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6667 r) rfl
  let h15 := neg h (eq6576 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 6 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h14)
    (cut0_6_10_8s r h6)
    (cut0_5_10_6s r h9)
    (cut0_10_z_5s r 10 h15)
    (cut8_0_z_10p r 0 h19)
    (cut8_6_z_us r 0 8 h17)
    (cut8_5_z_us r 0 6 h18)
    (cut8_10_z_up r 0 5 h20)
    (cut6_0_8_10s r h5)
    (cut6_8_z_us r 8 0 h16)
    (cut6_5_8_us r 6 h10)
    (cut6_10_8_us r 5 h7)
    (cut5_0_6_10s r h8)
    (cut5_8_6_us r 0 h13)
    (cut5_6_z_8s r 6 h11)
    (cut5_10_6_us r 5 h12)
    (cut10_0_z_up r 5 10)
    (cut10_8_z_up r 5 0)
    (cut10_6_z_up r 5 8)
    (cut10_5_z_up r 5 6)

theorem seed24967 (r : Model) : Yes (asgn r) (seeds 24967) :=
  moveClause r 24967 (sparseMask 0x18f01ab01eb02af02c306f3079107b5084b087d08e308ef0a4f0c4d3087308d312b312d3133313b317533eb33ed371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6630 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6594 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 6 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h18)
    (cut0_6_z_8s r 1 h11)
    (cut0_7_z_6s r 1 h13)
    (cut0_1_z_7s r 1 h15)
    (cut8_0_z_us r 0 1 h23)
    (cut8_6_z_us r 0 8 h20)
    (cut8_7_z_us r 0 6 h19)
    (cut8_1_z_us r 0 7 h21)
    (cut6_0_8_us r 1 h10)
    (cut6_8_z_us r 8 0 h17)
    (cut6_7_8_us r 6 h8)
    (cut6_1_8_7s r h5)
    (cut7_0_z_us r 6 1 h24)
    (cut7_8_z_us r 6 0 h16)
    (cut7_6_z_8s r 6 h7)
    (cut7_1_z_us r 6 7 h22)
    (cut1_0_7_us r 1 h14)
    (cut1_8_7_us r 0 h9)
    (cut1_6_7_8s r h6)
    (cut1_7_z_6s r 7 h12)

theorem seed24968 (r : Model) : Yes (asgn r) (seeds 24968) :=
  moveClause r 24968 (sparseMask 0x18f01ab02ff03bd03d106f3079107b5084b087d08e308ef09d10c4d3089308f312b312f3133313b317733eb33ed37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6631 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 6 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h18)
    (cut0_6_z_8s r 2 h11)
    (cut0_7_z_6s r 2 h13)
    (cut0_2_z_7s r 2 h15)
    (cut8_0_z_us r 0 2 h23)
    (cut8_6_z_us r 0 8 h20)
    (cut8_7_z_us r 0 6 h19)
    (cut8_2_z_us r 0 7 h21)
    (cut6_0_8_us r 2 h10)
    (cut6_8_z_us r 8 0 h17)
    (cut6_7_8_us r 6 h8)
    (cut6_2_8_7s r h5)
    (cut7_0_z_us r 6 2 h24)
    (cut7_8_z_us r 6 0 h16)
    (cut7_6_z_8s r 6 h7)
    (cut7_2_z_us r 6 7 h22)
    (cut2_0_7_us r 2 h14)
    (cut2_8_7_us r 0 h9)
    (cut2_6_7_8s r h6)
    (cut2_7_z_6s r 7 h12)

theorem seed24969 (r : Model) : Yes (asgn r) (seeds 24969) :=
  moveClause r 24969 (sparseMask 0x18f01ab040d04c504d906f3079107b5084b087d08e308ef09e90c4d308b3091312b3133313b3249326133eb33ed379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7418 r) rfl
  let h6 := neg h (eq7417 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq6736 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 6 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h18)
    (cut0_6_z_8s r 3 h12)
    (cut0_7_z_6s r 3 h13)
    (cut0_3_z_7s r 3 h15)
    (cut8_0_z_us r 0 3 h23)
    (cut8_6_z_us r 0 8 h20)
    (cut8_7_z_us r 0 6 h19)
    (cut8_3_z_us r 0 7 h21)
    (cut6_0_8_us r 3 h11)
    (cut6_8_z_us r 8 0 h17)
    (cut6_7_8_us r 6 h8)
    (cut6_3_8_7s r h5)
    (cut7_0_z_us r 6 3 h24)
    (cut7_8_z_us r 6 0 h16)
    (cut7_6_z_8s r 6 h7)
    (cut7_3_z_us r 6 7 h22)
    (cut3_0_7_us r 3 h14)
    (cut3_8_7_us r 0 h9)
    (cut3_6_7_8s r h6)
    (cut3_7_z_6s r 7 h10)

theorem seed24970 (r : Model) : Yes (asgn r) (seeds 24970) :=
  moveClause r 24970 (sparseMask 0x18f01ab051505c705db06f3079107b5084b087d08e308ef09fd0c4d30bf30c1312b3133313b32bd32cd33eb33ed37c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6802 r) rfl
  let h10 := neg h (eq6794 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 6 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h18)
    (cut0_6_z_8s r 4 h12)
    (cut0_7_z_6s r 4 h13)
    (cut0_4_z_7s r 4 h15)
    (cut8_0_z_us r 0 4 h23)
    (cut8_6_z_us r 0 8 h20)
    (cut8_7_z_us r 0 6 h19)
    (cut8_4_z_us r 0 7 h21)
    (cut6_0_8_us r 4 h11)
    (cut6_8_z_us r 8 0 h17)
    (cut6_7_8_us r 6 h8)
    (cut6_4_8_7s r h5)
    (cut7_0_z_us r 6 4 h24)
    (cut7_8_z_us r 6 0 h16)
    (cut7_6_z_8s r 6 h7)
    (cut7_4_z_us r 6 7 h22)
    (cut4_0_7_us r 4 h14)
    (cut4_8_7_us r 0 h9)
    (cut4_6_7_8s r h6)
    (cut4_7_z_6s r 7 h10)

theorem seed24971 (r : Model) : Yes (asgn r) (seeds 24971) :=
  moveClause r 24971 (sparseMask 0x33018f01ab060f06af06c106f3079107b5084b08e308ef0c4d30e930f130f5313b33413343334f335733eb33ed37e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6867 r) rfl
  let h11 := neg h (eq6861 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 8 6 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_5_us r 0 h14)
    (cut0_6_5_8s r h11)
    (cut0_7_5_6s r h10)
    (cut0_5_z_7s r 5 h16)
    (cut8_0_z_us r 0 5 h23)
    (cut8_6_z_us r 0 8 h20)
    (cut8_7_z_us r 0 6 h19)
    (cut8_5_z_us r 0 7 h21)
    (cut6_0_8_us r 5 h13)
    (cut6_8_z_us r 8 0 h18)
    (cut6_7_8_us r 6 h8)
    (cut6_5_8_7s r h5)
    (cut7_0_z_us r 6 5 h24)
    (cut7_8_z_us r 6 0 h17)
    (cut7_6_z_8s r 6 h7)
    (cut7_5_z_us r 6 7 h22)
    (cut5_0_7_us r 5 h15)
    (cut5_8_7_us r 0 h9)
    (cut5_6_7_8s r h6)
    (cut5_7_z_6s r 7 h12)

theorem seed24972 (r : Model) : Yes (asgn r) (seeds 24972) :=
  moveClause r 24972 (sparseMask 0x5b01aa01c006f30791079e07b5084b085608e308ef08f6090509600969096e0c4d317d318331b733e133eb33ed347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6940 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1201 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 6 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h10)
    (cut0_6_9_8s r h6)
    (cut0_7_9_6s r h9)
    (cut0_9_z_7s r 9 h12)
    (cut8_0_z_9p r 0 h18)
    (cut8_6_z_us r 0 8 h17)
    (cut8_7_z_us r 0 6 h16)
    (cut8_9_z_up r 0 7 h24)
    (cut6_0_8_9s r h5)
    (cut6_8_z_us r 8 0 h15)
    (cut6_7_8_us r 6 h8)
    (cut6_9_8_7p r h23)
    (cut7_0_z_9s r 6 h11)
    (cut7_8_z_us r 6 0 h14)
    (cut7_6_z_8s r 6 h7)
    (cut7_9_z_us r 6 7 h13)
    (cut9_0_z_up r 7 9 h19)
    (cut9_8_z_up r 7 0 h22)
    (cut9_6_z_up r 7 8 h20)
    (cut9_7_z_up r 7 6 h21)

theorem seed24973 (r : Model) : Yes (asgn r) (seeds 24973) :=
  moveClause r 24973 (sparseMask 0x6501a606f3079107b5084b08e308ef097909c609cd09d00c4d3187318d31bf33e533eb33ed347f3481) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7020 r) rfl
  let h6 := neg h (eq7019 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6942 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h10)
    (cut0_6_10_8s r h6)
    (cut0_7_10_6s r h9)
    (cut0_10_z_7s r 10 h12)
    (cut8_0_z_10p r 0 h18)
    (cut8_6_z_us r 0 8 h17)
    (cut8_7_z_us r 0 6 h16)
    (cut8_10_z_up r 0 7 h20)
    (cut6_0_8_10s r h5)
    (cut6_8_z_us r 8 0 h15)
    (cut6_7_8_us r 6 h8)
    (cut6_10_8_7p r h19)
    (cut7_0_z_10s r 6 h11)
    (cut7_8_z_us r 6 0 h14)
    (cut7_6_z_8s r 6 h7)
    (cut7_10_z_us r 6 7 h13)
    (cut10_0_z_up r 7 10)
    (cut10_8_z_up r 7 0)
    (cut10_6_z_up r 7 8)
    (cut10_7_z_up r 7 6)

theorem seed24974 (r : Model) : Yes (asgn r) (seeds 24974) :=
  moveClause r 24974 (sparseMask 0x1ab01c0030b03d003e206f30791079e087d08e308f60901096e09d10c4d30a130a73133313b313f314331f133f1383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6605 r) rfl
  let h10 := neg h (eq6603 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 6 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h16)
    (cut0_6_z_8s r 2 h12)
    (cut0_9_z_6s r 2 h10)
    (cut0_2_z_9s r 2 h14)
    (cut8_0_z_us r 0 2 h18)
    (cut8_6_z_us r 0 8 h17)
    (cut8_9_z_up r 0 6 h24)
    (cut8_2_z_9p r 0 h20)
    (cut6_0_8_us r 2 h11)
    (cut6_8_z_us r 8 0 h15)
    (cut6_9_8_us r 6 h7)
    (cut6_2_8_9s r h5)
    (cut9_0_z_up r 6 2 h19)
    (cut9_8_z_up r 6 0 h23)
    (cut9_6_z_up r 6 8 h22)
    (cut9_2_z_up r 6 9 h21)
    (cut2_0_9_us r 2 h13)
    (cut2_8_9_us r 0 h8)
    (cut2_6_9_8s r h6)
    (cut2_9_z_6s r 9 h9)

theorem seed24975 (r : Model) : Yes (asgn r) (seeds 24975) :=
  moveClause r 24975 (sparseMask 0x1ab01c0041904d804ea06f30791079e087d08e308f60901096e09e90c4d30a330a93133313b313f324d329333f1385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6603 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq6528 r) rfl
  let h14 := neg h (eq6525 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 6 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h16)
    (cut0_6_z_8s r 3 h12)
    (cut0_9_z_6s r 3 h10)
    (cut0_3_z_9s r 3 h14)
    (cut8_0_z_us r 0 3 h18)
    (cut8_6_z_us r 0 8 h17)
    (cut8_9_z_up r 0 6 h24)
    (cut8_3_z_9p r 0 h20)
    (cut6_0_8_us r 3 h11)
    (cut6_8_z_us r 8 0 h15)
    (cut6_9_8_us r 6 h7)
    (cut6_3_8_9s r h5)
    (cut9_0_z_up r 6 3 h19)
    (cut9_8_z_up r 6 0 h23)
    (cut9_6_z_up r 6 8 h22)
    (cut9_3_z_up r 6 9 h21)
    (cut3_0_9_us r 3 h13)
    (cut3_8_9_us r 0 h8)
    (cut3_6_9_8s r h6)
    (cut3_9_z_6s r 9 h9)

theorem seed24976 (r : Model) : Yes (asgn r) (seeds 24976) :=
  moveClause r 24976 (sparseMask 0x1ab01c0052105da05ec06f30791079e087d08e308f60901096e09fd0c4d30c730c93133313b313f32c132ef33f1387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6796 r) rfl
  let h10 := neg h (eq6603 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq6544 r) rfl
  let h14 := neg h (eq6543 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 6 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h16)
    (cut0_6_z_8s r 4 h12)
    (cut0_9_z_6s r 4 h10)
    (cut0_4_z_9s r 4 h14)
    (cut8_0_z_us r 0 4 h18)
    (cut8_6_z_us r 0 8 h17)
    (cut8_9_z_up r 0 6 h24)
    (cut8_4_z_9p r 0 h20)
    (cut6_0_8_us r 4 h11)
    (cut6_8_z_us r 8 0 h15)
    (cut6_9_8_us r 6 h7)
    (cut6_4_8_9s r h5)
    (cut9_0_z_up r 6 4 h19)
    (cut9_8_z_up r 6 0 h23)
    (cut9_6_z_up r 6 8 h22)
    (cut9_4_z_up r 6 9 h21)
    (cut4_0_9_us r 4 h13)
    (cut4_8_9_us r 0 h8)
    (cut4_6_9_8s r h6)
    (cut4_9_z_6s r 9 h9)

theorem seed24977 (r : Model) : Yes (asgn r) (seeds 24977) :=
  moveClause r 24977 (sparseMask 0x3301ab01c0061b06c006d006f30791079e08e308f60901096e0c4d30f530fd3105313b334333493375338333f1388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6886 r) rfl
  let h10 := neg h (eq6864 r) rfl
  let h11 := neg h (eq6861 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6574 r) rfl
  let h14 := neg h (eq6570 r) rfl
  let h15 := neg h (eq6566 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 6 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_5_us r 0 h15)
    (cut0_6_5_8s r h11)
    (cut0_9_5_6s r h9)
    (cut0_5_z_9s r 5 h14)
    (cut8_0_z_us r 0 5 h18)
    (cut8_6_z_us r 0 8 h17)
    (cut8_9_z_up r 0 6 h24)
    (cut8_5_z_9p r 0 h20)
    (cut6_0_8_us r 5 h12)
    (cut6_8_z_us r 8 0 h16)
    (cut6_9_8_us r 6 h7)
    (cut6_5_8_9s r h5)
    (cut9_0_z_up r 6 5 h19)
    (cut9_8_z_up r 6 0 h23)
    (cut9_6_z_up r 6 8 h22)
    (cut9_5_z_up r 6 9 h21)
    (cut5_0_9_us r 5 h13)
    (cut5_8_9_us r 0 h8)
    (cut5_6_9_8s r h6)
    (cut5_9_z_6s r 9 h10)

theorem seed24978 (r : Model) : Yes (asgn r) (seeds 24978) :=
  moveClause r 24978 (sparseMask 0x4701ab01c006f307800791079e07c1083c084a085608e308ee08f609010969096e0c4d3173317b318333f133f734433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6951 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6633 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1139 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq215 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1055 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 6 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_7_us r 0 h11)
    (cut0_6_7_8s r h6)
    (cut0_9_7_6s r h7)
    (cut0_7_z_9s r 7 h10)
    (cut8_0_z_us r 0 7 h15)
    (cut8_6_z_us r 0 8 h14)
    (cut8_9_z_up r 0 6 h24)
    (cut8_7_z_9p r 0 h20)
    (cut6_0_8_7s r h5)
    (cut6_8_z_us r 8 0 h13)
    (cut6_9_8_us r 6 h8)
    (cut6_7_8_9p r h19)
    (cut9_0_z_up r 6 7 h16)
    (cut9_8_z_up r 6 0 h23)
    (cut9_6_z_up r 6 8 h18)
    (cut9_7_z_up r 6 9 h21)
    (cut7_0_9_us r 7 h9)
    (cut7_8_9_up r 0 h22)
    (cut7_6_9_8p r h17)
    (cut7_9_z_us r 9 6 h12)

theorem seed24979 (r : Model) : Yes (asgn r) (seeds 24979) :=
  moveClause r 24979 (sparseMask 0x1ab052705d806f30791087d08e3097509d009fd0c4d30cb30cd3133313b314932c332ff33f538873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6608 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq6546 r) rfl
  let h14 := neg h (eq6545 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 6 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h16)
    (cut0_6_z_8s r 4 h12)
    (cut0_10_z_6s r 4 h10)
    (cut0_4_z_10s r 4 h14)
    (cut8_0_z_us r 0 4 h18)
    (cut8_6_z_us r 0 8 h17)
    (cut8_10_z_up r 0 6 h20)
    (cut8_4_z_10p r 0 h19)
    (cut6_0_8_us r 4 h11)
    (cut6_8_z_us r 8 0 h15)
    (cut6_10_8_us r 6 h7)
    (cut6_4_8_10s r h5)
    (cut10_0_z_up r 6 4)
    (cut10_8_z_up r 6 0)
    (cut10_6_z_up r 6 8)
    (cut10_4_z_up r 6 10)
    (cut4_0_10_us r 4 h13)
    (cut4_8_10_us r 0 h8)
    (cut4_6_10_8s r h6)
    (cut4_10_z_6s r 10 h9)

theorem seed24980 (r : Model) : Yes (asgn r) (seeds 24980) :=
  moveClause r 24980 (sparseMask 0x5b01aa06f3079108e3090f095c097509d00c4d31b731f333f5340f347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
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
  fiveTest r.q 0 8 6 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_9_us r 0 h10)
    (cut0_6_9_8s r h6)
    (cut0_10_9_6s r h7)
    (cut0_9_z_10s r 9 h9)
    (cut8_0_z_9p r 0 h13)
    (cut8_6_z_us r 0 8 h12)
    (cut8_10_z_up r 0 6 h15)
    (cut8_9_z_10p r 0)
    (cut6_0_8_9s r h5)
    (cut6_8_z_us r 8 0 h11)
    (cut6_10_8_us r 6 h8)
    (cut6_9_8_10p r h14)
    (cut10_0_z_up r 6 9)
    (cut10_8_z_up r 6 0)
    (cut10_6_z_up r 6 8)
    (cut10_9_z_up r 6 10)
    (cut9_0_10_up r 9)
    (cut9_8_10_up r 0)
    (cut9_6_10_up r 8)
    (cut9_10_z_up r 10 6)

theorem seed24981 (r : Model) : Yes (asgn r) (seeds 24981) :=
  moveClause r 24981 (sparseMask 0xa301ab01eb02c3031503d107bb084b087d08a108ef09d109e30c4d3087308d31713175317931af31b131b331b532513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1267 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 8 7 1 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_z_us r 2 0 h18)
    (cut0_7_z_8s r 2 h13)
    (cut0_1_z_7s r 2 h15)
    (cut0_2_z_us r 2 1 h21)
    (cut8_0_z_us r 0 2 h23)
    (cut8_7_z_us r 0 8 h19)
    (cut8_1_z_us r 0 7 h22)
    (cut8_2_z_us r 0 1 h20)
    (cut7_0_8_us r 2 h11)
    (cut7_8_z_us r 8 0 h16)
    (cut7_1_8_us r 7 h8)
    (cut7_2_8_us r 1 h7)
    (cut1_0_7_us r 2 h14)
    (cut1_8_7_us r 0 h12)
    (cut1_7_z_8s r 7 h10)
    (cut1_2_7_us r 1 h6)
    (cut2_0_z_us r 1 2 h24)
    (cut2_8_z_us r 1 0 h17)
    (cut2_7_z_8s r 1 h9)
    (cut2_1_z_7s r 1 h5)

theorem seed24982 (r : Model) : Yes (asgn r) (seeds 24982) :=
  moveClause r 24982 (sparseMask 0x11701ab01eb02c3052b05db07bb084b087d08c508ef09fd0a0d0c4d3087308d3159315d31713175317931af31b332db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6630 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTest r.q 0 8 7 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_z_us r 4 0 h18)
    (cut0_7_z_8s r 4 h11)
    (cut0_1_z_7s r 4 h15)
    (cut0_4_z_us r 4 1 h21)
    (cut8_0_z_us r 0 4 h23)
    (cut8_7_z_us r 0 8 h19)
    (cut8_1_z_us r 0 7 h22)
    (cut8_4_z_us r 0 1 h20)
    (cut7_0_8_us r 4 h9)
    (cut7_8_z_us r 8 0 h16)
    (cut7_1_8_us r 7 h7)
    (cut7_4_8_us r 1 h5)
    (cut1_0_7_us r 4 h14)
    (cut1_8_7_us r 0 h10)
    (cut1_7_z_8s r 7 h8)
    (cut1_4_7_us r 1 h13)
    (cut4_0_z_us r 1 4 h24)
    (cut4_8_z_us r 1 0 h17)
    (cut4_7_z_8s r 1 h6)
    (cut4_1_z_7s r 1 h12)

theorem seed24983 (r : Model) : Yes (asgn r) (seeds 24983) :=
  moveClause r 24983 (sparseMask 0x3d016d01ab01eb02c30703079107bb084b08e308ef0a2b0c4d31353169316d3175317931af31b333dd33eb33ed34b734b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7048 r) rfl
  let h6 := neg h (eq7047 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6938 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq6626 r) rfl
  let h15 := neg h (eq6624 r) rfl
  let h16 := neg h (eq6598 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq899 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 8 7 1 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_6_us r 0 h16)
    (cut0_7_6_8s r h9)
    (cut0_1_6_7s r h6)
    (cut0_6_z_us r 6 1 h21)
    (cut8_0_z_us r 0 6 h23)
    (cut8_7_z_us r 0 8 h19)
    (cut8_1_z_us r 0 7 h22)
    (cut8_6_z_us r 0 1 h20)
    (cut7_0_8_us r 6 h12)
    (cut7_8_z_us r 8 0 h17)
    (cut7_1_8_us r 7 h10)
    (cut7_6_8_us r 1 h7)
    (cut1_0_7_6s r h5)
    (cut1_8_7_us r 0 h13)
    (cut1_7_z_8s r 7 h11)
    (cut1_6_7_us r 1 h15)
    (cut6_0_z_us r 1 6 h24)
    (cut6_8_z_us r 1 0 h18)
    (cut6_7_z_8s r 1 h8)
    (cut6_1_z_7s r 1 h14)

theorem seed24984 (r : Model) : Yes (asgn r) (seeds 24984) :=
  moveClause r 24984 (sparseMask 0x6901ab020102c302ff03d107bb084b087d088f08ef0a4f0a5f0c4d3089308f31713177317931af31b131b331b532513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 8 7 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h18)
    (cut0_7_z_8s r 1 h13)
    (cut0_2_z_7s r 1 h15)
    (cut0_1_z_us r 1 2 h22)
    (cut8_0_z_us r 0 1 h23)
    (cut8_7_z_us r 0 8 h19)
    (cut8_2_z_us r 0 7 h20)
    (cut8_1_z_us r 0 2 h21)
    (cut7_0_8_us r 1 h11)
    (cut7_8_z_us r 8 0 h16)
    (cut7_2_8_us r 7 h7)
    (cut7_1_8_us r 2 h8)
    (cut2_0_7_us r 1 h14)
    (cut2_8_7_us r 0 h12)
    (cut2_7_z_8s r 7 h9)
    (cut2_1_7_us r 2 h5)
    (cut1_0_z_us r 2 1 h24)
    (cut1_8_z_us r 2 0 h17)
    (cut1_7_z_8s r 2 h10)
    (cut1_2_z_7s r 2 h6)

theorem seed24985 (r : Model) : Yes (asgn r) (seeds 24985) :=
  moveClause r 24985 (sparseMask 0x3d016d01ab02ff03d10703079107bb084b08e308ef0a970c4d3135316b316f3177317931b131b5339d339f33dd33eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6938 r) rfl
  let h8 := neg h (eq6907 r) rfl
  let h9 := neg h (eq6906 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6598 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq899 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 8 7 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_6_us r 0 h16)
    (cut0_7_6_8s r h7)
    (cut0_2_6_7s r h9)
    (cut0_6_z_us r 6 2 h21)
    (cut8_0_z_us r 0 6 h23)
    (cut8_7_z_us r 0 8 h19)
    (cut8_2_z_us r 0 7 h22)
    (cut8_6_z_us r 0 2 h20)
    (cut7_0_8_us r 6 h12)
    (cut7_8_z_us r 8 0 h17)
    (cut7_2_8_us r 7 h10)
    (cut7_6_8_us r 2 h5)
    (cut2_0_7_6s r h8)
    (cut2_8_7_us r 0 h13)
    (cut2_7_z_8s r 7 h11)
    (cut2_6_7_us r 2 h15)
    (cut6_0_z_us r 2 6 h24)
    (cut6_8_z_us r 2 0 h18)
    (cut6_7_z_8s r 2 h6)
    (cut6_2_z_7s r 2 h14)

theorem seed24986 (r : Model) : Yes (asgn r) (seeds 24986) :=
  moveClause r 24986 (sparseMask 0x3d016d01ab040d04d90703079107bb084b08e308ef0af90c4d31353179325d325f32613277327933ad33af33dd33eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6938 r) rfl
  let h8 := neg h (eq6915 r) rfl
  let h9 := neg h (eq6914 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6746 r) rfl
  let h15 := neg h (eq6632 r) rfl
  let h16 := neg h (eq6598 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq899 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 8 7 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_6_us r 0 h16)
    (cut0_7_6_8s r h7)
    (cut0_3_6_7s r h9)
    (cut0_6_z_us r 6 3 h21)
    (cut8_0_z_us r 0 6 h23)
    (cut8_7_z_us r 0 8 h19)
    (cut8_3_z_us r 0 7 h22)
    (cut8_6_z_us r 0 3 h20)
    (cut7_0_8_us r 6 h15)
    (cut7_8_z_us r 8 0 h17)
    (cut7_3_8_us r 7 h10)
    (cut7_6_8_us r 3 h5)
    (cut3_0_7_6s r h8)
    (cut3_8_7_us r 0 h12)
    (cut3_7_z_8s r 7 h11)
    (cut3_6_7_us r 3 h14)
    (cut6_0_z_us r 3 6 h24)
    (cut6_8_z_us r 3 0 h18)
    (cut6_7_z_8s r 3 h6)
    (cut6_3_z_7s r 3 h13)

theorem seed24987 (r : Model) : Yes (asgn r) (seeds 24987) :=
  moveClause r 24987 (sparseMask 0x250183018a01a6040d04d9084b08ef098509cc09d00b150c4d31bf3261326532773279342734293485) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1420 r) rfl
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
  fiveTestAlt r.q 0 8 7 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h12)
    (cut0_7_10_8s r h5)
    (cut0_3_10_7s r h7)
    (cut0_10_z_us r 10 3 h13)
    (cut8_0_z_10p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut8_3_z_us r 0 7 h16)
    (cut8_10_z_up r 0 3 h20)
    (cut7_0_8_10p r h17)
    (cut7_8_z_us r 8 0 h14)
    (cut7_3_8_us r 7 h8)
    (cut7_10_8_up r 3 h19)
    (cut3_0_7_10s r h6)
    (cut3_8_7_us r 0 h11)
    (cut3_7_z_8s r 7 h9)
    (cut3_10_7_us r 3 h10)
    (cut10_0_z_up r 3 10)
    (cut10_8_z_up r 3 0)
    (cut10_7_z_up r 3 8)
    (cut10_3_z_up r 3 7)

theorem seed24988 (r : Model) : Yes (asgn r) (seeds 24988) :=
  moveClause r 24988 (sparseMask 0x6901ab020102c3051505db07bb084b087d088f08ef0a4f0b250c4d30bf30c13159315d3171317931af31b332cd32db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 8 7 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h18)
    (cut0_7_z_8s r 1 h11)
    (cut0_4_z_7s r 1 h15)
    (cut0_1_z_us r 1 4 h22)
    (cut8_0_z_us r 0 1 h23)
    (cut8_7_z_us r 0 8 h19)
    (cut8_4_z_us r 0 7 h20)
    (cut8_1_z_us r 0 4 h21)
    (cut7_0_8_us r 1 h10)
    (cut7_8_z_us r 8 0 h16)
    (cut7_4_8_us r 7 h5)
    (cut7_1_8_us r 4 h8)
    (cut4_0_7_us r 1 h14)
    (cut4_8_7_us r 0 h7)
    (cut4_7_z_8s r 7 h6)
    (cut4_1_7_us r 4 h12)
    (cut1_0_z_us r 4 1 h24)
    (cut1_8_z_us r 4 0 h17)
    (cut1_7_z_8s r 4 h9)
    (cut1_4_z_7s r 4 h13)

theorem seed24989 (r : Model) : Yes (asgn r) (seeds 24989) :=
  moveClause r 24989 (sparseMask 0xa301ab031503d1051505db07bb084b087d08a108ef09d10b330c4d30bf30c1315b315f3171317931b131b532cd32db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 8 7 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h18)
    (cut0_7_z_8s r 2 h11)
    (cut0_4_z_7s r 2 h15)
    (cut0_2_z_us r 2 4 h22)
    (cut8_0_z_us r 0 2 h23)
    (cut8_7_z_us r 0 8 h19)
    (cut8_4_z_us r 0 7 h20)
    (cut8_2_z_us r 0 4 h21)
    (cut7_0_8_us r 2 h10)
    (cut7_8_z_us r 8 0 h16)
    (cut7_4_8_us r 7 h5)
    (cut7_2_8_us r 4 h8)
    (cut4_0_7_us r 2 h14)
    (cut4_8_7_us r 0 h7)
    (cut4_7_z_8s r 7 h6)
    (cut4_2_7_us r 4 h12)
    (cut2_0_z_us r 4 2 h24)
    (cut2_8_z_us r 4 0 h17)
    (cut2_7_z_8s r 4 h9)
    (cut2_4_z_7s r 4 h13)

theorem seed24990 (r : Model) : Yes (asgn r) (seeds 24990) :=
  moveClause r 24990 (sparseMask 0xdd01ab042304d9051505db07bb084b087d08b308ef09e90b410c4d30bf30c131713179325532573277327932cd32db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6743 r) rfl
  let h11 := neg h (eq6742 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 8 7 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h18)
    (cut0_7_z_8s r 3 h13)
    (cut0_4_z_7s r 3 h15)
    (cut0_3_z_us r 3 4 h22)
    (cut8_0_z_us r 0 3 h23)
    (cut8_7_z_us r 0 8 h19)
    (cut8_4_z_us r 0 7 h20)
    (cut8_3_z_us r 0 4 h21)
    (cut7_0_8_us r 3 h12)
    (cut7_8_z_us r 8 0 h16)
    (cut7_4_8_us r 7 h5)
    (cut7_3_8_us r 4 h8)
    (cut4_0_7_us r 3 h14)
    (cut4_8_7_us r 0 h7)
    (cut4_7_z_8s r 7 h6)
    (cut4_3_7_us r 4 h10)
    (cut3_0_z_us r 4 3 h24)
    (cut3_8_z_us r 4 0 h17)
    (cut3_7_z_8s r 4 h9)
    (cut3_4_z_7s r 4 h11)

theorem seed24991 (r : Model) : Yes (asgn r) (seeds 24991) :=
  moveClause r 24991 (sparseMask 0x5b018e01aa01c0051505db05ec07bb084b085608ef08f609130968096e0b710c4d31b732cd32cf32db32dd342f34313483) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6980 r) rfl
  let h7 := neg h (eq6979 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6803 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6663 r) rfl
  let h13 := neg h (eq1163 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 7 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h12)
    (cut0_7_9_8s r h5)
    (cut0_4_9_7s r h7)
    (cut0_9_z_us r 9 4 h13)
    (cut8_0_z_9p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut8_4_z_us r 0 7 h16)
    (cut8_9_z_up r 0 4 h24)
    (cut7_0_8_9p r h17)
    (cut7_8_z_us r 8 0 h14)
    (cut7_4_8_us r 7 h8)
    (cut7_9_8_up r 4 h23)
    (cut4_0_7_9s r h6)
    (cut4_8_7_us r 0 h11)
    (cut4_7_z_8s r 7 h9)
    (cut4_9_7_us r 4 h10)
    (cut9_0_z_up r 4 9 h19)
    (cut9_8_z_up r 4 0 h22)
    (cut9_7_z_up r 4 8 h21)
    (cut9_4_z_up r 4 7 h20)

theorem seed24992 (r : Model) : Yes (asgn r) (seeds 24992) :=
  moveClause r 24992 (sparseMask 0x1f0183018e01aa01c0051505db05ec084b085608ef08f609130968096e0b710c4d31b732cd32cf32db32dd342f34313483) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6980 r) rfl
  let h7 := neg h (eq6979 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6803 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6663 r) rfl
  let h13 := neg h (eq1163 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 8 7 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h12)
    (cut0_7_9_8s r h5)
    (cut0_4_9_7s r h7)
    (cut0_9_z_us r 9 4 h13)
    (cut8_0_z_9p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut8_4_z_us r 0 7 h16)
    (cut8_9_z_up r 0 4 h24)
    (cut7_0_8_9p r h17)
    (cut7_8_z_us r 8 0 h14)
    (cut7_4_8_us r 7 h8)
    (cut7_9_8_up r 4 h23)
    (cut4_0_7_9s r h6)
    (cut4_8_7_us r 0 h11)
    (cut4_7_z_8s r 7 h9)
    (cut4_9_7_us r 4 h10)
    (cut9_0_z_up r 4 9 h19)
    (cut9_8_z_up r 4 0 h22)
    (cut9_7_z_up r 4 8 h21)
    (cut9_4_z_up r 4 7 h20)

theorem seed24993 (r : Model) : Yes (asgn r) (seeds 24993) :=
  moveClause r 24993 (sparseMask 0x65018a01a6051505db07bb084b08ef098509cc09d00b750c4d31bf32cd32d132db32dd343334353485) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6982 r) rfl
  let h7 := neg h (eq6981 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq1220 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 7 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h12)
    (cut0_7_10_8s r h5)
    (cut0_4_10_7s r h7)
    (cut0_10_z_us r 10 4 h13)
    (cut8_0_z_10p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut8_4_z_us r 0 7 h16)
    (cut8_10_z_up r 0 4 h20)
    (cut7_0_8_10p r h17)
    (cut7_8_z_us r 8 0 h14)
    (cut7_4_8_us r 7 h8)
    (cut7_10_8_up r 4 h19)
    (cut4_0_7_10s r h6)
    (cut4_8_7_us r 0 h11)
    (cut4_7_z_8s r 7 h9)
    (cut4_10_7_us r 4 h10)
    (cut10_0_z_up r 4 10)
    (cut10_8_z_up r 4 0)
    (cut10_7_z_up r 4 8)
    (cut10_4_z_up r 4 7)

theorem seed24994 (r : Model) : Yes (asgn r) (seeds 24994) :=
  moveClause r 24994 (sparseMask 0x250183018a01a6051505db084b08ef098509cc09d00b750c4d31bf32cd32d132db32dd343334353485) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6982 r) rfl
  let h7 := neg h (eq6981 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq1220 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 8 7 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h12)
    (cut0_7_10_8s r h5)
    (cut0_4_10_7s r h7)
    (cut0_10_z_us r 10 4 h13)
    (cut8_0_z_10p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut8_4_z_us r 0 7 h16)
    (cut8_10_z_up r 0 4 h20)
    (cut7_0_8_10p r h17)
    (cut7_8_z_us r 8 0 h14)
    (cut7_4_8_us r 7 h8)
    (cut7_10_8_up r 4 h19)
    (cut4_0_7_10s r h6)
    (cut4_8_7_us r 0 h11)
    (cut4_7_z_8s r 7 h9)
    (cut4_10_7_us r 4 h10)
    (cut10_0_z_up r 4 10)
    (cut10_8_z_up r 4 0)
    (cut10_7_z_up r 4 8)
    (cut10_4_z_up r 4 7)

theorem seed24995 (r : Model) : Yes (asgn r) (seeds 24995) :=
  moveClause r 24995 (sparseMask 0x1ab01df02c3060f06c107bb084b087d08ef0a4f0c4d306f307530e930f130f7316131653171317931b333573369336b3515) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq7094 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6502 r) rfl
  let h18 := neg h (eq6499 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 8 7 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h20)
    (cut0_7_z_8s r 1 h11)
    (cut0_5_z_7s r 1 h16)
    (cut0_1_z_5s r 1 h18)
    (cut8_0_z_us r 0 1 h24)
    (cut8_7_z_us r 0 8 h21)
    (cut8_5_z_us r 0 7 h22)
    (cut8_1_z_us r 0 5 h23)
    (cut7_0_8_us r 1 h10)
    (cut7_8_z_us r 8 0 h19)
    (cut7_5_8_us r 7 h6)
    (cut7_1_8_us r 5 h9)
    (cut5_0_7_us r 1 h15)
    (cut5_8_7_us r 0 h8)
    (cut5_7_z_8s r 7 h7)
    (cut5_1_7_us r 5 h12)
    (cut1_0_5_us r 1 h17)
    (cut1_8_5_us r 0 h14)
    (cut1_7_5_8s r h5)
    (cut1_5_z_7s r 5 h13)

theorem seed24996 (r : Model) : Yes (asgn r) (seeds 24996) :=
  moveClause r 24996 (sparseMask 0x3d016d01ab060f06c106e7079107bb084b08e308ef0c4d30e1313531793351335333573369336b33cd33cf33dd33eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6938 r) rfl
  let h8 := neg h (eq6931 r) rfl
  let h9 := neg h (eq6930 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6871 r) rfl
  let h13 := neg h (eq6869 r) rfl
  let h14 := neg h (eq6868 r) rfl
  let h15 := neg h (eq6632 r) rfl
  let h16 := neg h (eq6598 r) rfl
  let h17 := neg h (eq6556 r) rfl
  let h18 := neg h (eq1145 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1063 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 8 7 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_6_us r 0 h16)
    (cut0_7_6_8s r h7)
    (cut0_5_6_7s r h9)
    (cut0_6_z_5s r 6 h17)
    (cut8_0_z_us r 0 6 h23)
    (cut8_7_z_us r 0 8 h20)
    (cut8_5_z_us r 0 7 h22)
    (cut8_6_z_us r 0 5 h21)
    (cut7_0_8_us r 6 h15)
    (cut7_8_z_us r 8 0 h18)
    (cut7_5_8_us r 7 h10)
    (cut7_6_8_us r 5 h5)
    (cut5_0_7_6s r h8)
    (cut5_8_7_us r 0 h12)
    (cut5_7_z_8s r 7 h11)
    (cut5_6_7_us r 5 h14)
    (cut6_0_z_us r 5 6 h24)
    (cut6_8_z_us r 5 0 h19)
    (cut6_7_z_8s r 5 h6)
    (cut6_5_z_7s r 5 h13)

theorem seed24997 (r : Model) : Yes (asgn r) (seeds 24997) :=
  moveClause r 24997 (sparseMask 0x5b018e01aa01c0060f06c106d007bb084b085608ef08f608fd0968096e0c4d30ff31b73357335b3369336b343b343d3483) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6986 r) rfl
  let h7 := neg h (eq6985 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6873 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6663 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 7 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h12)
    (cut0_7_9_8s r h5)
    (cut0_5_9_7s r h7)
    (cut0_9_z_5s r 9 h13)
    (cut8_0_z_9p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut8_5_z_us r 0 7 h16)
    (cut8_9_z_up r 0 5 h24)
    (cut7_0_8_9p r h17)
    (cut7_8_z_us r 8 0 h14)
    (cut7_5_8_us r 7 h8)
    (cut7_9_8_up r 5 h23)
    (cut5_0_7_9s r h6)
    (cut5_8_7_us r 0 h11)
    (cut5_7_z_8s r 7 h9)
    (cut5_9_7_us r 5 h10)
    (cut9_0_z_up r 5 9 h19)
    (cut9_8_z_up r 5 0 h22)
    (cut9_7_z_up r 5 8 h21)
    (cut9_5_z_up r 5 7 h20)

theorem seed24998 (r : Model) : Yes (asgn r) (seeds 24998) :=
  moveClause r 24998 (sparseMask 0x65018a01a6060f06c107bb084b08ef097109cc09d00c4d310931bf3357335f3369336b343f34413485) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6988 r) rfl
  let h7 := neg h (eq6987 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h12)
    (cut0_7_10_8s r h5)
    (cut0_5_10_7s r h7)
    (cut0_10_z_5s r 10 h13)
    (cut8_0_z_10p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut8_5_z_us r 0 7 h16)
    (cut8_10_z_up r 0 5 h20)
    (cut7_0_8_10p r h17)
    (cut7_8_z_us r 8 0 h14)
    (cut7_5_8_us r 7 h8)
    (cut7_10_8_up r 5 h19)
    (cut5_0_7_10s r h6)
    (cut5_8_7_us r 0 h11)
    (cut5_7_z_8s r 7 h9)
    (cut5_10_7_us r 5 h10)
    (cut10_0_z_up r 5 10)
    (cut10_8_z_up r 5 0)
    (cut10_7_z_up r 5 8)
    (cut10_5_z_up r 5 7)

theorem seed24999 (r : Model) : Yes (asgn r) (seeds 24999) :=
  moveClause r 24999 (sparseMask 0x250183018a01a6060f06c1084b08ef097109cc09d00c4d310931bf3357335f3369336b343f34413485) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6988 r) rfl
  let h7 := neg h (eq6987 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 8 7 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h12)
    (cut0_7_10_8s r h5)
    (cut0_5_10_7s r h7)
    (cut0_10_z_5s r 10 h13)
    (cut8_0_z_10p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut8_5_z_us r 0 7 h16)
    (cut8_10_z_up r 0 5 h20)
    (cut7_0_8_10p r h17)
    (cut7_8_z_us r 8 0 h14)
    (cut7_5_8_us r 7 h8)
    (cut7_10_8_up r 5 h19)
    (cut5_0_7_10s r h6)
    (cut5_8_7_us r 0 h11)
    (cut5_7_z_8s r 7 h9)
    (cut5_10_7_us r 5 h10)
    (cut10_0_z_up r 5 10)
    (cut10_8_z_up r 5 0)
    (cut10_7_z_up r 5 8)
    (cut10_5_z_up r 5 7)

theorem seed25000 (r : Model) : Yes (asgn r) (seeds 25000) :=
  moveClause r 25000 (sparseMask 0x1ab01e502c306ed079107bb084b087d08ef0a4f0c4d307b30813129313131373169316d3171317931b333df33eb33ed361d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq244 r) rfl
  let h5 := neg h (eq7226 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6508 r) rfl
  let h18 := neg h (eq6505 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 8 7 6 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h20)
    (cut0_7_z_8s r 1 h11)
    (cut0_6_z_7s r 1 h16)
    (cut0_1_z_6s r 1 h18)
    (cut8_0_z_us r 0 1 h24)
    (cut8_7_z_us r 0 8 h21)
    (cut8_6_z_us r 0 7 h22)
    (cut8_1_z_us r 0 6 h23)
    (cut7_0_8_us r 1 h10)
    (cut7_8_z_us r 8 0 h19)
    (cut7_6_8_us r 7 h6)
    (cut7_1_8_us r 6 h9)
    (cut6_0_7_us r 1 h15)
    (cut6_8_7_us r 0 h8)
    (cut6_7_z_8s r 7 h7)
    (cut6_1_7_us r 6 h12)
    (cut1_0_6_us r 1 h17)
    (cut1_8_6_us r 0 h14)
    (cut1_7_6_8s r h5)
    (cut1_6_z_7s r 6 h13)

theorem seed25001 (r : Model) : Yes (asgn r) (seeds 25001) :=
  moveClause r 25001 (sparseMask 0x3301ab060906c106ed079107bb084b08ef0c4d30df30e730f531313179333f3345335133533355336b33df33eb33ed36fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6870 r) rfl
  let h11 := neg h (eq6869 r) rfl
  let h12 := neg h (eq6868 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6859 r) rfl
  let h15 := neg h (eq6632 r) rfl
  let h16 := neg h (eq6596 r) rfl
  let h17 := neg h (eq6566 r) rfl
  let h18 := neg h (eq6559 r) rfl
  let h19 := neg h (eq6555 r) rfl
  let h20 := neg h (eq1145 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq866 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 8 7 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_5_us r 0 h17)
    (cut0_7_5_8s r h10)
    (cut0_6_5_7s r h14)
    (cut0_5_z_6s r 5 h19)
    (cut8_0_z_us r 0 5 h24)
    (cut8_7_z_us r 0 8 h21)
    (cut8_6_z_us r 0 7 h22)
    (cut8_5_z_us r 0 6 h23)
    (cut7_0_8_us r 5 h15)
    (cut7_8_z_us r 8 0 h20)
    (cut7_6_8_us r 7 h6)
    (cut7_5_8_us r 6 h9)
    (cut6_0_7_us r 5 h16)
    (cut6_8_7_us r 0 h8)
    (cut6_7_z_8s r 7 h7)
    (cut6_5_7_us r 6 h11)
    (cut5_0_6_us r 5 h18)
    (cut5_8_6_us r 0 h13)
    (cut5_7_6_8s r h5)
    (cut5_6_z_7s r 6 h12)

theorem seed25002 (r : Model) : Yes (asgn r) (seeds 25002) :=
  moveClause r 25002 (sparseMask 0x250183018a01a606ed0791084b08ef097509cc09d00c4d314931bf33df33e733eb33ed344b344d3485) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6994 r) rfl
  let h7 := neg h (eq6993 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 8 7 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h12)
    (cut0_7_10_8s r h5)
    (cut0_6_10_7s r h7)
    (cut0_10_z_6s r 10 h13)
    (cut8_0_z_10p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut8_6_z_us r 0 7 h16)
    (cut8_10_z_up r 0 6 h20)
    (cut7_0_8_10p r h17)
    (cut7_8_z_us r 8 0 h14)
    (cut7_6_8_us r 7 h8)
    (cut7_10_8_up r 6 h19)
    (cut6_0_7_10s r h6)
    (cut6_8_7_us r 0 h11)
    (cut6_7_z_8s r 7 h9)
    (cut6_10_7_us r 6 h10)
    (cut10_0_z_up r 6 10)
    (cut10_8_z_up r 6 0)
    (cut10_7_z_up r 6 8)
    (cut10_6_z_up r 6 7)

theorem seed25003 (r : Model) : Yes (asgn r) (seeds 25003) :=
  moveClause r 25003 (sparseMask 0x1ab01c0030b03bc03d003e207bb084b0856087d08ef08f609050968096e09d10c4d30a130a731713179317d318131f1383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq6692 r) rfl
  let h7 := neg h (eq6636 r) rfl
  let h8 := neg h (eq6634 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6628 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq479 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 7 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h14)
    (cut0_7_z_8s r 2 h10)
    (cut0_9_z_7s r 2 h8)
    (cut0_2_z_9s r 2 h12)
    (cut8_0_z_us r 0 2 h16)
    (cut8_7_z_us r 0 8 h15)
    (cut8_9_z_up r 0 7 h24)
    (cut8_2_z_9p r 0 h19)
    (cut7_0_8_us r 2 h9)
    (cut7_8_z_us r 8 0 h13)
    (cut7_9_8_up r 7 h23)
    (cut7_2_8_9p r h18)
    (cut9_0_z_up r 7 2 h17)
    (cut9_8_z_up r 7 0 h22)
    (cut9_7_z_up r 7 8 h21)
    (cut9_2_z_up r 7 9 h20)
    (cut2_0_9_us r 2 h11)
    (cut2_8_9_us r 0 h6)
    (cut2_7_9_8s r h5)
    (cut2_9_z_7s r 9 h7)

theorem seed25004 (r : Model) : Yes (asgn r) (seeds 25004) :=
  moveClause r 25004 (sparseMask 0x1ab01c0041904c404d804ea07bb084b0856087d08ef08f609050968096e09e90c4d30a330a931713179317d326332933863) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6634 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6628 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 7 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h14)
    (cut0_7_z_8s r 3 h10)
    (cut0_9_z_7s r 3 h8)
    (cut0_3_z_9s r 3 h12)
    (cut8_0_z_us r 0 3 h16)
    (cut8_7_z_us r 0 8 h15)
    (cut8_9_z_up r 0 7 h24)
    (cut8_3_z_9p r 0 h19)
    (cut7_0_8_us r 3 h9)
    (cut7_8_z_us r 8 0 h13)
    (cut7_9_8_up r 7 h23)
    (cut7_3_8_9p r h18)
    (cut9_0_z_up r 7 3 h17)
    (cut9_8_z_up r 7 0 h22)
    (cut9_7_z_up r 7 8 h21)
    (cut9_3_z_up r 7 9 h20)
    (cut3_0_9_us r 3 h11)
    (cut3_8_9_us r 0 h6)
    (cut3_7_9_8s r h5)
    (cut3_9_z_7s r 9 h7)

theorem seed25005 (r : Model) : Yes (asgn r) (seeds 25005) :=
  moveClause r 25005 (sparseMask 0x1ab01c0052105c605da05ec07bb084b0856087d08ef08f609050968096e09fd0c4d30c730c931713179317d32cf32ef387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6634 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6628 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq740 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 7 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h14)
    (cut0_7_z_8s r 4 h10)
    (cut0_9_z_7s r 4 h8)
    (cut0_4_z_9s r 4 h12)
    (cut8_0_z_us r 0 4 h16)
    (cut8_7_z_us r 0 8 h15)
    (cut8_9_z_up r 0 7 h24)
    (cut8_4_z_9p r 0 h19)
    (cut7_0_8_us r 4 h9)
    (cut7_8_z_us r 8 0 h13)
    (cut7_9_8_up r 7 h23)
    (cut7_4_8_9p r h18)
    (cut9_0_z_up r 7 4 h17)
    (cut9_8_z_up r 7 0 h22)
    (cut9_7_z_up r 7 8 h21)
    (cut9_4_z_up r 7 9 h20)
    (cut4_0_9_us r 4 h11)
    (cut4_8_9_us r 0 h6)
    (cut4_7_9_8s r h5)
    (cut4_9_z_7s r 9 h7)

theorem seed25006 (r : Model) : Yes (asgn r) (seeds 25006) :=
  moveClause r 25006 (sparseMask 0x3301ab01c0061b06ae06c006d007bb084b085608ef08f609050968096e0c4d30f530fd310531793355335b337b33833893) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6889 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6870 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq856 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 7 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_5_us r 0 h13)
    (cut0_7_5_8s r h9)
    (cut0_9_5_7s r h7)
    (cut0_5_z_9s r 5 h12)
    (cut8_0_z_us r 0 5 h16)
    (cut8_7_z_us r 0 8 h15)
    (cut8_9_z_up r 0 7 h24)
    (cut8_5_z_9p r 0 h19)
    (cut7_0_8_us r 5 h10)
    (cut7_8_z_us r 8 0 h14)
    (cut7_9_8_up r 7 h23)
    (cut7_5_8_9p r h18)
    (cut9_0_z_up r 7 5 h17)
    (cut9_8_z_up r 7 0 h22)
    (cut9_7_z_up r 7 8 h21)
    (cut9_5_z_up r 7 9 h20)
    (cut5_0_9_us r 5 h11)
    (cut5_8_9_us r 0 h6)
    (cut5_7_9_8s r h5)
    (cut5_9_z_7s r 9 h8)

theorem seed25007 (r : Model) : Yes (asgn r) (seeds 25007) :=
  moveClause r 25007 (sparseMask 0x3d01ab01c006f907800790079e07bb083c084b085608ef08f609050968096e0c4d3135313d3145317933dd33e333f733ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6955 r) rfl
  let h6 := neg h (eq6951 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6938 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq215 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 7 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_6_us r 0 h12)
    (cut0_7_6_8s r h8)
    (cut0_9_6_7s r h6)
    (cut0_6_z_9s r 6 h11)
    (cut8_0_z_us r 0 6 h15)
    (cut8_7_z_us r 0 8 h14)
    (cut8_9_z_up r 0 7 h24)
    (cut8_6_z_9p r 0 h18)
    (cut7_0_8_us r 6 h9)
    (cut7_8_z_us r 8 0 h13)
    (cut7_9_8_up r 7 h23)
    (cut7_6_8_9p r h17)
    (cut9_0_z_up r 7 6 h16)
    (cut9_8_z_up r 7 0 h22)
    (cut9_7_z_up r 7 8 h21)
    (cut9_6_z_up r 7 9 h19)
    (cut6_0_9_us r 6 h10)
    (cut6_8_9_us r 0 h5)
    (cut6_7_9_8p r h20)
    (cut6_9_z_7s r 9 h7)

theorem seed25008 (r : Model) : Yes (asgn r) (seeds 25008) :=
  moveClause r 25008 (sparseMask 0x65018a01a607bb084b085608ef08f609050968096e09810c4d31bf31f534553485) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6998 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq1145 r) rfl
  let h10 := neg h (eq1063 r) rfl
  let h11 := pos h (eq198 r) rfl
  let h12 := pos h (eq212 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h8)
    (cut0_7_10_8s r h5)
    (cut0_9_10_7s r h6)
    (cut0_10_z_9s r 10 h7)
    (cut8_0_z_10p r 0 h12)
    (cut8_7_z_us r 0 8 h10)
    (cut8_9_z_up r 0 7 h16)
    (cut8_10_z_9p r 0)
    (cut7_0_8_10p r h11)
    (cut7_8_z_us r 8 0 h9)
    (cut7_9_8_up r 7 h15)
    (cut7_10_8_9p r )
    (cut9_0_z_10p r 7)
    (cut9_8_z_up r 7 0 h14)
    (cut9_7_z_up r 7 8 h13)
    (cut9_10_z_up r 7 9)
    (cut10_0_z_up r 9 10)
    (cut10_8_z_up r 9 0)
    (cut10_7_z_up r 9 8)
    (cut10_9_z_up r 9 7)

theorem seed25009 (r : Model) : Yes (asgn r) (seeds 25009) :=
  moveClause r 25009 (sparseMask 0x250183018a01a6084b085608ef08f609050968096e09810c4d31bf31f534553485) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6998 r) rfl
  let h7 := neg h (eq6694 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq1145 r) rfl
  let h10 := neg h (eq1063 r) rfl
  let h11 := pos h (eq198 r) rfl
  let h12 := pos h (eq212 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 8 7 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h8)
    (cut0_7_10_8s r h5)
    (cut0_9_10_7s r h6)
    (cut0_10_z_9s r 10 h7)
    (cut8_0_z_10p r 0 h12)
    (cut8_7_z_us r 0 8 h10)
    (cut8_9_z_up r 0 7 h16)
    (cut8_10_z_9p r 0)
    (cut7_0_8_10p r h11)
    (cut7_8_z_us r 8 0 h9)
    (cut7_9_8_up r 7 h15)
    (cut7_10_8_9p r )
    (cut9_0_z_10p r 7)
    (cut9_8_z_up r 7 0 h14)
    (cut9_7_z_up r 7 8 h13)
    (cut9_10_z_up r 7 9)
    (cut10_0_z_up r 9 10)
    (cut10_8_z_up r 9 0)
    (cut10_7_z_up r 9 8)
    (cut10_9_z_up r 9 7)

theorem seed25010 (r : Model) : Yes (asgn r) (seeds 25010) :=
  moveClause r 25010 (sparseMask 0x1ab031103ba03ce07bb084b087d08ef097909cc09d009d10c4d30ad30b3317131793187318b32253853) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq6718 r) rfl
  let h7 := neg h (eq6641 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6628 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 7 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h14)
    (cut0_7_z_8s r 2 h10)
    (cut0_10_z_7s r 2 h8)
    (cut0_2_z_10s r 2 h12)
    (cut8_0_z_us r 0 2 h16)
    (cut8_7_z_us r 0 8 h15)
    (cut8_10_z_up r 0 7 h20)
    (cut8_2_z_10p r 0 h18)
    (cut7_0_8_us r 2 h9)
    (cut7_8_z_us r 8 0 h13)
    (cut7_10_8_up r 7 h19)
    (cut7_2_8_10p r h17)
    (cut10_0_z_up r 7 2)
    (cut10_8_z_up r 7 0)
    (cut10_7_z_up r 7 8)
    (cut10_2_z_up r 7 10)
    (cut2_0_10_us r 2 h11)
    (cut2_8_10_us r 0 h6)
    (cut2_7_10_8s r h5)
    (cut2_10_z_7s r 10 h7)

theorem seed25011 (r : Model) : Yes (asgn r) (seeds 25011) :=
  moveClause r 25011 (sparseMask 0x1ab052705c405d807bb084b087d08ef097909cc09d009fd0c4d30cb30cd31713179318732d132ff388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6628 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 7 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h14)
    (cut0_7_z_8s r 4 h10)
    (cut0_10_z_7s r 4 h8)
    (cut0_4_z_10s r 4 h12)
    (cut8_0_z_us r 0 4 h16)
    (cut8_7_z_us r 0 8 h15)
    (cut8_10_z_up r 0 7 h20)
    (cut8_4_z_10p r 0 h18)
    (cut7_0_8_us r 4 h9)
    (cut7_8_z_us r 8 0 h13)
    (cut7_10_8_up r 7 h19)
    (cut7_4_8_10p r h17)
    (cut10_0_z_up r 7 4)
    (cut10_8_z_up r 7 0)
    (cut10_7_z_up r 7 8)
    (cut10_4_z_up r 7 10)
    (cut4_0_10_us r 4 h11)
    (cut4_8_10_us r 0 h6)
    (cut4_7_10_8s r h5)
    (cut4_10_z_7s r 10 h7)

theorem seed25012 (r : Model) : Yes (asgn r) (seeds 25012) :=
  moveClause r 25012 (sparseMask 0x3d01ab06ff077e078e07bb083a084b08ef097909cc09d00c4d31353147314f317933dd33e73405340d) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6962 r) rfl
  let h6 := neg h (eq6958 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6938 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq215 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_6_us r 0 h12)
    (cut0_7_6_8s r h8)
    (cut0_10_6_7s r h6)
    (cut0_6_z_10s r 6 h11)
    (cut8_0_z_us r 0 6 h15)
    (cut8_7_z_us r 0 8 h14)
    (cut8_10_z_up r 0 7 h20)
    (cut8_6_z_10p r 0 h17)
    (cut7_0_8_us r 6 h9)
    (cut7_8_z_us r 8 0 h13)
    (cut7_10_8_up r 7 h19)
    (cut7_6_8_10p r h16)
    (cut10_0_z_up r 7 6)
    (cut10_8_z_up r 7 0)
    (cut10_7_z_up r 7 8)
    (cut10_6_z_up r 7 10)
    (cut6_0_10_us r 6 h10)
    (cut6_8_10_us r 0 h5)
    (cut6_7_10_8p r h18)
    (cut6_10_z_7s r 10 h7)

theorem seed25013 (r : Model) : Yes (asgn r) (seeds 25013) :=
  moveClause r 25013 (sparseMask 0x5b018e01aa07bb084b08ef090f097909cc09d00c4d31b731f334593483) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq7000 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq1145 r) rfl
  let h10 := neg h (eq1063 r) rfl
  let h11 := pos h (eq200 r) rfl
  let h12 := pos h (eq214 r) rfl
  let h13 := pos h (eq1255 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_9_us r 0 h8)
    (cut0_7_9_8s r h5)
    (cut0_10_9_7s r h6)
    (cut0_9_z_10s r 9 h7)
    (cut8_0_z_9p r 0 h12)
    (cut8_7_z_us r 0 8 h10)
    (cut8_10_z_up r 0 7 h14)
    (cut8_9_z_10p r 0)
    (cut7_0_8_9p r h11)
    (cut7_8_z_us r 8 0 h9)
    (cut7_10_8_up r 7 h13)
    (cut7_9_8_10p r )
    (cut10_0_z_up r 7 9)
    (cut10_8_z_up r 7 0)
    (cut10_7_z_up r 7 8)
    (cut10_9_z_up r 7 10)
    (cut9_0_10_up r 9)
    (cut9_8_10_up r 0)
    (cut9_7_10_up r 8)
    (cut9_10_z_up r 10 7)

theorem seed25014 (r : Model) : Yes (asgn r) (seeds 25014) :=
  moveClause r 25014 (sparseMask 0x11701ab01c001f702c202d4052b05db05ec087d08c508f60909096e09fd0a0d0c4d309f30a531b931bb31cf31d331ef32df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6811 r) rfl
  let h6 := neg h (eq6691 r) rfl
  let h7 := neg h (eq6677 r) rfl
  let h8 := neg h (eq6675 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq141 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 9 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_z_us r 4 0 h14)
    (cut0_9_z_8s r 4 h10)
    (cut0_1_z_9s r 4 h12)
    (cut0_4_z_us r 4 1 h16)
    (cut8_0_z_us r 0 4 h17)
    (cut8_9_z_up r 0 8 h24)
    (cut8_1_z_9p r 0 h20)
    (cut8_4_z_us r 0 1 h15)
    (cut9_0_z_up r 8 4 h19)
    (cut9_8_z_up r 8 0 h23)
    (cut9_1_z_up r 8 9 h21)
    (cut9_4_z_up r 8 1 h22)
    (cut1_0_9_us r 4 h11)
    (cut1_8_9_us r 0 h6)
    (cut1_9_z_8s r 9 h9)
    (cut1_4_9_us r 1 h8)
    (cut4_0_z_us r 1 4 h18)
    (cut4_8_z_us r 1 0 h13)
    (cut4_9_z_8s r 1 h5)
    (cut4_1_z_9s r 1 h7)

theorem seed25015 (r : Model) : Yes (asgn r) (seeds 25015) :=
  moveClause r 25015 (sparseMask 0x11701ab01c0030b03d003e2052b05db05ec087d08c508f60909096e09fd0a7d0c4d30a130a731b931bd31d131d531f132df) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6811 r) rfl
  let h6 := neg h (eq6692 r) rfl
  let h7 := neg h (eq6678 r) rfl
  let h8 := neg h (eq6676 r) rfl
  let h9 := neg h (eq6666 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq141 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 9 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_z_us r 4 0 h14)
    (cut0_9_z_8s r 4 h10)
    (cut0_2_z_9s r 4 h12)
    (cut0_4_z_us r 4 2 h16)
    (cut8_0_z_us r 0 4 h17)
    (cut8_9_z_up r 0 8 h24)
    (cut8_2_z_9p r 0 h20)
    (cut8_4_z_us r 0 2 h15)
    (cut9_0_z_up r 8 4 h19)
    (cut9_8_z_up r 8 0 h23)
    (cut9_2_z_up r 8 9 h21)
    (cut9_4_z_up r 8 2 h22)
    (cut2_0_9_us r 4 h11)
    (cut2_8_9_us r 0 h6)
    (cut2_9_z_8s r 9 h9)
    (cut2_4_9_us r 2 h8)
    (cut4_0_z_us r 2 4 h18)
    (cut4_8_z_us r 2 0 h13)
    (cut4_9_z_8s r 2 h5)
    (cut4_2_z_9s r 2 h7)

theorem seed25016 (r : Model) : Yes (asgn r) (seeds 25016) :=
  moveClause r 25016 (sparseMask 0xa301ab01c0031503d103e2041904d804ea087d08a108f60909096e09d10ad10c4d30a330a931b931bd31c931cd327b3293) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6773 r) rfl
  let h6 := neg h (eq6761 r) rfl
  let h7 := neg h (eq6674 r) rfl
  let h8 := neg h (eq6672 r) rfl
  let h9 := neg h (eq6666 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq396 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq83 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 9 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h14)
    (cut0_9_z_8s r 2 h10)
    (cut0_3_z_9s r 2 h12)
    (cut0_2_z_us r 2 3 h16)
    (cut8_0_z_us r 0 2 h17)
    (cut8_9_z_up r 0 8 h24)
    (cut8_3_z_9p r 0 h21)
    (cut8_2_z_us r 0 3 h15)
    (cut9_0_z_up r 8 2 h19)
    (cut9_8_z_up r 8 0 h23)
    (cut9_3_z_up r 8 9 h22)
    (cut9_2_z_up r 8 3 h20)
    (cut3_0_9_us r 2 h11)
    (cut3_8_9_us r 0 h5)
    (cut3_9_z_8s r 9 h6)
    (cut3_2_9_us r 3 h7)
    (cut2_0_z_us r 3 2 h18)
    (cut2_8_z_us r 3 0 h13)
    (cut2_9_z_8s r 3 h9)
    (cut2_3_z_9s r 3 h8)

theorem seed25017 (r : Model) : Yes (asgn r) (seeds 25017) :=
  moveClause r 25017 (sparseMask 0x6501a6041904d804ea08f60909096e098509d00b150c4d31bf327b329332953487348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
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
  fiveTest r.q 0 8 9 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h11)
    (cut0_9_10_8s r h7)
    (cut0_3_10_9s r h6)
    (cut0_10_z_us r 10 3 h12)
    (cut8_0_z_10p r 0 h13)
    (cut8_9_z_up r 0 8 h17)
    (cut8_3_z_9p r 0 h14)
    (cut8_10_z_up r 0 3 h18)
    (cut9_0_z_10p r 8)
    (cut9_8_z_up r 8 0 h16)
    (cut9_3_z_up r 8 9 h15)
    (cut9_10_z_up r 8 3)
    (cut3_0_9_10s r h5)
    (cut3_8_9_us r 0 h9)
    (cut3_9_z_8s r 9 h10)
    (cut3_10_9_us r 3 h8)
    (cut10_0_z_up r 3 10)
    (cut10_8_z_up r 3 0)
    (cut10_9_z_up r 3 8)
    (cut10_3_z_up r 3 9)

theorem seed25018 (r : Model) : Yes (asgn r) (seeds 25018) :=
  moveClause r 25018 (sparseMask 0xdd01ab01c0042304d904ea052105da05ec087d08b308f60909096e09e90b410c4d30c730c931b9327b3283328532df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6766 r) rfl
  let h8 := neg h (eq6765 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6544 r) rfl
  let h12 := neg h (eq6543 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq531 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq112 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 9 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h14)
    (cut0_9_z_8s r 3 h10)
    (cut0_4_z_9s r 3 h12)
    (cut0_3_z_us r 3 4 h16)
    (cut8_0_z_us r 0 3 h17)
    (cut8_9_z_up r 0 8 h24)
    (cut8_4_z_9p r 0 h21)
    (cut8_3_z_us r 0 4 h15)
    (cut9_0_z_up r 8 3 h19)
    (cut9_8_z_up r 8 0 h23)
    (cut9_4_z_up r 8 9 h22)
    (cut9_3_z_up r 8 4 h20)
    (cut4_0_9_us r 3 h11)
    (cut4_8_9_us r 0 h5)
    (cut4_9_z_8s r 9 h6)
    (cut4_3_9_us r 4 h7)
    (cut3_0_z_us r 4 3 h18)
    (cut3_8_z_us r 4 0 h13)
    (cut3_9_z_8s r 4 h9)
    (cut3_4_z_9s r 4 h8)

theorem seed25019 (r : Model) : Yes (asgn r) (seeds 25019) :=
  moveClause r 25019 (sparseMask 0x6501a6052105da05ec08f60909096e098509d00b750c4d31bf32df32ef32f1348734933495) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7030 r) rfl
  let h6 := neg h (eq7029 r) rfl
  let h7 := neg h (eq7023 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h11)
    (cut0_9_10_8s r h7)
    (cut0_4_10_9s r h6)
    (cut0_10_z_us r 10 4 h12)
    (cut8_0_z_10p r 0 h13)
    (cut8_9_z_up r 0 8 h17)
    (cut8_4_z_9p r 0 h14)
    (cut8_10_z_up r 0 4 h18)
    (cut9_0_z_10p r 8)
    (cut9_8_z_up r 8 0 h16)
    (cut9_4_z_up r 8 9 h15)
    (cut9_10_z_up r 8 4)
    (cut4_0_9_10s r h5)
    (cut4_8_9_us r 0 h9)
    (cut4_9_z_8s r 9 h10)
    (cut4_10_9_us r 4 h8)
    (cut10_0_z_up r 4 10)
    (cut10_8_z_up r 4 0)
    (cut10_9_z_up r 4 8)
    (cut10_4_z_up r 4 9)

theorem seed25020 (r : Model) : Yes (asgn r) (seeds 25020) :=
  moveClause r 25020 (sparseMask 0x47018f01ab01c006f90790079e07b5084b085608ef08f609090968096e0c4d312b317333f133f933fb33ff344734493453) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6997 r) rfl
  let h6 := neg h (eq6992 r) rfl
  let h7 := neg h (eq6991 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6948 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := neg h (eq201 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq969 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 9 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_7_us r 0 h12)
    (cut0_9_7_8s r h5)
    (cut0_6_7_9s r h7)
    (cut0_7_z_6s r 7 h13)
    (cut8_0_z_us r 0 7 h16)
    (cut8_9_z_up r 0 8 h24)
    (cut8_6_z_9p r 0 h19)
    (cut8_7_z_us r 0 6 h15)
    (cut9_0_z_up r 8 7 h18)
    (cut9_8_z_up r 8 0 h22)
    (cut9_6_z_up r 8 9 h20)
    (cut9_7_z_up r 8 6 h21)
    (cut6_0_9_7s r h6)
    (cut6_8_9_us r 0 h8)
    (cut6_9_z_8s r 9 h11)
    (cut6_7_9_us r 6 h10)
    (cut7_0_z_us r 6 7 h17)
    (cut7_8_z_us r 6 0 h14)
    (cut7_9_z_8p r 6 h23)
    (cut7_6_z_9s r 6 h9)

theorem seed25021 (r : Model) : Yes (asgn r) (seeds 25021) :=
  moveClause r 25021 (sparseMask 0x6501a606f90790079e08f60909096e097509d00c4d314931bf33f133ff34033487349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq7023 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq969 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h11)
    (cut0_9_10_8s r h7)
    (cut0_6_10_9s r h6)
    (cut0_10_z_6s r 10 h12)
    (cut8_0_z_10p r 0 h13)
    (cut8_9_z_up r 0 8 h17)
    (cut8_6_z_9p r 0 h14)
    (cut8_10_z_up r 0 6 h18)
    (cut9_0_z_10p r 8)
    (cut9_8_z_up r 8 0 h16)
    (cut9_6_z_up r 8 9 h15)
    (cut9_10_z_up r 8 6)
    (cut6_0_9_10s r h5)
    (cut6_8_9_us r 0 h9)
    (cut6_9_z_8s r 9 h10)
    (cut6_10_9_us r 6 h8)
    (cut10_0_z_up r 6 10)
    (cut10_8_z_up r 6 0)
    (cut10_9_z_up r 6 8)
    (cut10_6_z_up r 6 9)

theorem seed25022 (r : Model) : Yes (asgn r) (seeds 25022) :=
  moveClause r 25022 (sparseMask 0x1ab01c0040d04d904ea07c1084a0856087d08ee08f609090968096e09e90c4d308b3091317b318331b93261328f3291379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7419 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 9 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h14)
    (cut0_9_z_8s r 3 h9)
    (cut0_7_z_9s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut8_0_z_us r 0 3 h16)
    (cut8_9_z_up r 0 8 h24)
    (cut8_7_z_9p r 0 h19)
    (cut8_3_z_us r 0 7 h15)
    (cut9_0_z_up r 8 3 h17)
    (cut9_8_z_up r 8 0 h22)
    (cut9_7_z_up r 8 9 h20)
    (cut9_3_z_up r 8 7 h18)
    (cut7_0_9_us r 3 h10)
    (cut7_8_9_up r 0 h21)
    (cut7_9_z_8p r 9 h23)
    (cut7_3_9_us r 7 h6)
    (cut3_0_7_us r 3 h12)
    (cut3_8_7_us r 0 h8)
    (cut3_9_7_8s r h5)
    (cut3_7_z_9s r 7 h7)

theorem seed25023 (r : Model) : Yes (asgn r) (seeds 25023) :=
  moveClause r 25023 (sparseMask 0x1ab01c0051505db05ec07c1084a0856087d08ee08f609090968096e09fd0c4d30bf30c1317b318331b932cd32eb32ed37cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7441 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 9 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h14)
    (cut0_9_z_8s r 4 h9)
    (cut0_7_z_9s r 4 h11)
    (cut0_4_z_7s r 4 h13)
    (cut8_0_z_us r 0 4 h16)
    (cut8_9_z_up r 0 8 h24)
    (cut8_7_z_9p r 0 h19)
    (cut8_4_z_us r 0 7 h15)
    (cut9_0_z_up r 8 4 h17)
    (cut9_8_z_up r 8 0 h22)
    (cut9_7_z_up r 8 9 h20)
    (cut9_4_z_up r 8 7 h18)
    (cut7_0_9_us r 4 h10)
    (cut7_8_9_up r 0 h21)
    (cut7_9_z_8p r 9 h23)
    (cut7_4_9_us r 7 h6)
    (cut4_0_7_us r 4 h12)
    (cut4_8_7_us r 0 h8)
    (cut4_9_7_8s r h5)
    (cut4_7_z_9s r 7 h7)

theorem seed25024 (r : Model) : Yes (asgn r) (seeds 25024) :=
  moveClause r 25024 (sparseMask 0x3301ab01c0060f06c106d007c1084a085608ee08f609090968096e0c4d30e930f130f5318333573359337d337f338137eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7457 r) rfl
  let h6 := neg h (eq6892 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6872 r) rfl
  let h10 := neg h (eq6871 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq873 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 9 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_5_us r 0 h12)
    (cut0_9_5_8s r h6)
    (cut0_7_5_9s r h9)
    (cut0_5_z_7s r 5 h14)
    (cut8_0_z_us r 0 5 h16)
    (cut8_9_z_up r 0 8 h24)
    (cut8_7_z_9p r 0 h19)
    (cut8_5_z_us r 0 7 h15)
    (cut9_0_z_up r 8 5 h17)
    (cut9_8_z_up r 8 0 h22)
    (cut9_7_z_up r 8 9 h20)
    (cut9_5_z_up r 8 7 h18)
    (cut7_0_9_us r 5 h11)
    (cut7_8_9_up r 0 h21)
    (cut7_9_z_8p r 9 h23)
    (cut7_5_9_us r 7 h7)
    (cut5_0_7_us r 5 h13)
    (cut5_8_7_us r 0 h10)
    (cut5_9_7_8s r h5)
    (cut5_7_z_9s r 7 h8)

theorem seed25025 (r : Model) : Yes (asgn r) (seeds 25025) :=
  moveClause r 25025 (sparseMask 0x3d01ab01c006ed0791079e07c1084a085608ee08f6090909600968096e0c4d312931313135318333df33e133f933fb33fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6954 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6940 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq215 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq1144 r) rfl
  let h21 := pos h (eq1148 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 9 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_6_us r 0 h11)
    (cut0_9_6_8s r h5)
    (cut0_7_6_9s r h8)
    (cut0_6_z_7s r 6 h13)
    (cut8_0_z_us r 0 6 h15)
    (cut8_9_z_up r 0 8 h24)
    (cut8_7_z_9p r 0 h18)
    (cut8_6_z_us r 0 7 h14)
    (cut9_0_z_up r 8 6 h16)
    (cut9_8_z_up r 8 0 h21)
    (cut9_7_z_up r 8 9 h19)
    (cut9_6_z_up r 8 7 h17)
    (cut7_0_9_us r 6 h10)
    (cut7_8_9_up r 0 h20)
    (cut7_9_z_8p r 9 h23)
    (cut7_6_9_us r 7 h6)
    (cut6_0_7_us r 6 h12)
    (cut6_8_7_us r 0 h9)
    (cut6_9_7_8p r h22)
    (cut6_7_z_9s r 7 h7)

theorem seed25026 (r : Model) : Yes (asgn r) (seeds 25026) :=
  moveClause r 25026 (sparseMask 0x65018601a607c1084a085608ee08f609090968096e097909ca09d00c4d318731bf3487349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq7023 r) rfl
  let h7 := neg h (eq6667 r) rfl
  let h8 := neg h (eq6639 r) rfl
  let h9 := pos h (eq196 r) rfl
  let h10 := pos h (eq212 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_10_us r 0 h7)
    (cut0_9_10_8s r h6)
    (cut0_7_10_9s r h5)
    (cut0_10_z_7s r 10 h8)
    (cut8_0_z_10p r 0 h10)
    (cut8_9_z_up r 0 8 h16)
    (cut8_7_z_9p r 0 h11)
    (cut8_10_z_up r 0 7 h18)
    (cut9_0_z_10p r 8)
    (cut9_8_z_up r 8 0 h14)
    (cut9_7_z_up r 8 9 h12)
    (cut9_10_z_up r 8 7)
    (cut7_0_9_10p r h9)
    (cut7_8_9_up r 0 h13)
    (cut7_9_z_8p r 9 h15)
    (cut7_10_9_up r 7 h17)
    (cut10_0_z_up r 7 10)
    (cut10_8_z_up r 7 0)
    (cut10_9_z_up r 7 8)
    (cut10_7_z_up r 7 9)

theorem seed25027 (r : Model) : Yes (asgn r) (seeds 25027) :=
  moveClause r 25027 (sparseMask 0x1ab01c0052705d8087d08f60909096e098109fd0c4d30cb30cd31b931f532f132ff388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6694 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq1088 r) rfl
  let h13 := neg h (eq215 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 9 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h12)
    (cut0_9_z_8s r 4 h9)
    (cut0_10_z_9s r 4 h8)
    (cut0_4_z_10s r 4 h11)
    (cut8_0_z_us r 0 4 h13)
    (cut8_9_z_up r 0 8 h17)
    (cut8_10_z_9p r 0)
    (cut8_4_z_10p r 0 h15)
    (cut9_0_z_up r 8 4 h14)
    (cut9_8_z_up r 8 0 h16)
    (cut9_10_z_up r 8 9)
    (cut9_4_z_10p r 8)
    (cut10_0_z_up r 9 4)
    (cut10_8_z_up r 9 0)
    (cut10_9_z_up r 9 8)
    (cut10_4_z_up r 9 10)
    (cut4_0_10_us r 4 h10)
    (cut4_8_10_us r 0 h6)
    (cut4_9_10_8s r h5)
    (cut4_10_z_9s r 10 h7)

theorem seed25028 (r : Model) : Yes (asgn r) (seeds 25028) :=
  moveClause r 25028 (sparseMask 0x3d01ab01c006ff078e08f60909095c096e09810c4d31353147314f33fd3403340d340f) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq6963 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6954 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6607 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq215 r) rfl
  let h13 := pos h (eq225 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1199 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 0 8 9 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_6_us r 0 h11)
    (cut0_9_6_8s r h8)
    (cut0_10_6_9s r h5)
    (cut0_6_z_10s r 6 h10)
    (cut8_0_z_us r 0 6 h12)
    (cut8_9_z_up r 0 8 h17)
    (cut8_10_z_9p r 0)
    (cut8_6_z_10p r 0 h14)
    (cut9_0_z_up r 8 6 h13)
    (cut9_8_z_up r 8 0 h15)
    (cut9_10_z_up r 8 9)
    (cut9_6_z_10p r 8)
    (cut10_0_z_up r 9 6)
    (cut10_8_z_up r 9 0)
    (cut10_9_z_up r 9 8)
    (cut10_6_z_up r 9 10)
    (cut6_0_10_us r 6 h9)
    (cut6_8_10_us r 0 h6)
    (cut6_9_10_8p r h16)
    (cut6_10_z_9s r 10 h7)

theorem seed25029 (r : Model) : Yes (asgn r) (seeds 25029) :=
  moveClause r 25029 (sparseMask 0x4701ab01c007c7084808ec08f60909096e098109ca0c4d31733185318d34533459) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7000 r) rfl
  let h6 := neg h (eq6997 r) rfl
  let h7 := neg h (eq6642 r) rfl
  let h8 := neg h (eq6638 r) rfl
  let h9 := neg h (eq6629 r) rfl
  let h10 := neg h (eq215 r) rfl
  let h11 := pos h (eq225 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 0 8 9 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_7_us r 0 h9)
    (cut0_9_7_8s r h6)
    (cut0_10_7_9s r h5)
    (cut0_7_z_10s r 7 h8)
    (cut8_0_z_us r 0 7 h10)
    (cut8_9_z_up r 0 8 h15)
    (cut8_10_z_9p r 0)
    (cut8_7_z_10p r 0 h12)
    (cut9_0_z_up r 8 7 h11)
    (cut9_8_z_up r 8 0 h14)
    (cut9_10_z_up r 8 9)
    (cut9_7_z_10p r 8)
    (cut10_0_z_up r 9 7)
    (cut10_8_z_up r 9 0)
    (cut10_9_z_up r 9 8)
    (cut10_7_z_up r 9 10)
    (cut7_0_10_us r 7 h7)
    (cut7_8_10_up r 0 h13)
    (cut7_9_10_8p r )
    (cut7_10_z_9p r 10 h16)

theorem seed25030 (r : Model) : Yes (asgn r) (seeds 25030) :=
  moveClause r 25030 (sparseMask 0xdd01ab01fd02c0042304d9087d08b3097d09d009e909f90c4d30ab30b131c131c331fb31ff3223327d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1278 r) rfl
  let h5 := neg h (eq6762 r) rfl
  let h6 := neg h (eq6717 r) rfl
  let h7 := neg h (eq6699 r) rfl
  let h8 := neg h (eq6697 r) rfl
  let h9 := neg h (eq6669 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq531 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq112 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 1 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_z_us r 3 0 h14)
    (cut0_10_z_8s r 3 h10)
    (cut0_1_z_10s r 3 h12)
    (cut0_3_z_us r 3 1 h16)
    (cut8_0_z_us r 0 3 h17)
    (cut8_10_z_up r 0 8 h20)
    (cut8_1_z_10p r 0 h19)
    (cut8_3_z_us r 0 1 h15)
    (cut10_0_z_up r 8 3)
    (cut10_8_z_up r 8 0)
    (cut10_1_z_up r 8 10)
    (cut10_3_z_up r 8 1)
    (cut1_0_10_us r 3 h11)
    (cut1_8_10_us r 0 h6)
    (cut1_10_z_8s r 10 h9)
    (cut1_3_10_us r 1 h8)
    (cut3_0_z_us r 1 3 h18)
    (cut3_8_z_us r 1 0 h13)
    (cut3_10_z_8s r 1 h5)
    (cut3_1_z_10s r 1 h7)

theorem seed25031 (r : Model) : Yes (asgn r) (seeds 25031) :=
  moveClause r 25031 (sparseMask 0x11701ab01fd02c0052b05db087d08c5097d09d009fd0a0d0c4d30ab30b131c131c332033207322332e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1288 r) rfl
  let h5 := neg h (eq6812 r) rfl
  let h6 := neg h (eq6717 r) rfl
  let h7 := neg h (eq6703 r) rfl
  let h8 := neg h (eq6701 r) rfl
  let h9 := neg h (eq6669 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq141 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 1 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_z_us r 4 0 h14)
    (cut0_10_z_8s r 4 h10)
    (cut0_1_z_10s r 4 h12)
    (cut0_4_z_us r 4 1 h16)
    (cut8_0_z_us r 0 4 h17)
    (cut8_10_z_up r 0 8 h20)
    (cut8_1_z_10p r 0 h19)
    (cut8_4_z_us r 0 1 h15)
    (cut10_0_z_up r 8 4)
    (cut10_8_z_up r 8 0)
    (cut10_1_z_up r 8 10)
    (cut10_4_z_up r 8 1)
    (cut1_0_10_us r 4 h11)
    (cut1_8_10_us r 0 h6)
    (cut1_10_z_8s r 10 h9)
    (cut1_4_10_us r 1 h8)
    (cut4_0_z_us r 1 4 h18)
    (cut4_8_z_us r 1 0 h13)
    (cut4_10_z_8s r 1 h5)
    (cut4_1_z_10s r 1 h7)

theorem seed25032 (r : Model) : Yes (asgn r) (seeds 25032) :=
  moveClause r 25032 (sparseMask 0xdd01ab031103ce042304d9087d08b3097d09d009e90a6d0c4d30ad30b331c131c531fd32013225327d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6762 r) rfl
  let h6 := neg h (eq6718 r) rfl
  let h7 := neg h (eq6700 r) rfl
  let h8 := neg h (eq6698 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq531 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq112 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_z_us r 3 0 h14)
    (cut0_10_z_8s r 3 h10)
    (cut0_2_z_10s r 3 h12)
    (cut0_3_z_us r 3 2 h16)
    (cut8_0_z_us r 0 3 h17)
    (cut8_10_z_up r 0 8 h20)
    (cut8_2_z_10p r 0 h19)
    (cut8_3_z_us r 0 2 h15)
    (cut10_0_z_up r 8 3)
    (cut10_8_z_up r 8 0)
    (cut10_2_z_up r 8 10)
    (cut10_3_z_up r 8 2)
    (cut2_0_10_us r 3 h11)
    (cut2_8_10_us r 0 h6)
    (cut2_10_z_8s r 10 h9)
    (cut2_3_10_us r 2 h8)
    (cut3_0_z_us r 2 3 h18)
    (cut3_8_z_us r 2 0 h13)
    (cut3_10_z_8s r 2 h5)
    (cut3_2_z_10s r 2 h7)

theorem seed25033 (r : Model) : Yes (asgn r) (seeds 25033) :=
  moveClause r 25033 (sparseMask 0x11701ab031103ce052b05db087d08c5097d09d009fd0a7d0c4d30ad30b331c131c532053209322532e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6812 r) rfl
  let h6 := neg h (eq6718 r) rfl
  let h7 := neg h (eq6704 r) rfl
  let h8 := neg h (eq6702 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq141 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_z_us r 4 0 h14)
    (cut0_10_z_8s r 4 h10)
    (cut0_2_z_10s r 4 h12)
    (cut0_4_z_us r 4 2 h16)
    (cut8_0_z_us r 0 4 h17)
    (cut8_10_z_up r 0 8 h20)
    (cut8_2_z_10p r 0 h19)
    (cut8_4_z_us r 0 2 h15)
    (cut10_0_z_up r 8 4)
    (cut10_8_z_up r 8 0)
    (cut10_2_z_up r 8 10)
    (cut10_4_z_up r 8 2)
    (cut2_0_10_us r 4 h11)
    (cut2_8_10_us r 0 h6)
    (cut2_10_z_8s r 10 h9)
    (cut2_4_10_us r 2 h8)
    (cut4_0_z_us r 2 4 h18)
    (cut4_8_z_us r 2 0 h13)
    (cut4_10_z_8s r 2 h5)
    (cut4_2_z_10s r 2 h7)

theorem seed25034 (r : Model) : Yes (asgn r) (seeds 25034) :=
  moveClause r 25034 (sparseMask 0x3d016d01ab031103ce0703079108e3097d09d00a970c4d313531c532153219322533a933ab33f5340b) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6961 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6913 r) rfl
  let h8 := neg h (eq6912 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq184 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_6_us r 0 h13)
    (cut0_10_6_8s r h5)
    (cut0_2_6_10s r h8)
    (cut0_6_z_us r 6 2 h16)
    (cut8_0_z_us r 0 6 h17)
    (cut8_10_z_up r 0 8 h20)
    (cut8_2_z_10p r 0 h19)
    (cut8_6_z_us r 0 2 h15)
    (cut10_0_z_up r 8 6)
    (cut10_8_z_up r 8 0)
    (cut10_2_z_up r 8 10)
    (cut10_6_z_up r 8 2)
    (cut2_0_10_6s r h7)
    (cut2_8_10_us r 0 h9)
    (cut2_10_z_8s r 10 h12)
    (cut2_6_10_us r 2 h11)
    (cut6_0_z_us r 2 6 h18)
    (cut6_8_z_us r 2 0 h14)
    (cut6_10_z_8s r 2 h6)
    (cut6_2_z_10s r 2 h10)

theorem seed25035 (r : Model) : Yes (asgn r) (seeds 25035) :=
  moveClause r 25035 (sparseMask 0x47018f01ab031103ce07cb084b08ef097d09cc09d00aa10c4d317331c5321d32213225341b341d3457) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq6999 r) rfl
  let h6 := neg h (eq6970 r) rfl
  let h7 := neg h (eq6969 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq999 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := neg h (eq201 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 2 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_7_us r 0 h12)
    (cut0_10_7_8s r h5)
    (cut0_2_7_10s r h7)
    (cut0_7_z_us r 7 2 h15)
    (cut8_0_z_us r 0 7 h16)
    (cut8_10_z_up r 0 8 h20)
    (cut8_2_z_10p r 0 h18)
    (cut8_7_z_us r 0 2 h14)
    (cut10_0_z_up r 8 7)
    (cut10_8_z_up r 8 0)
    (cut10_2_z_up r 8 10)
    (cut10_7_z_up r 8 2)
    (cut2_0_10_7s r h6)
    (cut2_8_10_us r 0 h8)
    (cut2_10_z_8s r 10 h11)
    (cut2_7_10_us r 2 h10)
    (cut7_0_z_us r 2 7 h17)
    (cut7_8_z_us r 2 0 h13)
    (cut7_10_z_8p r 2 h19)
    (cut7_2_z_10s r 2 h9)

theorem seed25036 (r : Model) : Yes (asgn r) (seeds 25036) :=
  moveClause r 25036 (sparseMask 0xa301ab031503d1041f04d6087d08a1097d09d009d10ad10c4d30af30b531c131c531fd3201327d32ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6785 r) rfl
  let h6 := neg h (eq6762 r) rfl
  let h7 := neg h (eq6700 r) rfl
  let h8 := neg h (eq6698 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq396 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq83 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h14)
    (cut0_10_z_8s r 2 h10)
    (cut0_3_z_10s r 2 h12)
    (cut0_2_z_us r 2 3 h16)
    (cut8_0_z_us r 0 2 h17)
    (cut8_10_z_up r 0 8 h20)
    (cut8_3_z_10p r 0 h19)
    (cut8_2_z_us r 0 3 h15)
    (cut10_0_z_up r 8 2)
    (cut10_8_z_up r 8 0)
    (cut10_3_z_up r 8 10)
    (cut10_2_z_up r 8 3)
    (cut3_0_10_us r 2 h11)
    (cut3_8_10_us r 0 h5)
    (cut3_10_z_8s r 10 h6)
    (cut3_2_10_us r 3 h7)
    (cut2_0_z_us r 3 2 h18)
    (cut2_8_z_us r 3 0 h13)
    (cut2_10_z_8s r 3 h9)
    (cut2_3_z_10s r 3 h8)

theorem seed25037 (r : Model) : Yes (asgn r) (seeds 25037) :=
  moveClause r 25037 (sparseMask 0x5b01aa01c0041f04d608f60913096e097d09d00b110c4d31b7327d32ab32ad3489348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7028 r) rfl
  let h6 := neg h (eq7027 r) rfl
  let h7 := neg h (eq7024 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq1163 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h11)
    (cut0_10_9_8s r h7)
    (cut0_3_9_10s r h6)
    (cut0_9_z_us r 9 3 h12)
    (cut8_0_z_9p r 0 h13)
    (cut8_10_z_up r 0 8 h18)
    (cut8_3_z_10p r 0 h15)
    (cut8_9_z_up r 0 3 h17)
    (cut10_0_z_up r 8 9)
    (cut10_8_z_up r 8 0)
    (cut10_3_z_up r 8 10)
    (cut10_9_z_up r 8 3)
    (cut3_0_10_9s r h5)
    (cut3_8_10_us r 0 h9)
    (cut3_10_z_8s r 10 h10)
    (cut3_9_10_us r 3 h8)
    (cut9_0_z_up r 3 9 h14)
    (cut9_8_z_up r 3 0 h16)
    (cut9_10_z_up r 3 8)
    (cut9_3_z_10p r 3)

theorem seed25038 (r : Model) : Yes (asgn r) (seeds 25038) :=
  moveClause r 25038 (sparseMask 0xdd01ab042304d9052705d8087d08b3097d09d009e90b410c4d30cb30cd31c1327d329b329d32e132ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq531 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq112 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h14)
    (cut0_10_z_8s r 3 h10)
    (cut0_4_z_10s r 3 h12)
    (cut0_3_z_us r 3 4 h16)
    (cut8_0_z_us r 0 3 h17)
    (cut8_10_z_up r 0 8 h20)
    (cut8_4_z_10p r 0 h19)
    (cut8_3_z_us r 0 4 h15)
    (cut10_0_z_up r 8 3)
    (cut10_8_z_up r 8 0)
    (cut10_4_z_up r 8 10)
    (cut10_3_z_up r 8 4)
    (cut4_0_10_us r 3 h11)
    (cut4_8_10_us r 0 h5)
    (cut4_10_z_8s r 10 h6)
    (cut4_3_10_us r 4 h7)
    (cut3_0_z_us r 4 3 h18)
    (cut3_8_z_us r 4 0 h13)
    (cut3_10_z_8s r 4 h9)
    (cut3_4_z_10s r 4 h8)

theorem seed25039 (r : Model) : Yes (asgn r) (seeds 25039) :=
  moveClause r 25039 (sparseMask 0x3d016d01ab052705d80703079108e3097d09d00b590c4d313532e132f732f932ff33c933cb33f5340b) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6961 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6929 r) rfl
  let h8 := neg h (eq6928 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6812 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq184 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_6_us r 0 h13)
    (cut0_10_6_8s r h5)
    (cut0_4_6_10s r h8)
    (cut0_6_z_us r 6 4 h16)
    (cut8_0_z_us r 0 6 h17)
    (cut8_10_z_up r 0 8 h20)
    (cut8_4_z_10p r 0 h19)
    (cut8_6_z_us r 0 4 h15)
    (cut10_0_z_up r 8 6)
    (cut10_8_z_up r 8 0)
    (cut10_4_z_up r 8 10)
    (cut10_6_z_up r 8 4)
    (cut4_0_10_6s r h7)
    (cut4_8_10_us r 0 h9)
    (cut4_10_z_8s r 10 h12)
    (cut4_6_10_us r 4 h11)
    (cut6_0_z_us r 4 6 h18)
    (cut6_8_z_us r 4 0 h14)
    (cut6_10_z_8s r 4 h6)
    (cut6_4_z_10s r 4 h10)

theorem seed25040 (r : Model) : Yes (asgn r) (seeds 25040) :=
  moveClause r 25040 (sparseMask 0x47018f01ab052705d807cb084b08ef097d09cc09d00b630c4d317332e132fb32fd32ff343334353457) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6999 r) rfl
  let h6 := neg h (eq6982 r) rfl
  let h7 := neg h (eq6981 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6812 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq999 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := neg h (eq201 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_7_us r 0 h12)
    (cut0_10_7_8s r h5)
    (cut0_4_7_10s r h7)
    (cut0_7_z_us r 7 4 h15)
    (cut8_0_z_us r 0 7 h16)
    (cut8_10_z_up r 0 8 h20)
    (cut8_4_z_10p r 0 h18)
    (cut8_7_z_us r 0 4 h14)
    (cut10_0_z_up r 8 7)
    (cut10_8_z_up r 8 0)
    (cut10_4_z_up r 8 10)
    (cut10_7_z_up r 8 4)
    (cut4_0_10_7s r h6)
    (cut4_8_10_us r 0 h8)
    (cut4_10_z_8s r 10 h11)
    (cut4_7_10_us r 4 h10)
    (cut7_0_z_us r 4 7 h17)
    (cut7_8_z_us r 4 0 h13)
    (cut7_10_z_8p r 4 h19)
    (cut7_4_z_10s r 4 h9)

theorem seed25041 (r : Model) : Yes (asgn r) (seeds 25041) :=
  moveClause r 25041 (sparseMask 0x5b01aa01c0052705d808f60913096e097d09d00b710c4d31b732e132ff3301348934933495) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7030 r) rfl
  let h6 := neg h (eq7029 r) rfl
  let h7 := neg h (eq7024 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6812 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq1163 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h11)
    (cut0_10_9_8s r h7)
    (cut0_4_9_10s r h6)
    (cut0_9_z_us r 9 4 h12)
    (cut8_0_z_9p r 0 h13)
    (cut8_10_z_up r 0 8 h18)
    (cut8_4_z_10p r 0 h15)
    (cut8_9_z_up r 0 4 h17)
    (cut10_0_z_up r 8 9)
    (cut10_8_z_up r 8 0)
    (cut10_4_z_up r 8 10)
    (cut10_9_z_up r 8 4)
    (cut4_0_10_9s r h5)
    (cut4_8_10_us r 0 h9)
    (cut4_10_z_8s r 10 h10)
    (cut4_9_10_us r 4 h8)
    (cut9_0_z_up r 4 9 h14)
    (cut9_8_z_up r 4 0 h16)
    (cut9_10_z_up r 4 8)
    (cut9_4_z_10p r 4)

theorem seed25042 (r : Model) : Yes (asgn r) (seeds 25042) :=
  moveClause r 25042 (sparseMask 0x1ab02f303d1062106be087d097d09d009d10c4d3071307730f93107310f31c1320d3211337333973571) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7140 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6708 r) rfl
  let h9 := neg h (eq6706 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq6503 r) rfl
  let h15 := neg h (eq6500 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h16)
    (cut0_10_z_8s r 2 h10)
    (cut0_5_z_10s r 2 h12)
    (cut0_2_z_5s r 2 h15)
    (cut8_0_z_us r 0 2 h18)
    (cut8_10_z_up r 0 8 h20)
    (cut8_5_z_10p r 0 h19)
    (cut8_2_z_us r 0 5 h17)
    (cut10_0_z_up r 8 2)
    (cut10_8_z_up r 8 0)
    (cut10_5_z_up r 8 10)
    (cut10_2_z_up r 8 5)
    (cut5_0_10_us r 2 h11)
    (cut5_8_10_us r 0 h6)
    (cut5_10_z_8s r 10 h7)
    (cut5_2_10_us r 5 h8)
    (cut2_0_5_us r 2 h14)
    (cut2_8_5_us r 0 h13)
    (cut2_10_5_8s r h5)
    (cut2_5_z_10s r 5 h9)

theorem seed25043 (r : Model) : Yes (asgn r) (seeds 25043) :=
  moveClause r 25043 (sparseMask 0x1ab040104d9062106be087d097d09d009e90c4d307330793107310f31c13237329f32a13373339735b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7174 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6668 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h16)
    (cut0_10_z_8s r 3 h11)
    (cut0_5_z_10s r 3 h13)
    (cut0_3_z_5s r 3 h15)
    (cut8_0_z_us r 0 3 h18)
    (cut8_10_z_up r 0 8 h20)
    (cut8_5_z_10p r 0 h19)
    (cut8_3_z_us r 0 5 h17)
    (cut10_0_z_up r 8 3)
    (cut10_8_z_up r 8 0)
    (cut10_5_z_up r 8 10)
    (cut10_3_z_up r 8 5)
    (cut5_0_10_us r 3 h12)
    (cut5_8_10_us r 0 h6)
    (cut5_10_z_8s r 10 h7)
    (cut5_3_10_us r 5 h8)
    (cut3_0_5_us r 3 h14)
    (cut3_8_5_us r 0 h10)
    (cut3_10_5_8s r h5)
    (cut3_5_z_10s r 5 h9)

theorem seed25044 (r : Model) : Yes (asgn r) (seeds 25044) :=
  moveClause r 25044 (sparseMask 0x3d016d01ab062106be06e7079108e3097d09d00c4d30e131353373338b338d339733d933db33f5340b) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6961 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6937 r) rfl
  let h8 := neg h (eq6936 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6885 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq184 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_6_us r 0 h13)
    (cut0_10_6_8s r h5)
    (cut0_5_6_10s r h8)
    (cut0_6_z_5s r 6 h14)
    (cut8_0_z_us r 0 6 h17)
    (cut8_10_z_up r 0 8 h20)
    (cut8_5_z_10p r 0 h19)
    (cut8_6_z_us r 0 5 h16)
    (cut10_0_z_up r 8 6)
    (cut10_8_z_up r 8 0)
    (cut10_5_z_up r 8 10)
    (cut10_6_z_up r 8 5)
    (cut5_0_10_6s r h7)
    (cut5_8_10_us r 0 h9)
    (cut5_10_z_8s r 10 h12)
    (cut5_6_10_us r 5 h11)
    (cut6_0_z_us r 5 6 h18)
    (cut6_8_z_us r 5 0 h15)
    (cut6_10_z_8s r 5 h6)
    (cut6_5_z_10s r 5 h10)

theorem seed25045 (r : Model) : Yes (asgn r) (seeds 25045) :=
  moveClause r 25045 (sparseMask 0x47018f01ab062106be07b1084b08ef097d09cc09d00c4d30eb31733373339133933397343f34413457) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6999 r) rfl
  let h6 := neg h (eq6988 r) rfl
  let h7 := neg h (eq6987 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6885 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := neg h (eq201 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_7_us r 0 h12)
    (cut0_10_7_8s r h5)
    (cut0_5_7_10s r h7)
    (cut0_7_z_5s r 7 h13)
    (cut8_0_z_us r 0 7 h16)
    (cut8_10_z_up r 0 8 h20)
    (cut8_5_z_10p r 0 h18)
    (cut8_7_z_us r 0 5 h15)
    (cut10_0_z_up r 8 7)
    (cut10_8_z_up r 8 0)
    (cut10_5_z_up r 8 10)
    (cut10_7_z_up r 8 5)
    (cut5_0_10_7s r h6)
    (cut5_8_10_us r 0 h8)
    (cut5_10_z_8s r 10 h11)
    (cut5_7_10_us r 5 h10)
    (cut7_0_z_us r 5 7 h17)
    (cut7_8_z_us r 5 0 h14)
    (cut7_10_z_8p r 5 h19)
    (cut7_5_z_10s r 5 h9)

theorem seed25046 (r : Model) : Yes (asgn r) (seeds 25046) :=
  moveClause r 25046 (sparseMask 0x5b01aa01c0062106be08f608fd096e097d09d00c4d30ff31b733733397339b348934973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq7024 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := pos h (eq214 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h11)
    (cut0_10_9_8s r h7)
    (cut0_5_9_10s r h6)
    (cut0_9_z_5s r 9 h12)
    (cut8_0_z_9p r 0 h13)
    (cut8_10_z_up r 0 8 h18)
    (cut8_5_z_10p r 0 h15)
    (cut8_9_z_up r 0 5 h17)
    (cut10_0_z_up r 8 9)
    (cut10_8_z_up r 8 0)
    (cut10_5_z_up r 8 10)
    (cut10_9_z_up r 8 5)
    (cut5_0_10_9s r h5)
    (cut5_8_10_us r 0 h9)
    (cut5_10_z_8s r 10 h10)
    (cut5_9_10_us r 5 h8)
    (cut9_0_z_up r 5 9 h14)
    (cut9_8_z_up r 5 0 h16)
    (cut9_10_z_up r 5 8)
    (cut9_5_z_10p r 5)

theorem seed25047 (r : Model) : Yes (asgn r) (seeds 25047) :=
  moveClause r 25047 (sparseMask 0x1ab02f903d106ff078e087d097d09d009d10c4d307d308331393147314f31c13215321933f5340d3671) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7268 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h16)
    (cut0_10_z_8s r 2 h10)
    (cut0_6_z_10s r 2 h12)
    (cut0_2_z_6s r 2 h15)
    (cut8_0_z_us r 0 2 h18)
    (cut8_10_z_up r 0 8 h20)
    (cut8_6_z_10p r 0 h19)
    (cut8_2_z_us r 0 6 h17)
    (cut10_0_z_up r 8 2)
    (cut10_8_z_up r 8 0)
    (cut10_6_z_up r 8 10)
    (cut10_2_z_up r 8 6)
    (cut6_0_10_us r 2 h11)
    (cut6_8_10_us r 0 h6)
    (cut6_10_z_8s r 10 h7)
    (cut6_2_10_us r 6 h8)
    (cut2_0_6_us r 2 h14)
    (cut2_8_6_us r 0 h13)
    (cut2_10_6_8s r h5)
    (cut2_6_z_10s r 6 h9)

theorem seed25048 (r : Model) : Yes (asgn r) (seeds 25048) :=
  moveClause r 25048 (sparseMask 0x1ab050f05db06ff078e087d097d09d009fd0c4d30bb30bd3147314f31c132bf32f732f933f5340d36e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7324 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6668 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6538 r) rfl
  let h15 := neg h (eq6537 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h16)
    (cut0_10_z_8s r 4 h11)
    (cut0_6_z_10s r 4 h13)
    (cut0_4_z_6s r 4 h15)
    (cut8_0_z_us r 0 4 h18)
    (cut8_10_z_up r 0 8 h20)
    (cut8_6_z_10p r 0 h19)
    (cut8_4_z_us r 0 6 h17)
    (cut10_0_z_up r 8 4)
    (cut10_8_z_up r 8 0)
    (cut10_6_z_up r 8 10)
    (cut10_4_z_up r 8 6)
    (cut6_0_10_us r 4 h12)
    (cut6_8_10_us r 0 h6)
    (cut6_10_z_8s r 10 h7)
    (cut6_4_10_us r 6 h8)
    (cut4_0_6_us r 4 h14)
    (cut4_8_6_us r 0 h10)
    (cut4_10_6_8s r h5)
    (cut4_6_z_10s r 6 h9)

theorem seed25049 (r : Model) : Yes (asgn r) (seeds 25049) :=
  moveClause r 25049 (sparseMask 0x1ab02ff03d107c70848087d08ec097d09cc09d009d10c4d3089308f31773185318d31c1321d32213769) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7392 r) rfl
  let h6 := neg h (eq6716 r) rfl
  let h7 := neg h (eq6714 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6638 r) rfl
  let h11 := neg h (eq6631 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h14)
    (cut0_10_z_8s r 2 h8)
    (cut0_7_z_10s r 2 h10)
    (cut0_2_z_7s r 2 h13)
    (cut8_0_z_us r 0 2 h16)
    (cut8_10_z_up r 0 8 h20)
    (cut8_7_z_10p r 0 h17)
    (cut8_2_z_us r 0 7 h15)
    (cut10_0_z_up r 8 2)
    (cut10_8_z_up r 8 0)
    (cut10_7_z_up r 8 10)
    (cut10_2_z_up r 8 7)
    (cut7_0_10_us r 2 h9)
    (cut7_8_10_up r 0 h18)
    (cut7_10_z_8p r 10 h19)
    (cut7_2_10_us r 7 h6)
    (cut2_0_7_us r 2 h12)
    (cut2_8_7_us r 0 h11)
    (cut2_10_7_8s r h5)
    (cut2_7_z_10s r 7 h7)

theorem seed25050 (r : Model) : Yes (asgn r) (seeds 25050) :=
  moveClause r 25050 (sparseMask 0x1ab040d04d907c70848087d08ec097d09cc09d009e90c4d308b30913185318d31c1326132a732a937a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7420 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h14)
    (cut0_10_z_8s r 3 h9)
    (cut0_7_z_10s r 3 h11)
    (cut0_3_z_7s r 3 h13)
    (cut8_0_z_us r 0 3 h16)
    (cut8_10_z_up r 0 8 h20)
    (cut8_7_z_10p r 0 h17)
    (cut8_3_z_us r 0 7 h15)
    (cut10_0_z_up r 8 3)
    (cut10_8_z_up r 8 0)
    (cut10_7_z_up r 8 10)
    (cut10_3_z_up r 8 7)
    (cut7_0_10_us r 3 h10)
    (cut7_8_10_up r 0 h18)
    (cut7_10_z_8p r 10 h19)
    (cut7_3_10_us r 7 h6)
    (cut3_0_7_us r 3 h12)
    (cut3_8_7_us r 0 h8)
    (cut3_10_7_8s r h5)
    (cut3_7_z_10s r 7 h7)

theorem seed25051 (r : Model) : Yes (asgn r) (seeds 25051) :=
  moveClause r 25051 (sparseMask 0x1ab051505db07c70848087d08ec097d09cc09d009fd0c4d30bf30c13185318d31c132cd32fb32fd37cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7442 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1088 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h14)
    (cut0_10_z_8s r 4 h9)
    (cut0_7_z_10s r 4 h11)
    (cut0_4_z_7s r 4 h13)
    (cut8_0_z_us r 0 4 h16)
    (cut8_10_z_up r 0 8 h20)
    (cut8_7_z_10p r 0 h17)
    (cut8_4_z_us r 0 7 h15)
    (cut10_0_z_up r 8 4)
    (cut10_8_z_up r 8 0)
    (cut10_7_z_up r 8 10)
    (cut10_4_z_up r 8 7)
    (cut7_0_10_us r 4 h10)
    (cut7_8_10_up r 0 h18)
    (cut7_10_z_8p r 10 h19)
    (cut7_4_10_us r 7 h6)
    (cut4_0_7_us r 4 h12)
    (cut4_8_7_us r 0 h8)
    (cut4_10_7_8s r h5)
    (cut4_7_z_10s r 7 h7)

theorem seed25052 (r : Model) : Yes (asgn r) (seeds 25052) :=
  moveClause r 25052 (sparseMask 0x3301ab060f06c107c7084808ec097d09cc09d00c4d30e930f130f5318d3357335d33913393339537ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq6902 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6874 r) rfl
  let h10 := neg h (eq6871 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_5_us r 0 h12)
    (cut0_10_5_8s r h6)
    (cut0_7_5_10s r h9)
    (cut0_5_z_7s r 5 h14)
    (cut8_0_z_us r 0 5 h16)
    (cut8_10_z_up r 0 8 h20)
    (cut8_7_z_10p r 0 h17)
    (cut8_5_z_us r 0 7 h15)
    (cut10_0_z_up r 8 5)
    (cut10_8_z_up r 8 0)
    (cut10_7_z_up r 8 10)
    (cut10_5_z_up r 8 7)
    (cut7_0_10_us r 5 h11)
    (cut7_8_10_up r 0 h18)
    (cut7_10_z_8p r 10 h19)
    (cut7_5_10_us r 7 h7)
    (cut5_0_7_us r 5 h13)
    (cut5_8_7_us r 0 h10)
    (cut5_10_7_8s r h5)
    (cut5_7_z_10s r 7 h8)

theorem seed25053 (r : Model) : Yes (asgn r) (seeds 25053) :=
  moveClause r 25053 (sparseMask 0x3d01ab06ed079107c7084808ec097d09c609cc09d00c4d312931313135318d33df33e534073409340b) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6961 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6942 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq215 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1143 r) rfl
  let h18 := pos h (eq1252 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_6_us r 0 h11)
    (cut0_10_6_8s r h5)
    (cut0_7_6_10s r h8)
    (cut0_6_z_7s r 6 h13)
    (cut8_0_z_us r 0 6 h15)
    (cut8_10_z_up r 0 8 h20)
    (cut8_7_z_10p r 0 h16)
    (cut8_6_z_us r 0 7 h14)
    (cut10_0_z_up r 8 6)
    (cut10_8_z_up r 8 0)
    (cut10_7_z_up r 8 10)
    (cut10_6_z_up r 8 7)
    (cut7_0_10_us r 6 h10)
    (cut7_8_10_up r 0 h17)
    (cut7_10_z_8p r 10 h19)
    (cut7_6_10_us r 7 h6)
    (cut6_0_7_us r 6 h12)
    (cut6_8_7_us r 0 h9)
    (cut6_10_7_8p r h18)
    (cut6_7_z_10s r 7 h7)

theorem seed25054 (r : Model) : Yes (asgn r) (seeds 25054) :=
  moveClause r 25054 (sparseMask 0x5b018601aa01c007c7084808ec08f609050966096e097d09cc09d00c4d317d31b73489349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq7024 r) rfl
  let h7 := neg h (eq6663 r) rfl
  let h8 := neg h (eq6634 r) rfl
  let h9 := pos h (eq196 r) rfl
  let h10 := pos h (eq214 r) rfl
  let h11 := pos h (eq225 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_8_9_us r 0 h7)
    (cut0_10_9_8s r h6)
    (cut0_7_9_10s r h5)
    (cut0_9_z_7s r 9 h8)
    (cut8_0_z_9p r 0 h10)
    (cut8_10_z_up r 0 8 h18)
    (cut8_7_z_10p r 0 h12)
    (cut8_9_z_up r 0 7 h16)
    (cut10_0_z_up r 8 9)
    (cut10_8_z_up r 8 0)
    (cut10_7_z_up r 8 10)
    (cut10_9_z_up r 8 7)
    (cut7_0_10_9p r h9)
    (cut7_8_10_up r 0 h13)
    (cut7_10_z_8p r 10 h17)
    (cut7_9_10_up r 7 h15)
    (cut9_0_z_up r 7 9 h11)
    (cut9_8_z_up r 7 0 h14)
    (cut9_10_z_up r 7 8)
    (cut9_7_z_10p r 7)

theorem seed25055 (r : Model) : Yes (asgn r) (seeds 25055) :=
  moveClause r 25055 (sparseMask 0x1ab01f702c2087d090f097d09d00a4f0c4d309f30a531c131ef31f332273815) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq253 r) rfl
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
  fiveTest r.q 0 8 10 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 1 0 h12)
    (cut0_10_z_8s r 1 h9)
    (cut0_9_z_10s r 1 h7)
    (cut0_1_z_9s r 1 h11)
    (cut8_0_z_us r 0 1 h13)
    (cut8_10_z_up r 0 8 h15)
    (cut8_9_z_10p r 0)
    (cut8_1_z_9p r 0 h14)
    (cut10_0_z_up r 8 1)
    (cut10_8_z_up r 8 0)
    (cut10_9_z_up r 8 10)
    (cut10_1_z_up r 8 9)
    (cut9_0_10_up r 1)
    (cut9_8_10_up r 0)
    (cut9_10_z_up r 10 8)
    (cut9_1_10_up r 9)
    (cut1_0_9_us r 1 h10)
    (cut1_8_9_us r 0 h8)
    (cut1_10_9_8s r h5)
    (cut1_9_z_10s r 9 h6)

theorem seed25056 (r : Model) : Yes (asgn r) (seeds 25056) :=
  moveClause r 25056 (sparseMask 0x1ab030b03d0087d090f097d09d009d10c4d30a130a731c131f131f332293841) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7500 r) rfl
  let h6 := neg h (eq6720 r) rfl
  let h7 := neg h (eq6693 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6527 r) rfl
  let h11 := neg h (eq6524 r) rfl
  let h12 := neg h (eq1088 r) rfl
  let h13 := neg h (eq215 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 2 0 h12)
    (cut0_10_z_8s r 2 h9)
    (cut0_9_z_10s r 2 h7)
    (cut0_2_z_9s r 2 h11)
    (cut8_0_z_us r 0 2 h13)
    (cut8_10_z_up r 0 8 h15)
    (cut8_9_z_10p r 0)
    (cut8_2_z_9p r 0 h14)
    (cut10_0_z_up r 8 2)
    (cut10_8_z_up r 8 0)
    (cut10_9_z_up r 8 10)
    (cut10_2_z_up r 8 9)
    (cut9_0_10_up r 2)
    (cut9_8_10_up r 0)
    (cut9_10_z_up r 10 8)
    (cut9_2_10_up r 9)
    (cut2_0_9_us r 2 h10)
    (cut2_8_9_us r 0 h8)
    (cut2_10_9_8s r h5)
    (cut2_9_z_10s r 9 h6)

theorem seed25057 (r : Model) : Yes (asgn r) (seeds 25057) :=
  moveClause r 25057 (sparseMask 0x1ab041904d8087d090f097d09d009e90c4d30a330a931c131f3329332ad3865) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6525 r) rfl
  let h12 := neg h (eq1088 r) rfl
  let h13 := neg h (eq215 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 3 0 h12)
    (cut0_10_z_8s r 3 h9)
    (cut0_9_z_10s r 3 h8)
    (cut0_3_z_9s r 3 h11)
    (cut8_0_z_us r 0 3 h13)
    (cut8_10_z_up r 0 8 h15)
    (cut8_9_z_10p r 0)
    (cut8_3_z_9p r 0 h14)
    (cut10_0_z_up r 8 3)
    (cut10_8_z_up r 8 0)
    (cut10_9_z_up r 8 10)
    (cut10_3_z_up r 8 9)
    (cut9_0_10_up r 3)
    (cut9_8_10_up r 0)
    (cut9_10_z_up r 10 8)
    (cut9_3_10_up r 9)
    (cut3_0_9_us r 3 h10)
    (cut3_8_9_us r 0 h7)
    (cut3_10_9_8s r h5)
    (cut3_9_z_10s r 9 h6)

theorem seed25058 (r : Model) : Yes (asgn r) (seeds 25058) :=
  moveClause r 25058 (sparseMask 0x1ab052105da087d090f097d09d009fd0c4d30c730c931c131f332ef33013881) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq1088 r) rfl
  let h13 := neg h (eq215 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_z_us r 4 0 h12)
    (cut0_10_z_8s r 4 h9)
    (cut0_9_z_10s r 4 h8)
    (cut0_4_z_9s r 4 h11)
    (cut8_0_z_us r 0 4 h13)
    (cut8_10_z_up r 0 8 h15)
    (cut8_9_z_10p r 0)
    (cut8_4_z_9p r 0 h14)
    (cut10_0_z_up r 8 4)
    (cut10_8_z_up r 8 0)
    (cut10_9_z_up r 8 10)
    (cut10_4_z_up r 8 9)
    (cut9_0_10_up r 4)
    (cut9_8_10_up r 0)
    (cut9_10_z_up r 10 8)
    (cut9_4_10_up r 9)
    (cut4_0_9_us r 4 h10)
    (cut4_8_9_us r 0 h7)
    (cut4_10_9_8s r h5)
    (cut4_9_z_10s r 9 h6)

theorem seed25059 (r : Model) : Yes (asgn r) (seeds 25059) :=
  moveClause r 25059 (sparseMask 0x3301ab061b06c0090f097d09d00c4d30f530fd3105338333853395339b3895) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6902 r) rfl
  let h8 := neg h (eq6894 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq215 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_5_us r 0 h12)
    (cut0_10_5_8s r h7)
    (cut0_9_5_10s r h8)
    (cut0_5_z_9s r 5 h11)
    (cut8_0_z_us r 0 5 h13)
    (cut8_10_z_up r 0 8 h15)
    (cut8_9_z_10p r 0)
    (cut8_5_z_9p r 0 h14)
    (cut10_0_z_up r 8 5)
    (cut10_8_z_up r 8 0)
    (cut10_9_z_up r 8 10)
    (cut10_5_z_up r 8 9)
    (cut9_0_10_up r 5)
    (cut9_8_10_up r 0)
    (cut9_10_z_up r 10 8)
    (cut9_5_10_up r 9)
    (cut5_0_9_us r 5 h10)
    (cut5_8_9_us r 0 h9)
    (cut5_10_9_8s r h5)
    (cut5_9_z_10s r 9 h6)

theorem seed25060 (r : Model) : Yes (asgn r) (seeds 25060) :=
  moveClause r 25060 (sparseMask 0x3d01ab06f90790090f097d09c209d00c4d3135313d314533ff3401340b3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6961 r) rfl
  let h7 := neg h (eq6956 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6606 r) rfl
  let h10 := neg h (eq6602 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq215 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1250 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_6_us r 0 h11)
    (cut0_10_6_8s r h6)
    (cut0_9_6_10s r h7)
    (cut0_6_z_9s r 6 h10)
    (cut8_0_z_us r 0 6 h12)
    (cut8_10_z_up r 0 8 h15)
    (cut8_9_z_10p r 0)
    (cut8_6_z_9p r 0 h13)
    (cut10_0_z_up r 8 6)
    (cut10_8_z_up r 8 0)
    (cut10_9_z_up r 8 10)
    (cut10_6_z_up r 8 9)
    (cut9_0_10_up r 6)
    (cut9_8_10_up r 0)
    (cut9_10_z_up r 10 8)
    (cut9_6_10_up r 9)
    (cut6_0_9_us r 6 h9)
    (cut6_8_9_us r 0 h8)
    (cut6_10_9_8p r h14)
    (cut6_9_z_10s r 9 h5)

theorem seed25061 (r : Model) : Yes (asgn r) (seeds 25061) :=
  moveClause r 25061 (sparseMask 0x4701ab07c1084a08ee090f0966097d09d00c4d3173317b318334553457) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1576 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6999 r) rfl
  let h6 := neg h (eq6998 r) rfl
  let h7 := neg h (eq6637 r) rfl
  let h8 := neg h (eq6633 r) rfl
  let h9 := neg h (eq6629 r) rfl
  let h10 := neg h (eq215 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTest r.q 0 8 10 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_8_7_us r 0 h9)
    (cut0_10_7_8s r h5)
    (cut0_9_7_10s r h6)
    (cut0_7_z_9s r 7 h8)
    (cut8_0_z_us r 0 7 h10)
    (cut8_10_z_up r 0 8 h14)
    (cut8_9_z_10p r 0)
    (cut8_7_z_9p r 0 h11)
    (cut10_0_z_up r 8 7)
    (cut10_8_z_up r 8 0)
    (cut10_9_z_up r 8 10)
    (cut10_7_z_up r 8 9)
    (cut9_0_10_up r 7)
    (cut9_8_10_up r 0)
    (cut9_10_z_up r 10 8)
    (cut9_7_10_up r 9)
    (cut7_0_9_us r 7 h7)
    (cut7_8_9_up r 0 h12)
    (cut7_10_9_8p r )
    (cut7_9_z_10p r 9 h13)

theorem seed25062 (r : Model) : Yes (asgn r) (seeds 25062) :=
  moveClause r 25062 (sparseMask 0x25005502d403e20921092f0985099d09e30ab30c8d30ad30b331f331f7327f328134db34dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7066 r) rfl
  let h6 := neg h (eq7065 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTestAlt r.q 0 9 1 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h10)
    (cut0_1_10_9s r h6)
    (cut0_2_10_us r 1 h12)
    (cut0_10_z_us r 10 2 h14)
    (cut9_0_z_10p r 0)
    (cut9_1_z_up r 0 9 h17)
    (cut9_2_z_up r 0 1 h18)
    (cut9_10_z_up r 0 2)
    (cut1_0_9_10s r h5)
    (cut1_9_z_us r 9 0 h16)
    (cut1_2_9_us r 1 h8)
    (cut1_10_9_us r 2 h9)
    (cut2_0_z_10s r 1 h11)
    (cut2_9_z_us r 1 0 h15)
    (cut2_1_z_9s r 1 h7)
    (cut2_10_z_us r 1 2 h13)
    (cut10_0_z_up r 2 10)
    (cut10_9_z_up r 2 0)
    (cut10_1_z_up r 2 9)
    (cut10_2_z_up r 2 1)

theorem seed25063 (r : Model) : Yes (asgn r) (seeds 25063) :=
  moveClause r 25063 (sparseMask 0x25005502d404ea0921093d098509a909f90b150c8d30af30b531c731cb31f331f734db34dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7066 r) rfl
  let h6 := neg h (eq7065 r) rfl
  let h7 := neg h (eq6695 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6534 r) rfl
  let h12 := neg h (eq6531 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 0 9 1 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_1_10_9s r h6)
    (cut0_3_10_us r 1 h12)
    (cut0_10_z_us r 10 3 h14)
    (cut9_0_z_10p r 0)
    (cut9_1_z_up r 0 9 h17)
    (cut9_3_z_up r 0 1 h18)
    (cut9_10_z_up r 0 3)
    (cut1_0_9_10s r h5)
    (cut1_9_z_us r 9 0 h16)
    (cut1_3_9_us r 1 h10)
    (cut1_10_9_us r 3 h7)
    (cut3_0_z_10s r 1 h11)
    (cut3_9_z_us r 1 0 h15)
    (cut3_1_z_9s r 1 h9)
    (cut3_10_z_us r 1 3 h13)
    (cut10_0_z_up r 3 10)
    (cut10_9_z_up r 3 0)
    (cut10_1_z_up r 3 9)
    (cut10_3_z_up r 3 1)

theorem seed25064 (r : Model) : Yes (asgn r) (seeds 25064) :=
  moveClause r 25064 (sparseMask 0x25005502d405ec0921094b098509b50a0d0b750c8d30cb30cd31cf31d331f331f734db34dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7066 r) rfl
  let h6 := neg h (eq7065 r) rfl
  let h7 := neg h (eq6695 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6546 r) rfl
  let h12 := neg h (eq6545 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 0 9 1 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_1_10_9s r h6)
    (cut0_4_10_us r 1 h12)
    (cut0_10_z_us r 10 4 h14)
    (cut9_0_z_10p r 0)
    (cut9_1_z_up r 0 9 h17)
    (cut9_4_z_up r 0 1 h18)
    (cut9_10_z_up r 0 4)
    (cut1_0_9_10s r h5)
    (cut1_9_z_us r 9 0 h16)
    (cut1_4_9_us r 1 h10)
    (cut1_10_9_us r 4 h7)
    (cut4_0_z_10s r 1 h11)
    (cut4_9_z_us r 1 0 h15)
    (cut4_1_z_9s r 1 h9)
    (cut4_10_z_us r 1 4 h13)
    (cut10_0_z_up r 4 10)
    (cut10_9_z_up r 4 0)
    (cut10_1_z_up r 4 9)
    (cut10_4_z_up r 4 1)

theorem seed25065 (r : Model) : Yes (asgn r) (seeds 25065) :=
  moveClause r 25065 (sparseMask 0x25005502d406d009210957097109bf0a1d0c8d31073109310f31d731db31f334db34dd352d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7106 r) rfl
  let h6 := neg h (eq7066 r) rfl
  let h7 := neg h (eq7065 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6681 r) rfl
  let h10 := neg h (eq6679 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 0 9 1 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_1_10_9s r h7)
    (cut0_5_10_us r 1 h13)
    (cut0_10_z_5s r 10 h12)
    (cut9_0_z_10p r 0)
    (cut9_1_z_up r 0 9 h17)
    (cut9_5_z_up r 0 1 h18)
    (cut9_10_z_up r 0 5)
    (cut1_0_9_10s r h6)
    (cut1_9_z_us r 9 0 h16)
    (cut1_5_9_us r 1 h10)
    (cut1_10_9_5s r h5)
    (cut5_0_z_10s r 1 h11)
    (cut5_9_z_us r 1 0 h15)
    (cut5_1_z_9s r 1 h9)
    (cut5_10_z_us r 1 5 h14)
    (cut10_0_z_up r 5 10)
    (cut10_9_z_up r 5 0)
    (cut10_1_z_up r 5 9)
    (cut10_5_z_up r 5 1)

theorem seed25066 (r : Model) : Yes (asgn r) (seeds 25066) :=
  moveClause r 25066 (sparseMask 0x25005502d4079e09210961097509c70a2b0c8d31473149314f31df31e331f334db34dd3637) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7239 r) rfl
  let h6 := neg h (eq7066 r) rfl
  let h7 := neg h (eq7065 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6685 r) rfl
  let h10 := neg h (eq6683 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 9 1 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_1_10_9s r h7)
    (cut0_6_10_us r 1 h13)
    (cut0_10_z_6s r 10 h12)
    (cut9_0_z_10p r 0)
    (cut9_1_z_up r 0 9 h17)
    (cut9_6_z_up r 0 1 h18)
    (cut9_10_z_up r 0 6)
    (cut1_0_9_10s r h6)
    (cut1_9_z_us r 9 0 h16)
    (cut1_6_9_us r 1 h10)
    (cut1_10_9_6s r h5)
    (cut6_0_z_10s r 1 h11)
    (cut6_9_z_us r 1 0 h15)
    (cut6_1_z_9s r 1 h9)
    (cut6_10_z_us r 1 6 h14)
    (cut10_0_z_up r 6 10)
    (cut10_9_z_up r 6 0)
    (cut10_1_z_up r 6 9)
    (cut10_6_z_up r 6 1)

theorem seed25067 (r : Model) : Yes (asgn r) (seeds 25067) :=
  moveClause r 25067 (sparseMask 0x6501f702d4085609210969097909cd0a370c8d31853187318d31e731eb31f334db34dd373d) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7370 r) rfl
  let h6 := neg h (eq7066 r) rfl
  let h7 := neg h (eq7065 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 1 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_1_10_9s r h7)
    (cut0_7_10_us r 1 h13)
    (cut0_10_z_7s r 10 h12)
    (cut9_0_z_10p r 0)
    (cut9_1_z_up r 0 9 h17)
    (cut9_7_z_up r 0 1 h18)
    (cut9_10_z_up r 0 7)
    (cut1_0_9_10s r h6)
    (cut1_9_z_us r 9 0 h16)
    (cut1_7_9_us r 1 h10)
    (cut1_10_9_7s r h5)
    (cut7_0_z_10s r 1 h11)
    (cut7_9_z_us r 1 0 h15)
    (cut7_1_z_9s r 1 h9)
    (cut7_10_z_us r 1 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_9_z_up r 7 0)
    (cut10_1_z_up r 7 9)
    (cut10_7_z_up r 7 1)

theorem seed25068 (r : Model) : Yes (asgn r) (seeds 25068) :=
  moveClause r 25068 (sparseMask 0x25005502d4085609210969097909cd0a370c8d31853187318d31e731eb31f334db34dd373d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7370 r) rfl
  let h6 := neg h (eq7066 r) rfl
  let h7 := neg h (eq7065 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 0 9 1 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_1_10_9s r h7)
    (cut0_7_10_us r 1 h13)
    (cut0_10_z_7s r 10 h12)
    (cut9_0_z_10p r 0)
    (cut9_1_z_up r 0 9 h17)
    (cut9_7_z_up r 0 1 h18)
    (cut9_10_z_up r 0 7)
    (cut1_0_9_10s r h6)
    (cut1_9_z_us r 9 0 h16)
    (cut1_7_9_us r 1 h10)
    (cut1_10_9_7s r h5)
    (cut7_0_z_10s r 1 h11)
    (cut7_9_z_us r 1 0 h15)
    (cut7_1_z_9s r 1 h9)
    (cut7_10_z_us r 1 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_9_z_up r 7 0)
    (cut10_1_z_up r 7 9)
    (cut10_7_z_up r 7 1)

theorem seed25069 (r : Model) : Yes (asgn r) (seeds 25069) :=
  moveClause r 25069 (sparseMask 0x25005501a602c202d408f60921096e097d09d00a410c8d31bf31c131ef31f334db34dd3815) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7478 r) rfl
  let h6 := neg h (eq7066 r) rfl
  let h7 := neg h (eq7065 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq1170 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq354 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 9 1 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_1_10_9s r h7)
    (cut0_8_10_us r 1 h11)
    (cut0_10_z_8s r 10 h10)
    (cut9_0_z_10p r 0)
    (cut9_1_z_up r 0 9 h15)
    (cut9_8_z_up r 0 1 h16)
    (cut9_10_z_up r 0 8)
    (cut1_0_9_10s r h6)
    (cut1_9_z_us r 9 0 h12)
    (cut1_8_9_us r 1 h9)
    (cut1_10_9_8s r h5)
    (cut8_0_z_10p r 1 h13)
    (cut8_9_z_up r 1 0 h17)
    (cut8_1_z_9p r 1 h14)
    (cut8_10_z_up r 1 8 h18)
    (cut10_0_z_up r 8 10)
    (cut10_9_z_up r 8 0)
    (cut10_1_z_up r 8 9)
    (cut10_8_z_up r 8 1)

theorem seed25081 (r : Model) : Yes (asgn r) (seeds 25081) :=
  moveClause r 25081 (sparseMask 0x4701c001f702aa02d407c70921096609cd0a4d0c8d317d31853187318d31f734cb34cd38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7058 r) rfl
  let h7 := neg h (eq7057 r) rfl
  let h8 := neg h (eq6695 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq342 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 0 9 1 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_7_us r 0 h12)
    (cut0_1_7_9s r h7)
    (cut0_10_7_us r 1 h10)
    (cut0_7_z_10s r 7 h11)
    (cut9_0_z_up r 0 7 h15)
    (cut9_1_z_up r 0 9 h17)
    (cut9_10_z_up r 0 1)
    (cut9_7_z_10p r 0)
    (cut1_0_9_7s r h6)
    (cut1_9_z_us r 9 0 h14)
    (cut1_10_9_us r 1 h8)
    (cut1_7_9_10s r h5)
    (cut10_0_z_up r 1 7)
    (cut10_9_z_up r 1 0)
    (cut10_1_z_up r 1 9)
    (cut10_7_z_up r 1 10)
    (cut7_0_10_us r 7 h9)
    (cut7_9_10_up r 0 h18)
    (cut7_1_10_9p r h16)
    (cut7_10_z_us r 10 1 h13)

theorem seed25083 (r : Model) : Yes (asgn r) (seeds 25083) :=
  moveClause r 25083 (sparseMask 0x5101a601c001f702d40879092109d00a4d0c8d31b931bf31c131f734d334d538b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7062 r) rfl
  let h7 := neg h (eq7061 r) rfl
  let h8 := neg h (eq6695 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6664 r) rfl
  let h12 := neg h (eq1170 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 9 1 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_8_us r 0 h11)
    (cut0_1_8_9s r h7)
    (cut0_10_8_us r 1 h9)
    (cut0_8_z_10s r 8 h10)
    (cut9_0_z_up r 0 8 h14)
    (cut9_1_z_up r 0 9 h15)
    (cut9_10_z_up r 0 1)
    (cut9_8_z_10p r 0)
    (cut1_0_9_8s r h6)
    (cut1_9_z_us r 9 0 h12)
    (cut1_10_9_us r 1 h8)
    (cut1_8_9_10s r h5)
    (cut10_0_z_up r 1 8)
    (cut10_9_z_up r 1 0)
    (cut10_1_z_up r 1 9)
    (cut10_8_z_up r 1 10)
    (cut8_0_10_up r 8 h13)
    (cut8_9_10_up r 0)
    (cut8_1_10_9p r )
    (cut8_10_z_up r 10 1 h16)

theorem seed25084 (r : Model) : Yes (asgn r) (seeds 25084) :=
  moveClause r 25084 (sparseMask 0x25009b02d403e20921092f098509910a4d0a5f0c8d30ab30b131f331f9327f3281348b348d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7026 r) rfl
  let h6 := neg h (eq7025 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTestAlt r.q 0 9 2 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h10)
    (cut0_2_10_9s r h6)
    (cut0_1_10_us r 2 h12)
    (cut0_10_z_us r 10 1 h14)
    (cut9_0_z_10p r 0)
    (cut9_2_z_up r 0 9 h18)
    (cut9_1_z_up r 0 2 h17)
    (cut9_10_z_up r 0 1)
    (cut2_0_9_10s r h5)
    (cut2_9_z_us r 9 0 h15)
    (cut2_1_9_us r 2 h7)
    (cut2_10_9_us r 1 h9)
    (cut1_0_z_10s r 2 h11)
    (cut1_9_z_us r 2 0 h16)
    (cut1_2_z_9s r 2 h8)
    (cut1_10_z_us r 2 1 h13)
    (cut10_0_z_up r 1 10)
    (cut10_9_z_up r 1 0)
    (cut10_2_z_up r 1 9)
    (cut10_1_z_up r 1 2)

theorem seed25085 (r : Model) : Yes (asgn r) (seeds 25085) :=
  moveClause r 25085 (sparseMask 0x47018f01c0030b03e206af06d007b1082d0856092f095709690a8b0c8d30e930eb30f1317d31d931dd31ed34173419357d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7146 r) rfl
  let h6 := neg h (eq6968 r) rfl
  let h7 := neg h (eq6967 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 2 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_7_us r 0 h11)
    (cut0_2_7_9s r h7)
    (cut0_5_7_us r 2 h14)
    (cut0_7_z_5s r 7 h13)
    (cut9_0_z_up r 0 7 h21)
    (cut9_2_z_up r 0 9 h22)
    (cut9_5_z_up r 0 2 h23)
    (cut9_7_z_up r 0 5 h24)
    (cut2_0_9_7s r h6)
    (cut2_9_z_us r 9 0 h17)
    (cut2_5_9_us r 2 h10)
    (cut2_7_9_5s r h5)
    (cut5_0_z_7s r 2 h12)
    (cut5_9_z_us r 2 0 h16)
    (cut5_2_z_9s r 2 h9)
    (cut5_7_z_us r 2 5 h18)
    (cut7_0_z_us r 5 7 h20)
    (cut7_9_z_us r 5 0 h15)
    (cut7_2_z_9s r 5 h8)
    (cut7_5_z_us r 5 2 h19)

theorem seed25086 (r : Model) : Yes (asgn r) (seeds 25086) :=
  moveClause r 25086 (sparseMask 0x25009b03e2079e092f0961097509c70a970c8d31473149314f31e131e531f3348b348d3683) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7277 r) rfl
  let h6 := neg h (eq7026 r) rfl
  let h7 := neg h (eq7025 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6684 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 9 2 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_2_10_9s r h7)
    (cut0_6_10_us r 2 h13)
    (cut0_10_z_6s r 10 h12)
    (cut9_0_z_10p r 0)
    (cut9_2_z_up r 0 9 h17)
    (cut9_6_z_up r 0 2 h18)
    (cut9_10_z_up r 0 6)
    (cut2_0_9_10s r h6)
    (cut2_9_z_us r 9 0 h16)
    (cut2_6_9_us r 2 h10)
    (cut2_10_9_6s r h5)
    (cut6_0_z_10s r 2 h11)
    (cut6_9_z_us r 2 0 h15)
    (cut6_2_z_9s r 2 h9)
    (cut6_10_z_us r 2 6 h14)
    (cut10_0_z_up r 6 10)
    (cut10_9_z_up r 6 0)
    (cut10_2_z_up r 6 9)
    (cut10_6_z_up r 6 2)

theorem seed25087 (r : Model) : Yes (asgn r) (seeds 25087) :=
  moveClause r 25087 (sparseMask 0x25009b03e20856092f0969097909cd0aa10c8d31853187318d31e931ed31f3348b348d377d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7402 r) rfl
  let h6 := neg h (eq7026 r) rfl
  let h7 := neg h (eq7025 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 0 9 2 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_2_10_9s r h7)
    (cut0_7_10_us r 2 h13)
    (cut0_10_z_7s r 10 h12)
    (cut9_0_z_10p r 0)
    (cut9_2_z_up r 0 9 h17)
    (cut9_7_z_up r 0 2 h18)
    (cut9_10_z_up r 0 7)
    (cut2_0_9_10s r h6)
    (cut2_9_z_us r 9 0 h16)
    (cut2_7_9_us r 2 h10)
    (cut2_10_9_7s r h5)
    (cut7_0_z_10s r 2 h11)
    (cut7_9_z_us r 2 0 h15)
    (cut7_2_z_9s r 2 h9)
    (cut7_10_z_us r 2 7 h14)
    (cut10_0_z_up r 7 10)
    (cut10_9_z_up r 7 0)
    (cut10_2_z_up r 7 9)
    (cut10_7_z_up r 7 2)

theorem seed25088 (r : Model) : Yes (asgn r) (seeds 25088) :=
  moveClause r 25088 (sparseMask 0x25009b01a603d003e208f6092f096e097d09d00aa90c8d31bf31c131f131f3348b348d3841) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7500 r) rfl
  let h6 := neg h (eq7026 r) rfl
  let h7 := neg h (eq7025 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 9 2 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_2_10_9s r h7)
    (cut0_8_10_us r 2 h11)
    (cut0_10_z_8s r 10 h10)
    (cut9_0_z_10p r 0)
    (cut9_2_z_up r 0 9 h15)
    (cut9_8_z_up r 0 2 h16)
    (cut9_10_z_up r 0 8)
    (cut2_0_9_10s r h6)
    (cut2_9_z_us r 9 0 h12)
    (cut2_8_9_us r 2 h9)
    (cut2_10_9_8s r h5)
    (cut8_0_z_10p r 2 h13)
    (cut8_9_z_up r 2 0 h17)
    (cut8_2_z_9p r 2 h14)
    (cut8_10_z_up r 2 8 h18)
    (cut10_0_z_up r 8 10)
    (cut10_9_z_up r 8 0)
    (cut10_2_z_up r 8 9)
    (cut10_8_z_up r 8 2)

theorem seed25097 (r : Model) : Yes (asgn r) (seeds 25097) :=
  moveClause r 25097 (sparseMask 0x3d01c0030b03e206ff092f09c70ab30c8d313f31473149314f31f933a533a7341138c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6911 r) rfl
  let h9 := neg h (eq6910 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6603 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 0 9 2 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_6_us r 0 h14)
    (cut0_2_6_9s r h9)
    (cut0_10_6_us r 2 h12)
    (cut0_6_z_10s r 6 h13)
    (cut9_0_z_up r 0 6 h17)
    (cut9_2_z_up r 0 9 h18)
    (cut9_10_z_up r 0 2)
    (cut9_6_z_10p r 0)
    (cut2_0_9_6s r h8)
    (cut2_9_z_us r 9 0 h16)
    (cut2_10_9_us r 2 h10)
    (cut2_6_9_10s r h6)
    (cut10_0_z_up r 2 6)
    (cut10_9_z_up r 2 0)
    (cut10_2_z_up r 2 9)
    (cut10_6_z_up r 2 10)
    (cut6_0_10_us r 6 h11)
    (cut6_9_10_us r 0 h7)
    (cut6_2_10_9s r h5)
    (cut6_10_z_us r 10 2 h15)

theorem seed25100 (r : Model) : Yes (asgn r) (seeds 25100) :=
  moveClause r 25100 (sparseMask 0x5101a601c0030b03e20879092f09d00ab30c8d31b931bf31c131f9345b345d38c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq7002 r) rfl
  let h7 := neg h (eq7001 r) rfl
  let h8 := neg h (eq6696 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6664 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 9 2 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_8_us r 0 h11)
    (cut0_2_8_9s r h7)
    (cut0_10_8_us r 2 h9)
    (cut0_8_z_10s r 8 h10)
    (cut9_0_z_up r 0 8 h14)
    (cut9_2_z_up r 0 9 h15)
    (cut9_10_z_up r 0 2)
    (cut9_8_z_10p r 0)
    (cut2_0_9_8s r h6)
    (cut2_9_z_us r 9 0 h12)
    (cut2_10_9_us r 2 h8)
    (cut2_8_9_10s r h5)
    (cut10_0_z_up r 2 8)
    (cut10_9_z_up r 2 0)
    (cut10_2_z_up r 2 9)
    (cut10_8_z_up r 2 10)
    (cut8_0_10_up r 8 h13)
    (cut8_9_10_up r 0)
    (cut8_2_10_9p r )
    (cut8_10_z_up r 10 2 h16)

theorem seed25101 (r : Model) : Yes (asgn r) (seeds 25101) :=
  moveClause r 25101 (sparseMask 0x2500d502d404ea0921093d098509910a4d0ac30c8d30ab30b131c731cb31f33295348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq108 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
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
  fiveTestAlt r.q 0 9 3 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h8)
    (cut0_3_10_9s r h6)
    (cut0_1_10_us r 3 h12)
    (cut0_10_z_us r 10 1 h14)
    (cut9_0_z_10p r 0)
    (cut9_3_z_up r 0 9 h18)
    (cut9_1_z_up r 0 3 h17)
    (cut9_10_z_up r 0 1)
    (cut3_0_9_10s r h5)
    (cut3_9_z_us r 9 0 h15)
    (cut3_1_9_us r 3 h9)
    (cut3_10_9_us r 1 h7)
    (cut1_0_z_10s r 3 h11)
    (cut1_9_z_us r 3 0 h16)
    (cut1_3_z_9s r 3 h10)
    (cut1_10_z_us r 3 1 h13)
    (cut10_0_z_up r 1 10)
    (cut10_9_z_up r 1 0)
    (cut10_3_z_up r 1 9)
    (cut10_1_z_up r 1 3)

theorem seed25102 (r : Model) : Yes (asgn r) (seeds 25102) :=
  moveClause r 25102 (sparseMask 0x69011701c00201026702d4041904ea052b054705ec09130921093d094b0a4f0adf0b250c8d30a330a931c731cb32833285) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6766 r) rfl
  let h6 := neg h (eq6765 r) rfl
  let h7 := neg h (eq6673 r) rfl
  let h8 := neg h (eq6671 r) rfl
  let h9 := neg h (eq6528 r) rfl
  let h10 := neg h (eq6525 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq309 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 9 3 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h14)
    (cut0_3_z_9s r 1 h10)
    (cut0_4_z_us r 1 3 h16)
    (cut0_1_z_us r 1 4 h18)
    (cut9_0_z_up r 0 1 h21)
    (cut9_3_z_up r 0 9 h23)
    (cut9_4_z_up r 0 3 h24)
    (cut9_1_z_up r 0 4 h22)
    (cut3_0_9_us r 1 h9)
    (cut3_9_z_us r 9 0 h12)
    (cut3_4_9_us r 3 h6)
    (cut3_1_9_us r 4 h7)
    (cut4_0_z_us r 3 1 h19)
    (cut4_9_z_us r 3 0 h11)
    (cut4_3_z_9s r 3 h5)
    (cut4_1_z_us r 3 4 h17)
    (cut1_0_z_us r 4 1 h20)
    (cut1_9_z_us r 4 0 h13)
    (cut1_3_z_9s r 4 h8)
    (cut1_4_z_us r 4 3 h15)

theorem seed25103 (r : Model) : Yes (asgn r) (seeds 25103) :=
  moveClause r 25103 (sparseMask 0xa3011701c00315037503e2041904ea052b056305ec0913092f093d094b09d10adf0b330c8d30a330a931c931cd32833285) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6766 r) rfl
  let h6 := neg h (eq6765 r) rfl
  let h7 := neg h (eq6674 r) rfl
  let h8 := neg h (eq6672 r) rfl
  let h9 := neg h (eq6528 r) rfl
  let h10 := neg h (eq6525 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq663 r) rfl
  let h17 := neg h (eq444 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq141 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 9 3 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h14)
    (cut0_3_z_9s r 2 h10)
    (cut0_4_z_us r 2 3 h16)
    (cut0_2_z_us r 2 4 h18)
    (cut9_0_z_up r 0 2 h21)
    (cut9_3_z_up r 0 9 h23)
    (cut9_4_z_up r 0 3 h24)
    (cut9_2_z_up r 0 4 h22)
    (cut3_0_9_us r 2 h9)
    (cut3_9_z_us r 9 0 h12)
    (cut3_4_9_us r 3 h6)
    (cut3_2_9_us r 4 h7)
    (cut4_0_z_us r 3 2 h19)
    (cut4_9_z_us r 3 0 h11)
    (cut4_3_z_9s r 3 h5)
    (cut4_2_z_us r 3 4 h17)
    (cut2_0_z_us r 4 2 h20)
    (cut2_9_z_us r 4 0 h13)
    (cut2_3_z_9s r 4 h8)
    (cut2_4_z_us r 4 3 h15)

theorem seed25104 (r : Model) : Yes (asgn r) (seeds 25104) :=
  moveClause r 25104 (sparseMask 0x47018f01c0041904ea05c705ec07cb081b0856093d094b09690adf0b630c8d30bf30c1317d32833285328f329134233425) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6974 r) rfl
  let h6 := neg h (eq6973 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6766 r) rfl
  let h10 := neg h (eq6765 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 3 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_7_us r 0 h11)
    (cut0_3_7_9s r h6)
    (cut0_4_7_us r 3 h13)
    (cut0_7_z_us r 7 4 h18)
    (cut9_0_z_up r 0 7 h21)
    (cut9_3_z_up r 0 9 h22)
    (cut9_4_z_up r 0 3 h23)
    (cut9_7_z_up r 0 4 h24)
    (cut3_0_9_7s r h5)
    (cut3_9_z_us r 9 0 h16)
    (cut3_4_9_us r 3 h10)
    (cut3_7_9_us r 4 h8)
    (cut4_0_z_7s r 3 h12)
    (cut4_9_z_us r 3 0 h15)
    (cut4_3_z_9s r 3 h9)
    (cut4_7_z_us r 3 4 h17)
    (cut7_0_z_us r 4 7 h20)
    (cut7_9_z_us r 4 0 h14)
    (cut7_3_z_9s r 4 h7)
    (cut7_4_z_us r 4 3 h19)

theorem seed25105 (r : Model) : Yes (asgn r) (seeds 25105) :=
  moveClause r 25105 (sparseMask 0x5101ab01c0041904d804ea05db05ec087d08c508f6093d094b096e0adf0b6b0c8d30c330c531b932833285329334633465) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7006 r) rfl
  let h6 := neg h (eq7005 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6542 r) rfl
  let h12 := neg h (eq6541 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 3 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_8_us r 0 h10)
    (cut0_3_8_9s r h6)
    (cut0_4_8_us r 3 h12)
    (cut0_8_z_us r 8 4 h16)
    (cut9_0_z_up r 0 8 h19)
    (cut9_3_z_up r 0 9 h21)
    (cut9_4_z_up r 0 3 h22)
    (cut9_8_z_up r 0 4 h23)
    (cut3_0_9_8s r h5)
    (cut3_9_z_us r 9 0 h14)
    (cut3_4_9_us r 3 h9)
    (cut3_8_9_us r 4 h7)
    (cut4_0_z_8s r 3 h11)
    (cut4_9_z_us r 3 0 h13)
    (cut4_3_z_9s r 3 h8)
    (cut4_8_z_us r 3 4 h15)
    (cut8_0_z_us r 4 8 h18)
    (cut8_9_z_up r 4 0 h24)
    (cut8_3_z_9p r 4 h20)
    (cut8_4_z_us r 4 3 h17)

theorem seed25106 (r : Model) : Yes (asgn r) (seeds 25106) :=
  moveClause r 25106 (sparseMask 0x65041904ea05ec093d094b098509b50adf0b750c8d30cb30cd31f3328332853295348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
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
  fiveTest r.q 0 9 3 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h10)
    (cut0_3_10_9s r h6)
    (cut0_4_10_us r 3 h12)
    (cut0_10_z_us r 10 4 h14)
    (cut9_0_z_10p r 0)
    (cut9_3_z_up r 0 9 h17)
    (cut9_4_z_up r 0 3 h18)
    (cut9_10_z_up r 0 4)
    (cut3_0_9_10s r h5)
    (cut3_9_z_us r 9 0 h16)
    (cut3_4_9_us r 3 h9)
    (cut3_10_9_us r 4 h7)
    (cut4_0_z_10s r 3 h11)
    (cut4_9_z_us r 3 0 h15)
    (cut4_3_z_9s r 3 h8)
    (cut4_10_z_us r 3 4 h13)
    (cut10_0_z_up r 4 10)
    (cut10_9_z_up r 4 0)
    (cut10_3_z_up r 4 9)
    (cut10_4_z_up r 4 3)

theorem seed25107 (r : Model) : Yes (asgn r) (seeds 25107) :=
  moveClause r 25107 (sparseMask 0x2500d504ea05ec093d094b098509b50adf0b750c8d30cb30cd31f3328332853295348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq108 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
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
  fiveTestAlt r.q 0 9 3 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h10)
    (cut0_3_10_9s r h6)
    (cut0_4_10_us r 3 h12)
    (cut0_10_z_us r 10 4 h14)
    (cut9_0_z_10p r 0)
    (cut9_3_z_up r 0 9 h17)
    (cut9_4_z_up r 0 3 h18)
    (cut9_10_z_up r 0 4)
    (cut3_0_9_10s r h5)
    (cut3_9_z_us r 9 0 h16)
    (cut3_4_9_us r 3 h9)
    (cut3_10_9_us r 4 h7)
    (cut4_0_z_10s r 3 h11)
    (cut4_9_z_us r 3 0 h15)
    (cut4_3_z_9s r 3 h8)
    (cut4_10_z_us r 3 4 h13)
    (cut10_0_z_up r 4 10)
    (cut10_9_z_up r 4 0)
    (cut10_3_z_up r 4 9)
    (cut10_4_z_up r 4 3)

theorem seed25108 (r : Model) : Yes (asgn r) (seeds 25108) :=
  moveClause r 25108 (sparseMask 0x14501c001df028102d4041904ea0625063d06d00913093d09570a4f0aed0c8d306f307530a330a9310132873289351f3521) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq7100 r) rfl
  let h6 := neg h (eq7099 r) rfl
  let h7 := neg h (eq6768 r) rfl
  let h8 := neg h (eq6767 r) rfl
  let h9 := neg h (eq6572 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6525 r) rfl
  let h12 := neg h (eq6502 r) rfl
  let h13 := neg h (eq6499 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 3 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 1 0 h16)
    (cut0_3_z_9s r 1 h11)
    (cut0_5_z_us r 1 3 h18)
    (cut0_1_z_5s r 1 h13)
    (cut9_0_z_up r 0 1 h21)
    (cut9_3_z_up r 0 9 h23)
    (cut9_5_z_up r 0 3 h24)
    (cut9_1_z_up r 0 5 h22)
    (cut3_0_9_us r 1 h10)
    (cut3_9_z_us r 9 0 h15)
    (cut3_5_9_us r 3 h8)
    (cut3_1_9_5s r h5)
    (cut5_0_z_us r 3 1 h20)
    (cut5_9_z_us r 3 0 h14)
    (cut5_3_z_9s r 3 h7)
    (cut5_1_z_us r 3 5 h19)
    (cut1_0_5_us r 1 h12)
    (cut1_9_5_us r 0 h9)
    (cut1_3_5_9s r h6)
    (cut1_5_z_us r 5 3 h17)

theorem seed25109 (r : Model) : Yes (asgn r) (seeds 25109) :=
  moveClause r 25109 (sparseMask 0x14501c002f3038f03e2041904ea0625065506d00913093d095709d10aed0c8d3071307730a330a931033287328935733575) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7142 r) rfl
  let h6 := neg h (eq7141 r) rfl
  let h7 := neg h (eq6768 r) rfl
  let h8 := neg h (eq6767 r) rfl
  let h9 := neg h (eq6573 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6525 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 3 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h16)
    (cut0_3_z_9s r 2 h11)
    (cut0_5_z_us r 2 3 h18)
    (cut0_2_z_5s r 2 h13)
    (cut9_0_z_up r 0 2 h21)
    (cut9_3_z_up r 0 9 h23)
    (cut9_5_z_up r 0 3 h24)
    (cut9_2_z_up r 0 5 h22)
    (cut3_0_9_us r 2 h10)
    (cut3_9_z_us r 9 0 h15)
    (cut3_5_9_us r 3 h8)
    (cut3_2_9_5s r h5)
    (cut5_0_z_us r 3 2 h20)
    (cut5_9_z_us r 3 0 h14)
    (cut5_3_z_9s r 3 h7)
    (cut5_2_z_us r 3 5 h19)
    (cut2_0_5_us r 2 h12)
    (cut2_9_5_us r 0 h9)
    (cut2_3_5_9s r h6)
    (cut2_5_z_us r 5 3 h17)

theorem seed25110 (r : Model) : Yes (asgn r) (seeds 25110) :=
  moveClause r 25110 (sparseMask 0x5101ab01c0041904d804ea06c106d0086508d508f6093d0957096e0aed0c8d30f330f530fb31b9328732893463346535bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7179 r) rfl
  let h6 := neg h (eq7006 r) rfl
  let h7 := neg h (eq7005 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6566 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 9 3 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_8_us r 0 h10)
    (cut0_3_8_9s r h7)
    (cut0_5_8_us r 3 h13)
    (cut0_8_z_5s r 8 h12)
    (cut9_0_z_up r 0 8 h19)
    (cut9_3_z_up r 0 9 h21)
    (cut9_5_z_up r 0 3 h22)
    (cut9_8_z_up r 0 5 h23)
    (cut3_0_9_8s r h6)
    (cut3_9_z_us r 9 0 h15)
    (cut3_5_9_us r 3 h9)
    (cut3_8_9_5s r h5)
    (cut5_0_z_8s r 3 h11)
    (cut5_9_z_us r 3 0 h14)
    (cut5_3_z_9s r 3 h8)
    (cut5_8_z_us r 3 5 h16)
    (cut8_0_z_us r 5 8 h18)
    (cut8_9_z_up r 5 0 h24)
    (cut8_3_z_9p r 5 h20)
    (cut8_5_z_us r 5 3 h17)

theorem seed25111 (r : Model) : Yes (asgn r) (seeds 25111) :=
  moveClause r 25111 (sparseMask 0x65041904ea06d0093d0957097109bf0aed0c8d31073109310f31f332873289348f349135c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7180 r) rfl
  let h6 := neg h (eq7028 r) rfl
  let h7 := neg h (eq7027 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 0 9 3 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h10)
    (cut0_3_10_9s r h7)
    (cut0_5_10_us r 3 h13)
    (cut0_10_z_5s r 10 h12)
    (cut9_0_z_10p r 0)
    (cut9_3_z_up r 0 9 h17)
    (cut9_5_z_up r 0 3 h18)
    (cut9_10_z_up r 0 5)
    (cut3_0_9_10s r h6)
    (cut3_9_z_us r 9 0 h16)
    (cut3_5_9_us r 3 h9)
    (cut3_10_9_5s r h5)
    (cut5_0_z_10s r 3 h11)
    (cut5_9_z_us r 3 0 h15)
    (cut5_3_z_9s r 3 h8)
    (cut5_10_z_us r 3 5 h14)
    (cut10_0_z_up r 5 10)
    (cut10_9_z_up r 5 0)
    (cut10_3_z_up r 5 9)
    (cut10_5_z_up r 5 3)

theorem seed25112 (r : Model) : Yes (asgn r) (seeds 25112) :=
  moveClause r 25112 (sparseMask 0x16d01c002f903a703e2041904ea0703072f079e0913093d096109d10af90c8d307d308330a330a93143328b328d36733675) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7270 r) rfl
  let h6 := neg h (eq7269 r) rfl
  let h7 := neg h (eq6770 r) rfl
  let h8 := neg h (eq6769 r) rfl
  let h9 := neg h (eq6605 r) rfl
  let h10 := neg h (eq6528 r) rfl
  let h11 := neg h (eq6525 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 3 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 2 0 h16)
    (cut0_3_z_9s r 2 h11)
    (cut0_6_z_us r 2 3 h18)
    (cut0_2_z_6s r 2 h13)
    (cut9_0_z_up r 0 2 h21)
    (cut9_3_z_up r 0 9 h23)
    (cut9_6_z_up r 0 3 h24)
    (cut9_2_z_up r 0 6 h22)
    (cut3_0_9_us r 2 h10)
    (cut3_9_z_us r 9 0 h15)
    (cut3_6_9_us r 3 h8)
    (cut3_2_9_6s r h5)
    (cut6_0_z_us r 3 2 h20)
    (cut6_9_z_us r 3 0 h14)
    (cut6_3_z_9s r 3 h7)
    (cut6_2_z_us r 3 6 h19)
    (cut2_0_6_us r 2 h12)
    (cut2_9_6_us r 0 h9)
    (cut2_3_6_9s r h6)
    (cut2_6_z_us r 6 3 h17)

theorem seed25113 (r : Model) : Yes (asgn r) (seeds 25113) :=
  moveClause r 25113 (sparseMask 0x16d01c0041904ea050f05b105ec0703075b079e0913093d096109fd0af90c8d30a330a930bb30bd328b328d32c136b336b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7302 r) rfl
  let h6 := neg h (eq7301 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 3 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 4 0 h16)
    (cut0_3_z_9s r 4 h13)
    (cut0_6_z_us r 4 3 h18)
    (cut0_4_z_6s r 4 h11)
    (cut9_0_z_up r 0 4 h21)
    (cut9_3_z_up r 0 9 h22)
    (cut9_6_z_up r 0 3 h24)
    (cut9_4_z_up r 0 6 h23)
    (cut3_0_9_us r 4 h12)
    (cut3_9_z_us r 9 0 h15)
    (cut3_6_9_us r 3 h9)
    (cut3_4_9_6s r h6)
    (cut6_0_z_us r 3 4 h20)
    (cut6_9_z_us r 3 0 h14)
    (cut6_3_z_9s r 3 h8)
    (cut6_4_z_us r 3 6 h19)
    (cut4_0_6_us r 4 h10)
    (cut4_9_6_us r 0 h7)
    (cut4_3_6_9s r h5)
    (cut4_6_z_us r 6 3 h17)

theorem seed25114 (r : Model) : Yes (asgn r) (seeds 25114) :=
  moveClause r 25114 (sparseMask 0x65041904ea079e093d0961097509c70af90c8d31473149314f31f3328b328d348f349136bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7307 r) rfl
  let h6 := neg h (eq7028 r) rfl
  let h7 := neg h (eq7027 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 9 3 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h10)
    (cut0_3_10_9s r h7)
    (cut0_6_10_us r 3 h13)
    (cut0_10_z_6s r 10 h12)
    (cut9_0_z_10p r 0)
    (cut9_3_z_up r 0 9 h17)
    (cut9_6_z_up r 0 3 h18)
    (cut9_10_z_up r 0 6)
    (cut3_0_9_10s r h6)
    (cut3_9_z_us r 9 0 h16)
    (cut3_6_9_us r 3 h9)
    (cut3_10_9_6s r h5)
    (cut6_0_z_10s r 3 h11)
    (cut6_9_z_us r 3 0 h15)
    (cut6_3_z_9s r 3 h8)
    (cut6_10_z_us r 3 6 h14)
    (cut10_0_z_up r 6 10)
    (cut10_9_z_up r 6 0)
    (cut10_3_z_up r 6 9)
    (cut10_6_z_up r 6 3)

theorem seed25115 (r : Model) : Yes (asgn r) (seeds 25115) :=
  moveClause r 25115 (sparseMask 0x18f01c0041904ea051505c705ec07cb081b08560913093d096909fd0b030c8d30a330a930bf30c1328f329132cf37a337a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7422 r) rfl
  let h6 := neg h (eq7421 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 9 3 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_9_z_us r 4 0 h16)
    (cut0_3_z_9s r 4 h13)
    (cut0_7_z_us r 4 3 h18)
    (cut0_4_z_7s r 4 h11)
    (cut9_0_z_up r 0 4 h21)
    (cut9_3_z_up r 0 9 h22)
    (cut9_7_z_up r 0 3 h24)
    (cut9_4_z_up r 0 7 h23)
    (cut3_0_9_us r 4 h12)
    (cut3_9_z_us r 9 0 h15)
    (cut3_7_9_us r 3 h9)
    (cut3_4_9_7s r h6)
    (cut7_0_z_us r 3 4 h20)
    (cut7_9_z_us r 3 0 h14)
    (cut7_3_z_9s r 3 h8)
    (cut7_4_z_us r 3 7 h19)
    (cut4_0_7_us r 4 h10)
    (cut4_9_7_us r 0 h7)
    (cut4_3_7_9s r h5)
    (cut4_7_z_us r 7 3 h17)

theorem seed25116 (r : Model) : Yes (asgn r) (seeds 25116) :=
  moveClause r 25116 (sparseMask 0x6501a6041904d804ea08f6093d096e097d09d00b0b0c8d31bf31c131f33293348f34913865) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1608 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq7028 r) rfl
  let h7 := neg h (eq7027 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6693 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 0 9 3 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_9_10_us r 0 h9)
    (cut0_3_10_9s r h7)
    (cut0_8_10_us r 3 h11)
    (cut0_10_z_8s r 10 h10)
    (cut9_0_z_10p r 0)
    (cut9_3_z_up r 0 9 h15)
    (cut9_8_z_up r 0 3 h16)
    (cut9_10_z_up r 0 8)
    (cut3_0_9_10s r h6)
    (cut3_9_z_us r 9 0 h12)
    (cut3_8_9_us r 3 h8)
    (cut3_10_9_8s r h5)
    (cut8_0_z_10p r 3 h13)
    (cut8_9_z_up r 3 0 h17)
    (cut8_3_z_9p r 3 h14)
    (cut8_10_z_up r 3 8 h18)
    (cut10_0_z_up r 8 10)
    (cut10_9_z_up r 8 0)
    (cut10_3_z_up r 8 9)
    (cut10_8_z_up r 8 3)

end ElevenFiveSAT
