import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed24320 (r : Model) : Yes (asgn r) (seeds 24320) :=
  moveClause r 24320 (sparseMask 0x16d018f040104af04c5060f06af0703078107b5083d09e90bc73073307930e930f1312b32333259325b3341335133533597) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7159 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6745 r) rfl
  let h10 := neg h (eq6744 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6504 r) rfl
  let h16 := neg h (eq6501 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 7 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h19)
    (cut0_7_z_6s r 3 h12)
    (cut0_5_z_7s r 3 h14)
    (cut0_3_z_5s r 3 h16)
    (cut6_0_z_us r 0 3 h24)
    (cut6_7_z_us r 0 6 h17)
    (cut6_5_z_7s r 0 h6)
    (cut6_3_z_us r 0 5 h22)
    (cut7_0_z_us r 6 3 h23)
    (cut7_6_z_us r 6 0 h18)
    (cut7_5_z_us r 6 7 h20)
    (cut7_3_z_us r 6 5 h21)
    (cut5_0_7_us r 3 h13)
    (cut5_6_7_us r 0 h7)
    (cut5_7_z_6s r 7 h8)
    (cut5_3_7_us r 5 h9)
    (cut3_0_5_us r 3 h15)
    (cut3_6_5_us r 0 h11)
    (cut3_7_5_6s r h5)
    (cut3_5_z_7s r 5 h10)

theorem seed24321 (r : Model) : Yes (asgn r) (seeds 24321) :=
  moveClause r 24321 (sparseMask 0x16d018f050905b105c7060f06af0703078107b5083d09fd0bc730b730b930e930f1312b32af32c532c733413351335335cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq7187 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6799 r) rfl
  let h10 := neg h (eq6798 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq6564 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6536 r) rfl
  let h16 := neg h (eq6535 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 7 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h19)
    (cut0_7_z_6s r 4 h12)
    (cut0_5_z_7s r 4 h14)
    (cut0_4_z_5s r 4 h16)
    (cut6_0_z_us r 0 4 h24)
    (cut6_7_z_us r 0 6 h17)
    (cut6_5_z_7s r 0 h6)
    (cut6_4_z_us r 0 5 h22)
    (cut7_0_z_us r 6 4 h23)
    (cut7_6_z_us r 6 0 h18)
    (cut7_5_z_us r 6 7 h20)
    (cut7_4_z_us r 6 5 h21)
    (cut5_0_7_us r 4 h13)
    (cut5_6_7_us r 0 h7)
    (cut5_7_z_6s r 7 h8)
    (cut5_4_7_us r 5 h9)
    (cut4_0_5_us r 4 h15)
    (cut4_6_5_us r 0 h11)
    (cut4_7_5_6s r h5)
    (cut4_5_z_7s r 5 h10)

theorem seed24322 (r : Model) : Yes (asgn r) (seeds 24322) :=
  moveClause r 24322 (sparseMask 0x5101ab060f06af06c10781079107b5083d084b086508e308ef0bc730f53133313b3179334133513353335733dd34373439) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6984 r) rfl
  let h6 := neg h (eq6983 r) rfl
  let h7 := neg h (eq6938 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6860 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq6566 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq857 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 6 7 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_8_us r 0 h14)
    (cut0_7_8_6s r h7)
    (cut0_5_8_7s r h6)
    (cut0_8_z_5s r 8 h15)
    (cut6_0_z_8s r 0 h13)
    (cut6_7_z_us r 0 6 h19)
    (cut6_5_z_7s r 0 h9)
    (cut6_8_z_us r 0 5 h17)
    (cut7_0_z_8s r 6 h12)
    (cut7_6_z_us r 6 0 h21)
    (cut7_5_z_us r 6 7 h23)
    (cut7_8_z_us r 6 5 h16)
    (cut5_0_7_8s r h5)
    (cut5_6_7_us r 0 h10)
    (cut5_7_z_6s r 7 h11)
    (cut5_8_7_us r 5 h8)
    (cut8_0_z_us r 5 8 h24)
    (cut8_6_z_us r 5 0 h20)
    (cut8_7_z_us r 5 6 h18)
    (cut8_5_z_us r 5 7 h22)

theorem seed24323 (r : Model) : Yes (asgn r) (seeds 24323) :=
  moveClause r 24323 (sparseMask 0x5b01c0060f06af06d00781079e07b5083d085608fd096109690bc730ff313d31453183334133513353335b33e1343b343d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6986 r) rfl
  let h6 := neg h (eq6985 r) rfl
  let h7 := neg h (eq6940 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6860 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6606 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq6571 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 6 7 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h14)
    (cut0_7_9_6s r h7)
    (cut0_5_9_7s r h6)
    (cut0_9_z_5s r 9 h15)
    (cut6_0_z_9s r 0 h13)
    (cut6_7_z_us r 0 6 h18)
    (cut6_5_z_7s r 0 h9)
    (cut6_9_z_us r 0 5 h17)
    (cut7_0_z_9s r 6 h12)
    (cut7_6_z_us r 6 0 h19)
    (cut7_5_z_us r 6 7 h20)
    (cut7_9_z_us r 6 5 h16)
    (cut5_0_7_9s r h5)
    (cut5_6_7_us r 0 h10)
    (cut5_7_z_6s r 7 h11)
    (cut5_9_7_us r 5 h8)
    (cut9_0_z_up r 5 9 h21)
    (cut9_6_z_up r 5 0 h23)
    (cut9_7_z_up r 5 6 h24)
    (cut9_5_z_up r 5 7 h22)

theorem seed24324 (r : Model) : Yes (asgn r) (seeds 24324) :=
  moveClause r 24324 (sparseMask 0x65060f06af078107b5083d097109c709cd0bc731093147314f318d334133513353335f33e5343f3441) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6988 r) rfl
  let h6 := neg h (eq6987 r) rfl
  let h7 := neg h (eq6942 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6860 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6611 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq6576 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTest r.q 0 6 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h14)
    (cut0_7_10_6s r h7)
    (cut0_5_10_7s r h6)
    (cut0_10_z_5s r 10 h15)
    (cut6_0_z_10s r 0 h13)
    (cut6_7_z_us r 0 6 h18)
    (cut6_5_z_7s r 0 h9)
    (cut6_10_z_us r 0 5 h17)
    (cut7_0_z_10s r 6 h12)
    (cut7_6_z_us r 6 0 h19)
    (cut7_5_z_us r 6 7 h20)
    (cut7_10_z_us r 6 5 h16)
    (cut5_0_7_10s r h5)
    (cut5_6_7_us r 0 h10)
    (cut5_7_z_6s r 7 h11)
    (cut5_10_7_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_6_z_up r 5 0)
    (cut10_7_z_up r 5 6)
    (cut10_5_z_up r 5 7)

theorem seed24325 (r : Model) : Yes (asgn r) (seeds 24325) :=
  moveClause r 24325 (sparseMask 0x16d018f01ab030503d107030781079107b5083d084b086d08ef09d10bc73095309b312b3173317731a931ad31b533df366d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7266 r) rfl
  let h6 := neg h (eq6939 r) rfl
  let h7 := neg h (eq6662 r) rfl
  let h8 := neg h (eq6658 r) rfl
  let h9 := neg h (eq6656 r) rfl
  let h10 := neg h (eq6631 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq6521 r) rfl
  let h14 := neg h (eq6518 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq899 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 7 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h20)
    (cut0_7_z_6s r 2 h12)
    (cut0_8_z_7s r 2 h11)
    (cut0_2_z_8s r 2 h14)
    (cut6_0_z_us r 0 2 h24)
    (cut6_7_z_us r 0 6 h17)
    (cut6_8_z_7s r 0 h6)
    (cut6_2_z_8s r 0 h8)
    (cut7_0_z_us r 6 2 h23)
    (cut7_6_z_us r 6 0 h19)
    (cut7_8_z_us r 6 7 h15)
    (cut7_2_z_8s r 6 h7)
    (cut8_0_z_us r 7 2 h22)
    (cut8_6_z_us r 7 0 h18)
    (cut8_7_z_us r 7 6 h16)
    (cut8_2_z_us r 7 8 h21)
    (cut2_0_8_us r 2 h13)
    (cut2_6_8_us r 0 h9)
    (cut2_7_8_6s r h5)
    (cut2_8_z_7s r 8 h10)

theorem seed24326 (r : Model) : Yes (asgn r) (seeds 24326) :=
  moveClause r 24326 (sparseMask 0x16d018f01ab051b05db07030781079107b5083d084b086d08ef09fd0bc730c330c5312b317332cd32d732d932dd33df36dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7322 r) rfl
  let h6 := neg h (eq6939 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6802 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq6542 r) rfl
  let h14 := neg h (eq6541 r) rfl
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
  fiveTest r.q 0 6 7 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h20)
    (cut0_7_z_6s r 4 h12)
    (cut0_8_z_7s r 4 h11)
    (cut0_4_z_8s r 4 h14)
    (cut6_0_z_us r 0 4 h24)
    (cut6_7_z_us r 0 6 h17)
    (cut6_8_z_7s r 0 h6)
    (cut6_4_z_8s r 0 h8)
    (cut7_0_z_us r 6 4 h23)
    (cut7_6_z_us r 6 0 h19)
    (cut7_8_z_us r 6 7 h15)
    (cut7_4_z_8s r 6 h7)
    (cut8_0_z_us r 7 4 h22)
    (cut8_6_z_us r 7 0 h18)
    (cut8_7_z_us r 7 6 h16)
    (cut8_4_z_us r 7 8 h21)
    (cut4_0_8_us r 4 h13)
    (cut4_6_8_us r 0 h9)
    (cut4_7_8_6s r h5)
    (cut4_8_z_7s r 8 h10)

theorem seed24327 (r : Model) : Yes (asgn r) (seeds 24327) :=
  moveClause r 24327 (sparseMask 0x33016d018f01ab061506c10781079107b5083d084b086d08ef0bc730e130f330fb334f3357336333653367336b33df36fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq6939 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6879 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6867 r) rfl
  let h13 := neg h (eq6569 r) rfl
  let h14 := neg h (eq6565 r) rfl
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
  fiveTest r.q 0 6 7 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_5_us r 0 h15)
    (cut0_7_5_6s r h12)
    (cut0_8_5_7s r h8)
    (cut0_5_z_8s r 5 h14)
    (cut6_0_z_us r 0 5 h24)
    (cut6_7_z_us r 0 6 h18)
    (cut6_8_z_7s r 0 h6)
    (cut6_5_z_8s r 0 h9)
    (cut7_0_z_us r 6 5 h23)
    (cut7_6_z_us r 6 0 h20)
    (cut7_8_z_us r 6 7 h16)
    (cut7_5_z_8s r 6 h7)
    (cut8_0_z_us r 7 5 h22)
    (cut8_6_z_us r 7 0 h19)
    (cut8_7_z_us r 7 6 h17)
    (cut8_5_z_us r 7 8 h21)
    (cut5_0_8_us r 5 h13)
    (cut5_6_8_us r 0 h10)
    (cut5_7_8_6s r h5)
    (cut5_8_z_7s r 8 h11)

theorem seed24328 (r : Model) : Yes (asgn r) (seeds 24328) :=
  moveClause r 24328 (sparseMask 0x6501a60781079107b5083d084b086d08ef097d09cc09d00bc73147314f318d31c133df33e533f53451) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6996 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6942 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6668 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h12)
    (cut0_7_10_6s r h7)
    (cut0_8_10_7s r h5)
    (cut0_10_z_8s r 10 h9)
    (cut6_0_z_10s r 0 h11)
    (cut6_7_z_us r 0 6 h15)
    (cut6_8_z_7s r 0 h8)
    (cut6_10_z_8s r 0 h6)
    (cut7_0_z_10s r 6 h10)
    (cut7_6_z_us r 6 0 h17)
    (cut7_8_z_us r 6 7 h13)
    (cut7_10_z_8p r 6 h19)
    (cut8_0_z_10p r 7 h18)
    (cut8_6_z_us r 7 0 h16)
    (cut8_7_z_us r 7 6 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_6_z_up r 8 0)
    (cut10_7_z_up r 8 6)
    (cut10_8_z_up r 8 7)

theorem seed24329 (r : Model) : Yes (asgn r) (seeds 24329) :=
  moveClause r 24329 (sparseMask 0x16d018f01c0030b03e207030781079e07b5083d08560905096909d10bc730a130a7312b317d318131e131e531ed33e3367f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7275 r) rfl
  let h6 := neg h (eq6941 r) rfl
  let h7 := neg h (eq6690 r) rfl
  let h8 := neg h (eq6686 r) rfl
  let h9 := neg h (eq6684 r) rfl
  let h10 := neg h (eq6636 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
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
  fiveTest r.q 0 6 7 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h18)
    (cut0_7_z_6s r 2 h12)
    (cut0_9_z_7s r 2 h11)
    (cut0_2_z_9s r 2 h14)
    (cut6_0_z_us r 0 2 h20)
    (cut6_7_z_us r 0 6 h16)
    (cut6_9_z_7s r 0 h6)
    (cut6_2_z_9s r 0 h8)
    (cut7_0_z_us r 6 2 h19)
    (cut7_6_z_us r 6 0 h17)
    (cut7_9_z_us r 6 7 h15)
    (cut7_2_z_9s r 6 h7)
    (cut9_0_z_up r 7 2 h21)
    (cut9_6_z_up r 7 0 h23)
    (cut9_7_z_up r 7 6 h24)
    (cut9_2_z_up r 7 9 h22)
    (cut2_0_9_us r 2 h13)
    (cut2_6_9_us r 0 h9)
    (cut2_7_9_6s r h5)
    (cut2_9_z_7s r 9 h10)

theorem seed24330 (r : Model) : Yes (asgn r) (seeds 24330) :=
  moveClause r 24330 (sparseMask 0x16d018f01c0052105ec07030781079e07b5083d08560905096909fd0bc730c730c9312b317d32cf32e732e932ed33e336e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7327 r) rfl
  let h6 := neg h (eq6941 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6803 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq6544 r) rfl
  let h14 := neg h (eq6543 r) rfl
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
  fiveTest r.q 0 6 7 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h18)
    (cut0_7_z_6s r 4 h12)
    (cut0_9_z_7s r 4 h11)
    (cut0_4_z_9s r 4 h14)
    (cut6_0_z_us r 0 4 h20)
    (cut6_7_z_us r 0 6 h16)
    (cut6_9_z_7s r 0 h6)
    (cut6_4_z_9s r 0 h8)
    (cut7_0_z_us r 6 4 h19)
    (cut7_6_z_us r 6 0 h17)
    (cut7_9_z_us r 6 7 h15)
    (cut7_4_z_9s r 6 h7)
    (cut9_0_z_up r 7 4 h21)
    (cut9_6_z_up r 7 0 h23)
    (cut9_7_z_up r 7 6 h24)
    (cut9_4_z_up r 7 9 h22)
    (cut4_0_9_us r 4 h13)
    (cut4_6_9_us r 0 h9)
    (cut4_7_9_6s r h5)
    (cut4_9_z_7s r 9 h10)

theorem seed24331 (r : Model) : Yes (asgn r) (seeds 24331) :=
  moveClause r 24331 (sparseMask 0x33016d018f01c0061b06d00781079e07b5083d0856090509690bc730e130fd3105334f335b33773379337b337f33e33703) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7341 r) rfl
  let h6 := neg h (eq6941 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6889 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6867 r) rfl
  let h13 := neg h (eq6574 r) rfl
  let h14 := neg h (eq6570 r) rfl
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
  fiveTest r.q 0 6 7 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_5_us r 0 h15)
    (cut0_7_5_6s r h12)
    (cut0_9_5_7s r h8)
    (cut0_5_z_9s r 5 h14)
    (cut6_0_z_us r 0 5 h20)
    (cut6_7_z_us r 0 6 h17)
    (cut6_9_z_7s r 0 h6)
    (cut6_5_z_9s r 0 h9)
    (cut7_0_z_us r 6 5 h19)
    (cut7_6_z_us r 6 0 h18)
    (cut7_9_z_us r 6 7 h16)
    (cut7_5_z_9s r 6 h7)
    (cut9_0_z_up r 7 5 h21)
    (cut9_6_z_up r 7 0 h23)
    (cut9_7_z_up r 7 6 h24)
    (cut9_5_z_up r 7 9 h22)
    (cut5_0_9_us r 5 h13)
    (cut5_6_9_us r 0 h10)
    (cut5_7_9_6s r h5)
    (cut5_9_z_7s r 9 h11)

theorem seed24332 (r : Model) : Yes (asgn r) (seeds 24332) :=
  moveClause r 24332 (sparseMask 0x5101aa01c007810790079e07b5083d084a0856087308ee08f609050969096e0bc73133313b317931b733dd33e333ff3453) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6997 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6938 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_8_us r 0 h12)
    (cut0_7_8_6s r h8)
    (cut0_9_8_7s r h5)
    (cut0_8_z_9s r 8 h9)
    (cut6_0_z_8s r 0 h11)
    (cut6_7_z_us r 0 6 h14)
    (cut6_9_z_7s r 0 h7)
    (cut6_8_z_9s r 0 h6)
    (cut7_0_z_8s r 6 h10)
    (cut7_6_z_us r 6 0 h15)
    (cut7_9_z_us r 6 7 h13)
    (cut7_8_z_9p r 6 h22)
    (cut9_0_z_up r 7 8 h17)
    (cut9_6_z_up r 7 0 h19)
    (cut9_7_z_up r 7 6 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut8_0_9_up r 8 h16)
    (cut8_6_9_up r 0 h18)
    (cut8_7_9_up r 6 h20)
    (cut8_9_z_up r 9 7 h24)

theorem seed24333 (r : Model) : Yes (asgn r) (seeds 24333) :=
  moveClause r 24333 (sparseMask 0x650781079e07b5083d085609050969098109ca0bc73147314f318d31f533e333e534033455) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6998 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6942 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 0 6 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h12)
    (cut0_7_10_6s r h7)
    (cut0_9_10_7s r h5)
    (cut0_10_z_9s r 10 h9)
    (cut6_0_z_10s r 0 h11)
    (cut6_7_z_us r 0 6 h14)
    (cut6_9_z_7s r 0 h8)
    (cut6_10_z_9s r 0 h6)
    (cut7_0_z_10s r 6 h10)
    (cut7_6_z_us r 6 0 h15)
    (cut7_9_z_us r 6 7 h13)
    (cut7_10_z_9p r 6 h18)
    (cut9_0_z_10p r 7)
    (cut9_6_z_up r 7 0 h16)
    (cut9_7_z_up r 7 6 h17)
    (cut9_10_z_up r 7 9)
    (cut10_0_z_up r 9 10)
    (cut10_6_z_up r 9 0)
    (cut10_7_z_up r 9 6)
    (cut10_9_z_up r 9 7)

theorem seed24334 (r : Model) : Yes (asgn r) (seeds 24334) :=
  moveClause r 24334 (sparseMask 0x16d018f01fd0703078107b5083d097909cd0a4f0bc730ab30b1312b3187318932133217321f33e73649) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq256 r) rfl
  let h5 := neg h (eq7248 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6711 r) rfl
  let h9 := neg h (eq6709 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq6532 r) rfl
  let h14 := neg h (eq6529 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 7 10 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h18)
    (cut0_7_z_6s r 1 h12)
    (cut0_10_z_7s r 1 h11)
    (cut0_1_z_10s r 1 h14)
    (cut6_0_z_us r 0 1 h20)
    (cut6_7_z_us r 0 6 h16)
    (cut6_10_z_7s r 0 h6)
    (cut6_1_z_10s r 0 h8)
    (cut7_0_z_us r 6 1 h19)
    (cut7_6_z_us r 6 0 h17)
    (cut7_10_z_us r 6 7 h15)
    (cut7_1_z_10s r 6 h7)
    (cut10_0_z_up r 7 1)
    (cut10_6_z_up r 7 0)
    (cut10_7_z_up r 7 6)
    (cut10_1_z_up r 7 10)
    (cut1_0_10_us r 1 h13)
    (cut1_6_10_us r 0 h9)
    (cut1_7_10_6s r h5)
    (cut1_10_z_7s r 10 h10)

theorem seed24335 (r : Model) : Yes (asgn r) (seeds 24335) :=
  moveClause r 24335 (sparseMask 0x16d018f03110703078107b5083d097909cd09d10bc730ad30b3312b3187318b32153219322133e73691) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7284 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := neg h (eq6716 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6641 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq6533 r) rfl
  let h14 := neg h (eq6530 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 7 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h18)
    (cut0_7_z_6s r 2 h12)
    (cut0_10_z_7s r 2 h11)
    (cut0_2_z_10s r 2 h14)
    (cut6_0_z_us r 0 2 h20)
    (cut6_7_z_us r 0 6 h16)
    (cut6_10_z_7s r 0 h6)
    (cut6_2_z_10s r 0 h8)
    (cut7_0_z_us r 6 2 h19)
    (cut7_6_z_us r 6 0 h17)
    (cut7_10_z_us r 6 7 h15)
    (cut7_2_z_10s r 6 h7)
    (cut10_0_z_up r 7 2)
    (cut10_6_z_up r 7 0)
    (cut10_7_z_up r 7 6)
    (cut10_2_z_up r 7 10)
    (cut2_0_10_us r 2 h13)
    (cut2_6_10_us r 0 h9)
    (cut2_7_10_6s r h5)
    (cut2_10_z_7s r 10 h10)

theorem seed24336 (r : Model) : Yes (asgn r) (seeds 24336) :=
  moveClause r 24336 (sparseMask 0x16d018f05270703078107b5083d097909cd09fd0bc730cb30cd312b318732d132f732f932fd33e736f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq6546 r) rfl
  let h14 := neg h (eq6545 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq201 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 7 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h18)
    (cut0_7_z_6s r 4 h12)
    (cut0_10_z_7s r 4 h11)
    (cut0_4_z_10s r 4 h14)
    (cut6_0_z_us r 0 4 h20)
    (cut6_7_z_us r 0 6 h16)
    (cut6_10_z_7s r 0 h6)
    (cut6_4_z_10s r 0 h8)
    (cut7_0_z_us r 6 4 h19)
    (cut7_6_z_us r 6 0 h17)
    (cut7_10_z_us r 6 7 h15)
    (cut7_4_z_10s r 6 h7)
    (cut10_0_z_up r 7 4)
    (cut10_6_z_up r 7 0)
    (cut10_7_z_up r 7 6)
    (cut10_4_z_up r 7 10)
    (cut4_0_10_us r 4 h13)
    (cut4_6_10_us r 0 h9)
    (cut4_7_10_6s r h5)
    (cut4_10_z_7s r 10 h10)

theorem seed24337 (r : Model) : Yes (asgn r) (seeds 24337) :=
  moveClause r 24337 (sparseMask 0x5101a60781078e07b5083d0848087908ec097909cd09d00bc73133313b317931bf33dd33e7340d3457) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6999 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6938 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_8_us r 0 h12)
    (cut0_7_8_6s r h8)
    (cut0_10_8_7s r h5)
    (cut0_8_z_10s r 8 h9)
    (cut6_0_z_8s r 0 h11)
    (cut6_7_z_us r 0 6 h14)
    (cut6_10_z_7s r 0 h7)
    (cut6_8_z_10s r 0 h6)
    (cut7_0_z_8s r 6 h10)
    (cut7_6_z_us r 6 0 h15)
    (cut7_10_z_us r 6 7 h13)
    (cut7_8_z_10p r 6 h19)
    (cut10_0_z_up r 7 8)
    (cut10_6_z_up r 7 0)
    (cut10_7_z_up r 7 6)
    (cut10_8_z_up r 7 10)
    (cut8_0_10_up r 8 h16)
    (cut8_6_10_up r 0 h17)
    (cut8_7_10_up r 6 h18)
    (cut8_10_z_up r 10 7 h20)

theorem seed24338 (r : Model) : Yes (asgn r) (seeds 24338) :=
  moveClause r 24338 (sparseMask 0x5b078107b5083d090f0966097909cd0bc7313d3145318331f333e133e734113459) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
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
  fiveTest r.q 0 6 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_9_us r 0 h12)
    (cut0_7_9_6s r h8)
    (cut0_10_9_7s r h5)
    (cut0_9_z_10s r 9 h9)
    (cut6_0_z_9s r 0 h11)
    (cut6_7_z_us r 0 6 h14)
    (cut6_10_z_7s r 0 h7)
    (cut6_9_z_10s r 0 h6)
    (cut7_0_z_9s r 6 h10)
    (cut7_6_z_us r 6 0 h15)
    (cut7_10_z_us r 6 7 h13)
    (cut7_9_z_10p r 6 h16)
    (cut10_0_z_up r 7 9)
    (cut10_6_z_up r 7 0)
    (cut10_7_z_up r 7 6)
    (cut10_9_z_up r 7 10)
    (cut9_0_10_up r 9)
    (cut9_6_10_up r 0)
    (cut9_7_10_up r 6)
    (cut9_10_z_up r 10 7)

theorem seed24339 (r : Model) : Yes (asgn r) (seeds 24339) :=
  moveClause r 24339 (sparseMask 0xdd016d01ab030503d1042304af04d9070307450791086908e309e90a6d0bc73095309b313531393191319531a931ad324b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6737 r) rfl
  let h6 := neg h (eq6658 r) rfl
  let h7 := neg h (eq6656 r) rfl
  let h8 := neg h (eq6646 r) rfl
  let h9 := neg h (eq6644 r) rfl
  let h10 := neg h (eq6600 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq531 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 6 8 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_z_us r 3 0 h17)
    (cut0_8_z_6s r 3 h11)
    (cut0_2_z_8s r 3 h13)
    (cut0_3_z_us r 3 2 h20)
    (cut6_0_z_us r 0 3 h23)
    (cut6_8_z_us r 0 6 h14)
    (cut6_2_z_8s r 0 h6)
    (cut6_3_z_us r 0 2 h19)
    (cut8_0_z_us r 6 3 h22)
    (cut8_6_z_us r 6 0 h15)
    (cut8_2_z_us r 6 8 h21)
    (cut8_3_z_us r 6 2 h18)
    (cut2_0_8_us r 3 h12)
    (cut2_6_8_us r 0 h7)
    (cut2_8_z_6s r 8 h10)
    (cut2_3_8_us r 2 h9)
    (cut3_0_z_us r 2 3 h24)
    (cut3_6_z_us r 2 0 h16)
    (cut3_8_z_6s r 2 h5)
    (cut3_2_z_8s r 2 h8)

theorem seed24340 (r : Model) : Yes (asgn r) (seeds 24340) :=
  moveClause r 24340 (sparseMask 0x47018f01ab041304d90781079107cb083d084b086908e308ef0b030bc731293131324b327332753277327933e9341f3421) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6972 r) rfl
  let h6 := neg h (eq6971 r) rfl
  let h7 := neg h (eq6944 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6737 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 6 8 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_7_us r 0 h14)
    (cut0_8_7_6s r h7)
    (cut0_3_7_8s r h6)
    (cut0_7_z_us r 7 3 h19)
    (cut6_0_z_7s r 0 h13)
    (cut6_8_z_us r 0 6 h16)
    (cut6_3_z_8s r 0 h10)
    (cut6_7_z_us r 0 3 h18)
    (cut8_0_z_us r 6 7 h23)
    (cut8_6_z_us r 6 0 h20)
    (cut8_3_z_us r 6 8 h22)
    (cut8_7_z_us r 6 3 h17)
    (cut3_0_8_7s r h5)
    (cut3_6_8_us r 0 h11)
    (cut3_8_z_6s r 8 h12)
    (cut3_7_8_us r 3 h9)
    (cut7_0_z_us r 3 7 h24)
    (cut7_6_z_us r 3 0 h21)
    (cut7_8_z_us r 3 6 h15)
    (cut7_3_z_8s r 3 h8)

theorem seed24341 (r : Model) : Yes (asgn r) (seeds 24341) :=
  moveClause r 24341 (sparseMask 0x5b01aa01c0041304d904ea0791079e086908e308f609130961096e0b110bc7313d3145324b32733275327b33ef34633465) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7006 r) rfl
  let h6 := neg h (eq7005 r) rfl
  let h7 := neg h (eq6947 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6757 r) rfl
  let h11 := neg h (eq6737 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 8 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h13)
    (cut0_8_9_6s r h7)
    (cut0_3_9_8s r h6)
    (cut0_9_z_us r 9 3 h15)
    (cut6_0_z_9s r 0 h12)
    (cut6_8_z_us r 0 6 h16)
    (cut6_3_z_8s r 0 h9)
    (cut6_9_z_us r 0 3 h14)
    (cut8_0_z_9p r 6 h19)
    (cut8_6_z_us r 6 0 h17)
    (cut8_3_z_us r 6 8 h18)
    (cut8_9_z_up r 6 3 h24)
    (cut3_0_8_9s r h5)
    (cut3_6_8_us r 0 h10)
    (cut3_8_z_6s r 8 h11)
    (cut3_9_8_us r 3 h8)
    (cut9_0_z_up r 3 9 h20)
    (cut9_6_z_up r 3 0 h22)
    (cut9_8_z_up r 3 6 h23)
    (cut9_3_z_up r 3 8 h21)

theorem seed24342 (r : Model) : Yes (asgn r) (seeds 24342) :=
  moveClause r 24342 (sparseMask 0xdd016d01ab042304af04d9051b05db070307450791086908e309e90b410bc730c330c53135324b326b326d32bf32d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq622 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq215 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 6 8 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h17)
    (cut0_8_z_6s r 3 h11)
    (cut0_4_z_8s r 3 h13)
    (cut0_3_z_us r 3 4 h21)
    (cut6_0_z_us r 0 3 h23)
    (cut6_8_z_us r 0 6 h14)
    (cut6_4_z_8s r 0 h5)
    (cut6_3_z_us r 0 4 h20)
    (cut8_0_z_us r 6 3 h22)
    (cut8_6_z_us r 6 0 h15)
    (cut8_4_z_us r 6 8 h18)
    (cut8_3_z_us r 6 4 h19)
    (cut4_0_8_us r 3 h12)
    (cut4_6_8_us r 0 h6)
    (cut4_8_z_6s r 8 h7)
    (cut4_3_8_us r 4 h8)
    (cut3_0_z_us r 4 3 h24)
    (cut3_6_z_us r 4 0 h16)
    (cut3_8_z_6s r 4 h10)
    (cut3_4_z_8s r 4 h9)

theorem seed24343 (r : Model) : Yes (asgn r) (seeds 24343) :=
  moveClause r 24343 (sparseMask 0x47018f01ab051b05db0781079107cb083d084b086908e308ef0b630bc73129313132bf32d732d932db32dd33e9342b342d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6978 r) rfl
  let h6 := neg h (eq6977 r) rfl
  let h7 := neg h (eq6944 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 6 8 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_7_us r 0 h14)
    (cut0_8_7_6s r h7)
    (cut0_4_7_8s r h6)
    (cut0_7_z_us r 7 4 h19)
    (cut6_0_z_7s r 0 h13)
    (cut6_8_z_us r 0 6 h16)
    (cut6_4_z_8s r 0 h10)
    (cut6_7_z_us r 0 4 h18)
    (cut8_0_z_us r 6 7 h23)
    (cut8_6_z_us r 6 0 h20)
    (cut8_4_z_us r 6 8 h22)
    (cut8_7_z_us r 6 4 h17)
    (cut4_0_8_7s r h5)
    (cut4_6_8_us r 0 h11)
    (cut4_8_z_6s r 8 h12)
    (cut4_7_8_us r 4 h9)
    (cut7_0_z_us r 4 7 h24)
    (cut7_6_z_us r 4 0 h21)
    (cut7_8_z_us r 4 6 h15)
    (cut7_4_z_8s r 4 h8)

theorem seed24344 (r : Model) : Yes (asgn r) (seeds 24344) :=
  moveClause r 24344 (sparseMask 0x16d01ab01df029902c3061506c107030791086908e30a4f0bc7306f307530e330f330fb3135319f31a333453363336534ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq7074 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq6502 r) rfl
  let h16 := neg h (eq6499 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 8 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h19)
    (cut0_8_z_6s r 1 h11)
    (cut0_5_z_8s r 1 h13)
    (cut0_1_z_5s r 1 h16)
    (cut6_0_z_us r 0 1 h24)
    (cut6_8_z_us r 0 6 h17)
    (cut6_5_z_8s r 0 h6)
    (cut6_1_z_us r 0 5 h22)
    (cut8_0_z_us r 6 1 h23)
    (cut8_6_z_us r 6 0 h18)
    (cut8_5_z_us r 6 8 h20)
    (cut8_1_z_us r 6 5 h21)
    (cut5_0_8_us r 1 h12)
    (cut5_6_8_us r 0 h7)
    (cut5_8_z_6s r 8 h8)
    (cut5_1_8_us r 5 h9)
    (cut1_0_5_us r 1 h15)
    (cut1_6_5_us r 0 h14)
    (cut1_8_5_6s r h5)
    (cut1_5_z_8s r 5 h10)

theorem seed24345 (r : Model) : Yes (asgn r) (seeds 24345) :=
  moveClause r 24345 (sparseMask 0x16d01ab02f303a703d1061506c107030791086908e309d10bc73071307730e530f330fb313531a131a5334533633365354d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7122 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq6503 r) rfl
  let h16 := neg h (eq6500 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 8 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h19)
    (cut0_8_z_6s r 2 h11)
    (cut0_5_z_8s r 2 h13)
    (cut0_2_z_5s r 2 h16)
    (cut6_0_z_us r 0 2 h24)
    (cut6_8_z_us r 0 6 h17)
    (cut6_5_z_8s r 0 h6)
    (cut6_2_z_us r 0 5 h22)
    (cut8_0_z_us r 6 2 h23)
    (cut8_6_z_us r 6 0 h18)
    (cut8_5_z_us r 6 8 h20)
    (cut8_2_z_us r 6 5 h21)
    (cut5_0_8_us r 2 h12)
    (cut5_6_8_us r 0 h7)
    (cut5_8_z_6s r 8 h8)
    (cut5_2_8_us r 5 h9)
    (cut2_0_5_us r 2 h15)
    (cut2_6_5_us r 0 h14)
    (cut2_8_5_6s r h5)
    (cut2_5_z_8s r 5 h10)

theorem seed24346 (r : Model) : Yes (asgn r) (seeds 24346) :=
  moveClause r 24346 (sparseMask 0x16d01ab050905b105db061506c107030791086908e309fd0bc730b730b930f330fb313532af32d332d533453363336535d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq7188 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6787 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6569 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq6536 r) rfl
  let h16 := neg h (eq6535 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 8 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h19)
    (cut0_8_z_6s r 4 h12)
    (cut0_5_z_8s r 4 h14)
    (cut0_4_z_5s r 4 h16)
    (cut6_0_z_us r 0 4 h24)
    (cut6_8_z_us r 0 6 h17)
    (cut6_5_z_8s r 0 h6)
    (cut6_4_z_us r 0 5 h22)
    (cut8_0_z_us r 6 4 h23)
    (cut8_6_z_us r 6 0 h18)
    (cut8_5_z_us r 6 8 h20)
    (cut8_4_z_us r 6 5 h21)
    (cut5_0_8_us r 4 h13)
    (cut5_6_8_us r 0 h7)
    (cut5_8_z_6s r 8 h8)
    (cut5_4_8_us r 5 h9)
    (cut4_0_5_us r 4 h15)
    (cut4_6_5_us r 0 h11)
    (cut4_8_5_6s r h5)
    (cut4_5_z_8s r 5 h10)

theorem seed24347 (r : Model) : Yes (asgn r) (seeds 24347) :=
  moveClause r 24347 (sparseMask 0x47018f01ab061506c10781079107b1083d084b086908e308ef0bc730eb312931313345336333653369336b33e934373439) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6984 r) rfl
  let h6 := neg h (eq6983 r) rfl
  let h7 := neg h (eq6944 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6561 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 6 8 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_7_us r 0 h14)
    (cut0_8_7_6s r h7)
    (cut0_5_7_8s r h6)
    (cut0_7_z_5s r 7 h15)
    (cut6_0_z_7s r 0 h13)
    (cut6_8_z_us r 0 6 h17)
    (cut6_5_z_8s r 0 h10)
    (cut6_7_z_us r 0 5 h19)
    (cut8_0_z_us r 6 7 h23)
    (cut8_6_z_us r 6 0 h20)
    (cut8_5_z_us r 6 8 h22)
    (cut8_7_z_us r 6 5 h18)
    (cut5_0_8_7s r h5)
    (cut5_6_8_us r 0 h11)
    (cut5_8_z_6s r 8 h12)
    (cut5_7_8_us r 5 h9)
    (cut7_0_z_us r 5 7 h24)
    (cut7_6_z_us r 5 0 h21)
    (cut7_8_z_us r 5 6 h16)
    (cut7_5_z_8s r 5 h8)

theorem seed24348 (r : Model) : Yes (asgn r) (seeds 24348) :=
  moveClause r 24348 (sparseMask 0x5b01aa01c0061506c106d00791079e086908e308f608fd0961096e0bc730ff313d3145334533633365336f33ef34733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6947 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6571 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 8 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h13)
    (cut0_8_9_6s r h7)
    (cut0_5_9_8s r h6)
    (cut0_9_z_5s r 9 h14)
    (cut6_0_z_9s r 0 h12)
    (cut6_8_z_us r 0 6 h16)
    (cut6_5_z_8s r 0 h9)
    (cut6_9_z_us r 0 5 h15)
    (cut8_0_z_9p r 6 h19)
    (cut8_6_z_us r 6 0 h17)
    (cut8_5_z_us r 6 8 h18)
    (cut8_9_z_up r 6 5 h24)
    (cut5_0_8_9s r h5)
    (cut5_6_8_us r 0 h10)
    (cut5_8_z_6s r 8 h11)
    (cut5_9_8_us r 5 h8)
    (cut9_0_z_up r 5 9 h20)
    (cut9_6_z_up r 5 0 h22)
    (cut9_8_z_up r 5 6 h23)
    (cut9_5_z_up r 5 8 h21)

theorem seed24349 (r : Model) : Yes (asgn r) (seeds 24349) :=
  moveClause r 24349 (sparseMask 0x6501a6061506c10791086908e3097109c709d00bc731093147314f334533633365337333f334773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7016 r) rfl
  let h6 := neg h (eq7015 r) rfl
  let h7 := neg h (eq6949 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6576 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h13)
    (cut0_8_10_6s r h7)
    (cut0_5_10_8s r h6)
    (cut0_10_z_5s r 10 h14)
    (cut6_0_z_10s r 0 h12)
    (cut6_8_z_us r 0 6 h16)
    (cut6_5_z_8s r 0 h9)
    (cut6_10_z_us r 0 5 h15)
    (cut8_0_z_10p r 6 h19)
    (cut8_6_z_us r 6 0 h17)
    (cut8_5_z_us r 6 8 h18)
    (cut8_10_z_up r 6 5 h20)
    (cut5_0_8_10s r h5)
    (cut5_6_8_us r 0 h10)
    (cut5_8_z_6s r 8 h11)
    (cut5_10_8_us r 5 h8)
    (cut10_0_z_up r 5 10)
    (cut10_6_z_up r 5 0)
    (cut10_8_z_up r 5 6)
    (cut10_5_z_up r 5 8)

theorem seed24350 (r : Model) : Yes (asgn r) (seeds 24350) :=
  moveClause r 24350 (sparseMask 0x16d01ab01eb02c30703079107bb084b086908e308ef0a4f0bc73087308d31353169316d3171317931af31b333eb33ed3607) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7215 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq6514 r) rfl
  let h16 := neg h (eq6511 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq899 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 8 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h21)
    (cut0_8_z_6s r 1 h14)
    (cut0_7_z_8s r 1 h11)
    (cut0_1_z_7s r 1 h16)
    (cut6_0_z_us r 0 1 h24)
    (cut6_8_z_us r 0 6 h18)
    (cut6_7_z_8s r 0 h7)
    (cut6_1_z_7s r 0 h12)
    (cut8_0_z_us r 6 1 h23)
    (cut8_6_z_us r 6 0 h20)
    (cut8_7_z_us r 6 8 h19)
    (cut8_1_z_us r 6 7 h22)
    (cut7_0_8_us r 1 h10)
    (cut7_6_8_us r 0 h6)
    (cut7_8_z_us r 8 6 h17)
    (cut7_1_8_us r 7 h8)
    (cut1_0_7_us r 1 h15)
    (cut1_6_7_us r 0 h13)
    (cut1_8_7_6s r h5)
    (cut1_7_z_8s r 7 h9)

theorem seed24351 (r : Model) : Yes (asgn r) (seeds 24351) :=
  moveClause r 24351 (sparseMask 0x16d01ab02ff03d10703079107bb084b086908e308ef09d10bc73089308f3135316b316f3171317931b131b533eb33ed365b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7257 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq6515 r) rfl
  let h16 := neg h (eq6512 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq899 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 8 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h21)
    (cut0_8_z_6s r 2 h14)
    (cut0_7_z_8s r 2 h11)
    (cut0_2_z_7s r 2 h16)
    (cut6_0_z_us r 0 2 h24)
    (cut6_8_z_us r 0 6 h18)
    (cut6_7_z_8s r 0 h7)
    (cut6_2_z_7s r 0 h12)
    (cut8_0_z_us r 6 2 h23)
    (cut8_6_z_us r 6 0 h20)
    (cut8_7_z_us r 6 8 h19)
    (cut8_2_z_us r 6 7 h22)
    (cut7_0_8_us r 2 h10)
    (cut7_6_8_us r 0 h6)
    (cut7_8_z_us r 8 6 h17)
    (cut7_2_8_us r 7 h8)
    (cut2_0_7_us r 2 h15)
    (cut2_6_7_us r 0 h13)
    (cut2_8_7_6s r h5)
    (cut2_7_z_8s r 7 h9)

theorem seed24352 (r : Model) : Yes (asgn r) (seeds 24352) :=
  moveClause r 24352 (sparseMask 0x16d01ab040d04d90703079107bb084b086908e308ef09e90bc7308b3091313531713179325d325f3277327933eb33ed369f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7291 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq6516 r) rfl
  let h16 := neg h (eq6513 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq899 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 8 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h21)
    (cut0_8_z_6s r 3 h14)
    (cut0_7_z_8s r 3 h13)
    (cut0_3_z_7s r 3 h16)
    (cut6_0_z_us r 0 3 h24)
    (cut6_8_z_us r 0 6 h18)
    (cut6_7_z_8s r 0 h7)
    (cut6_3_z_7s r 0 h10)
    (cut8_0_z_us r 6 3 h23)
    (cut8_6_z_us r 6 0 h20)
    (cut8_7_z_us r 6 8 h19)
    (cut8_3_z_us r 6 7 h22)
    (cut7_0_8_us r 3 h12)
    (cut7_6_8_us r 0 h6)
    (cut7_8_z_us r 8 6 h17)
    (cut7_3_8_us r 7 h8)
    (cut3_0_7_us r 3 h15)
    (cut3_6_7_us r 0 h11)
    (cut3_8_7_6s r h5)
    (cut3_7_z_8s r 7 h9)

theorem seed24353 (r : Model) : Yes (asgn r) (seeds 24353) :=
  moveClause r 24353 (sparseMask 0x16d01ab051505db0703079107bb084b086908e308ef09fd0bc730bf30c131353171317932c932cb32db32dd33eb33ed36d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7317 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6598 r) rfl
  let h15 := neg h (eq6540 r) rfl
  let h16 := neg h (eq6539 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq899 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 8 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h21)
    (cut0_8_z_6s r 4 h14)
    (cut0_7_z_8s r 4 h13)
    (cut0_4_z_7s r 4 h16)
    (cut6_0_z_us r 0 4 h24)
    (cut6_8_z_us r 0 6 h18)
    (cut6_7_z_8s r 0 h7)
    (cut6_4_z_7s r 0 h10)
    (cut8_0_z_us r 6 4 h23)
    (cut8_6_z_us r 6 0 h20)
    (cut8_7_z_us r 6 8 h19)
    (cut8_4_z_us r 6 7 h22)
    (cut7_0_8_us r 4 h12)
    (cut7_6_8_us r 0 h6)
    (cut7_8_z_us r 8 6 h17)
    (cut7_4_8_us r 7 h8)
    (cut4_0_7_us r 4 h15)
    (cut4_6_7_us r 0 h11)
    (cut4_8_7_6s r h5)
    (cut4_7_z_8s r 7 h9)

theorem seed24354 (r : Model) : Yes (asgn r) (seeds 24354) :=
  moveClause r 24354 (sparseMask 0x33016d01ab060f06c1079107bb084b086908e308ef0bc730e130e930f1317933513353335533613369336b33eb33ed36f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7335 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6876 r) rfl
  let h11 := neg h (eq6870 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6632 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6556 r) rfl
  let h18 := neg h (eq1145 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1063 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 8 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_5_us r 0 h17)
    (cut0_8_5_6s r h10)
    (cut0_7_5_8s r h11)
    (cut0_5_z_7s r 5 h16)
    (cut6_0_z_us r 0 5 h24)
    (cut6_8_z_us r 0 6 h19)
    (cut6_7_z_8s r 0 h7)
    (cut6_5_z_7s r 0 h12)
    (cut8_0_z_us r 6 5 h23)
    (cut8_6_z_us r 6 0 h21)
    (cut8_7_z_us r 6 8 h20)
    (cut8_5_z_us r 6 7 h22)
    (cut7_0_8_us r 5 h14)
    (cut7_6_8_us r 0 h6)
    (cut7_8_z_us r 8 6 h18)
    (cut7_5_8_us r 7 h8)
    (cut5_0_7_us r 5 h15)
    (cut5_6_7_us r 0 h13)
    (cut5_8_7_6s r h5)
    (cut5_7_z_8s r 7 h9)

theorem seed24355 (r : Model) : Yes (asgn r) (seeds 24355) :=
  moveClause r 24355 (sparseMask 0x5b018e01aa01c00791079e07bb084b0856086908e308ef08f609050968096e0bc7313d3145317d33e333eb33ed33ef3483) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6947 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h12)
    (cut0_8_9_6s r h6)
    (cut0_7_9_8s r h5)
    (cut0_9_z_7s r 9 h10)
    (cut6_0_z_9s r 0 h11)
    (cut6_8_z_us r 0 6 h14)
    (cut6_7_z_8s r 0 h8)
    (cut6_9_z_7s r 0 h9)
    (cut8_0_z_9p r 6 h18)
    (cut8_6_z_us r 6 0 h16)
    (cut8_7_z_us r 6 8 h15)
    (cut8_9_z_up r 6 7 h24)
    (cut7_0_8_9p r h17)
    (cut7_6_8_us r 0 h7)
    (cut7_8_z_us r 8 6 h13)
    (cut7_9_8_up r 7 h23)
    (cut9_0_z_up r 7 9 h19)
    (cut9_6_z_up r 7 0 h20)
    (cut9_8_z_up r 7 6 h22)
    (cut9_7_z_up r 7 8 h21)

theorem seed24356 (r : Model) : Yes (asgn r) (seeds 24356) :=
  moveClause r 24356 (sparseMask 0x65018a01a6079107bb084b086908e308ef097909cc09d00bc73147314f318733e733eb33ed33f33485) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6949 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h12)
    (cut0_8_10_6s r h6)
    (cut0_7_10_8s r h5)
    (cut0_10_z_7s r 10 h10)
    (cut6_0_z_10s r 0 h11)
    (cut6_8_z_us r 0 6 h14)
    (cut6_7_z_8s r 0 h8)
    (cut6_10_z_7s r 0 h9)
    (cut8_0_z_10p r 6 h18)
    (cut8_6_z_us r 6 0 h16)
    (cut8_7_z_us r 6 8 h15)
    (cut8_10_z_up r 6 7 h20)
    (cut7_0_8_10p r h17)
    (cut7_6_8_us r 0 h7)
    (cut7_8_z_us r 8 6 h13)
    (cut7_10_8_up r 7 h19)
    (cut10_0_z_up r 7 10)
    (cut10_6_z_up r 7 0)
    (cut10_8_z_up r 7 6)
    (cut10_7_z_up r 7 8)

theorem seed24357 (r : Model) : Yes (asgn r) (seeds 24357) :=
  moveClause r 24357 (sparseMask 0x16d01ab01c001f702c202d407030791079e086908e308f60909096e0a4f0bc7309f30a5313531b931bb31df31e333f13635) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq253 r) rfl
  let h5 := neg h (eq7238 r) rfl
  let h6 := neg h (eq6948 r) rfl
  let h7 := neg h (eq6685 r) rfl
  let h8 := neg h (eq6683 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq184 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 8 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h16)
    (cut0_8_z_6s r 1 h11)
    (cut0_9_z_8s r 1 h10)
    (cut0_1_z_9s r 1 h13)
    (cut6_0_z_us r 0 1 h18)
    (cut6_8_z_us r 0 6 h14)
    (cut6_9_z_8s r 0 h6)
    (cut6_1_z_9s r 0 h7)
    (cut8_0_z_us r 6 1 h17)
    (cut8_6_z_us r 6 0 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut8_1_z_9p r 6 h20)
    (cut9_0_z_up r 8 1 h19)
    (cut9_6_z_up r 8 0 h22)
    (cut9_8_z_up r 8 6 h23)
    (cut9_1_z_up r 8 9 h21)
    (cut1_0_9_us r 1 h12)
    (cut1_6_9_us r 0 h8)
    (cut1_8_9_6s r h5)
    (cut1_9_z_8s r 9 h9)

theorem seed24358 (r : Model) : Yes (asgn r) (seeds 24358) :=
  moveClause r 24358 (sparseMask 0x16d01ab01c0041904d804ea07030791079e086908e308f60909096e09e90bc730a330a9313531b9327b328b328d33f136bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq6948 r) rfl
  let h7 := neg h (eq6770 r) rfl
  let h8 := neg h (eq6769 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq184 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 8 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h16)
    (cut0_8_z_6s r 3 h11)
    (cut0_9_z_8s r 3 h10)
    (cut0_3_z_9s r 3 h13)
    (cut6_0_z_us r 0 3 h18)
    (cut6_8_z_us r 0 6 h14)
    (cut6_9_z_8s r 0 h6)
    (cut6_3_z_9s r 0 h7)
    (cut8_0_z_us r 6 3 h17)
    (cut8_6_z_us r 6 0 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut8_3_z_9p r 6 h20)
    (cut9_0_z_up r 8 3 h19)
    (cut9_6_z_up r 8 0 h22)
    (cut9_8_z_up r 8 6 h23)
    (cut9_3_z_up r 8 9 h21)
    (cut3_0_9_us r 3 h12)
    (cut3_6_9_us r 0 h8)
    (cut3_8_9_6s r h5)
    (cut3_9_z_8s r 9 h9)

theorem seed24359 (r : Model) : Yes (asgn r) (seeds 24359) :=
  moveClause r 24359 (sparseMask 0x33016d01ab01c0061b06c006d00791079e086908e308f60909096e0bc730e130fd31053361336f33773379338133f13705) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7342 r) rfl
  let h6 := neg h (eq6948 r) rfl
  let h7 := neg h (eq6892 r) rfl
  let h8 := neg h (eq6888 r) rfl
  let h9 := neg h (eq6887 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6876 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq184 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 8 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_5_us r 0 h14)
    (cut0_8_5_6s r h11)
    (cut0_9_5_8s r h7)
    (cut0_5_z_9s r 5 h13)
    (cut6_0_z_us r 0 5 h18)
    (cut6_8_z_us r 0 6 h15)
    (cut6_9_z_8s r 0 h6)
    (cut6_5_z_9s r 0 h8)
    (cut8_0_z_us r 6 5 h17)
    (cut8_6_z_us r 6 0 h16)
    (cut8_9_z_up r 6 8 h24)
    (cut8_5_z_9p r 6 h20)
    (cut9_0_z_up r 8 5 h19)
    (cut9_6_z_up r 8 0 h22)
    (cut9_8_z_up r 8 6 h23)
    (cut9_5_z_up r 8 9 h21)
    (cut5_0_9_us r 5 h12)
    (cut5_6_9_us r 0 h9)
    (cut5_8_9_6s r h5)
    (cut5_9_z_8s r 9 h10)

theorem seed24360 (r : Model) : Yes (asgn r) (seeds 24360) :=
  moveClause r 24360 (sparseMask 0x4701ab01c00791079e07c1084a0856086908e308ee08f609090968096e0bc731293131317b318333e933f133f933fb3453) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6997 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6944 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_7_us r 0 h13)
    (cut0_8_7_6s r h9)
    (cut0_9_7_8s r h5)
    (cut0_7_z_9s r 7 h11)
    (cut6_0_z_7s r 0 h12)
    (cut6_8_z_us r 0 6 h14)
    (cut6_9_z_8s r 0 h8)
    (cut6_7_z_9s r 0 h7)
    (cut8_0_z_us r 6 7 h16)
    (cut8_6_z_us r 6 0 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut8_7_z_9p r 6 h19)
    (cut9_0_z_up r 8 7 h17)
    (cut9_6_z_up r 8 0 h18)
    (cut9_8_z_up r 8 6 h22)
    (cut9_7_z_up r 8 9 h20)
    (cut7_0_9_us r 7 h10)
    (cut7_6_9_us r 0 h6)
    (cut7_8_9_up r 6 h21)
    (cut7_9_z_8p r 9 h23)

theorem seed24361 (r : Model) : Yes (asgn r) (seeds 24361) :=
  moveClause r 24361 (sparseMask 0x16d01ab031103ce07030791086908e3097d09d009d10bc730ad30b3313531c131c53215321933f53693) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7285 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6712 r) rfl
  let h8 := neg h (eq6710 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq184 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 8 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h16)
    (cut0_8_z_6s r 2 h11)
    (cut0_10_z_8s r 2 h10)
    (cut0_2_z_10s r 2 h13)
    (cut6_0_z_us r 0 2 h18)
    (cut6_8_z_us r 0 6 h14)
    (cut6_10_z_8s r 0 h6)
    (cut6_2_z_10s r 0 h7)
    (cut8_0_z_us r 6 2 h17)
    (cut8_6_z_us r 6 0 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut8_2_z_10p r 6 h19)
    (cut10_0_z_up r 8 2)
    (cut10_6_z_up r 8 0)
    (cut10_8_z_up r 8 6)
    (cut10_2_z_up r 8 10)
    (cut2_0_10_us r 2 h12)
    (cut2_6_10_us r 0 h8)
    (cut2_8_10_6s r h5)
    (cut2_10_z_8s r 10 h9)

theorem seed24362 (r : Model) : Yes (asgn r) (seeds 24362) :=
  moveClause r 24362 (sparseMask 0x16d01ab052705d807030791086908e3097d09d009fd0bc730cb30cd313531c132e132f732f933f536f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7333 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6824 r) rfl
  let h8 := neg h (eq6823 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq184 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 8 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h16)
    (cut0_8_z_6s r 4 h11)
    (cut0_10_z_8s r 4 h10)
    (cut0_4_z_10s r 4 h13)
    (cut6_0_z_us r 0 4 h18)
    (cut6_8_z_us r 0 6 h14)
    (cut6_10_z_8s r 0 h6)
    (cut6_4_z_10s r 0 h7)
    (cut8_0_z_us r 6 4 h17)
    (cut8_6_z_us r 6 0 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut8_4_z_10p r 6 h19)
    (cut10_0_z_up r 8 4)
    (cut10_6_z_up r 8 0)
    (cut10_8_z_up r 8 6)
    (cut10_4_z_up r 8 10)
    (cut4_0_10_us r 4 h12)
    (cut4_6_10_us r 0 h8)
    (cut4_8_10_6s r h5)
    (cut4_10_z_8s r 10 h9)

theorem seed24363 (r : Model) : Yes (asgn r) (seeds 24363) :=
  moveClause r 24363 (sparseMask 0x33016d01ab062106be0791086908e3097d09d00bc730e13107310f33613373338b338d339533f5370b) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7345 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6902 r) rfl
  let h8 := neg h (eq6898 r) rfl
  let h9 := neg h (eq6897 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq6876 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq215 r) rfl
  let h18 := neg h (eq184 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 8 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_5_us r 0 h14)
    (cut0_8_5_6s r h11)
    (cut0_10_5_8s r h7)
    (cut0_5_z_10s r 5 h13)
    (cut6_0_z_us r 0 5 h18)
    (cut6_8_z_us r 0 6 h15)
    (cut6_10_z_8s r 0 h6)
    (cut6_5_z_10s r 0 h8)
    (cut8_0_z_us r 6 5 h17)
    (cut8_6_z_us r 6 0 h16)
    (cut8_10_z_up r 6 8 h20)
    (cut8_5_z_10p r 6 h19)
    (cut10_0_z_up r 8 5)
    (cut10_6_z_up r 8 0)
    (cut10_8_z_up r 8 6)
    (cut10_5_z_up r 8 10)
    (cut5_0_10_us r 5 h12)
    (cut5_6_10_us r 0 h9)
    (cut5_8_10_6s r h5)
    (cut5_10_z_8s r 10 h10)

theorem seed24364 (r : Model) : Yes (asgn r) (seeds 24364) :=
  moveClause r 24364 (sparseMask 0x4701ab079107c70848086908e308ec097d09cc09d00bc7312931313185318d33e933f5340734093457) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6999 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6944 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_7_us r 0 h13)
    (cut0_8_7_6s r h9)
    (cut0_10_7_8s r h5)
    (cut0_7_z_10s r 7 h11)
    (cut6_0_z_7s r 0 h12)
    (cut6_8_z_us r 0 6 h14)
    (cut6_10_z_8s r 0 h8)
    (cut6_7_z_10s r 0 h7)
    (cut8_0_z_us r 6 7 h16)
    (cut8_6_z_us r 6 0 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut8_7_z_10p r 6 h17)
    (cut10_0_z_up r 8 7)
    (cut10_6_z_up r 8 0)
    (cut10_8_z_up r 8 6)
    (cut10_7_z_up r 8 10)
    (cut7_0_10_us r 7 h10)
    (cut7_6_10_us r 0 h6)
    (cut7_8_10_up r 6 h18)
    (cut7_10_z_8p r 10 h19)

theorem seed24365 (r : Model) : Yes (asgn r) (seeds 24365) :=
  moveClause r 24365 (sparseMask 0x5b01aa0791086908e3090f097d09d00bc7313d314531f333ef33f534113489) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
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
  fiveTest r.q 0 6 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_9_us r 0 h11)
    (cut0_8_9_6s r h8)
    (cut0_10_9_8s r h5)
    (cut0_9_z_10s r 9 h9)
    (cut6_0_z_9s r 0 h10)
    (cut6_8_z_us r 0 6 h12)
    (cut6_10_z_8s r 0 h7)
    (cut6_9_z_10s r 0 h6)
    (cut8_0_z_9p r 6 h14)
    (cut8_6_z_us r 6 0 h13)
    (cut8_10_z_up r 6 8 h15)
    (cut8_9_z_10p r 6)
    (cut10_0_z_up r 8 9)
    (cut10_6_z_up r 8 0)
    (cut10_8_z_up r 8 6)
    (cut10_9_z_up r 8 10)
    (cut9_0_10_up r 9)
    (cut9_6_10_up r 0)
    (cut9_8_10_up r 6)
    (cut9_10_z_up r 10 8)

theorem seed24366 (r : Model) : Yes (asgn r) (seeds 24366) :=
  moveClause r 24366 (sparseMask 0xdd016d01c0030b03e2042304af04ea07030745079e0901096109e90a6d0bc730a130a7313f314331c931cd31e131e5324d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6738 r) rfl
  let h6 := neg h (eq6686 r) rfl
  let h7 := neg h (eq6684 r) rfl
  let h8 := neg h (eq6674 r) rfl
  let h9 := neg h (eq6672 r) rfl
  let h10 := neg h (eq6605 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 9 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_z_us r 3 0 h16)
    (cut0_9_z_6s r 3 h11)
    (cut0_2_z_9s r 3 h13)
    (cut0_3_z_us r 3 2 h18)
    (cut6_0_z_us r 0 3 h19)
    (cut6_9_z_us r 0 6 h14)
    (cut6_2_z_9s r 0 h6)
    (cut6_3_z_us r 0 2 h17)
    (cut9_0_z_up r 6 3 h21)
    (cut9_6_z_up r 6 0 h24)
    (cut9_2_z_up r 6 9 h22)
    (cut9_3_z_up r 6 2 h23)
    (cut2_0_9_us r 3 h12)
    (cut2_6_9_us r 0 h7)
    (cut2_9_z_6s r 9 h10)
    (cut2_3_9_us r 2 h9)
    (cut3_0_z_us r 2 3 h20)
    (cut3_6_z_us r 2 0 h15)
    (cut3_9_z_6s r 2 h5)
    (cut3_2_z_9s r 2 h8)

theorem seed24367 (r : Model) : Yes (asgn r) (seeds 24367) :=
  moveClause r 24367 (sparseMask 0x69016d01c00201029902d4041904ea07030719079e090109610a4f0ac30bc730a330a9313f314131c731cb324d328b328d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6770 r) rfl
  let h6 := neg h (eq6769 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6673 r) rfl
  let h9 := neg h (eq6671 r) rfl
  let h10 := neg h (eq6604 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq334 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 9 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h16)
    (cut0_9_z_6s r 1 h11)
    (cut0_3_z_9s r 1 h13)
    (cut0_1_z_us r 1 3 h18)
    (cut6_0_z_us r 0 1 h19)
    (cut6_9_z_us r 0 6 h14)
    (cut6_3_z_9s r 0 h5)
    (cut6_1_z_us r 0 3 h17)
    (cut9_0_z_up r 6 1 h21)
    (cut9_6_z_up r 6 0 h24)
    (cut9_3_z_up r 6 9 h23)
    (cut9_1_z_up r 6 3 h22)
    (cut3_0_9_us r 1 h12)
    (cut3_6_9_us r 0 h6)
    (cut3_9_z_6s r 9 h7)
    (cut3_1_9_us r 3 h8)
    (cut1_0_z_us r 3 1 h20)
    (cut1_6_z_us r 3 0 h15)
    (cut1_9_z_6s r 3 h10)
    (cut1_3_z_9s r 3 h9)

theorem seed24368 (r : Model) : Yes (asgn r) (seeds 24368) :=
  moveClause r 24368 (sparseMask 0xa3016d01c0031503a703e2041904ea0703072f079e0901096109d10ad10bc730a330a9313f314331c931cd324d328b328d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6770 r) rfl
  let h6 := neg h (eq6769 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6674 r) rfl
  let h9 := neg h (eq6672 r) rfl
  let h10 := neg h (eq6605 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq469 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq83 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 9 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h16)
    (cut0_9_z_6s r 2 h11)
    (cut0_3_z_9s r 2 h13)
    (cut0_2_z_us r 2 3 h18)
    (cut6_0_z_us r 0 2 h19)
    (cut6_9_z_us r 0 6 h14)
    (cut6_3_z_9s r 0 h5)
    (cut6_2_z_us r 0 3 h17)
    (cut9_0_z_up r 6 2 h21)
    (cut9_6_z_up r 6 0 h24)
    (cut9_3_z_up r 6 9 h23)
    (cut9_2_z_up r 6 3 h22)
    (cut3_0_9_us r 2 h12)
    (cut3_6_9_us r 0 h6)
    (cut3_9_z_6s r 9 h7)
    (cut3_2_9_us r 3 h8)
    (cut2_0_z_us r 3 2 h20)
    (cut2_6_z_us r 3 0 h15)
    (cut2_9_z_6s r 3 h10)
    (cut2_3_z_9s r 3 h9)

theorem seed24369 (r : Model) : Yes (asgn r) (seeds 24369) :=
  moveClause r 24369 (sparseMask 0x47018f01c0041904ea0781079e07cb083d08560901096109690b030bc731293131324d328b328d328f329133f734233425) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6974 r) rfl
  let h6 := neg h (eq6973 r) rfl
  let h7 := neg h (eq6951 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6738 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 6 9 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_7_us r 0 h14)
    (cut0_9_7_6s r h7)
    (cut0_3_7_9s r h6)
    (cut0_7_z_us r 7 3 h18)
    (cut6_0_z_7s r 0 h13)
    (cut6_9_z_us r 0 6 h16)
    (cut6_3_z_9s r 0 h10)
    (cut6_7_z_us r 0 3 h17)
    (cut9_0_z_up r 6 7 h21)
    (cut9_6_z_up r 6 0 h23)
    (cut9_3_z_up r 6 9 h22)
    (cut9_7_z_up r 6 3 h24)
    (cut3_0_9_7s r h5)
    (cut3_6_9_us r 0 h11)
    (cut3_9_z_6s r 9 h12)
    (cut3_7_9_us r 3 h9)
    (cut7_0_z_us r 3 7 h20)
    (cut7_6_z_us r 3 0 h19)
    (cut7_9_z_us r 3 6 h15)
    (cut7_3_z_9s r 3 h8)

theorem seed24370 (r : Model) : Yes (asgn r) (seeds 24370) :=
  moveClause r 24370 (sparseMask 0x69016d01c00201029902d4052105ec07030719079e090109610a4f0b250bc730c730c9313f314131cf31d332c132e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6677 r) rfl
  let h9 := neg h (eq6675 r) rfl
  let h10 := neg h (eq6604 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq334 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq54 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 9 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h16)
    (cut0_9_z_6s r 1 h11)
    (cut0_4_z_9s r 1 h13)
    (cut0_1_z_us r 1 4 h18)
    (cut6_0_z_us r 0 1 h19)
    (cut6_9_z_us r 0 6 h14)
    (cut6_4_z_9s r 0 h5)
    (cut6_1_z_us r 0 4 h17)
    (cut9_0_z_up r 6 1 h21)
    (cut9_6_z_up r 6 0 h24)
    (cut9_4_z_up r 6 9 h23)
    (cut9_1_z_up r 6 4 h22)
    (cut4_0_9_us r 1 h12)
    (cut4_6_9_us r 0 h6)
    (cut4_9_z_6s r 9 h7)
    (cut4_1_9_us r 4 h8)
    (cut1_0_z_us r 4 1 h20)
    (cut1_6_z_us r 4 0 h15)
    (cut1_9_z_6s r 4 h10)
    (cut1_4_z_9s r 4 h9)

theorem seed24371 (r : Model) : Yes (asgn r) (seeds 24371) :=
  moveClause r 24371 (sparseMask 0xdd016d01c0042304af04ea052105ec07030745079e0901096109e90b410bc730c730c9313f324d3283328532c132e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq112 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 9 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h16)
    (cut0_9_z_6s r 3 h11)
    (cut0_4_z_9s r 3 h13)
    (cut0_3_z_us r 3 4 h18)
    (cut6_0_z_us r 0 3 h19)
    (cut6_9_z_us r 0 6 h14)
    (cut6_4_z_9s r 0 h5)
    (cut6_3_z_us r 0 4 h17)
    (cut9_0_z_up r 6 3 h21)
    (cut9_6_z_up r 6 0 h24)
    (cut9_4_z_up r 6 9 h23)
    (cut9_3_z_up r 6 4 h22)
    (cut4_0_9_us r 3 h12)
    (cut4_6_9_us r 0 h6)
    (cut4_9_z_6s r 9 h7)
    (cut4_3_9_us r 4 h8)
    (cut3_0_z_us r 4 3 h20)
    (cut3_6_z_us r 4 0 h15)
    (cut3_9_z_6s r 4 h10)
    (cut3_4_z_9s r 4 h9)

theorem seed24372 (r : Model) : Yes (asgn r) (seeds 24372) :=
  moveClause r 24372 (sparseMask 0x5101ab01c0052105da05ec0791079e087d08e308f609010961096e0b6b0bc73133313b32c132e732e932ef33fd346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6954 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq1202 r) rfl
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
  fiveTest r.q 0 6 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_8_us r 0 h13)
    (cut0_9_8_6s r h7)
    (cut0_4_8_9s r h6)
    (cut0_8_z_us r 8 4 h16)
    (cut6_0_z_8s r 0 h12)
    (cut6_9_z_us r 0 6 h14)
    (cut6_4_z_9s r 0 h9)
    (cut6_8_z_us r 0 4 h15)
    (cut9_0_z_up r 6 8 h19)
    (cut9_6_z_up r 6 0 h22)
    (cut9_4_z_up r 6 9 h21)
    (cut9_8_z_up r 6 4 h23)
    (cut4_0_9_8s r h5)
    (cut4_6_9_us r 0 h10)
    (cut4_9_z_6s r 9 h11)
    (cut4_8_9_us r 4 h8)
    (cut8_0_z_us r 4 8 h18)
    (cut8_6_z_us r 4 0 h17)
    (cut8_9_z_up r 4 6 h24)
    (cut8_4_z_9p r 4 h20)

theorem seed24373 (r : Model) : Yes (asgn r) (seeds 24373) :=
  moveClause r 24373 (sparseMask 0x16d01c001df029902d4061b06d00703079e090109610a4f0bc7306f307530e330fd3105313f31d731db33493377337934ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq7075 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6681 r) rfl
  let h10 := neg h (eq6679 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq6502 r) rfl
  let h16 := neg h (eq6499 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 9 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h18)
    (cut0_9_z_6s r 1 h11)
    (cut0_5_z_9s r 1 h13)
    (cut0_1_z_5s r 1 h16)
    (cut6_0_z_us r 0 1 h20)
    (cut6_9_z_us r 0 6 h17)
    (cut6_5_z_9s r 0 h6)
    (cut6_1_z_us r 0 5 h19)
    (cut9_0_z_up r 6 1 h21)
    (cut9_6_z_up r 6 0 h24)
    (cut9_5_z_up r 6 9 h23)
    (cut9_1_z_up r 6 5 h22)
    (cut5_0_9_us r 1 h12)
    (cut5_6_9_us r 0 h7)
    (cut5_9_z_6s r 9 h8)
    (cut5_1_9_us r 5 h9)
    (cut1_0_5_us r 1 h15)
    (cut1_6_5_us r 0 h14)
    (cut1_9_5_6s r h5)
    (cut1_5_z_9s r 5 h10)

theorem seed24374 (r : Model) : Yes (asgn r) (seeds 24374) :=
  moveClause r 24374 (sparseMask 0x16d01c002f303a703e2061b06d00703079e0901096109d10bc73071307730e530fd3105313f31d931dd334933773379354f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7123 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq6503 r) rfl
  let h16 := neg h (eq6500 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 9 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h18)
    (cut0_9_z_6s r 2 h11)
    (cut0_5_z_9s r 2 h13)
    (cut0_2_z_5s r 2 h16)
    (cut6_0_z_us r 0 2 h20)
    (cut6_9_z_us r 0 6 h17)
    (cut6_5_z_9s r 0 h6)
    (cut6_2_z_us r 0 5 h19)
    (cut9_0_z_up r 6 2 h21)
    (cut9_6_z_up r 6 0 h24)
    (cut9_5_z_up r 6 9 h23)
    (cut9_2_z_up r 6 5 h22)
    (cut5_0_9_us r 2 h12)
    (cut5_6_9_us r 0 h7)
    (cut5_9_z_6s r 9 h8)
    (cut5_2_9_us r 5 h9)
    (cut2_0_5_us r 2 h15)
    (cut2_6_5_us r 0 h14)
    (cut2_9_5_6s r h5)
    (cut2_5_z_9s r 5 h10)

theorem seed24375 (r : Model) : Yes (asgn r) (seeds 24375) :=
  moveClause r 24375 (sparseMask 0x16d01c0040104af04ea061b06d00703079e0901096109e90bc73073307930fd3105313f323332873289334933773379359b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7161 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6574 r) rfl
  let h14 := neg h (eq6570 r) rfl
  let h15 := neg h (eq6504 r) rfl
  let h16 := neg h (eq6501 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 9 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h18)
    (cut0_9_z_6s r 3 h12)
    (cut0_5_z_9s r 3 h14)
    (cut0_3_z_5s r 3 h16)
    (cut6_0_z_us r 0 3 h20)
    (cut6_9_z_us r 0 6 h17)
    (cut6_5_z_9s r 0 h6)
    (cut6_3_z_us r 0 5 h19)
    (cut9_0_z_up r 6 3 h21)
    (cut9_6_z_up r 6 0 h24)
    (cut9_5_z_up r 6 9 h23)
    (cut9_3_z_up r 6 5 h22)
    (cut5_0_9_us r 3 h13)
    (cut5_6_9_us r 0 h7)
    (cut5_9_z_6s r 9 h8)
    (cut5_3_9_us r 5 h9)
    (cut3_0_5_us r 3 h15)
    (cut3_6_5_us r 0 h11)
    (cut3_9_5_6s r h5)
    (cut3_5_z_9s r 5 h10)

theorem seed24376 (r : Model) : Yes (asgn r) (seeds 24376) :=
  moveClause r 24376 (sparseMask 0x47018f01c0061b06d00781079e07b1083d08560901096109690bc730eb31293131334933773379337d337f33f7343b343d) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6986 r) rfl
  let h6 := neg h (eq6985 r) rfl
  let h7 := neg h (eq6951 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6561 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 6 9 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_7_us r 0 h14)
    (cut0_9_7_6s r h7)
    (cut0_5_7_9s r h6)
    (cut0_7_z_5s r 7 h15)
    (cut6_0_z_7s r 0 h13)
    (cut6_9_z_us r 0 6 h17)
    (cut6_5_z_9s r 0 h10)
    (cut6_7_z_us r 0 5 h18)
    (cut9_0_z_up r 6 7 h21)
    (cut9_6_z_up r 6 0 h23)
    (cut9_5_z_up r 6 9 h22)
    (cut9_7_z_up r 6 5 h24)
    (cut5_0_9_7s r h5)
    (cut5_6_9_us r 0 h11)
    (cut5_9_z_6s r 9 h12)
    (cut5_7_9_us r 5 h9)
    (cut7_0_z_us r 5 7 h20)
    (cut7_6_z_us r 5 0 h19)
    (cut7_9_z_us r 5 6 h16)
    (cut7_5_z_9s r 5 h8)

theorem seed24377 (r : Model) : Yes (asgn r) (seeds 24377) :=
  moveClause r 24377 (sparseMask 0x5101ab01c0061b06c006d00791079e086508e308f609010961096e0bc730f53133313b334933773379338333fd34733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6954 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_8_us r 0 h13)
    (cut0_9_8_6s r h7)
    (cut0_5_8_9s r h6)
    (cut0_8_z_5s r 8 h14)
    (cut6_0_z_8s r 0 h12)
    (cut6_9_z_us r 0 6 h15)
    (cut6_5_z_9s r 0 h9)
    (cut6_8_z_us r 0 5 h16)
    (cut9_0_z_up r 6 8 h19)
    (cut9_6_z_up r 6 0 h22)
    (cut9_5_z_up r 6 9 h21)
    (cut9_8_z_up r 6 5 h23)
    (cut5_0_9_8s r h5)
    (cut5_6_9_us r 0 h10)
    (cut5_9_z_6s r 9 h11)
    (cut5_8_9_us r 5 h8)
    (cut8_0_z_us r 5 8 h18)
    (cut8_6_z_us r 5 0 h17)
    (cut8_9_z_up r 5 6 h24)
    (cut8_5_z_9p r 5 h20)

theorem seed24378 (r : Model) : Yes (asgn r) (seeds 24378) :=
  moveClause r 24378 (sparseMask 0x16d01c001eb02d40703079e07c108560901096109690a4f0bc73087308d313f3169316d317b318331e731eb33f933fb3609) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7216 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6603 r) rfl
  let h15 := neg h (eq6514 r) rfl
  let h16 := neg h (eq6511 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 6 9 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h19)
    (cut0_9_z_6s r 1 h14)
    (cut0_7_z_9s r 1 h11)
    (cut0_1_z_7s r 1 h16)
    (cut6_0_z_us r 0 1 h20)
    (cut6_9_z_us r 0 6 h18)
    (cut6_7_z_9s r 0 h7)
    (cut6_1_z_7s r 0 h12)
    (cut9_0_z_up r 6 1 h21)
    (cut9_6_z_up r 6 0 h23)
    (cut9_7_z_up r 6 9 h24)
    (cut9_1_z_up r 6 7 h22)
    (cut7_0_9_us r 1 h10)
    (cut7_6_9_us r 0 h6)
    (cut7_9_z_us r 9 6 h17)
    (cut7_1_9_us r 7 h8)
    (cut1_0_7_us r 1 h15)
    (cut1_6_7_us r 0 h13)
    (cut1_9_7_6s r h5)
    (cut1_7_z_9s r 7 h9)

theorem seed24379 (r : Model) : Yes (asgn r) (seeds 24379) :=
  moveClause r 24379 (sparseMask 0x16d01c002ff03e20703079e07c1085609010961096909d10bc73089308f313f316b316f317b318331e931ed33f933fb365d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7258 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6603 r) rfl
  let h15 := neg h (eq6515 r) rfl
  let h16 := neg h (eq6512 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 6 9 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h19)
    (cut0_9_z_6s r 2 h14)
    (cut0_7_z_9s r 2 h11)
    (cut0_2_z_7s r 2 h16)
    (cut6_0_z_us r 0 2 h20)
    (cut6_9_z_us r 0 6 h18)
    (cut6_7_z_9s r 0 h7)
    (cut6_2_z_7s r 0 h12)
    (cut9_0_z_up r 6 2 h21)
    (cut9_6_z_up r 6 0 h23)
    (cut9_7_z_up r 6 9 h24)
    (cut9_2_z_up r 6 7 h22)
    (cut7_0_9_us r 2 h10)
    (cut7_6_9_us r 0 h6)
    (cut7_9_z_us r 9 6 h17)
    (cut7_2_9_us r 7 h8)
    (cut2_0_7_us r 2 h15)
    (cut2_6_7_us r 0 h13)
    (cut2_9_7_6s r h5)
    (cut2_7_z_9s r 7 h9)

theorem seed24380 (r : Model) : Yes (asgn r) (seeds 24380) :=
  moveClause r 24380 (sparseMask 0x16d01c0051505ec0703079e07c1085609010961096909fd0bc730bf30c1313f317b318332c932cb32eb32ed33f933fb36d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7318 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq6603 r) rfl
  let h15 := neg h (eq6540 r) rfl
  let h16 := neg h (eq6539 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 6 9 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h19)
    (cut0_9_z_6s r 4 h14)
    (cut0_7_z_9s r 4 h13)
    (cut0_4_z_7s r 4 h16)
    (cut6_0_z_us r 0 4 h20)
    (cut6_9_z_us r 0 6 h18)
    (cut6_7_z_9s r 0 h7)
    (cut6_4_z_7s r 0 h10)
    (cut9_0_z_up r 6 4 h21)
    (cut9_6_z_up r 6 0 h23)
    (cut9_7_z_up r 6 9 h24)
    (cut9_4_z_up r 6 7 h22)
    (cut7_0_9_us r 4 h12)
    (cut7_6_9_us r 0 h6)
    (cut7_9_z_us r 9 6 h17)
    (cut7_4_9_us r 7 h8)
    (cut4_0_7_us r 4 h15)
    (cut4_6_7_us r 0 h11)
    (cut4_9_7_6s r h5)
    (cut4_7_z_9s r 7 h9)

theorem seed24381 (r : Model) : Yes (asgn r) (seeds 24381) :=
  moveClause r 24381 (sparseMask 0x33016d01c0060f06d0079e07c108560901096109690bc730e130e930f131833351335333593375337d337f33f933fb36f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7336 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6886 r) rfl
  let h11 := neg h (eq6872 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6637 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6556 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 6 9 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_5_us r 0 h17)
    (cut0_9_5_6s r h10)
    (cut0_7_5_9s r h11)
    (cut0_5_z_7s r 5 h16)
    (cut6_0_z_us r 0 5 h20)
    (cut6_9_z_us r 0 6 h19)
    (cut6_7_z_9s r 0 h7)
    (cut6_5_z_7s r 0 h12)
    (cut9_0_z_up r 6 5 h21)
    (cut9_6_z_up r 6 0 h23)
    (cut9_7_z_up r 6 9 h24)
    (cut9_5_z_up r 6 7 h22)
    (cut7_0_9_us r 5 h14)
    (cut7_6_9_us r 0 h6)
    (cut7_9_z_us r 9 6 h18)
    (cut7_5_9_us r 7 h8)
    (cut5_0_7_us r 5 h15)
    (cut5_6_7_us r 0 h13)
    (cut5_9_7_6s r h5)
    (cut5_7_z_9s r 7 h9)

theorem seed24382 (r : Model) : Yes (asgn r) (seeds 24382) :=
  moveClause r 24382 (sparseMask 0x51018e01ab01c00791079e07c1084a0856086d08ee08f6090109610969096e0bc73133313b317333df33f933fb33fd3483) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6954 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 9 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_8_us r 0 h12)
    (cut0_9_8_6s r h6)
    (cut0_7_8_9s r h5)
    (cut0_8_z_7s r 8 h10)
    (cut6_0_z_8s r 0 h11)
    (cut6_9_z_us r 0 6 h14)
    (cut6_7_z_9s r 0 h8)
    (cut6_8_z_7s r 0 h9)
    (cut9_0_z_up r 6 8 h18)
    (cut9_6_z_up r 6 0 h19)
    (cut9_7_z_up r 6 9 h21)
    (cut9_8_z_up r 6 7 h23)
    (cut7_0_9_8p r h17)
    (cut7_6_9_us r 0 h7)
    (cut7_9_z_us r 9 6 h13)
    (cut7_8_9_up r 7 h22)
    (cut8_0_z_us r 7 8 h16)
    (cut8_6_z_us r 7 0 h15)
    (cut8_9_z_up r 7 6 h24)
    (cut8_7_z_9p r 7 h20)

theorem seed24383 (r : Model) : Yes (asgn r) (seeds 24383) :=
  moveClause r 24383 (sparseMask 0x16d01aa01c0041304d804ea07030790079e087308f609010961096e09e90bc73097309d313f31b732733275329333ff36af) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7299 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 9 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h15)
    (cut0_9_z_6s r 3 h11)
    (cut0_8_z_9s r 3 h10)
    (cut0_3_z_8s r 3 h13)
    (cut6_0_z_us r 0 3 h16)
    (cut6_9_z_us r 0 6 h14)
    (cut6_8_z_9s r 0 h6)
    (cut6_3_z_8s r 0 h8)
    (cut9_0_z_up r 6 3 h18)
    (cut9_6_z_up r 6 0 h22)
    (cut9_8_z_up r 6 9 h23)
    (cut9_3_z_up r 6 8 h20)
    (cut8_0_9_up r 3 h17)
    (cut8_6_9_up r 0 h21)
    (cut8_9_z_up r 9 6 h24)
    (cut8_3_9_up r 8 h19)
    (cut3_0_8_us r 3 h12)
    (cut3_6_8_us r 0 h9)
    (cut3_9_8_6s r h5)
    (cut3_8_z_9s r 8 h7)

theorem seed24384 (r : Model) : Yes (asgn r) (seeds 24384) :=
  moveClause r 24384 (sparseMask 0x4701aa01c00790079e07bb084a0856087308ee08f6090109610968096e0bc7312931313171317933eb33ed33f733ff344f) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6995 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6951 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := pos h (eq214 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 9 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_7_us r 0 h13)
    (cut0_9_7_6s r h7)
    (cut0_8_7_9s r h5)
    (cut0_7_z_8s r 7 h11)
    (cut6_0_z_7s r 0 h12)
    (cut6_9_z_us r 0 6 h14)
    (cut6_8_z_9s r 0 h6)
    (cut6_7_z_8s r 0 h9)
    (cut9_0_z_up r 6 7 h16)
    (cut9_6_z_up r 6 0 h18)
    (cut9_8_z_up r 6 9 h22)
    (cut9_7_z_up r 6 8 h20)
    (cut8_0_9_up r 7 h15)
    (cut8_6_9_up r 0 h17)
    (cut8_9_z_up r 9 6 h24)
    (cut8_7_9_up r 8 h19)
    (cut7_0_8_us r 7 h10)
    (cut7_6_8_us r 0 h8)
    (cut7_9_8_up r 6 h23)
    (cut7_8_z_9p r 8 h21)

theorem seed24385 (r : Model) : Yes (asgn r) (seeds 24385) :=
  moveClause r 24385 (sparseMask 0x650790079e087308f609010961096e097d0bc73147314f31c133f533ff340134a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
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
  fiveTest r.q 0 6 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h11)
    (cut0_9_10_6s r h6)
    (cut0_8_10_9s r h5)
    (cut0_10_z_8s r 10 h9)
    (cut6_0_z_10s r 0 h10)
    (cut6_9_z_us r 0 6 h12)
    (cut6_8_z_9s r 0 h7)
    (cut6_10_z_8s r 0 h8)
    (cut9_0_z_10p r 6)
    (cut9_6_z_up r 6 0 h14)
    (cut9_8_z_up r 6 9 h15)
    (cut9_10_z_up r 6 8)
    (cut8_0_9_10p r )
    (cut8_6_9_up r 0 h13)
    (cut8_9_z_up r 9 6 h16)
    (cut8_10_9_up r 8)
    (cut10_0_z_up r 8 10)
    (cut10_6_z_up r 8 0)
    (cut10_9_z_up r 8 6)
    (cut10_8_z_up r 8 9)

theorem seed24386 (r : Model) : Yes (asgn r) (seeds 24386) :=
  moveClause r 24386 (sparseMask 0x16d01c0041f0703079e09010961098109e90bc730af30b5313f31f5329532a332a5340336cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6782 r) rfl
  let h8 := neg h (eq6781 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 9 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h15)
    (cut0_9_z_6s r 3 h11)
    (cut0_10_z_9s r 3 h10)
    (cut0_3_z_10s r 3 h13)
    (cut6_0_z_us r 0 3 h16)
    (cut6_9_z_us r 0 6 h14)
    (cut6_10_z_9s r 0 h6)
    (cut6_3_z_10s r 0 h7)
    (cut9_0_z_up r 6 3 h17)
    (cut9_6_z_up r 6 0 h18)
    (cut9_10_z_up r 6 9)
    (cut9_3_z_10p r 6)
    (cut10_0_z_up r 9 3)
    (cut10_6_z_up r 9 0)
    (cut10_9_z_up r 9 6)
    (cut10_3_z_up r 9 10)
    (cut3_0_10_us r 3 h12)
    (cut3_6_10_us r 0 h8)
    (cut3_9_10_6s r h5)
    (cut3_10_z_9s r 10 h9)

theorem seed24387 (r : Model) : Yes (asgn r) (seeds 24387) :=
  moveClause r 24387 (sparseMask 0x16d01c005270703079e09010961098109fd0bc730cb30cd313f31f532f132f732f9340336f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6824 r) rfl
  let h8 := neg h (eq6823 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 9 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h15)
    (cut0_9_z_6s r 4 h11)
    (cut0_10_z_9s r 4 h10)
    (cut0_4_z_10s r 4 h13)
    (cut6_0_z_us r 0 4 h16)
    (cut6_9_z_us r 0 6 h14)
    (cut6_10_z_9s r 0 h6)
    (cut6_4_z_10s r 0 h7)
    (cut9_0_z_up r 6 4 h17)
    (cut9_6_z_up r 6 0 h18)
    (cut9_10_z_up r 6 9)
    (cut9_4_z_10p r 6)
    (cut10_0_z_up r 9 4)
    (cut10_6_z_up r 9 0)
    (cut10_9_z_up r 9 6)
    (cut10_4_z_up r 9 10)
    (cut4_0_10_us r 4 h12)
    (cut4_6_10_us r 0 h8)
    (cut4_9_10_6s r h5)
    (cut4_10_z_9s r 10 h9)

theorem seed24388 (r : Model) : Yes (asgn r) (seeds 24388) :=
  moveClause r 24388 (sparseMask 0x33016d01c00621079e0901096109810bc730e13107310f33753387338b338d33993403370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6904 r) rfl
  let h8 := neg h (eq6898 r) rfl
  let h9 := neg h (eq6897 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6886 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq184 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 9 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_5_us r 0 h14)
    (cut0_9_5_6s r h11)
    (cut0_10_5_9s r h7)
    (cut0_5_z_10s r 5 h13)
    (cut6_0_z_us r 0 5 h16)
    (cut6_9_z_us r 0 6 h15)
    (cut6_10_z_9s r 0 h6)
    (cut6_5_z_10s r 0 h8)
    (cut9_0_z_up r 6 5 h17)
    (cut9_6_z_up r 6 0 h18)
    (cut9_10_z_up r 6 9)
    (cut9_5_z_10p r 6)
    (cut10_0_z_up r 9 5)
    (cut10_6_z_up r 9 0)
    (cut10_9_z_up r 9 6)
    (cut10_5_z_up r 9 10)
    (cut5_0_10_us r 5 h12)
    (cut5_6_10_us r 0 h9)
    (cut5_9_10_6s r h5)
    (cut5_10_z_9s r 10 h10)

theorem seed24389 (r : Model) : Yes (asgn r) (seeds 24389) :=
  moveClause r 24389 (sparseMask 0x5101a601c0078e079e08790901096109810bc73133313b31bf33fd3403340d3489) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7024 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6954 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq1202 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq968 r) rfl
  let h16 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 9 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_8_us r 0 h11)
    (cut0_9_8_6s r h8)
    (cut0_10_8_9s r h5)
    (cut0_8_z_10s r 8 h9)
    (cut6_0_z_8s r 0 h10)
    (cut6_9_z_us r 0 6 h12)
    (cut6_10_z_9s r 0 h7)
    (cut6_8_z_10s r 0 h6)
    (cut9_0_z_up r 6 8 h14)
    (cut9_6_z_up r 6 0 h16)
    (cut9_10_z_up r 6 9)
    (cut9_8_z_10p r 6)
    (cut10_0_z_up r 9 8)
    (cut10_6_z_up r 9 0)
    (cut10_9_z_up r 9 6)
    (cut10_8_z_up r 9 10)
    (cut8_0_10_up r 8 h13)
    (cut8_6_10_up r 0 h15)
    (cut8_9_10_up r 6)
    (cut8_10_z_9p r 10)

theorem seed24390 (r : Model) : Yes (asgn r) (seeds 24390) :=
  moveClause r 24390 (sparseMask 0xa3016d01fd031503a70703072f097509c709d109e30bc730ab30b13149314b314d3213321732973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1267 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6711 r) rfl
  let h8 := neg h (eq6709 r) rfl
  let h9 := neg h (eq6610 r) rfl
  let h10 := neg h (eq6609 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq469 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 6 10 1 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_z_us r 2 0 h16)
    (cut0_10_z_6s r 2 h11)
    (cut0_1_z_10s r 2 h13)
    (cut0_2_z_us r 2 1 h18)
    (cut6_0_z_us r 0 2 h19)
    (cut6_10_z_us r 0 6 h14)
    (cut6_1_z_10s r 0 h7)
    (cut6_2_z_us r 0 1 h17)
    (cut10_0_z_up r 6 2)
    (cut10_6_z_up r 6 0)
    (cut10_1_z_up r 6 10)
    (cut10_2_z_up r 6 1)
    (cut1_0_10_us r 2 h12)
    (cut1_6_10_us r 0 h8)
    (cut1_10_z_6s r 10 h10)
    (cut1_2_10_us r 1 h6)
    (cut2_0_z_us r 1 2 h20)
    (cut2_6_z_us r 1 0 h15)
    (cut2_10_z_6s r 1 h9)
    (cut2_1_z_10s r 1 h5)

theorem seed24391 (r : Model) : Yes (asgn r) (seeds 24391) :=
  moveClause r 24391 (sparseMask 0xdd016d01fd042304af07030745097509c709e909f90bc730ab30b13149314b31fb31ff32133217324f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1278 r) rfl
  let h5 := neg h (eq6739 r) rfl
  let h6 := neg h (eq6711 r) rfl
  let h7 := neg h (eq6709 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6609 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 6 10 1 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_z_us r 3 0 h16)
    (cut0_10_z_6s r 3 h11)
    (cut0_1_z_10s r 3 h13)
    (cut0_3_z_us r 3 1 h18)
    (cut6_0_z_us r 0 3 h19)
    (cut6_10_z_us r 0 6 h14)
    (cut6_1_z_10s r 0 h6)
    (cut6_3_z_us r 0 1 h17)
    (cut10_0_z_up r 6 3)
    (cut10_6_z_up r 6 0)
    (cut10_1_z_up r 6 10)
    (cut10_3_z_up r 6 1)
    (cut1_0_10_us r 3 h12)
    (cut1_6_10_us r 0 h7)
    (cut1_10_z_6s r 10 h10)
    (cut1_3_10_us r 1 h9)
    (cut3_0_z_us r 1 3 h20)
    (cut3_6_z_us r 1 0 h15)
    (cut3_10_z_6s r 1 h5)
    (cut3_1_z_10s r 1 h8)

theorem seed24392 (r : Model) : Yes (asgn r) (seeds 24392) :=
  moveClause r 24392 (sparseMask 0x69016d02010299031107030719097509c70a4f0a5f0bc730ad30b33149314b314d3215321932973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6712 r) rfl
  let h8 := neg h (eq6710 r) rfl
  let h9 := neg h (eq6610 r) rfl
  let h10 := neg h (eq6609 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq334 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 6 10 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h16)
    (cut0_10_z_6s r 1 h11)
    (cut0_2_z_10s r 1 h13)
    (cut0_1_z_us r 1 2 h18)
    (cut6_0_z_us r 0 1 h19)
    (cut6_10_z_us r 0 6 h14)
    (cut6_2_z_10s r 0 h7)
    (cut6_1_z_us r 0 2 h17)
    (cut10_0_z_up r 6 1)
    (cut10_6_z_up r 6 0)
    (cut10_2_z_up r 6 10)
    (cut10_1_z_up r 6 2)
    (cut2_0_10_us r 1 h12)
    (cut2_6_10_us r 0 h8)
    (cut2_10_z_6s r 10 h9)
    (cut2_1_10_us r 2 h5)
    (cut1_0_z_us r 2 1 h20)
    (cut1_6_z_us r 2 0 h15)
    (cut1_10_z_6s r 2 h10)
    (cut1_2_z_10s r 2 h6)

theorem seed24393 (r : Model) : Yes (asgn r) (seeds 24393) :=
  moveClause r 24393 (sparseMask 0x69016d02010299041f07030719097509c70a4f0ac30bc730af30b53149314b31fb31ff324f32a332a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6782 r) rfl
  let h6 := neg h (eq6781 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6609 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq334 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 6 10 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h16)
    (cut0_10_z_6s r 1 h11)
    (cut0_3_z_10s r 1 h13)
    (cut0_1_z_us r 1 3 h18)
    (cut6_0_z_us r 0 1 h19)
    (cut6_10_z_us r 0 6 h14)
    (cut6_3_z_10s r 0 h5)
    (cut6_1_z_us r 0 3 h17)
    (cut10_0_z_up r 6 1)
    (cut10_6_z_up r 6 0)
    (cut10_3_z_up r 6 10)
    (cut10_1_z_up r 6 3)
    (cut3_0_10_us r 1 h12)
    (cut3_6_10_us r 0 h6)
    (cut3_10_z_6s r 10 h7)
    (cut3_1_10_us r 3 h8)
    (cut1_0_z_us r 3 1 h20)
    (cut1_6_z_us r 3 0 h15)
    (cut1_10_z_6s r 3 h10)
    (cut1_3_z_10s r 3 h9)

theorem seed24394 (r : Model) : Yes (asgn r) (seeds 24394) :=
  moveClause r 24394 (sparseMask 0xa3016d031503a7041f0703072f097509c709d10ad10bc730af30b53149314d31fd3201324f32a332a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6782 r) rfl
  let h6 := neg h (eq6781 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6610 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq469 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 6 10 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h16)
    (cut0_10_z_6s r 2 h11)
    (cut0_3_z_10s r 2 h13)
    (cut0_2_z_us r 2 3 h18)
    (cut6_0_z_us r 0 2 h19)
    (cut6_10_z_us r 0 6 h14)
    (cut6_3_z_10s r 0 h5)
    (cut6_2_z_us r 0 3 h17)
    (cut10_0_z_up r 6 2)
    (cut10_6_z_up r 6 0)
    (cut10_3_z_up r 6 10)
    (cut10_2_z_up r 6 3)
    (cut3_0_10_us r 2 h12)
    (cut3_6_10_us r 0 h6)
    (cut3_10_z_6s r 10 h7)
    (cut3_2_10_us r 3 h8)
    (cut2_0_z_us r 3 2 h20)
    (cut2_6_z_us r 3 0 h15)
    (cut2_10_z_6s r 3 h10)
    (cut2_3_z_10s r 3 h9)

theorem seed24395 (r : Model) : Yes (asgn r) (seeds 24395) :=
  moveClause r 24395 (sparseMask 0x330145016d041f0625069b076f097509c70aed0bc730e1324f329f32a132a332a533273329334d3389) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq6896 r) rfl
  let h6 := neg h (eq6866 r) rfl
  let h7 := neg h (eq6848 r) rfl
  let h8 := neg h (eq6847 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTest r.q 0 6 10 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_5_us r 0 h14)
    (cut0_10_5_6s r h5)
    (cut0_3_5_10s r h8)
    (cut0_5_z_us r 5 3 h18)
    (cut6_0_z_us r 0 5 h19)
    (cut6_10_z_us r 0 6 h15)
    (cut6_3_z_10s r 0 h9)
    (cut6_5_z_us r 0 3 h17)
    (cut10_0_z_up r 6 5)
    (cut10_6_z_up r 6 0)
    (cut10_3_z_up r 6 10)
    (cut10_5_z_up r 6 3)
    (cut3_0_10_5s r h7)
    (cut3_6_10_us r 0 h10)
    (cut3_10_z_6s r 10 h13)
    (cut3_5_10_us r 3 h12)
    (cut5_0_z_us r 3 5 h20)
    (cut5_6_z_us r 3 0 h16)
    (cut5_10_z_6s r 3 h6)
    (cut5_3_z_10s r 3 h11)

theorem seed24396 (r : Model) : Yes (asgn r) (seeds 24396) :=
  moveClause r 24396 (sparseMask 0x5b01c0041f079e09130961097509c70b110bc7313d3145324f32a332a532ad340f348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7028 r) rfl
  let h6 := neg h (eq7027 r) rfl
  let h7 := neg h (eq6963 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 10 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h13)
    (cut0_10_9_6s r h7)
    (cut0_3_9_10s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut6_0_z_9s r 0 h12)
    (cut6_10_z_us r 0 6 h14)
    (cut6_3_z_10s r 0 h9)
    (cut6_9_z_us r 0 3 h15)
    (cut10_0_z_up r 6 9)
    (cut10_6_z_up r 6 0)
    (cut10_3_z_up r 6 10)
    (cut10_9_z_up r 6 3)
    (cut3_0_10_9s r h5)
    (cut3_6_10_us r 0 h10)
    (cut3_10_z_6s r 10 h11)
    (cut3_9_10_us r 3 h8)
    (cut9_0_z_up r 3 9 h17)
    (cut9_6_z_up r 3 0 h18)
    (cut9_10_z_up r 3 6)
    (cut9_3_z_10p r 3)

theorem seed24397 (r : Model) : Yes (asgn r) (seeds 24397) :=
  moveClause r 24397 (sparseMask 0x69016d02010299052707030719097509c70a4f0b250bc730cb30cd3149314b3203320732c332f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1428 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6609 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq334 r) rfl
  let h18 := neg h (eq258 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq54 r) rfl
  fiveTest r.q 0 6 10 4 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h16)
    (cut0_10_z_6s r 1 h11)
    (cut0_4_z_10s r 1 h13)
    (cut0_1_z_us r 1 4 h18)
    (cut6_0_z_us r 0 1 h19)
    (cut6_10_z_us r 0 6 h14)
    (cut6_4_z_10s r 0 h5)
    (cut6_1_z_us r 0 4 h17)
    (cut10_0_z_up r 6 1)
    (cut10_6_z_up r 6 0)
    (cut10_4_z_up r 6 10)
    (cut10_1_z_up r 6 4)
    (cut4_0_10_us r 1 h12)
    (cut4_6_10_us r 0 h6)
    (cut4_10_z_6s r 10 h7)
    (cut4_1_10_us r 4 h8)
    (cut1_0_z_us r 4 1 h20)
    (cut1_6_z_us r 4 0 h15)
    (cut1_10_z_6s r 4 h10)
    (cut1_4_z_10s r 4 h9)

theorem seed24398 (r : Model) : Yes (asgn r) (seeds 24398) :=
  moveClause r 24398 (sparseMask 0xa3016d031503a705270703072f097509c709d10b330bc730cb30cd3149314d3205320932c332f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6610 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq469 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq83 r) rfl
  fiveTest r.q 0 6 10 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h16)
    (cut0_10_z_6s r 2 h11)
    (cut0_4_z_10s r 2 h13)
    (cut0_2_z_us r 2 4 h18)
    (cut6_0_z_us r 0 2 h19)
    (cut6_10_z_us r 0 6 h14)
    (cut6_4_z_10s r 0 h5)
    (cut6_2_z_us r 0 4 h17)
    (cut10_0_z_up r 6 2)
    (cut10_6_z_up r 6 0)
    (cut10_4_z_up r 6 10)
    (cut10_2_z_up r 6 4)
    (cut4_0_10_us r 2 h12)
    (cut4_6_10_us r 0 h6)
    (cut4_10_z_6s r 10 h7)
    (cut4_2_10_us r 4 h8)
    (cut2_0_z_us r 4 2 h20)
    (cut2_6_z_us r 4 0 h15)
    (cut2_10_z_6s r 4 h10)
    (cut2_4_z_10s r 4 h9)

theorem seed24399 (r : Model) : Yes (asgn r) (seeds 24399) :=
  moveClause r 24399 (sparseMask 0xdd016d042304af052707030745097509c709e90b410bc730cb30cd3149324f329b329d32c332f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq184 r) rfl
  let h20 := neg h (eq112 r) rfl
  fiveTest r.q 0 6 10 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h16)
    (cut0_10_z_6s r 3 h11)
    (cut0_4_z_10s r 3 h13)
    (cut0_3_z_us r 3 4 h18)
    (cut6_0_z_us r 0 3 h19)
    (cut6_10_z_us r 0 6 h14)
    (cut6_4_z_10s r 0 h5)
    (cut6_3_z_us r 0 4 h17)
    (cut10_0_z_up r 6 3)
    (cut10_6_z_up r 6 0)
    (cut10_4_z_up r 6 10)
    (cut10_3_z_up r 6 4)
    (cut4_0_10_us r 3 h12)
    (cut4_6_10_us r 0 h6)
    (cut4_10_z_6s r 10 h7)
    (cut4_3_10_us r 4 h8)
    (cut3_0_z_us r 4 3 h20)
    (cut3_6_z_us r 4 0 h15)
    (cut3_10_z_6s r 4 h10)
    (cut3_4_z_10s r 4 h9)

theorem seed24400 (r : Model) : Yes (asgn r) (seeds 24400) :=
  moveClause r 24400 (sparseMask 0x16d01df029906210703097509c70a4f0bc7306f307530e33107310f3149320b320f334d338b338d34f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq7076 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6707 r) rfl
  let h10 := neg h (eq6705 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq6502 r) rfl
  let h16 := neg h (eq6499 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 10 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h18)
    (cut0_10_z_6s r 1 h11)
    (cut0_5_z_10s r 1 h13)
    (cut0_1_z_5s r 1 h16)
    (cut6_0_z_us r 0 1 h20)
    (cut6_10_z_us r 0 6 h17)
    (cut6_5_z_10s r 0 h6)
    (cut6_1_z_us r 0 5 h19)
    (cut10_0_z_up r 6 1)
    (cut10_6_z_up r 6 0)
    (cut10_5_z_up r 6 10)
    (cut10_1_z_up r 6 5)
    (cut5_0_10_us r 1 h12)
    (cut5_6_10_us r 0 h7)
    (cut5_10_z_6s r 10 h8)
    (cut5_1_10_us r 5 h9)
    (cut1_0_5_us r 1 h15)
    (cut1_6_5_us r 0 h14)
    (cut1_10_5_6s r h5)
    (cut1_5_z_10s r 5 h10)

theorem seed24401 (r : Model) : Yes (asgn r) (seeds 24401) :=
  moveClause r 24401 (sparseMask 0x16d02f303a706210703097509c709d10bc73071307730e53107310f3149320d3211334d338b338d3551) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7124 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6706 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6575 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq6503 r) rfl
  let h16 := neg h (eq6500 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 10 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h18)
    (cut0_10_z_6s r 2 h11)
    (cut0_5_z_10s r 2 h13)
    (cut0_2_z_5s r 2 h16)
    (cut6_0_z_us r 0 2 h20)
    (cut6_10_z_us r 0 6 h17)
    (cut6_5_z_10s r 0 h6)
    (cut6_2_z_us r 0 5 h19)
    (cut10_0_z_up r 6 2)
    (cut10_6_z_up r 6 0)
    (cut10_5_z_up r 6 10)
    (cut10_2_z_up r 6 5)
    (cut5_0_10_us r 2 h12)
    (cut5_6_10_us r 0 h7)
    (cut5_10_z_6s r 10 h8)
    (cut5_2_10_us r 5 h9)
    (cut2_0_5_us r 2 h15)
    (cut2_6_5_us r 0 h14)
    (cut2_10_5_6s r h5)
    (cut2_5_z_10s r 5 h10)

theorem seed24402 (r : Model) : Yes (asgn r) (seeds 24402) :=
  moveClause r 24402 (sparseMask 0x5101ab062106be0791086508e3097509c709d00bc730f53133313b334d338b338d3397340b34773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7016 r) rfl
  let h6 := neg h (eq7015 r) rfl
  let h7 := neg h (eq6961 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 10 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_8_us r 0 h13)
    (cut0_10_8_6s r h7)
    (cut0_5_8_10s r h6)
    (cut0_8_z_5s r 8 h14)
    (cut6_0_z_8s r 0 h12)
    (cut6_10_z_us r 0 6 h15)
    (cut6_5_z_10s r 0 h9)
    (cut6_8_z_us r 0 5 h16)
    (cut10_0_z_up r 6 8)
    (cut10_6_z_up r 6 0)
    (cut10_5_z_up r 6 10)
    (cut10_8_z_up r 6 5)
    (cut5_0_10_8s r h5)
    (cut5_6_10_us r 0 h10)
    (cut5_10_z_6s r 10 h11)
    (cut5_8_10_us r 5 h8)
    (cut8_0_z_us r 5 8 h18)
    (cut8_6_z_us r 5 0 h17)
    (cut8_10_z_up r 5 6 h20)
    (cut8_5_z_10p r 5 h19)

theorem seed24403 (r : Model) : Yes (asgn r) (seeds 24403) :=
  moveClause r 24403 (sparseMask 0x16d01eb070307c7097509c709cd0a4f0bc73087308d31493169316d3185318d321b321f34073409360b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7217 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6608 r) rfl
  let h15 := neg h (eq6514 r) rfl
  let h16 := neg h (eq6511 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 10 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h19)
    (cut0_10_z_6s r 1 h14)
    (cut0_7_z_10s r 1 h11)
    (cut0_1_z_7s r 1 h16)
    (cut6_0_z_us r 0 1 h20)
    (cut6_10_z_us r 0 6 h18)
    (cut6_7_z_10s r 0 h7)
    (cut6_1_z_7s r 0 h12)
    (cut10_0_z_up r 6 1)
    (cut10_6_z_up r 6 0)
    (cut10_7_z_up r 6 10)
    (cut10_1_z_up r 6 7)
    (cut7_0_10_us r 1 h10)
    (cut7_6_10_us r 0 h6)
    (cut7_10_z_us r 10 6 h17)
    (cut7_1_10_us r 7 h8)
    (cut1_0_7_us r 1 h15)
    (cut1_6_7_us r 0 h13)
    (cut1_10_7_6s r h5)
    (cut1_7_z_10s r 7 h9)

theorem seed24404 (r : Model) : Yes (asgn r) (seeds 24404) :=
  moveClause r 24404 (sparseMask 0x16d02ff070307c7097509c709cd09d10bc73089308f3149316b316f3185318d321d322134073409365f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7259 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6608 r) rfl
  let h15 := neg h (eq6515 r) rfl
  let h16 := neg h (eq6512 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 10 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h19)
    (cut0_10_z_6s r 2 h14)
    (cut0_7_z_10s r 2 h11)
    (cut0_2_z_7s r 2 h16)
    (cut6_0_z_us r 0 2 h20)
    (cut6_10_z_us r 0 6 h18)
    (cut6_7_z_10s r 0 h7)
    (cut6_2_z_7s r 0 h12)
    (cut10_0_z_up r 6 2)
    (cut10_6_z_up r 6 0)
    (cut10_7_z_up r 6 10)
    (cut10_2_z_up r 6 7)
    (cut7_0_10_us r 2 h10)
    (cut7_6_10_us r 0 h6)
    (cut7_10_z_us r 10 6 h17)
    (cut7_2_10_us r 7 h8)
    (cut2_0_7_us r 2 h15)
    (cut2_6_7_us r 0 h13)
    (cut2_10_7_6s r h5)
    (cut2_7_z_10s r 7 h9)

theorem seed24405 (r : Model) : Yes (asgn r) (seeds 24405) :=
  moveClause r 24405 (sparseMask 0x16d0515070307c7097509c709cd09fd0bc730bf30c131493185318d32c932cb32fb32fd3407340936d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7319 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6608 r) rfl
  let h15 := neg h (eq6540 r) rfl
  let h16 := neg h (eq6539 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 10 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h19)
    (cut0_10_z_6s r 4 h14)
    (cut0_7_z_10s r 4 h13)
    (cut0_4_z_7s r 4 h16)
    (cut6_0_z_us r 0 4 h20)
    (cut6_10_z_us r 0 6 h18)
    (cut6_7_z_10s r 0 h7)
    (cut6_4_z_7s r 0 h10)
    (cut10_0_z_up r 6 4)
    (cut10_6_z_up r 6 0)
    (cut10_7_z_up r 6 10)
    (cut10_4_z_up r 6 7)
    (cut7_0_10_us r 4 h12)
    (cut7_6_10_us r 0 h6)
    (cut7_10_z_us r 10 6 h17)
    (cut7_4_10_us r 7 h8)
    (cut4_0_7_us r 4 h15)
    (cut4_6_7_us r 0 h11)
    (cut4_10_7_6s r h5)
    (cut4_7_z_10s r 7 h9)

theorem seed24406 (r : Model) : Yes (asgn r) (seeds 24406) :=
  moveClause r 24406 (sparseMask 0x33016d060f07c7097509c709cd0bc730e130e930f1318d33513353335d3389339133933407340936fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7337 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6896 r) rfl
  let h11 := neg h (eq6874 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6642 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq6556 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 10 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_5_us r 0 h17)
    (cut0_10_5_6s r h10)
    (cut0_7_5_10s r h11)
    (cut0_5_z_7s r 5 h16)
    (cut6_0_z_us r 0 5 h20)
    (cut6_10_z_us r 0 6 h19)
    (cut6_7_z_10s r 0 h7)
    (cut6_5_z_7s r 0 h12)
    (cut10_0_z_up r 6 5)
    (cut10_6_z_up r 6 0)
    (cut10_7_z_up r 6 10)
    (cut10_5_z_up r 6 7)
    (cut7_0_10_us r 5 h14)
    (cut7_6_10_us r 0 h6)
    (cut7_10_z_us r 10 6 h18)
    (cut7_5_10_us r 7 h8)
    (cut5_0_7_us r 5 h15)
    (cut5_6_7_us r 0 h13)
    (cut5_10_7_6s r h5)
    (cut5_7_z_10s r 7 h9)

theorem seed24407 (r : Model) : Yes (asgn r) (seeds 24407) :=
  moveClause r 24407 (sparseMask 0x51018a01ab079107c70848086d08ec097509c709cd09d00bc73133313b317333df34073409340b3485) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6961 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6629 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_8_us r 0 h12)
    (cut0_10_8_6s r h6)
    (cut0_7_8_10s r h5)
    (cut0_8_z_7s r 8 h10)
    (cut6_0_z_8s r 0 h11)
    (cut6_10_z_us r 0 6 h14)
    (cut6_7_z_10s r 0 h8)
    (cut6_8_z_7s r 0 h9)
    (cut10_0_z_up r 6 8)
    (cut10_6_z_up r 6 0)
    (cut10_7_z_up r 6 10)
    (cut10_8_z_up r 6 7)
    (cut7_0_10_8p r h17)
    (cut7_6_10_us r 0 h7)
    (cut7_10_z_us r 10 6 h13)
    (cut7_8_10_up r 7 h19)
    (cut8_0_z_us r 7 8 h16)
    (cut8_6_z_us r 7 0 h15)
    (cut8_10_z_up r 7 6 h20)
    (cut8_7_z_10p r 7 h18)

theorem seed24408 (r : Model) : Yes (asgn r) (seeds 24408) :=
  moveClause r 24408 (sparseMask 0x5b018601c0079e07c709050966097509c709cd0bc7313d3145317d33e334073409340f349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6963 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6634 r) rfl
  let h11 := neg h (eq6606 r) rfl
  let h12 := neg h (eq6602 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 0 6 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h12)
    (cut0_10_9_6s r h6)
    (cut0_7_9_10s r h5)
    (cut0_9_z_7s r 9 h10)
    (cut6_0_z_9s r 0 h11)
    (cut6_10_z_us r 0 6 h14)
    (cut6_7_z_10s r 0 h8)
    (cut6_9_z_7s r 0 h9)
    (cut10_0_z_up r 6 9)
    (cut10_6_z_up r 6 0)
    (cut10_7_z_up r 6 10)
    (cut10_9_z_up r 6 7)
    (cut7_0_10_9p r h15)
    (cut7_6_10_us r 0 h7)
    (cut7_10_z_us r 10 6 h13)
    (cut7_9_10_up r 7 h18)
    (cut9_0_z_up r 7 9 h16)
    (cut9_6_z_up r 7 0 h17)
    (cut9_10_z_up r 7 6)
    (cut9_7_z_10p r 7)

theorem seed24409 (r : Model) : Yes (asgn r) (seeds 24409) :=
  moveClause r 24409 (sparseMask 0x16d01a601f102c00703078e0879097509c709d00a4f0bc730933099314931a731ab31bf3223340d3621) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq7228 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 10 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h15)
    (cut0_10_z_6s r 1 h11)
    (cut0_8_z_10s r 1 h8)
    (cut0_1_z_8s r 1 h13)
    (cut6_0_z_us r 0 1 h16)
    (cut6_10_z_us r 0 6 h14)
    (cut6_8_z_10s r 0 h6)
    (cut6_1_z_8s r 0 h9)
    (cut10_0_z_up r 6 1)
    (cut10_6_z_up r 6 0)
    (cut10_8_z_up r 6 10)
    (cut10_1_z_up r 6 8)
    (cut8_0_10_up r 1 h17)
    (cut8_6_10_up r 0 h19)
    (cut8_10_z_up r 10 6 h20)
    (cut8_1_10_up r 8 h18)
    (cut1_0_8_us r 1 h12)
    (cut1_6_8_us r 0 h10)
    (cut1_10_8_6s r h5)
    (cut1_8_z_10s r 8 h7)

theorem seed24410 (r : Model) : Yes (asgn r) (seeds 24410) :=
  moveClause r 24410 (sparseMask 0x16d01a6030503ce0703078e0879097509c709d009d10bc73095309b314931a931ad31bf3225340d3671) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7268 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6658 r) rfl
  let h10 := neg h (eq6656 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 10 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h15)
    (cut0_10_z_6s r 2 h11)
    (cut0_8_z_10s r 2 h8)
    (cut0_2_z_8s r 2 h13)
    (cut6_0_z_us r 0 2 h16)
    (cut6_10_z_us r 0 6 h14)
    (cut6_8_z_10s r 0 h6)
    (cut6_2_z_8s r 0 h9)
    (cut10_0_z_up r 6 2)
    (cut10_6_z_up r 6 0)
    (cut10_8_z_up r 6 10)
    (cut10_2_z_up r 6 8)
    (cut8_0_10_up r 2 h17)
    (cut8_6_10_up r 0 h19)
    (cut8_10_z_up r 10 6 h20)
    (cut8_2_10_up r 8 h18)
    (cut2_0_8_us r 2 h12)
    (cut2_6_8_us r 0 h10)
    (cut2_10_8_6s r h5)
    (cut2_8_z_10s r 8 h7)

theorem seed24411 (r : Model) : Yes (asgn r) (seeds 24411) :=
  moveClause r 24411 (sparseMask 0x16d01a6051b05d80703078e0879097509c709d009fd0bc730c330c5314931bf32d732d932ff340d36e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7324 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 10 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h15)
    (cut0_10_z_6s r 4 h11)
    (cut0_8_z_10s r 4 h10)
    (cut0_4_z_8s r 4 h13)
    (cut6_0_z_us r 0 4 h16)
    (cut6_10_z_us r 0 6 h14)
    (cut6_8_z_10s r 0 h6)
    (cut6_4_z_8s r 0 h8)
    (cut10_0_z_up r 6 4)
    (cut10_6_z_up r 6 0)
    (cut10_8_z_up r 6 10)
    (cut10_4_z_up r 6 8)
    (cut8_0_10_up r 4 h17)
    (cut8_6_10_up r 0 h19)
    (cut8_10_z_up r 10 6 h20)
    (cut8_4_10_up r 8 h18)
    (cut4_0_8_us r 4 h12)
    (cut4_6_8_us r 0 h9)
    (cut4_10_8_6s r h5)
    (cut4_8_z_10s r 8 h7)

theorem seed24412 (r : Model) : Yes (asgn r) (seeds 24412) :=
  moveClause r 24412 (sparseMask 0x4701a6078e07bb0848087908ec097509c709cc09d00bc7312931313171317933eb33ed3405340d3451) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6996 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6958 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq212 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_7_us r 0 h13)
    (cut0_10_7_6s r h7)
    (cut0_8_7_10s r h5)
    (cut0_7_z_8s r 7 h11)
    (cut6_0_z_7s r 0 h12)
    (cut6_10_z_us r 0 6 h14)
    (cut6_8_z_10s r 0 h6)
    (cut6_7_z_8s r 0 h9)
    (cut10_0_z_up r 6 7)
    (cut10_6_z_up r 6 0)
    (cut10_8_z_up r 6 10)
    (cut10_7_z_up r 6 8)
    (cut8_0_10_up r 7 h15)
    (cut8_6_10_up r 0 h16)
    (cut8_10_z_up r 10 6 h20)
    (cut8_7_10_up r 8 h17)
    (cut7_0_8_us r 7 h10)
    (cut7_6_8_us r 0 h8)
    (cut7_10_8_up r 6 h19)
    (cut7_8_z_10p r 8 h18)

theorem seed24413 (r : Model) : Yes (asgn r) (seeds 24413) :=
  moveClause r 24413 (sparseMask 0x5b01c0078e079e08790909097509c709d00bc7313d314531b933f1340d340f34a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq6963 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := pos h (eq225 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h11)
    (cut0_10_9_6s r h6)
    (cut0_8_9_10s r h5)
    (cut0_9_z_8s r 9 h9)
    (cut6_0_z_9s r 0 h10)
    (cut6_10_z_us r 0 6 h12)
    (cut6_8_z_10s r 0 h7)
    (cut6_9_z_8s r 0 h8)
    (cut10_0_z_up r 6 9)
    (cut10_6_z_up r 6 0)
    (cut10_8_z_up r 6 10)
    (cut10_9_z_up r 6 8)
    (cut8_0_10_9p r )
    (cut8_6_10_up r 0 h14)
    (cut8_10_z_up r 10 6 h16)
    (cut8_9_10_up r 8)
    (cut9_0_z_up r 8 9 h13)
    (cut9_6_z_up r 8 0 h15)
    (cut9_10_z_up r 8 6)
    (cut9_8_z_10p r 8)

theorem seed24414 (r : Model) : Yes (asgn r) (seeds 24414) :=
  moveClause r 24414 (sparseMask 0x16d01f70703090f097509c70a4f0bc7309f30a5314931df31e331f3322734113637) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq253 r) rfl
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
  fiveTest r.q 0 6 10 9 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h15)
    (cut0_10_z_6s r 1 h11)
    (cut0_9_z_10s r 1 h8)
    (cut0_1_z_9s r 1 h13)
    (cut6_0_z_us r 0 1 h16)
    (cut6_10_z_us r 0 6 h14)
    (cut6_9_z_10s r 0 h6)
    (cut6_1_z_9s r 0 h9)
    (cut10_0_z_up r 6 1)
    (cut10_6_z_up r 6 0)
    (cut10_9_z_up r 6 10)
    (cut10_1_z_up r 6 9)
    (cut9_0_10_up r 1)
    (cut9_6_10_up r 0)
    (cut9_10_z_up r 10 6)
    (cut9_1_10_up r 9)
    (cut1_0_9_us r 1 h12)
    (cut1_6_9_us r 0 h10)
    (cut1_10_9_6s r h5)
    (cut1_9_z_10s r 9 h7)

theorem seed24415 (r : Model) : Yes (asgn r) (seeds 24415) :=
  moveClause r 24415 (sparseMask 0x16d030b0703090f097509c709d10bc730a130a7314931e131e531f3322934113683) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7277 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6684 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 10 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h15)
    (cut0_10_z_6s r 2 h11)
    (cut0_9_z_10s r 2 h8)
    (cut0_2_z_9s r 2 h13)
    (cut6_0_z_us r 0 2 h16)
    (cut6_10_z_us r 0 6 h14)
    (cut6_9_z_10s r 0 h6)
    (cut6_2_z_9s r 0 h9)
    (cut10_0_z_up r 6 2)
    (cut10_6_z_up r 6 0)
    (cut10_9_z_up r 6 10)
    (cut10_2_z_up r 6 9)
    (cut9_0_10_up r 2)
    (cut9_6_10_up r 0)
    (cut9_10_z_up r 10 6)
    (cut9_2_10_up r 9)
    (cut2_0_9_us r 2 h12)
    (cut2_6_9_us r 0 h10)
    (cut2_10_9_6s r h5)
    (cut2_9_z_10s r 9 h7)

theorem seed24416 (r : Model) : Yes (asgn r) (seeds 24416) :=
  moveClause r 24416 (sparseMask 0x16d04190703090f097509c709e90bc730a330a9314931f3328b328d32ad341136bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7307 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 10 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h15)
    (cut0_10_z_6s r 3 h11)
    (cut0_9_z_10s r 3 h10)
    (cut0_3_z_9s r 3 h13)
    (cut6_0_z_us r 0 3 h16)
    (cut6_10_z_us r 0 6 h14)
    (cut6_9_z_10s r 0 h6)
    (cut6_3_z_9s r 0 h8)
    (cut10_0_z_up r 6 3)
    (cut10_6_z_up r 6 0)
    (cut10_9_z_up r 6 10)
    (cut10_3_z_up r 6 9)
    (cut9_0_10_up r 3)
    (cut9_6_10_up r 0)
    (cut9_10_z_up r 10 6)
    (cut9_3_10_up r 9)
    (cut3_0_9_us r 3 h12)
    (cut3_6_9_us r 0 h9)
    (cut3_10_9_6s r h5)
    (cut3_9_z_10s r 9 h7)

theorem seed24417 (r : Model) : Yes (asgn r) (seeds 24417) :=
  moveClause r 24417 (sparseMask 0x16d05210703090f097509c709fd0bc730c730c9314931f332e732e93301341136eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7329 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq899 r) rfl
  let h16 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 10 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h15)
    (cut0_10_z_6s r 4 h11)
    (cut0_9_z_10s r 4 h10)
    (cut0_4_z_9s r 4 h13)
    (cut6_0_z_us r 0 4 h16)
    (cut6_10_z_us r 0 6 h14)
    (cut6_9_z_10s r 0 h6)
    (cut6_4_z_9s r 0 h8)
    (cut10_0_z_up r 6 4)
    (cut10_6_z_up r 6 0)
    (cut10_9_z_up r 6 10)
    (cut10_4_z_up r 6 9)
    (cut9_0_10_up r 4)
    (cut9_6_10_up r 0)
    (cut9_10_z_up r 10 6)
    (cut9_4_10_up r 9)
    (cut4_0_9_us r 4 h12)
    (cut4_6_9_us r 0 h9)
    (cut4_10_9_6s r h5)
    (cut4_9_z_10s r 9 h7)

theorem seed24418 (r : Model) : Yes (asgn r) (seeds 24418) :=
  moveClause r 24418 (sparseMask 0x4707c1090f0966097509c709ca0bc731293131317b318333f933fb340534113455) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6998 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6958 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 0 6 10 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_7_us r 0 h13)
    (cut0_10_7_6s r h7)
    (cut0_9_7_10s r h5)
    (cut0_7_z_9s r 7 h11)
    (cut6_0_z_7s r 0 h12)
    (cut6_10_z_us r 0 6 h14)
    (cut6_9_z_10s r 0 h6)
    (cut6_7_z_9s r 0 h9)
    (cut10_0_z_up r 6 7)
    (cut10_6_z_up r 6 0)
    (cut10_9_z_up r 6 10)
    (cut10_7_z_up r 6 9)
    (cut9_0_10_up r 7)
    (cut9_6_10_up r 0)
    (cut9_10_z_up r 10 6)
    (cut9_7_10_up r 9)
    (cut7_0_9_us r 7 h10)
    (cut7_6_9_us r 0 h8)
    (cut7_10_9_up r 6 h16)
    (cut7_9_z_10p r 9 h15)

theorem seed24419 (r : Model) : Yes (asgn r) (seeds 24419) :=
  moveClause r 24419 (sparseMask 0x5101ab01eb02af02c303bd03d107df07f3084b087d08a108ef09e30aa90c0b3095309b3171317531793251325334c734c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7056 r) rfl
  let h6 := neg h (eq7055 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6630 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 7 1 2 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h11)
    (cut0_1_8_7s r h6)
    (cut0_2_8_us r 1 h13)
    (cut0_8_z_us r 8 2 h16)
    (cut7_0_z_8s r 0 h9)
    (cut7_1_z_us r 0 7 h23)
    (cut7_2_z_us r 0 1 h21)
    (cut7_8_z_us r 0 2 h14)
    (cut1_0_7_8s r h5)
    (cut1_7_z_us r 7 0 h19)
    (cut1_2_7_us r 1 h8)
    (cut1_8_7_us r 2 h10)
    (cut2_0_z_8s r 1 h12)
    (cut2_7_z_us r 1 0 h18)
    (cut2_1_z_7s r 1 h7)
    (cut2_8_z_us r 1 2 h15)
    (cut8_0_z_us r 2 8 h24)
    (cut8_7_z_us r 2 0 h17)
    (cut8_1_z_us r 2 7 h22)
    (cut8_2_z_us r 2 1 h20)

theorem seed24420 (r : Model) : Yes (asgn r) (seeds 24420) :=
  moveClause r 24420 (sparseMask 0x19004101ab02af02c303bd03d107df07f3084b087d08a108ef09e30aa90c0b3095309b3171317531793251325334c734c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7056 r) rfl
  let h6 := neg h (eq7055 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6630 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 0 7 1 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_8_us r 0 h11)
    (cut0_1_8_7s r h6)
    (cut0_2_8_us r 1 h13)
    (cut0_8_z_us r 8 2 h16)
    (cut7_0_z_8s r 0 h9)
    (cut7_1_z_us r 0 7 h23)
    (cut7_2_z_us r 0 1 h21)
    (cut7_8_z_us r 0 2 h14)
    (cut1_0_7_8s r h5)
    (cut1_7_z_us r 7 0 h19)
    (cut1_2_7_us r 1 h8)
    (cut1_8_7_us r 2 h10)
    (cut2_0_z_8s r 1 h12)
    (cut2_7_z_us r 1 0 h18)
    (cut2_1_z_7s r 1 h7)
    (cut2_8_z_us r 1 2 h15)
    (cut8_0_z_us r 2 8 h24)
    (cut8_7_z_us r 2 0 h17)
    (cut8_1_z_us r 2 7 h22)
    (cut8_2_z_us r 2 1 h20)

theorem seed24421 (r : Model) : Yes (asgn r) (seeds 24421) :=
  moveClause r 24421 (sparseMask 0x1f004101c002af02d403bd03e207df07f308560913092f096909e30aaf0c0b30a130a7317b317f31833251325334cb34cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7058 r) rfl
  let h6 := neg h (eq7057 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6635 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 0 7 1 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h11)
    (cut0_1_9_7s r h6)
    (cut0_2_9_us r 1 h13)
    (cut0_9_z_us r 9 2 h16)
    (cut7_0_z_9s r 0 h9)
    (cut7_1_z_us r 0 7 h20)
    (cut7_2_z_us r 0 1 h19)
    (cut7_9_z_us r 0 2 h14)
    (cut1_0_7_9s r h5)
    (cut1_7_z_us r 7 0 h18)
    (cut1_2_7_us r 1 h8)
    (cut1_9_7_us r 2 h10)
    (cut2_0_z_9s r 1 h12)
    (cut2_7_z_us r 1 0 h17)
    (cut2_1_z_7s r 1 h7)
    (cut2_9_z_us r 1 2 h15)
    (cut9_0_z_up r 2 9 h21)
    (cut9_7_z_up r 2 0 h24)
    (cut9_1_z_up r 2 7 h22)
    (cut9_2_z_up r 2 1 h23)

theorem seed24422 (r : Model) : Yes (asgn r) (seeds 24422) :=
  moveClause r 24422 (sparseMask 0x25004102af03bd07df07f30985099d09cd09e30ab30c0b30ad30b331853189318d3251325334cf34d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7060 r) rfl
  let h6 := neg h (eq7059 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 0 7 1 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_1_10_7s r h6)
    (cut0_2_10_us r 1 h13)
    (cut0_10_z_us r 10 2 h16)
    (cut7_0_z_10s r 0 h9)
    (cut7_1_z_us r 0 7 h20)
    (cut7_2_z_us r 0 1 h19)
    (cut7_10_z_us r 0 2 h14)
    (cut1_0_7_10s r h5)
    (cut1_7_z_us r 7 0 h18)
    (cut1_2_7_us r 1 h8)
    (cut1_10_7_us r 2 h10)
    (cut2_0_z_10s r 1 h12)
    (cut2_7_z_us r 1 0 h17)
    (cut2_1_z_7s r 1 h7)
    (cut2_10_z_us r 1 2 h15)
    (cut10_0_z_up r 2 10)
    (cut10_7_z_up r 2 0)
    (cut10_1_z_up r 2 7)
    (cut10_2_z_up r 2 1)

theorem seed24423 (r : Model) : Yes (asgn r) (seeds 24423) :=
  moveClause r 24423 (sparseMask 0x1f004101c002af02d405c705ec07df081b08560913094b09690a0d0b710c0b30c730c93159315d317b317f318334cb34cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7058 r) rfl
  let h6 := neg h (eq7057 r) rfl
  let h7 := neg h (eq6637 r) rfl
  let h8 := neg h (eq6635 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6618 r) rfl
  let h11 := neg h (eq6616 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 0 7 1 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h9)
    (cut0_1_9_7s r h6)
    (cut0_4_9_us r 1 h13)
    (cut0_9_z_us r 9 4 h16)
    (cut7_0_z_9s r 0 h7)
    (cut7_1_z_us r 0 7 h20)
    (cut7_4_z_us r 0 1 h19)
    (cut7_9_z_us r 0 4 h14)
    (cut1_0_7_9s r h5)
    (cut1_7_z_us r 7 0 h18)
    (cut1_4_7_us r 1 h11)
    (cut1_9_7_us r 4 h8)
    (cut4_0_z_9s r 1 h12)
    (cut4_7_z_us r 1 0 h17)
    (cut4_1_z_7s r 1 h10)
    (cut4_9_z_us r 1 4 h15)
    (cut9_0_z_up r 4 9 h21)
    (cut9_7_z_up r 4 0 h24)
    (cut9_1_z_up r 4 7 h22)
    (cut9_4_z_up r 4 1 h23)

theorem seed24424 (r : Model) : Yes (asgn r) (seeds 24424) :=
  moveClause r 24424 (sparseMask 0x1f004101c002af02d406af06d007df082d085608fd095709690a1d0c0b30fd30ff310531613165317b318334cb34cd3503) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7085 r) rfl
  let h6 := neg h (eq7058 r) rfl
  let h7 := neg h (eq7057 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6622 r) rfl
  let h11 := neg h (eq6620 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6570 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 0 7 1 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h9)
    (cut0_1_9_7s r h7)
    (cut0_5_9_us r 1 h14)
    (cut0_9_z_5s r 9 h13)
    (cut7_0_z_9s r 0 h8)
    (cut7_1_z_us r 0 7 h20)
    (cut7_5_z_us r 0 1 h19)
    (cut7_9_z_us r 0 5 h15)
    (cut1_0_7_9s r h6)
    (cut1_7_z_us r 7 0 h18)
    (cut1_5_7_us r 1 h11)
    (cut1_9_7_5s r h5)
    (cut5_0_z_9s r 1 h12)
    (cut5_7_z_us r 1 0 h17)
    (cut5_1_z_7s r 1 h10)
    (cut5_9_z_us r 1 5 h16)
    (cut9_0_z_up r 5 9 h21)
    (cut9_7_z_up r 5 0 h24)
    (cut9_1_z_up r 5 7 h22)
    (cut9_5_z_up r 5 1 h23)

theorem seed24425 (r : Model) : Yes (asgn r) (seeds 24425) :=
  moveClause r 24425 (sparseMask 0x33016d018f01eb02af0609069b06af076f078107df083d0a2b0c0b30df30e130e730eb3169316d334134a734a936033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7214 r) rfl
  let h6 := neg h (eq7213 r) rfl
  let h7 := neg h (eq7040 r) rfl
  let h8 := neg h (eq7039 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6626 r) rfl
  let h11 := neg h (eq6624 r) rfl
  let h12 := neg h (eq6561 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6555 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 1 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_5_us r 0 h12)
    (cut0_1_5_7s r h8)
    (cut0_6_5_us r 1 h14)
    (cut0_5_z_6s r 5 h15)
    (cut7_0_z_us r 0 5 h23)
    (cut7_1_z_us r 0 7 h22)
    (cut7_6_z_us r 0 1 h18)
    (cut7_5_z_us r 0 6 h20)
    (cut1_0_7_5s r h7)
    (cut1_7_z_us r 7 0 h17)
    (cut1_6_7_us r 1 h11)
    (cut1_5_7_6s r h6)
    (cut6_0_z_us r 1 5 h24)
    (cut6_7_z_us r 1 0 h16)
    (cut6_1_z_7s r 1 h10)
    (cut6_5_z_us r 1 6 h21)
    (cut5_0_6_us r 5 h13)
    (cut5_7_6_us r 0 h9)
    (cut5_1_6_7s r h5)
    (cut5_6_z_us r 6 1 h19)

theorem seed24426 (r : Model) : Yes (asgn r) (seeds 24426) :=
  moveClause r 24426 (sparseMask 0x25004102af078107df083d097509c709cd0a2b0c0b31473149314f3169316d3185318d34cf34d1360b) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7217 r) rfl
  let h6 := neg h (eq7060 r) rfl
  let h7 := neg h (eq7059 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6626 r) rfl
  let h11 := neg h (eq6624 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 0 7 1 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h9)
    (cut0_1_10_7s r h7)
    (cut0_6_10_us r 1 h14)
    (cut0_10_z_6s r 10 h13)
    (cut7_0_z_10s r 0 h8)
    (cut7_1_z_us r 0 7 h20)
    (cut7_6_z_us r 0 1 h19)
    (cut7_10_z_us r 0 6 h15)
    (cut1_0_7_10s r h6)
    (cut1_7_z_us r 7 0 h18)
    (cut1_6_7_us r 1 h11)
    (cut1_10_7_6s r h5)
    (cut6_0_z_10s r 1 h12)
    (cut6_7_z_us r 1 0 h17)
    (cut6_1_z_7s r 1 h10)
    (cut6_10_z_us r 1 6 h16)
    (cut10_0_z_up r 6 10)
    (cut10_7_z_up r 6 0)
    (cut10_1_z_up r 6 7)
    (cut10_6_z_up r 6 1)

theorem seed24435 (r : Model) : Yes (asgn r) (seeds 24435) :=
  moveClause r 24435 (sparseMask 0x33018f01ab01eb02af02c3061506c107df084b08d508ef0a410c0b30eb30f330f530fb31753369336b34a734a9371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7354 r) rfl
  let h6 := neg h (eq7353 r) rfl
  let h7 := neg h (eq7040 r) rfl
  let h8 := neg h (eq7039 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6630 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq6561 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 1 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_5_us r 0 h15)
    (cut0_1_5_7s r h8)
    (cut0_8_5_us r 1 h13)
    (cut0_5_z_8s r 5 h14)
    (cut7_0_z_us r 0 5 h24)
    (cut7_1_z_us r 0 7 h22)
    (cut7_8_z_us r 0 1 h16)
    (cut7_5_z_8s r 0 h9)
    (cut1_0_7_5s r h7)
    (cut1_7_z_us r 7 0 h19)
    (cut1_8_7_us r 1 h11)
    (cut1_5_7_8s r h6)
    (cut8_0_z_us r 1 5 h23)
    (cut8_7_z_us r 1 0 h18)
    (cut8_1_z_us r 1 7 h21)
    (cut8_5_z_us r 1 8 h20)
    (cut5_0_8_us r 5 h12)
    (cut5_7_8_us r 0 h10)
    (cut5_1_8_7s r h5)
    (cut5_8_z_us r 8 1 h17)

theorem seed24440 (r : Model) : Yes (asgn r) (seeds 24440) :=
  moveClause r 24440 (sparseMask 0x6501a601eb02af02c307df084b08ef097d09cc09d00a410c0b31753185318d31bf31c134cf34d13725) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7358 r) rfl
  let h6 := neg h (eq7060 r) rfl
  let h7 := neg h (eq7059 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := neg h (eq345 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 1 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_1_10_7s r h7)
    (cut0_8_10_us r 1 h9)
    (cut0_10_z_8s r 10 h8)
    (cut7_0_z_10s r 0 h10)
    (cut7_1_z_us r 0 7 h17)
    (cut7_8_z_us r 0 1 h13)
    (cut7_10_z_8p r 0 h19)
    (cut1_0_7_10s r h6)
    (cut1_7_z_us r 7 0 h15)
    (cut1_8_7_us r 1 h12)
    (cut1_10_7_8s r h5)
    (cut8_0_z_10p r 1 h18)
    (cut8_7_z_us r 1 0 h14)
    (cut8_1_z_us r 1 7 h16)
    (cut8_10_z_up r 1 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_7_z_up r 8 0)
    (cut10_1_z_up r 8 7)
    (cut10_8_z_up r 8 1)

theorem seed24452 (r : Model) : Yes (asgn r) (seeds 24452) :=
  moveClause r 24452 (sparseMask 0x5101aa01c001eb02af02c202d407df084a0856087308ee08f60969096e0a490c0b31713179317f31b731b934c734c9373b) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7369 r) rfl
  let h6 := neg h (eq7056 r) rfl
  let h7 := neg h (eq7055 r) rfl
  let h8 := neg h (eq6664 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6635 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 7 1 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_8_us r 0 h12)
    (cut0_1_8_7s r h7)
    (cut0_9_8_us r 1 h8)
    (cut0_8_z_9s r 8 h9)
    (cut7_0_z_8s r 0 h11)
    (cut7_1_z_us r 0 7 h15)
    (cut7_9_z_us r 0 1 h13)
    (cut7_8_z_9p r 0 h22)
    (cut1_0_7_8s r h6)
    (cut1_7_z_us r 7 0 h14)
    (cut1_9_7_us r 1 h10)
    (cut1_8_7_9s r h5)
    (cut9_0_z_up r 1 8 h17)
    (cut9_7_z_up r 1 0 h21)
    (cut9_1_z_up r 1 7 h19)
    (cut9_8_z_up r 1 9 h23)
    (cut8_0_9_up r 8 h16)
    (cut8_7_9_up r 0 h20)
    (cut8_1_9_up r 7 h18)
    (cut8_9_z_up r 9 1 h24)

theorem seed24458 (r : Model) : Yes (asgn r) (seeds 24458) :=
  moveClause r 24458 (sparseMask 0x18f01eb02af041f07cb07df098509a909cd09e90a4d0c0b3087308d30af30b5318932a732a937433745) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7374 r) rfl
  let h6 := neg h (eq7373 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6640 r) rfl
  let h10 := neg h (eq6534 r) rfl
  let h11 := neg h (eq6531 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 1 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h18)
    (cut0_1_z_7s r 3 h13)
    (cut0_10_z_us r 3 1 h16)
    (cut0_3_z_10s r 3 h11)
    (cut7_0_z_us r 0 3 h20)
    (cut7_1_z_us r 0 7 h19)
    (cut7_10_z_us r 0 1 h14)
    (cut7_3_z_10s r 0 h7)
    (cut1_0_7_us r 3 h12)
    (cut1_7_z_us r 7 0 h17)
    (cut1_10_7_us r 1 h9)
    (cut1_3_7_10s r h6)
    (cut10_0_z_up r 1 3)
    (cut10_7_z_up r 1 0)
    (cut10_1_z_up r 1 7)
    (cut10_3_z_up r 1 10)
    (cut3_0_10_us r 3 h10)
    (cut3_7_10_us r 0 h8)
    (cut3_1_10_7s r h5)
    (cut3_10_z_us r 10 1 h15)

theorem seed24466 (r : Model) : Yes (asgn r) (seeds 24466) :=
  moveClause r 24466 (sparseMask 0x5101a601eb02af02c007df0848087908ec09cd09d00a4d0c0b31713179318931bf31c134c734c93753) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7381 r) rfl
  let h6 := neg h (eq7056 r) rfl
  let h7 := neg h (eq7055 r) rfl
  let h8 := neg h (eq6668 r) rfl
  let h9 := neg h (eq6667 r) rfl
  let h10 := neg h (eq6640 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 7 1 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_8_us r 0 h12)
    (cut0_1_8_7s r h7)
    (cut0_10_8_us r 1 h8)
    (cut0_8_z_10s r 8 h9)
    (cut7_0_z_8s r 0 h11)
    (cut7_1_z_us r 0 7 h15)
    (cut7_10_z_us r 0 1 h13)
    (cut7_8_z_10p r 0 h19)
    (cut1_0_7_8s r h6)
    (cut1_7_z_us r 7 0 h14)
    (cut1_10_7_us r 1 h10)
    (cut1_8_7_10s r h5)
    (cut10_0_z_up r 1 8)
    (cut10_7_z_up r 1 0)
    (cut10_1_z_up r 1 7)
    (cut10_8_z_up r 1 10)
    (cut8_0_10_up r 8 h16)
    (cut8_7_10_up r 0 h18)
    (cut8_1_10_up r 7 h17)
    (cut8_10_z_up r 10 1 h20)

theorem seed24468 (r : Model) : Yes (asgn r) (seeds 24468) :=
  moveClause r 24468 (sparseMask 0x1f009301c002af02d403bd03e207df07f308560913092109690a490a5f0c0b309f30a5317b318131833251325334173419) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq6968 r) rfl
  let h6 := neg h (eq6967 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6637 r) rfl
  let h10 := neg h (eq6636 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 0 7 2 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h11)
    (cut0_2_9_7s r h6)
    (cut0_1_9_us r 2 h13)
    (cut0_9_z_us r 9 1 h16)
    (cut7_0_z_9s r 0 h9)
    (cut7_2_z_us r 0 7 h19)
    (cut7_1_z_us r 0 2 h20)
    (cut7_9_z_us r 0 1 h14)
    (cut2_0_7_9s r h5)
    (cut2_7_z_us r 7 0 h17)
    (cut2_1_7_us r 2 h7)
    (cut2_9_7_us r 1 h10)
    (cut1_0_z_9s r 2 h12)
    (cut1_7_z_us r 2 0 h18)
    (cut1_2_z_7s r 2 h8)
    (cut1_9_z_us r 2 1 h15)
    (cut9_0_z_up r 1 9 h21)
    (cut9_7_z_up r 1 0 h24)
    (cut9_2_z_up r 1 7 h23)
    (cut9_1_z_up r 1 2 h22)

theorem seed24469 (r : Model) : Yes (asgn r) (seeds 24469) :=
  moveClause r 24469 (sparseMask 0x25009302af03bd07df07f30985099109cd0a4d0a5f0c0b30ab30b13185318b318d32513253341b341d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq6970 r) rfl
  let h6 := neg h (eq6969 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6641 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 0 7 2 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h11)
    (cut0_2_10_7s r h6)
    (cut0_1_10_us r 2 h13)
    (cut0_10_z_us r 10 1 h16)
    (cut7_0_z_10s r 0 h9)
    (cut7_2_z_us r 0 7 h19)
    (cut7_1_z_us r 0 2 h20)
    (cut7_10_z_us r 0 1 h14)
    (cut2_0_7_10s r h5)
    (cut2_7_z_us r 7 0 h17)
    (cut2_1_7_us r 2 h7)
    (cut2_10_7_us r 1 h10)
    (cut1_0_z_10s r 2 h12)
    (cut1_7_z_us r 2 0 h18)
    (cut1_2_z_7s r 2 h8)
    (cut1_10_z_us r 2 1 h15)
    (cut10_0_z_up r 1 10)
    (cut10_7_z_up r 1 0)
    (cut10_2_z_up r 1 7)
    (cut10_1_z_up r 1 2)

theorem seed24470 (r : Model) : Yes (asgn r) (seeds 24470) :=
  moveClause r 24470 (sparseMask 0x25009303bd04c507f30807098509a909cd0a6d0b150c0b30af30b5315331573185318b318d341b341d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq6970 r) rfl
  let h6 := neg h (eq6969 r) rfl
  let h7 := neg h (eq6642 r) rfl
  let h8 := neg h (eq6641 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6615 r) rfl
  let h11 := neg h (eq6613 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 0 7 2 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h9)
    (cut0_2_10_7s r h6)
    (cut0_3_10_us r 2 h13)
    (cut0_10_z_us r 10 3 h16)
    (cut7_0_z_10s r 0 h7)
    (cut7_2_z_us r 0 7 h20)
    (cut7_3_z_us r 0 2 h19)
    (cut7_10_z_us r 0 3 h14)
    (cut2_0_7_10s r h5)
    (cut2_7_z_us r 7 0 h18)
    (cut2_3_7_us r 2 h11)
    (cut2_10_7_us r 3 h8)
    (cut3_0_z_10s r 2 h12)
    (cut3_7_z_us r 2 0 h17)
    (cut3_2_z_7s r 2 h10)
    (cut3_10_z_us r 2 3 h15)
    (cut10_0_z_up r 3 10)
    (cut10_7_z_up r 3 0)
    (cut10_2_z_up r 3 7)
    (cut10_3_z_up r 3 2)

theorem seed24471 (r : Model) : Yes (asgn r) (seeds 24471) :=
  moveClause r 24471 (sparseMask 0x330145018f02ff03bd059905c70625068506af07f3081b082d0a7d0b4d0c0b30b730b930eb315b315f3163316733073309) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6832 r) rfl
  let h6 := neg h (eq6831 r) rfl
  let h7 := neg h (eq6623 r) rfl
  let h8 := neg h (eq6621 r) rfl
  let h9 := neg h (eq6619 r) rfl
  let h10 := neg h (eq6617 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 7 2 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_5_us r 0 h11)
    (cut0_2_5_7s r h6)
    (cut0_4_5_us r 2 h13)
    (cut0_5_z_us r 5 4 h19)
    (cut7_0_z_us r 0 5 h23)
    (cut7_2_z_us r 0 7 h22)
    (cut7_4_z_us r 0 2 h20)
    (cut7_5_z_us r 0 4 h17)
    (cut2_0_7_5s r h5)
    (cut2_7_z_us r 7 0 h16)
    (cut2_4_7_us r 2 h10)
    (cut2_5_7_us r 4 h8)
    (cut4_0_z_5s r 2 h12)
    (cut4_7_z_us r 2 0 h15)
    (cut4_2_z_7s r 2 h9)
    (cut4_5_z_us r 2 4 h18)
    (cut5_0_z_us r 4 5 h24)
    (cut5_7_z_us r 4 0 h14)
    (cut5_2_z_7s r 4 h7)
    (cut5_4_z_us r 4 2 h21)

theorem seed24472 (r : Model) : Yes (asgn r) (seeds 24472) :=
  moveClause r 24472 (sparseMask 0x1f009301c003bd03e205c705ec07f3081b08560913094b09690a7d0b710c0b30c730c9315b315f317b3181318334173419) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6968 r) rfl
  let h6 := neg h (eq6967 r) rfl
  let h7 := neg h (eq6637 r) rfl
  let h8 := neg h (eq6636 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6619 r) rfl
  let h11 := neg h (eq6617 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 0 7 2 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_9_us r 0 h9)
    (cut0_2_9_7s r h6)
    (cut0_4_9_us r 2 h13)
    (cut0_9_z_us r 9 4 h16)
    (cut7_0_z_9s r 0 h7)
    (cut7_2_z_us r 0 7 h20)
    (cut7_4_z_us r 0 2 h19)
    (cut7_9_z_us r 0 4 h14)
    (cut2_0_7_9s r h5)
    (cut2_7_z_us r 7 0 h18)
    (cut2_4_7_us r 2 h11)
    (cut2_9_7_us r 4 h8)
    (cut4_0_z_9s r 2 h12)
    (cut4_7_z_us r 2 0 h17)
    (cut4_2_z_7s r 2 h10)
    (cut4_9_z_us r 2 4 h15)
    (cut9_0_z_up r 4 9 h21)
    (cut9_7_z_up r 4 0 h24)
    (cut9_2_z_up r 4 7 h22)
    (cut9_4_z_up r 4 2 h23)

theorem seed24473 (r : Model) : Yes (asgn r) (seeds 24473) :=
  moveClause r 24473 (sparseMask 0x25009303bd05c707f3081b098509b509cd0a7d0b750c0b30cb30cd315b315f3185318b318d341b341d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq6970 r) rfl
  let h6 := neg h (eq6969 r) rfl
  let h7 := neg h (eq6642 r) rfl
  let h8 := neg h (eq6641 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6619 r) rfl
  let h11 := neg h (eq6617 r) rfl
  let h12 := neg h (eq6546 r) rfl
  let h13 := neg h (eq6545 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 0 7 2 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h9)
    (cut0_2_10_7s r h6)
    (cut0_4_10_us r 2 h13)
    (cut0_10_z_us r 10 4 h16)
    (cut7_0_z_10s r 0 h7)
    (cut7_2_z_us r 0 7 h20)
    (cut7_4_z_us r 0 2 h19)
    (cut7_10_z_us r 0 4 h14)
    (cut2_0_7_10s r h5)
    (cut2_7_z_us r 7 0 h18)
    (cut2_4_7_us r 2 h11)
    (cut2_10_7_us r 4 h8)
    (cut4_0_z_10s r 2 h12)
    (cut4_7_z_us r 2 0 h17)
    (cut4_2_z_7s r 2 h10)
    (cut4_10_z_us r 2 4 h15)
    (cut10_0_z_up r 4 10)
    (cut10_7_z_up r 4 0)
    (cut10_2_z_up r 4 7)
    (cut10_4_z_up r 4 2)

theorem seed24474 (r : Model) : Yes (asgn r) (seeds 24474) :=
  moveClause r 24474 (sparseMask 0x25009303bd06af07f3082d097109bf09cd0a8b0c0b31073109310f316331673185318d341b341d3561) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7132 r) rfl
  let h6 := neg h (eq6970 r) rfl
  let h7 := neg h (eq6969 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6623 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 0 7 2 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h9)
    (cut0_2_10_7s r h7)
    (cut0_5_10_us r 2 h14)
    (cut0_10_z_5s r 10 h13)
    (cut7_0_z_10s r 0 h8)
    (cut7_2_z_us r 0 7 h20)
    (cut7_5_z_us r 0 2 h19)
    (cut7_10_z_us r 0 5 h15)
    (cut2_0_7_10s r h6)
    (cut2_7_z_us r 7 0 h18)
    (cut2_5_7_us r 2 h11)
    (cut2_10_7_5s r h5)
    (cut5_0_z_10s r 2 h12)
    (cut5_7_z_us r 2 0 h17)
    (cut5_2_z_7s r 2 h10)
    (cut5_10_z_us r 2 5 h16)
    (cut10_0_z_up r 5 10)
    (cut10_7_z_up r 5 0)
    (cut10_2_z_up r 5 7)
    (cut10_5_z_up r 5 2)

theorem seed24475 (r : Model) : Yes (asgn r) (seeds 24475) :=
  moveClause r 24475 (sparseMask 0x33016d018f02ff03bd0609069b06af076f078107f3083d0a970c0b30df30e130e730eb316b316f33073309334136573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6832 r) rfl
  let h9 := neg h (eq6831 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6561 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6555 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 7 2 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_5_us r 0 h12)
    (cut0_2_5_7s r h9)
    (cut0_6_5_us r 2 h14)
    (cut0_5_z_6s r 5 h15)
    (cut7_0_z_us r 0 5 h23)
    (cut7_2_z_us r 0 7 h22)
    (cut7_6_z_us r 0 2 h18)
    (cut7_5_z_us r 0 6 h20)
    (cut2_0_7_5s r h8)
    (cut2_7_z_us r 7 0 h17)
    (cut2_6_7_us r 2 h11)
    (cut2_5_7_6s r h6)
    (cut6_0_z_us r 2 5 h24)
    (cut6_7_z_us r 2 0 h16)
    (cut6_2_z_7s r 2 h10)
    (cut6_5_z_us r 2 6 h21)
    (cut5_0_6_us r 5 h13)
    (cut5_7_6_us r 0 h7)
    (cut5_2_6_7s r h5)
    (cut5_6_z_us r 6 2 h19)

theorem seed24476 (r : Model) : Yes (asgn r) (seeds 24476) :=
  moveClause r 24476 (sparseMask 0x25009303bd078107f3083d097509c709cd0a970c0b31473149314f316b316f3185318d341b341d365f) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7259 r) rfl
  let h6 := neg h (eq6970 r) rfl
  let h7 := neg h (eq6969 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 0 7 2 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_7_10_us r 0 h9)
    (cut0_2_10_7s r h7)
    (cut0_6_10_us r 2 h14)
    (cut0_10_z_6s r 10 h13)
    (cut7_0_z_10s r 0 h8)
    (cut7_2_z_us r 0 7 h20)
    (cut7_6_z_us r 0 2 h19)
    (cut7_10_z_us r 0 6 h15)
    (cut2_0_7_10s r h6)
    (cut2_7_z_us r 7 0 h18)
    (cut2_6_7_us r 2 h11)
    (cut2_10_7_6s r h5)
    (cut6_0_z_10s r 2 h12)
    (cut6_7_z_us r 2 0 h17)
    (cut6_2_z_7s r 2 h10)
    (cut6_10_z_us r 2 6 h16)
    (cut10_0_z_up r 6 10)
    (cut10_7_z_up r 6 0)
    (cut10_2_z_up r 6 7)
    (cut10_6_z_up r 6 2)

theorem seed24479 (r : Model) : Yes (asgn r) (seeds 24479) :=
  moveClause r 24479 (sparseMask 0x18f01ab02ff03bd03d1041304d907cb07f3084b087d08b308ef09e90aa90c0b3089308f3097309d31773277327937573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1543 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7384 r) rfl
  let h6 := neg h (eq7383 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6631 r) rfl
  let h10 := neg h (eq6522 r) rfl
  let h11 := neg h (eq6519 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 7 2 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_7_z_us r 3 0 h19)
    (cut0_2_z_7s r 3 h13)
    (cut0_8_z_us r 3 2 h16)
    (cut0_3_z_8s r 3 h11)
    (cut7_0_z_us r 0 3 h24)
    (cut7_2_z_us r 0 7 h22)
    (cut7_8_z_us r 0 2 h14)
    (cut7_3_z_8s r 0 h7)
    (cut2_0_7_us r 3 h12)
    (cut2_7_z_us r 7 0 h18)
    (cut2_8_7_us r 2 h9)
    (cut2_3_7_8s r h6)
    (cut8_0_z_us r 2 3 h23)
    (cut8_7_z_us r 2 0 h17)
    (cut8_2_z_us r 2 7 h21)
    (cut8_3_z_us r 2 8 h20)
    (cut3_0_8_us r 3 h10)
    (cut3_7_8_us r 0 h8)
    (cut3_2_8_7s r h5)
    (cut3_8_z_us r 8 2 h15)

end ElevenFiveSAT
