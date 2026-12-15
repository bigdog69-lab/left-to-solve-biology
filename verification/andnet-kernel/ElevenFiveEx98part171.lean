import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed27360 (r : Model) : Yes (asgn r) (seeds 27360) :=
  moveClause r 27360 (sparseMask 0x25009701a603d106c1086508d5098509bf09d00ab30b8130f93107310f31a131a531c53371345f3461) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7004 r) rfl
  let h6 := neg h (eq7003 r) rfl
  let h7 := neg h (eq6884 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 0 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h8)
    (cut2_0_8_10s r h5)
    (cut2_5_8_us r 0 h10)
    (cut2_8_z_5s r 8 h13)
    (cut10_2_z_up r 2 8)
    (cut10_0_z_up r 2 10)
    (cut10_5_z_up r 2 0)
    (cut10_8_z_up r 2 5)
    (cut0_2_10_8s r h6)
    (cut0_10_z_us r 10 2 h15)
    (cut0_5_10_us r 0 h12)
    (cut0_8_10_5s r h7)
    (cut5_2_z_8s r 0 h9)
    (cut5_10_z_us r 0 2 h14)
    (cut5_0_z_10s r 0 h11)
    (cut5_8_z_us r 0 5 h16)
    (cut8_2_z_us r 5 8 h18)
    (cut8_10_z_up r 5 2 h20)
    (cut8_0_z_10p r 5 h19)
    (cut8_5_z_us r 5 0 h17)

theorem seed27361 (r : Model) : Yes (asgn r) (seeds 27361) :=
  moveClause r 27361 (sparseMask 0x25009b03e206d008fd0957098509bf0ab30b8131033107310f31d931dd31f93385348b348d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7026 r) rfl
  let h6 := neg h (eq7025 r) rfl
  let h7 := neg h (eq6894 r) rfl
  let h8 := neg h (eq6696 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 2 10 0 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h8)
    (cut2_0_9_10s r h5)
    (cut2_5_9_us r 0 h10)
    (cut2_9_z_5s r 9 h13)
    (cut10_2_z_up r 2 9)
    (cut10_0_z_up r 2 10)
    (cut10_5_z_up r 2 0)
    (cut10_9_z_up r 2 5)
    (cut0_2_10_9s r h6)
    (cut0_10_z_us r 10 2 h15)
    (cut0_5_10_us r 0 h12)
    (cut0_9_10_5s r h7)
    (cut5_2_z_9s r 0 h9)
    (cut5_10_z_us r 0 2 h14)
    (cut5_0_z_10s r 0 h11)
    (cut5_9_z_us r 0 5 h16)
    (cut9_2_z_up r 5 9 h17)
    (cut9_10_z_up r 5 2)
    (cut9_0_z_10p r 5)
    (cut9_5_z_up r 5 0 h18)

theorem seed27362 (r : Model) : Yes (asgn r) (seeds 27362) :=
  moveClause r 27362 (sparseMask 0x25009303bd078107b5083d098509c709cd0ab30bc7312f3147314f316b316f318b318d33e5341b341d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6970 r) rfl
  let h6 := neg h (eq6969 r) rfl
  let h7 := neg h (eq6942 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1220 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 2 10 0 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h9)
    (cut2_0_7_10s r h5)
    (cut2_6_7_us r 0 h11)
    (cut2_7_z_6s r 7 h14)
    (cut10_2_z_up r 2 7)
    (cut10_0_z_up r 2 10)
    (cut10_6_z_up r 2 0)
    (cut10_7_z_up r 2 6)
    (cut0_2_10_7s r h6)
    (cut0_10_z_us r 10 2 h17)
    (cut0_6_10_us r 0 h13)
    (cut0_7_10_6s r h7)
    (cut6_2_z_7s r 0 h10)
    (cut6_10_z_us r 0 2 h16)
    (cut6_0_z_10s r 0 h12)
    (cut6_7_z_us r 0 6 h18)
    (cut7_2_z_us r 6 7 h20)
    (cut7_10_z_us r 6 2 h15)
    (cut7_0_z_10s r 6 h8)
    (cut7_6_z_us r 6 0 h19)

theorem seed27363 (r : Model) : Yes (asgn r) (seeds 27363) :=
  moveClause r 27363 (sparseMask 0x25009701a603d10791086908e3098509c709d00ab30bc731393147314f31a931ad31c533f3345f3461) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7004 r) rfl
  let h6 := neg h (eq7003 r) rfl
  let h7 := neg h (eq6949 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6658 r) rfl
  let h10 := neg h (eq6656 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 0 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h8)
    (cut2_0_8_10s r h5)
    (cut2_6_8_us r 0 h10)
    (cut2_8_z_6s r 8 h13)
    (cut10_2_z_up r 2 8)
    (cut10_0_z_up r 2 10)
    (cut10_6_z_up r 2 0)
    (cut10_8_z_up r 2 6)
    (cut0_2_10_8s r h6)
    (cut0_10_z_us r 10 2 h15)
    (cut0_6_10_us r 0 h12)
    (cut0_8_10_6s r h7)
    (cut6_2_z_8s r 0 h9)
    (cut6_10_z_us r 0 2 h14)
    (cut6_0_z_10s r 0 h11)
    (cut6_8_z_us r 0 6 h16)
    (cut8_2_z_us r 6 8 h18)
    (cut8_10_z_up r 6 2 h20)
    (cut8_0_z_10p r 6 h19)
    (cut8_6_z_us r 6 0 h17)

theorem seed27364 (r : Model) : Yes (asgn r) (seeds 27364) :=
  moveClause r 27364 (sparseMask 0x25009701a603d1084b086d08ef098509cd09d00ab30c0b31773185318d31b131b531c53451345f3461) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7004 r) rfl
  let h6 := neg h (eq7003 r) rfl
  let h7 := neg h (eq6996 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 0 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h8)
    (cut2_0_8_10s r h5)
    (cut2_7_8_us r 0 h10)
    (cut2_8_z_7s r 8 h13)
    (cut10_2_z_up r 2 8)
    (cut10_0_z_up r 2 10)
    (cut10_7_z_up r 2 0)
    (cut10_8_z_up r 2 7)
    (cut0_2_10_8s r h6)
    (cut0_10_z_us r 10 2 h15)
    (cut0_7_10_us r 0 h12)
    (cut0_8_10_7s r h7)
    (cut7_2_z_8s r 0 h9)
    (cut7_10_z_us r 0 2 h14)
    (cut7_0_z_10s r 0 h11)
    (cut7_8_z_us r 0 7 h16)
    (cut8_2_z_us r 7 8 h18)
    (cut8_10_z_up r 7 2 h20)
    (cut8_0_z_10p r 7 h19)
    (cut8_7_z_us r 7 0 h17)

theorem seed27365 (r : Model) : Yes (asgn r) (seeds 27365) :=
  moveClause r 27365 (sparseMask 0x25009b03e2085609050969098509cd0ab30c0b31813185318d31e931ed31f93455348b348d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1156 r) rfl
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
  fiveTestAlt r.q 2 10 0 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h8)
    (cut2_0_9_10s r h5)
    (cut2_7_9_us r 0 h10)
    (cut2_9_z_7s r 9 h13)
    (cut10_2_z_up r 2 9)
    (cut10_0_z_up r 2 10)
    (cut10_7_z_up r 2 0)
    (cut10_9_z_up r 2 7)
    (cut0_2_10_9s r h6)
    (cut0_10_z_us r 10 2 h15)
    (cut0_7_10_us r 0 h12)
    (cut0_9_10_7s r h7)
    (cut7_2_z_9s r 0 h9)
    (cut7_10_z_us r 0 2 h14)
    (cut7_0_z_10s r 0 h11)
    (cut7_9_z_us r 0 7 h16)
    (cut9_2_z_up r 7 9 h17)
    (cut9_10_z_up r 7 2)
    (cut9_0_z_10p r 7)
    (cut9_7_z_up r 7 0 h18)

theorem seed27366 (r : Model) : Yes (asgn r) (seeds 27366) :=
  moveClause r 27366 (sparseMask 0x250093018a01a603d107bb084b08ef098509cc09d00ab30c4d3177318b31b131b531bf341b341d3485) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6970 r) rfl
  let h7 := neg h (eq6969 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1220 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 0 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_7_us r 2 h11)
    (cut2_0_7_10s r h6)
    (cut2_8_7_us r 0 h12)
    (cut2_7_z_8s r 7 h10)
    (cut10_2_z_up r 2 7)
    (cut10_0_z_up r 2 10)
    (cut10_8_z_up r 2 0)
    (cut10_7_z_up r 2 8)
    (cut0_2_10_7s r h7)
    (cut0_10_z_us r 10 2 h13)
    (cut0_8_10_us r 0 h8)
    (cut0_7_10_8s r h5)
    (cut8_2_z_us r 0 7 h16)
    (cut8_10_z_up r 0 2 h20)
    (cut8_0_z_10p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut7_2_8_us r 7 h9)
    (cut7_10_8_up r 2 h19)
    (cut7_0_8_10p r h17)
    (cut7_8_z_us r 8 0 h14)

theorem seed27367 (r : Model) : Yes (asgn r) (seeds 27367) :=
  moveClause r 27367 (sparseMask 0x25009b01a603d003e208f60909096e098509d00ab30c4d31bd31bf31f131f93487348b348d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7026 r) rfl
  let h6 := neg h (eq7025 r) rfl
  let h7 := neg h (eq7023 r) rfl
  let h8 := neg h (eq6696 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6667 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq212 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 0 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h8)
    (cut2_0_9_10s r h5)
    (cut2_8_9_us r 0 h9)
    (cut2_9_z_8s r 9 h11)
    (cut10_2_z_up r 2 9)
    (cut10_0_z_up r 2 10)
    (cut10_8_z_up r 2 0)
    (cut10_9_z_up r 2 8)
    (cut0_2_10_9s r h6)
    (cut0_10_z_us r 10 2 h12)
    (cut0_8_10_us r 0 h10)
    (cut0_9_10_8s r h7)
    (cut8_2_z_9p r 0 h14)
    (cut8_10_z_up r 0 2 h18)
    (cut8_0_z_10p r 0 h13)
    (cut8_9_z_up r 0 8 h17)
    (cut9_2_z_up r 8 9 h15)
    (cut9_10_z_up r 8 2)
    (cut9_0_z_10p r 8)
    (cut9_8_z_up r 8 0 h16)

theorem seed27368 (r : Model) : Yes (asgn r) (seeds 27368) :=
  moveClause r 27368 (sparseMask 0x250093018603e207c108560969098509ca0ab30c8d3181318b31e931ed31f3341b341d349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6970 r) rfl
  let h7 := neg h (eq6969 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1220 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 2 10 0 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_7_us r 2 h11)
    (cut2_0_7_10s r h6)
    (cut2_9_7_us r 0 h12)
    (cut2_7_z_9s r 7 h10)
    (cut10_2_z_up r 2 7)
    (cut10_0_z_up r 2 10)
    (cut10_9_z_up r 2 0)
    (cut10_7_z_up r 2 9)
    (cut0_2_10_7s r h7)
    (cut0_10_z_us r 10 2 h13)
    (cut0_9_10_us r 0 h8)
    (cut0_7_10_9s r h5)
    (cut9_2_z_up r 0 7 h16)
    (cut9_10_z_up r 0 2)
    (cut9_0_z_10p r 0)
    (cut9_7_z_up r 0 9 h17)
    (cut7_2_9_us r 7 h9)
    (cut7_10_9_up r 2 h18)
    (cut7_0_9_10p r h15)
    (cut7_9_z_us r 9 0 h14)

theorem seed27369 (r : Model) : Yes (asgn r) (seeds 27369) :=
  moveClause r 27369 (sparseMask 0x25009703d003e2087308f6096e09850ab30c8d31bd31c531f131f3345f346134a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7004 r) rfl
  let h7 := neg h (eq7003 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 10 0 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_8_us r 2 h10)
    (cut2_0_8_10s r h6)
    (cut2_9_8_us r 0 h11)
    (cut2_8_z_9s r 8 h9)
    (cut10_2_z_up r 2 8)
    (cut10_0_z_up r 2 10)
    (cut10_9_z_up r 2 0)
    (cut10_8_z_up r 2 9)
    (cut0_2_10_8s r h7)
    (cut0_10_z_us r 10 2 h12)
    (cut0_9_10_us r 0 h8)
    (cut0_8_10_9s r h5)
    (cut9_2_z_up r 0 8 h14)
    (cut9_10_z_up r 0 2)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h15)
    (cut8_2_9_up r 8 h13)
    (cut8_10_9_up r 2)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h16)

theorem seed27370 (r : Model) : Yes (asgn r) (seeds 27370) :=
  moveClause r 27370 (sparseMask 0x5f0093018f03bd07cb07f30985099109cd0a4f0ab30c0b3089308f30ab30b1318b321b321f373f3741) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7372 r) rfl
  let h6 := neg h (eq7371 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6713 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6532 r) rfl
  let h11 := neg h (eq6529 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTestAlt r.q 2 10 1 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h9)
    (cut2_1_7_10s r h5)
    (cut2_0_7_us r 1 h12)
    (cut2_7_z_us r 7 0 h17)
    (cut10_2_z_up r 2 7)
    (cut10_1_z_up r 2 10)
    (cut10_0_z_up r 2 1)
    (cut10_7_z_up r 2 0)
    (cut1_2_10_7s r h6)
    (cut1_10_z_us r 10 2 h15)
    (cut1_0_10_us r 1 h10)
    (cut1_7_10_us r 0 h8)
    (cut0_2_z_7s r 1 h13)
    (cut0_10_z_us r 1 2 h16)
    (cut0_1_z_10s r 1 h11)
    (cut0_7_z_us r 1 0 h18)
    (cut7_2_z_us r 0 7 h19)
    (cut7_10_z_us r 0 2 h14)
    (cut7_1_z_10s r 0 h7)
    (cut7_0_z_us r 0 1 h20)

theorem seed27371 (r : Model) : Yes (asgn r) (seeds 27371) :=
  moveClause r 27371 (sparseMask 0x5f009701ab02c003d1087d08a10985099109d00a4f0ab30c4d3095309b30ab30b131c5322338173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6532 r) rfl
  let h10 := neg h (eq6529 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 1 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h8)
    (cut2_1_8_10s r h5)
    (cut2_0_8_us r 1 h11)
    (cut2_8_z_us r 8 0 h15)
    (cut10_2_z_up r 2 8)
    (cut10_1_z_up r 2 10)
    (cut10_0_z_up r 2 1)
    (cut10_8_z_up r 2 0)
    (cut1_2_10_8s r h6)
    (cut1_10_z_us r 10 2 h13)
    (cut1_0_10_us r 1 h9)
    (cut1_8_10_us r 0 h7)
    (cut0_2_z_8s r 1 h12)
    (cut0_10_z_us r 1 2 h14)
    (cut0_1_z_10s r 1 h10)
    (cut0_8_z_us r 1 0 h16)
    (cut8_2_z_us r 0 8 h17)
    (cut8_10_z_up r 0 2 h20)
    (cut8_1_z_10p r 0 h19)
    (cut8_0_z_us r 0 1 h18)

theorem seed27372 (r : Model) : Yes (asgn r) (seeds 27372) :=
  moveClause r 27372 (sparseMask 0x5f009b01c003e20913092f098509910a4f0ab30c8d30a130a730ab30b131f93227389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6696 r) rfl
  let h9 := neg h (eq6532 r) rfl
  let h10 := neg h (eq6529 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTestAlt r.q 2 10 1 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h8)
    (cut2_1_9_10s r h5)
    (cut2_0_9_us r 1 h11)
    (cut2_9_z_us r 9 0 h15)
    (cut10_2_z_up r 2 9)
    (cut10_1_z_up r 2 10)
    (cut10_0_z_up r 2 1)
    (cut10_9_z_up r 2 0)
    (cut1_2_10_9s r h6)
    (cut1_10_z_us r 10 2 h13)
    (cut1_0_10_us r 1 h9)
    (cut1_9_10_us r 0 h7)
    (cut0_2_z_9s r 1 h12)
    (cut0_10_z_us r 1 2 h14)
    (cut0_1_z_10s r 1 h10)
    (cut0_9_z_us r 1 0 h16)
    (cut9_2_z_up r 0 9 h18)
    (cut9_10_z_up r 0 2)
    (cut9_1_z_10p r 0)
    (cut9_0_z_up r 0 1 h17)

theorem seed27373 (r : Model) : Yes (asgn r) (seeds 27373) :=
  moveClause r 27373 (sparseMask 0x5f009702c003d104d908a108b3099109a909d009f90ab30b0b3191319531c531fb31ff322338173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 1 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h10)
    (cut2_1_8_10s r h5)
    (cut2_3_8_us r 1 h12)
    (cut2_8_z_us r 8 3 h16)
    (cut10_2_z_up r 2 8)
    (cut10_1_z_up r 2 10)
    (cut10_3_z_up r 2 1)
    (cut10_8_z_up r 2 3)
    (cut1_2_10_8s r h6)
    (cut1_10_z_us r 10 2 h14)
    (cut1_3_10_us r 1 h9)
    (cut1_8_10_us r 3 h7)
    (cut3_2_z_8s r 1 h11)
    (cut3_10_z_us r 1 2 h13)
    (cut3_1_z_10s r 1 h8)
    (cut3_8_z_us r 1 3 h15)
    (cut8_2_z_us r 3 8 h18)
    (cut8_10_z_up r 3 2 h20)
    (cut8_1_z_10p r 3 h19)
    (cut8_3_z_us r 3 1 h17)

theorem seed27374 (r : Model) : Yes (asgn r) (seeds 27374) :=
  moveClause r 27374 (sparseMask 0x5f009b03e204ea092f093d099109a909f90ab30b1131c931cd31f931fb31ff3227389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 2 10 1 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h10)
    (cut2_1_9_10s r h5)
    (cut2_3_9_us r 1 h12)
    (cut2_9_z_us r 9 3 h16)
    (cut10_2_z_up r 2 9)
    (cut10_1_z_up r 2 10)
    (cut10_3_z_up r 2 1)
    (cut10_9_z_up r 2 3)
    (cut1_2_10_9s r h6)
    (cut1_10_z_us r 10 2 h14)
    (cut1_3_10_us r 1 h9)
    (cut1_9_10_us r 3 h7)
    (cut3_2_z_9s r 1 h11)
    (cut3_10_z_us r 1 2 h13)
    (cut3_1_z_10s r 1 h8)
    (cut3_9_z_us r 1 3 h15)
    (cut9_2_z_up r 3 9 h17)
    (cut9_10_z_up r 3 2)
    (cut9_1_z_10p r 3)
    (cut9_3_z_up r 3 1 h18)

theorem seed27375 (r : Model) : Yes (asgn r) (seeds 27375) :=
  moveClause r 27375 (sparseMask 0x5f008f03a705b1072f075b099109b509c70a0d0ab30b59311b311f314d32033207321332173639363b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7241 r) rfl
  let h6 := neg h (eq7240 r) rfl
  let h7 := neg h (eq6711 r) rfl
  let h8 := neg h (eq6709 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6610 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 2 10 1 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_6_us r 2 h11)
    (cut2_1_6_10s r h5)
    (cut2_4_6_us r 1 h13)
    (cut2_6_z_us r 6 4 h18)
    (cut10_2_z_up r 2 6)
    (cut10_1_z_up r 2 10)
    (cut10_4_z_up r 2 1)
    (cut10_6_z_up r 2 4)
    (cut1_2_10_6s r h6)
    (cut1_10_z_us r 10 2 h16)
    (cut1_4_10_us r 1 h10)
    (cut1_6_10_us r 4 h8)
    (cut4_2_z_6s r 1 h12)
    (cut4_10_z_us r 1 2 h15)
    (cut4_1_z_10s r 1 h9)
    (cut4_6_z_us r 1 4 h17)
    (cut6_2_z_us r 4 6 h20)
    (cut6_10_z_us r 4 2 h14)
    (cut6_1_z_10s r 4 h7)
    (cut6_4_z_us r 4 1 h19)

theorem seed27376 (r : Model) : Yes (asgn r) (seeds 27376) :=
  moveClause r 27376 (sparseMask 0x5f009303bd05c707f3081b099109b509cd0a0d0ab30b63315b315f318b32033207321b321f373f3741) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7372 r) rfl
  let h6 := neg h (eq7371 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6713 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 2 10 1 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h11)
    (cut2_1_7_10s r h5)
    (cut2_4_7_us r 1 h13)
    (cut2_7_z_us r 7 4 h18)
    (cut10_2_z_up r 2 7)
    (cut10_1_z_up r 2 10)
    (cut10_4_z_up r 2 1)
    (cut10_7_z_up r 2 4)
    (cut1_2_10_7s r h6)
    (cut1_10_z_us r 10 2 h16)
    (cut1_4_10_us r 1 h10)
    (cut1_7_10_us r 4 h8)
    (cut4_2_z_7s r 1 h12)
    (cut4_10_z_us r 1 2 h15)
    (cut4_1_z_10s r 1 h9)
    (cut4_7_z_us r 1 4 h17)
    (cut7_2_z_us r 4 7 h20)
    (cut7_10_z_us r 4 2 h14)
    (cut7_1_z_10s r 4 h7)
    (cut7_4_z_us r 4 1 h19)

theorem seed27377 (r : Model) : Yes (asgn r) (seeds 27377) :=
  moveClause r 27377 (sparseMask 0x5f009702c003d105db08a108c5099109b509d00a0d0ab30b6b3199319d31c532033207322338173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 1 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h10)
    (cut2_1_8_10s r h5)
    (cut2_4_8_us r 1 h12)
    (cut2_8_z_us r 8 4 h16)
    (cut10_2_z_up r 2 8)
    (cut10_1_z_up r 2 10)
    (cut10_4_z_up r 2 1)
    (cut10_8_z_up r 2 4)
    (cut1_2_10_8s r h6)
    (cut1_10_z_us r 10 2 h14)
    (cut1_4_10_us r 1 h9)
    (cut1_8_10_us r 4 h7)
    (cut4_2_z_8s r 1 h11)
    (cut4_10_z_us r 1 2 h13)
    (cut4_1_z_10s r 1 h8)
    (cut4_8_z_us r 1 4 h15)
    (cut8_2_z_us r 4 8 h18)
    (cut8_10_z_up r 4 2 h20)
    (cut8_1_z_10p r 4 h19)
    (cut8_4_z_us r 4 1 h17)

theorem seed27378 (r : Model) : Yes (asgn r) (seeds 27378) :=
  moveClause r 27378 (sparseMask 0x5f009b03e205ec092f094b099109b50a0d0ab30b7131d131d531f9320332073227389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 2 10 1 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h10)
    (cut2_1_9_10s r h5)
    (cut2_4_9_us r 1 h12)
    (cut2_9_z_us r 9 4 h16)
    (cut10_2_z_up r 2 9)
    (cut10_1_z_up r 2 10)
    (cut10_4_z_up r 2 1)
    (cut10_9_z_up r 2 4)
    (cut1_2_10_9s r h6)
    (cut1_10_z_us r 10 2 h14)
    (cut1_4_10_us r 1 h9)
    (cut1_9_10_us r 4 h7)
    (cut4_2_z_9s r 1 h11)
    (cut4_10_z_us r 1 2 h13)
    (cut4_1_z_10s r 1 h8)
    (cut4_9_z_us r 1 4 h15)
    (cut9_2_z_up r 4 9 h17)
    (cut9_10_z_up r 4 2)
    (cut9_1_z_10p r 4)
    (cut9_4_z_up r 4 1 h18)

theorem seed27379 (r : Model) : Yes (asgn r) (seeds 27379) :=
  moveClause r 27379 (sparseMask 0x5f009303bd06af07b1082d099109bf09cd0a1d0ab330ef31633167318b320b320f321f353d373f3741) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7372 r) rfl
  let h6 := neg h (eq7371 r) rfl
  let h7 := neg h (eq7114 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6707 r) rfl
  let h10 := neg h (eq6705 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 2 10 1 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h11)
    (cut2_1_7_10s r h5)
    (cut2_5_7_us r 1 h13)
    (cut2_7_z_5s r 7 h14)
    (cut10_2_z_up r 2 7)
    (cut10_1_z_up r 2 10)
    (cut10_5_z_up r 2 1)
    (cut10_7_z_up r 2 5)
    (cut1_2_10_7s r h6)
    (cut1_10_z_us r 10 2 h17)
    (cut1_5_10_us r 1 h10)
    (cut1_7_10_5s r h7)
    (cut5_2_z_7s r 1 h12)
    (cut5_10_z_us r 1 2 h16)
    (cut5_1_z_10s r 1 h9)
    (cut5_7_z_us r 1 5 h18)
    (cut7_2_z_us r 5 7 h20)
    (cut7_10_z_us r 5 2 h15)
    (cut7_1_z_10s r 5 h8)
    (cut7_5_z_us r 5 1 h19)

theorem seed27380 (r : Model) : Yes (asgn r) (seeds 27380) :=
  moveClause r 27380 (sparseMask 0x5f009702c003d106c1086508d5099109bf09d00a1d0ab330f931a131a531c5320b320f353f38173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq7115 r) rfl
  let h8 := neg h (eq6707 r) rfl
  let h9 := neg h (eq6705 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6652 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 1 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h10)
    (cut2_1_8_10s r h5)
    (cut2_5_8_us r 1 h12)
    (cut2_8_z_5s r 8 h13)
    (cut10_2_z_up r 2 8)
    (cut10_1_z_up r 2 10)
    (cut10_5_z_up r 2 1)
    (cut10_8_z_up r 2 5)
    (cut1_2_10_8s r h6)
    (cut1_10_z_us r 10 2 h15)
    (cut1_5_10_us r 1 h9)
    (cut1_8_10_5s r h7)
    (cut5_2_z_8s r 1 h11)
    (cut5_10_z_us r 1 2 h14)
    (cut5_1_z_10s r 1 h8)
    (cut5_8_z_us r 1 5 h16)
    (cut8_2_z_us r 5 8 h18)
    (cut8_10_z_up r 5 2 h20)
    (cut8_1_z_10p r 5 h19)
    (cut8_5_z_us r 5 1 h17)

theorem seed27381 (r : Model) : Yes (asgn r) (seeds 27381) :=
  moveClause r 27381 (sparseMask 0x5f009b03e206d008fd0957099109bf0a1d0ab3310331d931dd31f9320b320f3541389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq7116 r) rfl
  let h8 := neg h (eq6707 r) rfl
  let h9 := neg h (eq6705 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 2 10 1 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h10)
    (cut2_1_9_10s r h5)
    (cut2_5_9_us r 1 h12)
    (cut2_9_z_5s r 9 h13)
    (cut10_2_z_up r 2 9)
    (cut10_1_z_up r 2 10)
    (cut10_5_z_up r 2 1)
    (cut10_9_z_up r 2 5)
    (cut1_2_10_9s r h6)
    (cut1_10_z_us r 10 2 h15)
    (cut1_5_10_us r 1 h9)
    (cut1_9_10_5s r h7)
    (cut5_2_z_9s r 1 h11)
    (cut5_10_z_us r 1 2 h14)
    (cut5_1_z_10s r 1 h8)
    (cut5_9_z_us r 1 5 h16)
    (cut9_2_z_up r 5 9 h17)
    (cut9_10_z_up r 5 2)
    (cut9_1_z_10p r 5)
    (cut9_5_z_up r 5 1 h18)

theorem seed27382 (r : Model) : Yes (asgn r) (seeds 27382) :=
  moveClause r 27382 (sparseMask 0x5f009702c003d1084b086d08ef099109cd09d00a370ab3317731b131b531c5321b321f375338173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq7381 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 1 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h10)
    (cut2_1_8_10s r h5)
    (cut2_7_8_us r 1 h12)
    (cut2_8_z_7s r 8 h13)
    (cut10_2_z_up r 2 8)
    (cut10_1_z_up r 2 10)
    (cut10_7_z_up r 2 1)
    (cut10_8_z_up r 2 7)
    (cut1_2_10_8s r h6)
    (cut1_10_z_us r 10 2 h15)
    (cut1_7_10_us r 1 h9)
    (cut1_8_10_7s r h7)
    (cut7_2_z_8s r 1 h11)
    (cut7_10_z_us r 1 2 h14)
    (cut7_1_z_10s r 1 h8)
    (cut7_8_z_us r 1 7 h16)
    (cut8_2_z_us r 7 8 h18)
    (cut8_10_z_up r 7 2 h20)
    (cut8_1_z_10p r 7 h19)
    (cut8_7_z_us r 7 1 h17)

theorem seed27383 (r : Model) : Yes (asgn r) (seeds 27383) :=
  moveClause r 27383 (sparseMask 0x5f009b03e2085609050969099109cd0a370ab3318131e931ed31f9321b321f3755389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq7382 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6688 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 10 1 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h10)
    (cut2_1_9_10s r h5)
    (cut2_7_9_us r 1 h12)
    (cut2_9_z_7s r 9 h13)
    (cut10_2_z_up r 2 9)
    (cut10_1_z_up r 2 10)
    (cut10_7_z_up r 2 1)
    (cut10_9_z_up r 2 7)
    (cut1_2_10_9s r h6)
    (cut1_10_z_us r 10 2 h15)
    (cut1_7_10_us r 1 h9)
    (cut1_9_10_7s r h7)
    (cut7_2_z_9s r 1 h11)
    (cut7_10_z_us r 1 2 h14)
    (cut7_1_z_10s r 1 h8)
    (cut7_9_z_us r 1 7 h16)
    (cut9_2_z_up r 7 9 h17)
    (cut9_10_z_up r 7 2)
    (cut9_1_z_10p r 7)
    (cut9_7_z_up r 7 1 h18)

theorem seed27384 (r : Model) : Yes (asgn r) (seeds 27384) :=
  moveClause r 27384 (sparseMask 0x5f009b02c003d003e208f60909096e099109d00a410ab331bd31f131f93223382d389f38a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7548 r) rfl
  let h6 := neg h (eq7547 r) rfl
  let h7 := neg h (eq7490 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1226 r) rfl
  let h13 := pos h (eq353 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 1 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h9)
    (cut2_1_9_10s r h5)
    (cut2_8_9_us r 1 h10)
    (cut2_9_z_8s r 9 h11)
    (cut10_2_z_up r 2 9)
    (cut10_1_z_up r 2 10)
    (cut10_8_z_up r 2 1)
    (cut10_9_z_up r 2 8)
    (cut1_2_10_9s r h6)
    (cut1_10_z_us r 10 2 h12)
    (cut1_8_10_us r 1 h8)
    (cut1_9_10_8s r h7)
    (cut8_2_z_9p r 1 h14)
    (cut8_10_z_up r 1 2 h18)
    (cut8_1_z_10p r 1 h13)
    (cut8_9_z_up r 1 8 h17)
    (cut9_2_z_up r 8 9 h15)
    (cut9_10_z_up r 8 2)
    (cut9_1_z_10p r 8)
    (cut9_8_z_up r 8 1 h16)

theorem seed27385 (r : Model) : Yes (asgn r) (seeds 27385) :=
  moveClause r 27385 (sparseMask 0x5f009302aa03e207c108560969099109ca0a490ab33181318b31e931ed3227373f374138b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7372 r) rfl
  let h7 := neg h (eq7371 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 2 10 1 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_7_us r 2 h11)
    (cut2_1_7_10s r h6)
    (cut2_9_7_us r 1 h12)
    (cut2_7_z_9s r 7 h10)
    (cut10_2_z_up r 2 7)
    (cut10_1_z_up r 2 10)
    (cut10_9_z_up r 2 1)
    (cut10_7_z_up r 2 9)
    (cut1_2_10_7s r h7)
    (cut1_10_z_us r 10 2 h13)
    (cut1_9_10_us r 1 h8)
    (cut1_7_10_9s r h5)
    (cut9_2_z_up r 1 7 h16)
    (cut9_10_z_up r 1 2)
    (cut9_1_z_10p r 1)
    (cut9_7_z_up r 1 9 h17)
    (cut7_2_9_us r 7 h9)
    (cut7_10_9_up r 2 h18)
    (cut7_1_9_10p r h15)
    (cut7_9_z_us r 9 1 h14)

theorem seed27386 (r : Model) : Yes (asgn r) (seeds 27386) :=
  moveClause r 27386 (sparseMask 0x8f00d9029903a70719072f099109a909c70a2b0ab30ac3314d31fb31ff323d323f32a332a536853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7279 r) rfl
  let h6 := neg h (eq7278 r) rfl
  let h7 := neg h (eq6782 r) rfl
  let h8 := neg h (eq6781 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 2 10 3 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_6_us r 2 h13)
    (cut2_3_6_10s r h6)
    (cut2_1_6_us r 3 h9)
    (cut2_6_z_us r 6 1 h17)
    (cut10_2_z_up r 2 6)
    (cut10_3_z_up r 2 10)
    (cut10_1_z_up r 2 3)
    (cut10_6_z_up r 2 1)
    (cut3_2_10_6s r h5)
    (cut3_10_z_us r 10 2 h15)
    (cut3_1_10_us r 3 h11)
    (cut3_6_10_us r 1 h8)
    (cut1_2_z_6s r 3 h10)
    (cut1_10_z_us r 3 2 h16)
    (cut1_3_z_10s r 3 h12)
    (cut1_6_z_us r 3 1 h18)
    (cut6_2_z_us r 1 6 h19)
    (cut6_10_z_us r 1 2 h14)
    (cut6_3_z_10s r 1 h7)
    (cut6_1_z_us r 1 3 h20)

theorem seed27387 (r : Model) : Yes (asgn r) (seeds 27387) :=
  moveClause r 27387 (sparseMask 0x30503d1041f04d605db08a108c509a909b509d00ab30adf0b6b3199319d31c5329b329d32ab38433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 3 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h10)
    (cut2_3_8_10s r h6)
    (cut2_4_8_us r 3 h12)
    (cut2_8_z_us r 8 4 h16)
    (cut10_2_z_up r 2 8)
    (cut10_3_z_up r 2 10)
    (cut10_4_z_up r 2 3)
    (cut10_8_z_up r 2 4)
    (cut3_2_10_8s r h5)
    (cut3_10_z_us r 10 2 h14)
    (cut3_4_10_us r 3 h9)
    (cut3_8_10_us r 4 h7)
    (cut4_2_z_8s r 3 h11)
    (cut4_10_z_us r 3 2 h13)
    (cut4_3_z_10s r 3 h8)
    (cut4_8_z_us r 3 4 h15)
    (cut8_2_z_us r 4 8 h18)
    (cut8_10_z_up r 4 2 h20)
    (cut8_3_z_10p r 4 h19)
    (cut8_4_z_us r 4 3 h17)

theorem seed27388 (r : Model) : Yes (asgn r) (seeds 27388) :=
  moveClause r 27388 (sparseMask 0x9700d903d104d605db08a108c509a909b509d00ab30adf0b6b3199319d31c5329b329d32ab38433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 3 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h10)
    (cut2_3_8_10s r h6)
    (cut2_4_8_us r 3 h12)
    (cut2_8_z_us r 8 4 h16)
    (cut10_2_z_up r 2 8)
    (cut10_3_z_up r 2 10)
    (cut10_4_z_up r 2 3)
    (cut10_8_z_up r 2 4)
    (cut3_2_10_8s r h5)
    (cut3_10_z_us r 10 2 h14)
    (cut3_4_10_us r 3 h9)
    (cut3_8_10_us r 4 h7)
    (cut4_2_z_8s r 3 h11)
    (cut4_10_z_us r 3 2 h13)
    (cut4_3_z_10s r 3 h8)
    (cut4_8_z_us r 3 4 h15)
    (cut8_2_z_us r 4 8 h18)
    (cut8_10_z_up r 4 2 h20)
    (cut8_3_z_10p r 4 h19)
    (cut8_4_z_us r 4 3 h17)

theorem seed27389 (r : Model) : Yes (asgn r) (seeds 27389) :=
  moveClause r 27389 (sparseMask 0x30b03e2041f05ec092f094b09a909b50ab30adf0b7131d131d531f9329b329d32ad38b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 10 3 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h10)
    (cut2_3_9_10s r h6)
    (cut2_4_9_us r 3 h12)
    (cut2_9_z_us r 9 4 h16)
    (cut10_2_z_up r 2 9)
    (cut10_3_z_up r 2 10)
    (cut10_4_z_up r 2 3)
    (cut10_9_z_up r 2 4)
    (cut3_2_10_9s r h5)
    (cut3_10_z_us r 10 2 h14)
    (cut3_4_10_us r 3 h9)
    (cut3_9_10_us r 4 h7)
    (cut4_2_z_9s r 3 h11)
    (cut4_10_z_us r 3 2 h13)
    (cut4_3_z_10s r 3 h8)
    (cut4_9_z_us r 3 4 h15)
    (cut9_2_z_up r 4 9 h17)
    (cut9_10_z_up r 4 2)
    (cut9_3_z_10p r 4)
    (cut9_4_z_up r 4 3 h18)

theorem seed27390 (r : Model) : Yes (asgn r) (seeds 27390) :=
  moveClause r 27390 (sparseMask 0x9300d903bd06af07b1082d09a909bf09cd0ab30aed30ef31633167318b329f32a132a935c9377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq7184 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 2 10 3 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h11)
    (cut2_3_7_10s r h6)
    (cut2_5_7_us r 3 h13)
    (cut2_7_z_5s r 7 h14)
    (cut10_2_z_up r 2 7)
    (cut10_3_z_up r 2 10)
    (cut10_5_z_up r 2 3)
    (cut10_7_z_up r 2 5)
    (cut3_2_10_7s r h5)
    (cut3_10_z_us r 10 2 h17)
    (cut3_5_10_us r 3 h10)
    (cut3_7_10_5s r h7)
    (cut5_2_z_7s r 3 h12)
    (cut5_10_z_us r 3 2 h16)
    (cut5_3_z_10s r 3 h9)
    (cut5_7_z_us r 3 5 h18)
    (cut7_2_z_us r 5 7 h20)
    (cut7_10_z_us r 5 2 h15)
    (cut7_3_z_10s r 5 h8)
    (cut7_5_z_us r 5 3 h19)

theorem seed27391 (r : Model) : Yes (asgn r) (seeds 27391) :=
  moveClause r 27391 (sparseMask 0x30503d1041f04d606c1086508d509a909bf09d00ab30aed30f931a131a531c5329f32a135cb38433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq7185 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6652 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 3 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h10)
    (cut2_3_8_10s r h6)
    (cut2_5_8_us r 3 h12)
    (cut2_8_z_5s r 8 h13)
    (cut10_2_z_up r 2 8)
    (cut10_3_z_up r 2 10)
    (cut10_5_z_up r 2 3)
    (cut10_8_z_up r 2 5)
    (cut3_2_10_8s r h5)
    (cut3_10_z_us r 10 2 h15)
    (cut3_5_10_us r 3 h9)
    (cut3_8_10_5s r h7)
    (cut5_2_z_8s r 3 h11)
    (cut5_10_z_us r 3 2 h14)
    (cut5_3_z_10s r 3 h8)
    (cut5_8_z_us r 3 5 h16)
    (cut8_2_z_us r 5 8 h18)
    (cut8_10_z_up r 5 2 h20)
    (cut8_3_z_10p r 5 h19)
    (cut8_5_z_us r 5 3 h17)

theorem seed27392 (r : Model) : Yes (asgn r) (seeds 27392) :=
  moveClause r 27392 (sparseMask 0x30b03e2041f06d008fd095709a909bf0ab30aed310331d931dd31f9329f32a135cd38b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq7186 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 10 3 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h10)
    (cut2_3_9_10s r h6)
    (cut2_5_9_us r 3 h12)
    (cut2_9_z_5s r 9 h13)
    (cut10_2_z_up r 2 9)
    (cut10_3_z_up r 2 10)
    (cut10_5_z_up r 2 3)
    (cut10_9_z_up r 2 5)
    (cut3_2_10_9s r h5)
    (cut3_10_z_us r 10 2 h15)
    (cut3_5_10_us r 3 h9)
    (cut3_9_10_5s r h7)
    (cut5_2_z_9s r 3 h11)
    (cut5_10_z_us r 3 2 h14)
    (cut5_3_z_10s r 3 h8)
    (cut5_9_z_us r 3 5 h16)
    (cut9_2_z_up r 5 9 h17)
    (cut9_10_z_up r 5 2)
    (cut9_3_z_10p r 5)
    (cut9_5_z_up r 5 3 h18)

theorem seed27393 (r : Model) : Yes (asgn r) (seeds 27393) :=
  moveClause r 27393 (sparseMask 0x2f303a7041f0609069b076f09a909c70ab30af930e5310d3123312732a332a5334d3583358536c536c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7311 r) rfl
  let h6 := neg h (eq7310 r) rfl
  let h7 := neg h (eq7150 r) rfl
  let h8 := neg h (eq7149 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 10 3 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_5_us r 2 h14)
    (cut2_3_5_10s r h8)
    (cut2_6_5_us r 3 h15)
    (cut2_5_z_6s r 5 h13)
    (cut10_2_z_up r 2 5)
    (cut10_3_z_up r 2 10)
    (cut10_6_z_up r 2 3)
    (cut10_5_z_up r 2 6)
    (cut3_2_10_5s r h7)
    (cut3_10_z_us r 10 2 h17)
    (cut3_6_10_us r 3 h11)
    (cut3_5_10_6s r h6)
    (cut6_2_z_us r 3 5 h20)
    (cut6_10_z_us r 3 2 h16)
    (cut6_3_z_10s r 3 h10)
    (cut6_5_z_us r 3 6 h19)
    (cut5_2_6_us r 5 h12)
    (cut5_10_6_us r 2 h9)
    (cut5_3_6_10s r h5)
    (cut5_6_z_us r 6 3 h18)

theorem seed27394 (r : Model) : Yes (asgn r) (seeds 27394) :=
  moveClause r 27394 (sparseMask 0x30503d1041f04d6084b086d08ef09a909cd09d00ab30b03317731b131b531c532a732a937bf38433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq7435 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 3 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h10)
    (cut2_3_8_10s r h6)
    (cut2_7_8_us r 3 h12)
    (cut2_8_z_7s r 8 h13)
    (cut10_2_z_up r 2 8)
    (cut10_3_z_up r 2 10)
    (cut10_7_z_up r 2 3)
    (cut10_8_z_up r 2 7)
    (cut3_2_10_8s r h5)
    (cut3_10_z_us r 10 2 h15)
    (cut3_7_10_us r 3 h9)
    (cut3_8_10_7s r h7)
    (cut7_2_z_8s r 3 h11)
    (cut7_10_z_us r 3 2 h14)
    (cut7_3_z_10s r 3 h8)
    (cut7_8_z_us r 3 7 h16)
    (cut8_2_z_us r 7 8 h18)
    (cut8_10_z_up r 7 2 h20)
    (cut8_3_z_10p r 7 h19)
    (cut8_7_z_us r 7 3 h17)

theorem seed27395 (r : Model) : Yes (asgn r) (seeds 27395) :=
  moveClause r 27395 (sparseMask 0x3d1041f04d6051b05db08a108c5099d09a909d00ab30b0b0b333199319d31fd320132ab32e138673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6700 r) rfl
  let h10 := neg h (eq6698 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 3 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 4 2 h14)
    (cut2_3_z_10s r 4 h10)
    (cut2_8_z_us r 4 3 h16)
    (cut2_4_z_8s r 4 h12)
    (cut10_2_z_up r 2 4)
    (cut10_3_z_up r 2 10)
    (cut10_8_z_up r 2 3)
    (cut10_4_z_up r 2 8)
    (cut3_2_10_us r 4 h9)
    (cut3_10_z_us r 10 2 h13)
    (cut3_8_10_us r 3 h8)
    (cut3_4_10_8s r h6)
    (cut8_2_z_us r 3 4 h18)
    (cut8_10_z_up r 3 2 h20)
    (cut8_3_z_10p r 3 h19)
    (cut8_4_z_us r 3 8 h17)
    (cut4_2_8_us r 4 h11)
    (cut4_10_8_us r 2 h7)
    (cut4_3_8_10s r h5)
    (cut4_8_z_us r 8 3 h15)

theorem seed27396 (r : Model) : Yes (asgn r) (seeds 27396) :=
  moveClause r 27396 (sparseMask 0x30b03d003e2041f04d608f60909096e09a909d00ab30b0b31bd31f131f932ab387538b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq7526 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 3 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h9)
    (cut2_3_9_10s r h6)
    (cut2_8_9_us r 3 h10)
    (cut2_9_z_8s r 9 h11)
    (cut10_2_z_up r 2 9)
    (cut10_3_z_up r 2 10)
    (cut10_8_z_up r 2 3)
    (cut10_9_z_up r 2 8)
    (cut3_2_10_9s r h5)
    (cut3_10_z_us r 10 2 h12)
    (cut3_8_10_us r 3 h8)
    (cut3_9_10_8s r h7)
    (cut8_2_z_9p r 3 h13)
    (cut8_10_z_up r 3 2 h18)
    (cut8_3_z_10p r 3 h15)
    (cut8_9_z_up r 3 8 h17)
    (cut9_2_z_up r 8 9 h14)
    (cut9_10_z_up r 8 2)
    (cut9_3_z_10p r 8)
    (cut9_8_z_up r 8 3 h16)

theorem seed27397 (r : Model) : Yes (asgn r) (seeds 27397) :=
  moveClause r 27397 (sparseMask 0x3e2041f052105ec092f094b099d09a90ab30b110b3331d131d531fd320132ad32f138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6700 r) rfl
  let h10 := neg h (eq6698 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 10 3 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 4 2 h14)
    (cut2_3_z_10s r 4 h10)
    (cut2_9_z_us r 4 3 h16)
    (cut2_4_z_9s r 4 h12)
    (cut10_2_z_up r 2 4)
    (cut10_3_z_up r 2 10)
    (cut10_9_z_up r 2 3)
    (cut10_4_z_up r 2 9)
    (cut3_2_10_us r 4 h9)
    (cut3_10_z_us r 10 2 h13)
    (cut3_9_10_us r 3 h8)
    (cut3_4_10_9s r h6)
    (cut9_2_z_up r 3 4 h17)
    (cut9_10_z_up r 3 2)
    (cut9_3_z_10p r 3)
    (cut9_4_z_up r 3 9 h18)
    (cut4_2_9_us r 4 h11)
    (cut4_10_9_us r 2 h7)
    (cut4_3_9_10s r h5)
    (cut4_9_z_us r 9 3 h15)

theorem seed27398 (r : Model) : Yes (asgn r) (seeds 27398) :=
  moveClause r 27398 (sparseMask 0x2f303e2041f061b06d0095709a90ab30b113103310d31d931dd32ad33873583358538cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7150 r) rfl
  let h8 := neg h (eq7149 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 10 3 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_5_us r 2 h13)
    (cut2_3_5_10s r h8)
    (cut2_9_5_us r 3 h14)
    (cut2_5_z_9s r 5 h12)
    (cut10_2_z_up r 2 5)
    (cut10_3_z_up r 2 10)
    (cut10_9_z_up r 2 3)
    (cut10_5_z_up r 2 9)
    (cut3_2_10_5s r h7)
    (cut3_10_z_us r 10 2 h15)
    (cut3_9_10_us r 3 h10)
    (cut3_5_10_9s r h6)
    (cut9_2_z_up r 3 5 h17)
    (cut9_10_z_up r 3 2)
    (cut9_3_z_10p r 3)
    (cut9_5_z_up r 3 9 h18)
    (cut5_2_9_us r 5 h11)
    (cut5_10_9_us r 2 h9)
    (cut5_3_9_10s r h5)
    (cut5_9_z_us r 9 3 h16)

theorem seed27399 (r : Model) : Yes (asgn r) (seeds 27399) :=
  moveClause r 27399 (sparseMask 0x2ff03e2041f04c007c10856096909a909ca0ab30b113181318b31e931ed32ad377f378138d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7404 r) rfl
  let h7 := neg h (eq7403 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq609 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 10 3 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_7_us r 2 h11)
    (cut2_3_7_10s r h7)
    (cut2_9_7_us r 3 h12)
    (cut2_7_z_9s r 7 h10)
    (cut10_2_z_up r 2 7)
    (cut10_3_z_up r 2 10)
    (cut10_9_z_up r 2 3)
    (cut10_7_z_up r 2 9)
    (cut3_2_10_7s r h6)
    (cut3_10_z_us r 10 2 h13)
    (cut3_9_10_us r 3 h8)
    (cut3_7_10_9s r h5)
    (cut9_2_z_up r 3 7 h15)
    (cut9_10_z_up r 3 2)
    (cut9_3_z_10p r 3)
    (cut9_7_z_up r 3 9 h17)
    (cut7_2_9_us r 7 h9)
    (cut7_10_9_up r 2 h18)
    (cut7_3_9_10p r h16)
    (cut7_9_z_us r 9 3 h14)

theorem seed27400 (r : Model) : Yes (asgn r) (seeds 27400) :=
  moveClause r 27400 (sparseMask 0x9300d903e204c007c10856096909a909ca0ab30b113181318b31e931ed32ad377f378138d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7404 r) rfl
  let h7 := neg h (eq7403 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq609 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 2 10 3 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_7_us r 2 h11)
    (cut2_3_7_10s r h7)
    (cut2_9_7_us r 3 h12)
    (cut2_7_z_9s r 7 h10)
    (cut10_2_z_up r 2 7)
    (cut10_3_z_up r 2 10)
    (cut10_9_z_up r 2 3)
    (cut10_7_z_up r 2 9)
    (cut3_2_10_7s r h6)
    (cut3_10_z_us r 10 2 h13)
    (cut3_9_10_us r 3 h8)
    (cut3_7_10_9s r h5)
    (cut9_2_z_up r 3 7 h15)
    (cut9_10_z_up r 3 2)
    (cut9_3_z_10p r 3)
    (cut9_7_z_up r 3 9 h17)
    (cut7_2_9_us r 7 h9)
    (cut7_10_9_up r 2 h18)
    (cut7_3_9_10p r h16)
    (cut7_9_z_us r 9 3 h14)

theorem seed27401 (r : Model) : Yes (asgn r) (seeds 27401) :=
  moveClause r 27401 (sparseMask 0x30503d003e2041f087308f6096e09a90ab30b1131bd31c531f132ad3843384538d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7502 r) rfl
  let h7 := neg h (eq7501 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 2 10 3 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_8_us r 2 h10)
    (cut2_3_8_10s r h7)
    (cut2_9_8_us r 3 h11)
    (cut2_8_z_9s r 8 h9)
    (cut10_2_z_up r 2 8)
    (cut10_3_z_up r 2 10)
    (cut10_9_z_up r 2 3)
    (cut10_8_z_up r 2 9)
    (cut3_2_10_8s r h6)
    (cut3_10_z_us r 10 2 h12)
    (cut3_9_10_us r 3 h8)
    (cut3_8_10_9s r h5)
    (cut9_2_z_up r 3 8 h14)
    (cut9_10_z_up r 3 2)
    (cut9_3_z_10p r 3)
    (cut9_8_z_up r 3 9 h15)
    (cut8_2_9_up r 8 h13)
    (cut8_10_9_up r 2)
    (cut8_3_9_10p r )
    (cut8_9_z_up r 9 3 h16)

theorem seed27402 (r : Model) : Yes (asgn r) (seeds 27402) :=
  moveClause r 27402 (sparseMask 0x93011302af03bd07df07f3099109b509cd0a370ab30b25318b320332073251325332fb32fd37833785) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq139 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7406 r) rfl
  let h6 := neg h (eq7405 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6741 r) rfl
  let h10 := neg h (eq6740 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 2 10 4 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h13)
    (cut2_4_7_10s r h6)
    (cut2_1_7_us r 4 h9)
    (cut2_7_z_us r 7 1 h17)
    (cut10_2_z_up r 2 7)
    (cut10_4_z_up r 2 10)
    (cut10_1_z_up r 2 4)
    (cut10_7_z_up r 2 1)
    (cut4_2_10_7s r h5)
    (cut4_10_z_us r 10 2 h15)
    (cut4_1_10_us r 4 h11)
    (cut4_7_10_us r 1 h8)
    (cut1_2_z_7s r 4 h10)
    (cut1_10_z_us r 4 2 h16)
    (cut1_4_z_10s r 4 h12)
    (cut1_7_z_us r 4 1 h18)
    (cut7_2_z_us r 1 7 h19)
    (cut7_10_z_us r 1 2 h14)
    (cut7_4_z_10s r 1 h7)
    (cut7_1_z_us r 1 4 h20)

theorem seed27403 (r : Model) : Yes (asgn r) (seeds 27403) :=
  moveClause r 27403 (sparseMask 0x30b03e204ea0527092f093d09a909b50ab30b110b4131c931cd31f9329b329d330138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 2 10 4 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h10)
    (cut2_4_9_10s r h6)
    (cut2_3_9_us r 4 h12)
    (cut2_9_z_us r 9 3 h16)
    (cut10_2_z_up r 2 9)
    (cut10_4_z_up r 2 10)
    (cut10_3_z_up r 2 4)
    (cut10_9_z_up r 2 3)
    (cut4_2_10_9s r h5)
    (cut4_10_z_us r 10 2 h13)
    (cut4_3_10_us r 4 h8)
    (cut4_9_10_us r 3 h7)
    (cut3_2_z_9s r 4 h11)
    (cut3_10_z_us r 4 2 h14)
    (cut3_4_z_10s r 4 h9)
    (cut3_9_z_us r 4 3 h15)
    (cut9_2_z_up r 3 9 h17)
    (cut9_10_z_up r 3 2)
    (cut9_4_z_10p r 3)
    (cut9_3_z_up r 3 4 h18)

theorem seed27404 (r : Model) : Yes (asgn r) (seeds 27404) :=
  moveClause r 27404 (sparseMask 0x3bd040d04c5052707f30807099d09b509cd0ab30ad10b633153315732053209326532fb32fd37b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 10 4 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 3 2 h16)
    (cut2_4_z_10s r 3 h11)
    (cut2_7_z_us r 3 4 h18)
    (cut2_3_z_7s r 3 h13)
    (cut10_2_z_up r 2 3)
    (cut10_4_z_up r 2 10)
    (cut10_7_z_up r 2 4)
    (cut10_3_z_up r 2 7)
    (cut4_2_10_us r 3 h10)
    (cut4_10_z_us r 10 2 h15)
    (cut4_7_10_us r 4 h8)
    (cut4_3_10_7s r h5)
    (cut7_2_z_us r 4 3 h20)
    (cut7_10_z_us r 4 2 h14)
    (cut7_4_z_10s r 4 h7)
    (cut7_3_z_us r 4 7 h19)
    (cut3_2_7_us r 3 h12)
    (cut3_10_7_us r 2 h9)
    (cut3_4_7_10s r h6)
    (cut3_7_z_us r 7 4 h17)

theorem seed27405 (r : Model) : Yes (asgn r) (seeds 27405) :=
  moveClause r 27405 (sparseMask 0x2f303bd0527060f06af082d09b509cd0ab30b6330ef310d3163316732fb32fd335f3587358937db37dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7450 r) rfl
  let h6 := neg h (eq7449 r) rfl
  let h7 := neg h (eq7152 r) rfl
  let h8 := neg h (eq7151 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6825 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 10 4 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_5_us r 2 h14)
    (cut2_4_5_10s r h8)
    (cut2_7_5_us r 4 h15)
    (cut2_5_z_7s r 5 h13)
    (cut10_2_z_up r 2 5)
    (cut10_4_z_up r 2 10)
    (cut10_7_z_up r 2 4)
    (cut10_5_z_up r 2 7)
    (cut4_2_10_5s r h7)
    (cut4_10_z_us r 10 2 h17)
    (cut4_7_10_us r 4 h11)
    (cut4_5_10_7s r h6)
    (cut7_2_z_us r 4 5 h20)
    (cut7_10_z_us r 4 2 h16)
    (cut7_4_z_10s r 4 h10)
    (cut7_5_z_us r 4 7 h19)
    (cut5_2_7_us r 5 h12)
    (cut5_10_7_us r 2 h9)
    (cut5_4_7_10s r h5)
    (cut5_7_z_us r 7 4 h18)

theorem seed27406 (r : Model) : Yes (asgn r) (seeds 27406) :=
  moveClause r 27406 (sparseMask 0x3d1041304d9052705d808a108b3099d09b509d00ab30ad10b6b3191319532053209327d32ff38673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 4 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 3 2 h14)
    (cut2_4_z_10s r 3 h10)
    (cut2_8_z_us r 3 4 h16)
    (cut2_3_z_8s r 3 h12)
    (cut10_2_z_up r 2 3)
    (cut10_4_z_up r 2 10)
    (cut10_8_z_up r 2 4)
    (cut10_3_z_up r 2 8)
    (cut4_2_10_us r 3 h9)
    (cut4_10_z_us r 10 2 h13)
    (cut4_8_10_us r 4 h7)
    (cut4_3_10_8s r h5)
    (cut8_2_z_us r 4 3 h18)
    (cut8_10_z_up r 4 2 h20)
    (cut8_4_z_10p r 4 h19)
    (cut8_3_z_us r 4 8 h17)
    (cut3_2_8_us r 3 h11)
    (cut3_10_8_us r 2 h8)
    (cut3_4_8_10s r h6)
    (cut3_8_z_us r 8 4 h15)

theorem seed27407 (r : Model) : Yes (asgn r) (seeds 27407) :=
  moveClause r 27407 (sparseMask 0x2f303d1052705d8061506c108d509b509d00ab30b6b30f9310d31a131a532ff33733587358938833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq7152 r) rfl
  let h8 := neg h (eq7151 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6827 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6652 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 4 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_5_us r 2 h13)
    (cut2_4_5_10s r h8)
    (cut2_8_5_us r 4 h14)
    (cut2_5_z_8s r 5 h12)
    (cut10_2_z_up r 2 5)
    (cut10_4_z_up r 2 10)
    (cut10_8_z_up r 2 4)
    (cut10_5_z_up r 2 8)
    (cut4_2_10_5s r h7)
    (cut4_10_z_us r 10 2 h15)
    (cut4_8_10_us r 4 h10)
    (cut4_5_10_8s r h6)
    (cut8_2_z_us r 4 5 h18)
    (cut8_10_z_up r 4 2 h20)
    (cut8_4_z_10p r 4 h19)
    (cut8_5_z_us r 4 8 h17)
    (cut5_2_8_us r 5 h11)
    (cut5_10_8_us r 2 h9)
    (cut5_4_8_10s r h5)
    (cut5_8_z_us r 8 4 h16)

theorem seed27408 (r : Model) : Yes (asgn r) (seeds 27408) :=
  moveClause r 27408 (sparseMask 0x2f903d1052705d806f3079108e309b509d00ab30b6b3139314d31a931ad32ff33f53689368b38873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq7281 r) rfl
  let h8 := neg h (eq7280 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6827 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 4 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_6_us r 2 h13)
    (cut2_4_6_10s r h8)
    (cut2_8_6_us r 4 h14)
    (cut2_6_z_8s r 6 h12)
    (cut10_2_z_up r 2 6)
    (cut10_4_z_up r 2 10)
    (cut10_8_z_up r 2 4)
    (cut10_6_z_up r 2 8)
    (cut4_2_10_6s r h7)
    (cut4_10_z_us r 10 2 h15)
    (cut4_8_10_us r 4 h10)
    (cut4_6_10_8s r h6)
    (cut8_2_z_us r 4 6 h18)
    (cut8_10_z_up r 4 2 h20)
    (cut8_4_z_10p r 4 h19)
    (cut8_6_z_us r 4 8 h17)
    (cut6_2_8_us r 6 h11)
    (cut6_10_8_us r 2 h9)
    (cut6_4_8_10s r h5)
    (cut6_8_z_us r 8 4 h16)

theorem seed27409 (r : Model) : Yes (asgn r) (seeds 27409) :=
  moveClause r 27409 (sparseMask 0x3e2041904ea0527092f093d099d09b50ab30ad10b7131c931cd320532093295330138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 2 10 4 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 3 2 h14)
    (cut2_4_z_10s r 3 h10)
    (cut2_9_z_us r 3 4 h16)
    (cut2_3_z_9s r 3 h12)
    (cut10_2_z_up r 2 3)
    (cut10_4_z_up r 2 10)
    (cut10_9_z_up r 2 4)
    (cut10_3_z_up r 2 9)
    (cut4_2_10_us r 3 h9)
    (cut4_10_z_us r 10 2 h13)
    (cut4_9_10_us r 4 h7)
    (cut4_3_10_9s r h5)
    (cut9_2_z_up r 4 3 h17)
    (cut9_10_z_up r 4 2)
    (cut9_4_z_10p r 4)
    (cut9_3_z_up r 4 9 h18)
    (cut3_2_9_us r 3 h11)
    (cut3_10_9_us r 2 h8)
    (cut3_4_9_10s r h6)
    (cut3_9_z_us r 9 4 h15)

theorem seed27410 (r : Model) : Yes (asgn r) (seeds 27410) :=
  moveClause r 27410 (sparseMask 0x2f303e20527061b06d0095709b50ab30b713103310d31d931dd330133873587358938db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7152 r) rfl
  let h8 := neg h (eq7151 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6828 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 10 4 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_5_us r 2 h13)
    (cut2_4_5_10s r h8)
    (cut2_9_5_us r 4 h14)
    (cut2_5_z_9s r 5 h12)
    (cut10_2_z_up r 2 5)
    (cut10_4_z_up r 2 10)
    (cut10_9_z_up r 2 4)
    (cut10_5_z_up r 2 9)
    (cut4_2_10_5s r h7)
    (cut4_10_z_us r 10 2 h15)
    (cut4_9_10_us r 4 h10)
    (cut4_5_10_9s r h6)
    (cut9_2_z_up r 4 5 h17)
    (cut9_10_z_up r 4 2)
    (cut9_4_z_10p r 4)
    (cut9_5_z_up r 4 9 h18)
    (cut5_2_9_us r 5 h11)
    (cut5_10_9_us r 2 h9)
    (cut5_4_9_10s r h5)
    (cut5_9_z_us r 9 4 h16)

theorem seed27411 (r : Model) : Yes (asgn r) (seeds 27411) :=
  moveClause r 27411 (sparseMask 0x2f903e2052706f9079e096109b50ab30b713143314d31e131e5330134033689368b38df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7281 r) rfl
  let h8 := neg h (eq7280 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6828 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 10 4 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_6_us r 2 h13)
    (cut2_4_6_10s r h8)
    (cut2_9_6_us r 4 h14)
    (cut2_6_z_9s r 6 h12)
    (cut10_2_z_up r 2 6)
    (cut10_4_z_up r 2 10)
    (cut10_9_z_up r 2 4)
    (cut10_6_z_up r 2 9)
    (cut4_2_10_6s r h7)
    (cut4_10_z_us r 10 2 h15)
    (cut4_9_10_us r 4 h10)
    (cut4_6_10_9s r h6)
    (cut9_2_z_up r 4 6 h17)
    (cut9_10_z_up r 4 2)
    (cut9_4_z_10p r 4)
    (cut9_6_z_up r 4 9 h18)
    (cut6_2_9_us r 6 h11)
    (cut6_10_9_us r 2 h9)
    (cut6_4_9_10s r h5)
    (cut6_9_z_us r 9 4 h16)

theorem seed27412 (r : Model) : Yes (asgn r) (seeds 27412) :=
  moveClause r 27412 (sparseMask 0x2ff03e2052705c207c10856096909b509ca0ab30b713181318b31e931ed33013783378538e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7406 r) rfl
  let h7 := neg h (eq7405 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 10 4 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_7_us r 2 h11)
    (cut2_4_7_10s r h7)
    (cut2_9_7_us r 4 h12)
    (cut2_7_z_9s r 7 h10)
    (cut10_2_z_up r 2 7)
    (cut10_4_z_up r 2 10)
    (cut10_9_z_up r 2 4)
    (cut10_7_z_up r 2 9)
    (cut4_2_10_7s r h6)
    (cut4_10_z_us r 10 2 h13)
    (cut4_9_10_us r 4 h8)
    (cut4_7_10_9s r h5)
    (cut9_2_z_up r 4 7 h15)
    (cut9_10_z_up r 4 2)
    (cut9_4_z_10p r 4)
    (cut9_7_z_up r 4 9 h17)
    (cut7_2_9_us r 7 h9)
    (cut7_10_9_up r 2 h18)
    (cut7_4_9_10p r h16)
    (cut7_9_z_us r 9 4 h14)

theorem seed27413 (r : Model) : Yes (asgn r) (seeds 27413) :=
  moveClause r 27413 (sparseMask 0x30503d003e20527087308f6096e09b50ab30b7131bd31c531f133013847384938e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7504 r) rfl
  let h7 := neg h (eq7503 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1244 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 2 10 4 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_8_us r 2 h10)
    (cut2_4_8_10s r h7)
    (cut2_9_8_us r 4 h11)
    (cut2_8_z_9s r 8 h9)
    (cut10_2_z_up r 2 8)
    (cut10_4_z_up r 2 10)
    (cut10_9_z_up r 2 4)
    (cut10_8_z_up r 2 9)
    (cut4_2_10_8s r h6)
    (cut4_10_z_us r 10 2 h12)
    (cut4_9_10_us r 4 h8)
    (cut4_8_10_9s r h5)
    (cut9_2_z_up r 4 8 h14)
    (cut9_10_z_up r 4 2)
    (cut9_4_z_10p r 4)
    (cut9_8_z_up r 4 9 h15)
    (cut8_2_9_up r 8 h13)
    (cut8_10_9_up r 2)
    (cut8_4_9_10p r )
    (cut8_9_z_up r 9 4 h16)

theorem seed27414 (r : Model) : Yes (asgn r) (seeds 27414) :=
  moveClause r 27414 (sparseMask 0x93014101df02af03bd07f309bf09cd0a370ab330ed310b318b320b320f3391339334f334f537873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq162 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7408 r) rfl
  let h6 := neg h (eq7407 r) rfl
  let h7 := neg h (eq7078 r) rfl
  let h8 := neg h (eq7077 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 2 10 5 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h13)
    (cut2_5_7_10s r h6)
    (cut2_1_7_5s r h7)
    (cut2_7_z_us r 7 1 h18)
    (cut10_2_z_up r 2 7)
    (cut10_5_z_up r 2 10)
    (cut10_1_z_up r 2 5)
    (cut10_7_z_up r 2 1)
    (cut5_2_10_7s r h5)
    (cut5_10_z_us r 10 2 h17)
    (cut5_1_10_us r 5 h11)
    (cut5_7_10_us r 1 h10)
    (cut1_2_5_7s r h8)
    (cut1_10_5_us r 2 h14)
    (cut1_5_z_10s r 5 h12)
    (cut1_7_5_us r 1 h15)
    (cut7_2_z_us r 1 7 h19)
    (cut7_10_z_us r 1 2 h16)
    (cut7_5_z_10s r 1 h9)
    (cut7_1_z_us r 1 5 h20)

theorem seed27415 (r : Model) : Yes (asgn r) (seeds 27415) :=
  moveClause r 27415 (sparseMask 0x2f903a7040104af0621072f09bf09c70ab30af9314d3233323b329f32a1338b338d35433545368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq7118 r) rfl
  let h8 := neg h (eq7117 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq6610 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 10 5 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_6_us r 2 h15)
    (cut2_5_6_10s r h6)
    (cut2_3_6_5s r h8)
    (cut2_6_z_us r 6 3 h18)
    (cut10_2_z_up r 2 6)
    (cut10_5_z_up r 2 10)
    (cut10_3_z_up r 2 5)
    (cut10_6_z_up r 2 3)
    (cut5_2_10_6s r h5)
    (cut5_10_z_us r 10 2 h17)
    (cut5_3_10_us r 5 h11)
    (cut5_6_10_us r 3 h10)
    (cut3_2_5_6s r h7)
    (cut3_10_5_us r 2 h13)
    (cut3_5_z_10s r 5 h12)
    (cut3_6_5_us r 3 h14)
    (cut6_2_z_us r 3 6 h20)
    (cut6_10_z_us r 3 2 h16)
    (cut6_5_z_10s r 3 h9)
    (cut6_3_z_us r 3 5 h19)

theorem seed27416 (r : Model) : Yes (asgn r) (seeds 27416) :=
  moveClause r 27416 (sparseMask 0x30503d1040104d9062106be08a109bf09d00ab30b0b31c53237323b329f32a1339735633565384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq7134 r) rfl
  let h8 := neg h (eq7133 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq6670 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 5 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h14)
    (cut2_5_8_10s r h6)
    (cut2_3_8_5s r h8)
    (cut2_8_z_us r 8 3 h16)
    (cut10_2_z_up r 2 8)
    (cut10_5_z_up r 2 10)
    (cut10_3_z_up r 2 5)
    (cut10_8_z_up r 2 3)
    (cut5_2_10_8s r h5)
    (cut5_10_z_us r 10 2 h15)
    (cut5_3_10_us r 5 h10)
    (cut5_8_10_us r 3 h9)
    (cut3_2_5_8s r h7)
    (cut3_10_5_us r 2 h12)
    (cut3_5_z_10s r 5 h11)
    (cut3_8_5_us r 3 h13)
    (cut8_2_z_us r 3 8 h18)
    (cut8_10_z_up r 3 2 h20)
    (cut8_5_z_10p r 3 h19)
    (cut8_3_z_us r 3 5 h17)

theorem seed27417 (r : Model) : Yes (asgn r) (seeds 27417) :=
  moveClause r 27417 (sparseMask 0x97014103d1040104d906be08a109bf09d00ab30b0b31c53237323b329f32a1339735633565384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq162 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq7134 r) rfl
  let h8 := neg h (eq7133 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq6670 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 5 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h14)
    (cut2_5_8_10s r h6)
    (cut2_3_8_5s r h8)
    (cut2_8_z_us r 8 3 h16)
    (cut10_2_z_up r 2 8)
    (cut10_5_z_up r 2 10)
    (cut10_3_z_up r 2 5)
    (cut10_8_z_up r 2 3)
    (cut5_2_10_8s r h5)
    (cut5_10_z_us r 10 2 h15)
    (cut5_3_10_us r 5 h10)
    (cut5_8_10_us r 3 h9)
    (cut3_2_5_8s r h7)
    (cut3_10_5_us r 2 h12)
    (cut3_5_z_10s r 5 h11)
    (cut3_8_5_us r 3 h13)
    (cut8_2_z_us r 3 8 h18)
    (cut8_10_z_up r 3 2 h20)
    (cut8_5_z_10p r 3 h19)
    (cut8_3_z_us r 3 5 h17)

theorem seed27418 (r : Model) : Yes (asgn r) (seeds 27418) :=
  moveClause r 27418 (sparseMask 0x30b03e2040104ea0621092f09bf0ab30b1131f93239323b329f32a1339b3573357538bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq7142 r) rfl
  let h8 := neg h (eq7141 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6696 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 2 10 5 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h14)
    (cut2_5_9_10s r h6)
    (cut2_3_9_5s r h8)
    (cut2_9_z_us r 9 3 h16)
    (cut10_2_z_up r 2 9)
    (cut10_5_z_up r 2 10)
    (cut10_3_z_up r 2 5)
    (cut10_9_z_up r 2 3)
    (cut5_2_10_9s r h5)
    (cut5_10_z_us r 10 2 h15)
    (cut5_3_10_us r 5 h10)
    (cut5_9_10_us r 3 h9)
    (cut3_2_5_9s r h7)
    (cut3_10_5_us r 2 h12)
    (cut3_5_z_10s r 5 h11)
    (cut3_9_5_us r 3 h13)
    (cut9_2_z_up r 3 9 h17)
    (cut9_10_z_up r 3 2)
    (cut9_5_z_10p r 3)
    (cut9_3_z_up r 3 5 h18)

theorem seed27419 (r : Model) : Yes (asgn r) (seeds 27419) :=
  moveClause r 27419 (sparseMask 0x2ff03bd050905c7062107f309bf09cd0ab30b63318b32b132b732f332f5339133933557355937873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7408 r) rfl
  let h6 := neg h (eq7407 r) rfl
  let h7 := neg h (eq7128 r) rfl
  let h8 := neg h (eq7127 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6822 r) rfl
  let h12 := neg h (eq6821 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq6788 r) rfl
  let h15 := neg h (eq6641 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 10 5 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h15)
    (cut2_5_7_10s r h6)
    (cut2_4_7_5s r h8)
    (cut2_7_z_us r 7 4 h18)
    (cut10_2_z_up r 2 7)
    (cut10_5_z_up r 2 10)
    (cut10_4_z_up r 2 5)
    (cut10_7_z_up r 2 4)
    (cut5_2_10_7s r h5)
    (cut5_10_z_us r 10 2 h17)
    (cut5_4_10_us r 5 h11)
    (cut5_7_10_us r 4 h10)
    (cut4_2_5_7s r h7)
    (cut4_10_5_us r 2 h13)
    (cut4_5_z_10s r 5 h12)
    (cut4_7_5_us r 4 h14)
    (cut7_2_z_us r 4 7 h20)
    (cut7_10_z_us r 4 2 h16)
    (cut7_5_z_10s r 4 h9)
    (cut7_4_z_us r 4 5 h19)

theorem seed27420 (r : Model) : Yes (asgn r) (seeds 27420) :=
  moveClause r 27420 (sparseMask 0x30503d1050905db062106be08a109bf09d00ab30b6b31c532b332b732f332f5339735673569384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq7136 r) rfl
  let h8 := neg h (eq7135 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6670 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 5 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h14)
    (cut2_5_8_10s r h6)
    (cut2_4_8_5s r h8)
    (cut2_8_z_us r 8 4 h16)
    (cut10_2_z_up r 2 8)
    (cut10_5_z_up r 2 10)
    (cut10_4_z_up r 2 5)
    (cut10_8_z_up r 2 4)
    (cut5_2_10_8s r h5)
    (cut5_10_z_us r 10 2 h15)
    (cut5_4_10_us r 5 h10)
    (cut5_8_10_us r 4 h9)
    (cut4_2_5_8s r h7)
    (cut4_10_5_us r 2 h12)
    (cut4_5_z_10s r 5 h11)
    (cut4_8_5_us r 4 h13)
    (cut8_2_z_us r 4 8 h18)
    (cut8_10_z_up r 4 2 h20)
    (cut8_5_z_10p r 4 h19)
    (cut8_4_z_us r 4 5 h17)

theorem seed27421 (r : Model) : Yes (asgn r) (seeds 27421) :=
  moveClause r 27421 (sparseMask 0x3a7050f05b1062106e7099d09bf09c70ab30b3330e5311b311f320d321132af32c3338b338d36ed36ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7331 r) rfl
  let h6 := neg h (eq7330 r) rfl
  let h7 := neg h (eq6898 r) rfl
  let h8 := neg h (eq6897 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6787 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6587 r) rfl
  let h14 := neg h (eq6585 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 10 5 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 4 2 h18)
    (cut2_5_z_10s r 4 h12)
    (cut2_6_z_5s r 4 h15)
    (cut2_4_z_6s r 4 h14)
    (cut10_2_z_up r 2 4)
    (cut10_5_z_up r 2 10)
    (cut10_6_z_up r 2 5)
    (cut10_4_z_up r 2 6)
    (cut5_2_10_us r 4 h11)
    (cut5_10_z_us r 10 2 h17)
    (cut5_6_10_us r 5 h8)
    (cut5_4_10_6s r h5)
    (cut6_2_z_us r 5 4 h20)
    (cut6_10_z_us r 5 2 h16)
    (cut6_5_z_10s r 5 h7)
    (cut6_4_z_us r 5 6 h19)
    (cut4_2_6_us r 4 h13)
    (cut4_10_6_us r 2 h9)
    (cut4_5_6_10s r h6)
    (cut4_6_z_5s r 6 h10)

theorem seed27422 (r : Model) : Yes (asgn r) (seeds 27422) :=
  moveClause r 27422 (sparseMask 0x30503d1062106be06e70791086908e309bf09c709d00ab3313931ad31c5338b338d356b370b384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq7345 r) rfl
  let h8 := neg h (eq7137 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 5 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h11)
    (cut2_5_8_10s r h6)
    (cut2_6_8_5s r h8)
    (cut2_8_z_6s r 8 h13)
    (cut10_2_z_up r 2 8)
    (cut10_5_z_up r 2 10)
    (cut10_6_z_up r 2 5)
    (cut10_8_z_up r 2 6)
    (cut5_2_10_8s r h5)
    (cut5_10_z_us r 10 2 h15)
    (cut5_6_10_us r 5 h10)
    (cut5_8_10_6s r h7)
    (cut6_2_z_8s r 5 h12)
    (cut6_10_z_us r 5 2 h14)
    (cut6_5_z_10s r 5 h9)
    (cut6_8_z_us r 5 6 h16)
    (cut8_2_z_us r 6 8 h18)
    (cut8_10_z_up r 6 2 h20)
    (cut8_5_z_10p r 6 h19)
    (cut8_6_z_us r 6 5 h17)

theorem seed27423 (r : Model) : Yes (asgn r) (seeds 27423) :=
  moveClause r 27423 (sparseMask 0x3bd040d04c5062107b1099d09bf09cd0ab30ad130ef31533157320d3211323532653391339337b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6615 r) rfl
  let h14 := neg h (eq6613 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 10 5 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 3 2 h18)
    (cut2_5_z_10s r 3 h12)
    (cut2_7_z_5s r 3 h15)
    (cut2_3_z_7s r 3 h14)
    (cut10_2_z_up r 2 3)
    (cut10_5_z_up r 2 10)
    (cut10_7_z_up r 2 5)
    (cut10_3_z_up r 2 7)
    (cut5_2_10_us r 3 h11)
    (cut5_10_z_us r 10 2 h17)
    (cut5_7_10_us r 5 h8)
    (cut5_3_10_7s r h5)
    (cut7_2_z_us r 5 3 h20)
    (cut7_10_z_us r 5 2 h16)
    (cut7_5_z_10s r 5 h7)
    (cut7_3_z_us r 5 7 h19)
    (cut3_2_7_us r 3 h13)
    (cut3_10_7_us r 2 h9)
    (cut3_5_7_10s r h6)
    (cut3_7_z_5s r 7 h10)

theorem seed27424 (r : Model) : Yes (asgn r) (seeds 27424) :=
  moveClause r 27424 (sparseMask 0x2f903bd062106ed078107b1083d09bf09cd0ab3314d316b316f3391339333e7354b368d368f37f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7283 r) rfl
  let h8 := neg h (eq7282 r) rfl
  let h9 := neg h (eq7121 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6901 r) rfl
  let h12 := neg h (eq6900 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6610 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 10 5 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_6_us r 2 h15)
    (cut2_5_6_10s r h8)
    (cut2_7_6_5s r h9)
    (cut2_6_z_7s r 6 h14)
    (cut10_2_z_up r 2 6)
    (cut10_5_z_up r 2 10)
    (cut10_7_z_up r 2 5)
    (cut10_6_z_up r 2 7)
    (cut5_2_10_6s r h7)
    (cut5_10_z_us r 10 2 h17)
    (cut5_7_10_us r 5 h12)
    (cut5_6_10_7s r h6)
    (cut7_2_z_us r 5 6 h20)
    (cut7_10_z_us r 5 2 h16)
    (cut7_5_z_10s r 5 h11)
    (cut7_6_z_us r 5 7 h19)
    (cut6_2_7_us r 6 h13)
    (cut6_10_7_us r 2 h10)
    (cut6_5_7_10s r h5)
    (cut6_7_z_us r 7 5 h18)

theorem seed27425 (r : Model) : Yes (asgn r) (seeds 27425) :=
  moveClause r 27425 (sparseMask 0x30503d1062106be07b1084b086d08ef09bf09cd09d00ab3317731b531c533913393356d37fb384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq7465 r) rfl
  let h8 := neg h (eq7138 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 5 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h11)
    (cut2_5_8_10s r h6)
    (cut2_7_8_5s r h8)
    (cut2_8_z_7s r 8 h13)
    (cut10_2_z_up r 2 8)
    (cut10_5_z_up r 2 10)
    (cut10_7_z_up r 2 5)
    (cut10_8_z_up r 2 7)
    (cut5_2_10_8s r h5)
    (cut5_10_z_us r 10 2 h15)
    (cut5_7_10_us r 5 h10)
    (cut5_8_10_7s r h7)
    (cut7_2_z_8s r 5 h12)
    (cut7_10_z_us r 5 2 h14)
    (cut7_5_z_10s r 5 h9)
    (cut7_8_z_us r 5 7 h16)
    (cut8_2_z_us r 7 8 h18)
    (cut8_10_z_up r 7 2 h20)
    (cut8_5_z_10p r 7 h19)
    (cut8_7_z_us r 7 5 h17)

theorem seed27426 (r : Model) : Yes (asgn r) (seeds 27426) :=
  moveClause r 27426 (sparseMask 0x30b03e2062107b108560905096909bf09cd0ab3318131ed31f933913393357d37fd38bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq7466 r) rfl
  let h8 := neg h (eq7146 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 2 10 5 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h11)
    (cut2_5_9_10s r h6)
    (cut2_7_9_5s r h8)
    (cut2_9_z_7s r 9 h13)
    (cut10_2_z_up r 2 9)
    (cut10_5_z_up r 2 10)
    (cut10_7_z_up r 2 5)
    (cut10_9_z_up r 2 7)
    (cut5_2_10_9s r h5)
    (cut5_10_z_us r 10 2 h15)
    (cut5_7_10_us r 5 h10)
    (cut5_9_10_7s r h7)
    (cut7_2_z_9s r 5 h12)
    (cut7_10_z_us r 5 2 h14)
    (cut7_5_z_10s r 5 h9)
    (cut7_9_z_us r 5 7 h16)
    (cut9_2_z_up r 7 9 h17)
    (cut9_10_z_up r 7 2)
    (cut9_5_z_10p r 7)
    (cut9_7_z_up r 7 5 h18)

theorem seed27427 (r : Model) : Yes (asgn r) (seeds 27427) :=
  moveClause r 27427 (sparseMask 0x3d1041304d9062106be0865099d09bf09d00ab30ad130f931913195320d32113237327d3397386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6646 r) rfl
  let h13 := neg h (eq6644 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 5 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 3 2 h16)
    (cut2_5_z_10s r 3 h11)
    (cut2_8_z_5s r 3 h14)
    (cut2_3_z_8s r 3 h13)
    (cut10_2_z_up r 2 3)
    (cut10_5_z_up r 2 10)
    (cut10_8_z_up r 2 5)
    (cut10_3_z_up r 2 8)
    (cut5_2_10_us r 3 h10)
    (cut5_10_z_us r 10 2 h15)
    (cut5_8_10_us r 5 h7)
    (cut5_3_10_8s r h5)
    (cut8_2_z_us r 5 3 h18)
    (cut8_10_z_up r 5 2 h20)
    (cut8_5_z_10p r 5 h19)
    (cut8_3_z_us r 5 8 h17)
    (cut3_2_8_us r 3 h12)
    (cut3_10_8_us r 2 h8)
    (cut3_5_8_10s r h6)
    (cut3_8_z_5s r 8 h9)

theorem seed27428 (r : Model) : Yes (asgn r) (seeds 27428) :=
  moveClause r 27428 (sparseMask 0x3e2041904ea062108fd099d09bf0ab30ad1310331c931cd320d321132393295339b38cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6674 r) rfl
  let h13 := neg h (eq6672 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 2 10 5 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 3 2 h16)
    (cut2_5_z_10s r 3 h11)
    (cut2_9_z_5s r 3 h14)
    (cut2_3_z_9s r 3 h13)
    (cut10_2_z_up r 2 3)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut10_3_z_up r 2 9)
    (cut5_2_10_us r 3 h10)
    (cut5_10_z_us r 10 2 h15)
    (cut5_9_10_us r 5 h7)
    (cut5_3_10_9s r h5)
    (cut9_2_z_up r 5 3 h17)
    (cut9_10_z_up r 5 2)
    (cut9_5_z_10p r 5)
    (cut9_3_z_up r 5 9 h18)
    (cut3_2_9_us r 3 h12)
    (cut3_10_9_us r 2 h8)
    (cut3_5_9_10s r h6)
    (cut3_9_z_5s r 9 h9)

theorem seed27429 (r : Model) : Yes (asgn r) (seeds 27429) :=
  moveClause r 27429 (sparseMask 0x3e2052105ec062108fd099d09bf0ab30b33310331d131d5320d321132b532f1339b38db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6678 r) rfl
  let h13 := neg h (eq6676 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 10 5 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 4 2 h16)
    (cut2_5_z_10s r 4 h11)
    (cut2_9_z_5s r 4 h14)
    (cut2_4_z_9s r 4 h13)
    (cut10_2_z_up r 2 4)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut10_4_z_up r 2 9)
    (cut5_2_10_us r 4 h10)
    (cut5_10_z_us r 10 2 h15)
    (cut5_9_10_us r 5 h7)
    (cut5_4_10_9s r h5)
    (cut9_2_z_up r 5 4 h17)
    (cut9_10_z_up r 5 2)
    (cut9_5_z_10p r 5)
    (cut9_4_z_up r 5 9 h18)
    (cut4_2_9_us r 4 h12)
    (cut4_10_9_us r 2 h8)
    (cut4_5_9_10s r h6)
    (cut4_9_z_5s r 9 h9)

theorem seed27430 (r : Model) : Yes (asgn r) (seeds 27430) :=
  moveClause r 27430 (sparseMask 0x2f903e2062106f9079e08fd096109bf0ab3314d31e131e5339b3403354f368d368f38e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7283 r) rfl
  let h8 := neg h (eq7282 r) rfl
  let h9 := neg h (eq7123 r) rfl
  let h10 := neg h (eq6957 r) rfl
  let h11 := neg h (eq6905 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 10 5 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_6_us r 2 h14)
    (cut2_5_6_10s r h8)
    (cut2_9_6_5s r h9)
    (cut2_6_z_9s r 6 h13)
    (cut10_2_z_up r 2 6)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut10_6_z_up r 2 9)
    (cut5_2_10_6s r h7)
    (cut5_10_z_us r 10 2 h15)
    (cut5_9_10_us r 5 h11)
    (cut5_6_10_9s r h6)
    (cut9_2_z_up r 5 6 h17)
    (cut9_10_z_up r 5 2)
    (cut9_5_z_10p r 5)
    (cut9_6_z_up r 5 9 h18)
    (cut6_2_9_us r 6 h12)
    (cut6_10_9_us r 2 h10)
    (cut6_5_9_10s r h5)
    (cut6_9_z_us r 9 5 h16)

theorem seed27431 (r : Model) : Yes (asgn r) (seeds 27431) :=
  moveClause r 27431 (sparseMask 0x2ff03e2062106aa07c1085608fd096909bf09ca0ab3318b31e931ed339b355f3787378938eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7408 r) rfl
  let h7 := neg h (eq7407 r) rfl
  let h8 := neg h (eq7131 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1249 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 10 5 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_7_us r 2 h12)
    (cut2_5_7_10s r h7)
    (cut2_9_7_5s r h8)
    (cut2_7_z_9s r 7 h11)
    (cut10_2_z_up r 2 7)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut10_7_z_up r 2 9)
    (cut5_2_10_7s r h6)
    (cut5_10_z_us r 10 2 h13)
    (cut5_9_10_us r 5 h9)
    (cut5_7_10_9s r h5)
    (cut9_2_z_up r 5 7 h15)
    (cut9_10_z_up r 5 2)
    (cut9_5_z_10p r 5)
    (cut9_7_z_up r 5 9 h17)
    (cut7_2_9_us r 7 h10)
    (cut7_10_9_up r 2 h18)
    (cut7_5_9_10p r h16)
    (cut7_9_z_us r 9 5 h14)

theorem seed27432 (r : Model) : Yes (asgn r) (seeds 27432) :=
  moveClause r 27432 (sparseMask 0x30503d003e20621087308f608fd096e09bf0ab331c531f1339b356f384b384d38ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7506 r) rfl
  let h7 := neg h (eq7505 r) rfl
  let h8 := neg h (eq7139 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 2 10 5 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_8_us r 2 h11)
    (cut2_5_8_10s r h7)
    (cut2_9_8_5s r h8)
    (cut2_8_z_9s r 8 h10)
    (cut10_2_z_up r 2 8)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut10_8_z_up r 2 9)
    (cut5_2_10_8s r h6)
    (cut5_10_z_us r 10 2 h12)
    (cut5_9_10_us r 5 h9)
    (cut5_8_10_9s r h5)
    (cut9_2_z_up r 5 8 h14)
    (cut9_10_z_up r 5 2)
    (cut9_5_z_10p r 5)
    (cut9_8_z_up r 5 9 h15)
    (cut8_2_9_up r 8 h13)
    (cut8_10_9_up r 2)
    (cut8_5_9_10p r )
    (cut8_9_z_up r 9 5 h16)

theorem seed27433 (r : Model) : Yes (asgn r) (seeds 27433) :=
  moveClause r 27433 (sparseMask 0x93016901e502af03bd07f309c709cd0a370ab3312d314b318b321332173407340935f735f9378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7208 r) rfl
  let h8 := neg h (eq7207 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 2 10 6 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h13)
    (cut2_6_7_10s r h6)
    (cut2_1_7_6s r h7)
    (cut2_7_z_us r 7 1 h18)
    (cut10_2_z_up r 2 7)
    (cut10_6_z_up r 2 10)
    (cut10_1_z_up r 2 6)
    (cut10_7_z_up r 2 1)
    (cut6_2_10_7s r h5)
    (cut6_10_z_us r 10 2 h17)
    (cut6_1_10_us r 6 h11)
    (cut6_7_10_us r 1 h10)
    (cut1_2_6_7s r h8)
    (cut1_10_6_us r 2 h14)
    (cut1_6_z_10s r 6 h12)
    (cut1_7_6_us r 1 h15)
    (cut7_2_z_us r 1 7 h19)
    (cut7_10_z_us r 1 2 h16)
    (cut7_6_z_10s r 1 h9)
    (cut7_1_z_us r 1 6 h20)

theorem seed27434 (r : Model) : Yes (asgn r) (seeds 27434) :=
  moveClause r 27434 (sparseMask 0x30b03e2040704ea06ff092f09c70ab30b1131f9324d324f32a332a534113673367538c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq7270 r) rfl
  let h8 := neg h (eq7269 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6696 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 2 10 6 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h14)
    (cut2_6_9_10s r h6)
    (cut2_3_9_6s r h8)
    (cut2_9_z_us r 9 3 h16)
    (cut10_2_z_up r 2 9)
    (cut10_6_z_up r 2 10)
    (cut10_3_z_up r 2 6)
    (cut10_9_z_up r 2 3)
    (cut6_2_10_9s r h5)
    (cut6_10_z_us r 10 2 h15)
    (cut6_3_10_us r 6 h10)
    (cut6_9_10_us r 3 h9)
    (cut3_2_6_9s r h7)
    (cut3_10_6_us r 2 h12)
    (cut3_6_z_10s r 6 h11)
    (cut3_9_6_us r 3 h13)
    (cut9_2_z_up r 3 9 h17)
    (cut9_10_z_up r 3 2)
    (cut9_6_z_10p r 3)
    (cut9_3_z_up r 3 6 h18)

theorem seed27435 (r : Model) : Yes (asgn r) (seeds 27435) :=
  moveClause r 27435 (sparseMask 0x9b016903e2040704ea092f09c70ab30b1131f9324d324f32a332a534113673367538c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq7270 r) rfl
  let h8 := neg h (eq7269 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6696 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 2 10 6 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h14)
    (cut2_6_9_10s r h6)
    (cut2_3_9_6s r h8)
    (cut2_9_z_us r 9 3 h16)
    (cut10_2_z_up r 2 9)
    (cut10_6_z_up r 2 10)
    (cut10_3_z_up r 2 6)
    (cut10_9_z_up r 2 3)
    (cut6_2_10_9s r h5)
    (cut6_10_z_us r 10 2 h15)
    (cut6_3_10_us r 6 h10)
    (cut6_9_10_us r 3 h9)
    (cut3_2_6_9s r h7)
    (cut3_10_6_us r 2 h12)
    (cut3_6_z_10s r 6 h11)
    (cut3_9_6_us r 3 h13)
    (cut9_2_z_up r 3 9 h17)
    (cut9_10_z_up r 3 2)
    (cut9_6_z_10p r 3)
    (cut9_3_z_up r 3 6 h18)

theorem seed27436 (r : Model) : Yes (asgn r) (seeds 27436) :=
  moveClause r 27436 (sparseMask 0x353045b050f06ff099d09a909c70ab30ad10b41311b311f321532193241324332a332a532c332f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6587 r) rfl
  let h15 := neg h (eq6585 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 2 10 6 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 3 2 h18)
    (cut2_6_z_10s r 3 h13)
    (cut2_4_z_6s r 3 h15)
    (cut2_3_z_us r 3 4 h19)
    (cut10_2_z_up r 2 3)
    (cut10_6_z_up r 2 10)
    (cut10_4_z_up r 2 6)
    (cut10_3_z_up r 2 4)
    (cut6_2_10_us r 3 h12)
    (cut6_10_z_us r 10 2 h16)
    (cut6_4_10_us r 6 h5)
    (cut6_3_10_us r 4 h8)
    (cut4_2_6_us r 3 h14)
    (cut4_10_6_us r 2 h7)
    (cut4_6_z_10s r 6 h6)
    (cut4_3_6_us r 4 h10)
    (cut3_2_z_us r 4 3 h20)
    (cut3_10_z_us r 4 2 h17)
    (cut3_6_z_10s r 4 h9)
    (cut3_4_z_6s r 4 h11)

theorem seed27437 (r : Model) : Yes (asgn r) (seeds 27437) :=
  moveClause r 27437 (sparseMask 0x2ff03bd050f05c706ff07f309c709cd0ab30b63318b32bd32c332f732f93407340936533655378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7254 r) rfl
  let h8 := neg h (eq7253 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6824 r) rfl
  let h12 := neg h (eq6823 r) rfl
  let h13 := neg h (eq6797 r) rfl
  let h14 := neg h (eq6794 r) rfl
  let h15 := neg h (eq6641 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 10 6 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h15)
    (cut2_6_7_10s r h6)
    (cut2_4_7_6s r h8)
    (cut2_7_z_us r 7 4 h18)
    (cut10_2_z_up r 2 7)
    (cut10_6_z_up r 2 10)
    (cut10_4_z_up r 2 6)
    (cut10_7_z_up r 2 4)
    (cut6_2_10_7s r h5)
    (cut6_10_z_us r 10 2 h17)
    (cut6_4_10_us r 6 h11)
    (cut6_7_10_us r 4 h10)
    (cut4_2_6_7s r h7)
    (cut4_10_6_us r 2 h13)
    (cut4_6_z_10s r 6 h12)
    (cut4_7_6_us r 4 h14)
    (cut7_2_z_us r 4 7 h20)
    (cut7_10_z_us r 4 2 h16)
    (cut7_6_z_10s r 4 h9)
    (cut7_4_z_us r 4 6 h19)

theorem seed27438 (r : Model) : Yes (asgn r) (seeds 27438) :=
  moveClause r 27438 (sparseMask 0x97016903d1050f05db078e08a109c709d00ab30b6b31c532bf32c332f732f9340d36653667384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq7263 r) rfl
  let h8 := neg h (eq7262 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq6670 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 6 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h14)
    (cut2_6_8_10s r h6)
    (cut2_4_8_6s r h8)
    (cut2_8_z_us r 8 4 h16)
    (cut10_2_z_up r 2 8)
    (cut10_6_z_up r 2 10)
    (cut10_4_z_up r 2 6)
    (cut10_8_z_up r 2 4)
    (cut6_2_10_8s r h5)
    (cut6_10_z_us r 10 2 h15)
    (cut6_4_10_us r 6 h10)
    (cut6_8_10_us r 4 h9)
    (cut4_2_6_8s r h7)
    (cut4_10_6_us r 2 h12)
    (cut4_6_z_10s r 6 h11)
    (cut4_8_6_us r 4 h13)
    (cut8_2_z_us r 4 8 h18)
    (cut8_10_z_up r 4 2 h20)
    (cut8_6_z_10p r 4 h19)
    (cut8_4_z_us r 4 6 h17)

theorem seed27439 (r : Model) : Yes (asgn r) (seeds 27439) :=
  moveClause r 27439 (sparseMask 0x30503d1060906c106ff078e086509c709d00ab330f931c53345334d338b338d340d3669366b384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq7265 r) rfl
  let h8 := neg h (eq7264 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6670 r) rfl
  let h15 := neg h (eq6568 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 6 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h14)
    (cut2_6_8_10s r h6)
    (cut2_5_8_6s r h8)
    (cut2_8_z_5s r 8 h15)
    (cut10_2_z_up r 2 8)
    (cut10_6_z_up r 2 10)
    (cut10_5_z_up r 2 6)
    (cut10_8_z_up r 2 5)
    (cut6_2_10_8s r h5)
    (cut6_10_z_us r 10 2 h16)
    (cut6_5_10_us r 6 h10)
    (cut6_8_10_us r 5 h9)
    (cut5_2_6_8s r h7)
    (cut5_10_6_us r 2 h12)
    (cut5_6_z_10s r 6 h11)
    (cut5_8_6_us r 5 h13)
    (cut8_2_z_us r 5 8 h18)
    (cut8_10_z_up r 5 2 h20)
    (cut8_6_z_10p r 5 h19)
    (cut8_5_z_us r 5 6 h17)

theorem seed27440 (r : Model) : Yes (asgn r) (seeds 27440) :=
  moveClause r 27440 (sparseMask 0x30b03e2060906d006ff08fd09c70ab3310331f93349334d338b338d3411367b367d38c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq7274 r) rfl
  let h8 := neg h (eq7273 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := neg h (eq6696 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 10 6 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h14)
    (cut2_6_9_10s r h6)
    (cut2_5_9_6s r h8)
    (cut2_9_z_5s r 9 h15)
    (cut10_2_z_up r 2 9)
    (cut10_6_z_up r 2 10)
    (cut10_5_z_up r 2 6)
    (cut10_9_z_up r 2 5)
    (cut6_2_10_9s r h5)
    (cut6_10_z_us r 10 2 h16)
    (cut6_5_10_us r 6 h10)
    (cut6_9_10_us r 5 h9)
    (cut5_2_6_9s r h7)
    (cut5_10_6_us r 2 h12)
    (cut5_6_z_10s r 6 h11)
    (cut5_9_6_us r 5 h13)
    (cut9_2_z_up r 5 9 h17)
    (cut9_10_z_up r 5 2)
    (cut9_6_z_10p r 5)
    (cut9_5_z_up r 5 6 h18)

theorem seed27441 (r : Model) : Yes (asgn r) (seeds 27441) :=
  moveClause r 27441 (sparseMask 0x2f303bd060f06af06ff07b509c709cd0ab3310d3163316732193341335f34073409354b358b37f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7153 r) rfl
  let h8 := neg h (eq7121 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6875 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6623 r) rfl
  let h15 := neg h (eq6621 r) rfl
  let h16 := neg h (eq6578 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 10 6 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_5_us r 2 h16)
    (cut2_6_5_10s r h7)
    (cut2_7_5_6s r h8)
    (cut2_5_z_7s r 5 h15)
    (cut10_2_z_up r 2 5)
    (cut10_6_z_up r 2 10)
    (cut10_7_z_up r 2 6)
    (cut10_5_z_up r 2 7)
    (cut6_2_10_us r 5 h13)
    (cut6_10_z_us r 10 2 h18)
    (cut6_7_10_us r 6 h10)
    (cut6_5_10_7s r h5)
    (cut7_2_z_us r 6 5 h20)
    (cut7_10_z_us r 6 2 h17)
    (cut7_6_z_10s r 6 h9)
    (cut7_5_z_us r 6 7 h19)
    (cut5_2_7_us r 5 h14)
    (cut5_10_7_us r 2 h11)
    (cut5_6_7_10s r h6)
    (cut5_7_z_6s r 7 h12)

theorem seed27442 (r : Model) : Yes (asgn r) (seeds 27442) :=
  moveClause r 27442 (sparseMask 0x30503d106ff078e07b5084b086d08e008ef09c709cd09d00ab3317731b531c534073409366d384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq7266 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 6 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h10)
    (cut2_6_8_10s r h6)
    (cut2_7_8_6s r h7)
    (cut2_8_z_7s r 8 h12)
    (cut10_2_z_up r 2 8)
    (cut10_6_z_up r 2 10)
    (cut10_7_z_up r 2 6)
    (cut10_8_z_up r 2 7)
    (cut6_2_10_8s r h5)
    (cut6_10_z_us r 10 2 h14)
    (cut6_7_10_us r 6 h9)
    (cut6_8_10_7p r h19)
    (cut7_2_z_8s r 6 h11)
    (cut7_10_z_us r 6 2 h13)
    (cut7_6_z_10s r 6 h8)
    (cut7_8_z_us r 6 7 h15)
    (cut8_2_z_us r 7 8 h17)
    (cut8_10_z_up r 7 2 h20)
    (cut8_6_z_10p r 7 h18)
    (cut8_7_z_us r 7 6 h16)

theorem seed27443 (r : Model) : Yes (asgn r) (seeds 27443) :=
  moveClause r 27443 (sparseMask 0x30b03e206ff07b508560905095e096909c709cd0ab3318131ed31f934073409367f38c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq7275 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1200 r) rfl
  fiveTest r.q 2 10 6 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h10)
    (cut2_6_9_10s r h6)
    (cut2_7_9_6s r h7)
    (cut2_9_z_7s r 9 h12)
    (cut10_2_z_up r 2 9)
    (cut10_6_z_up r 2 10)
    (cut10_7_z_up r 2 6)
    (cut10_9_z_up r 2 7)
    (cut6_2_10_9s r h5)
    (cut6_10_z_us r 10 2 h14)
    (cut6_7_10_us r 6 h9)
    (cut6_9_10_7p r h18)
    (cut7_2_z_9s r 6 h11)
    (cut7_10_z_us r 6 2 h13)
    (cut7_6_z_10s r 6 h8)
    (cut7_9_z_us r 6 7 h15)
    (cut9_2_z_up r 7 9 h16)
    (cut9_10_z_up r 7 2)
    (cut9_6_z_10p r 7)
    (cut9_7_z_up r 7 6 h17)

theorem seed27444 (r : Model) : Yes (asgn r) (seeds 27444) :=
  moveClause r 27444 (sparseMask 0x3d1051b05db06ff078e0869099d09c709d00ab30b3331393199319d3215321932bf32e1340d38873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6795 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6650 r) rfl
  let h13 := neg h (eq6648 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 6 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 4 2 h16)
    (cut2_6_z_10s r 4 h11)
    (cut2_8_z_6s r 4 h14)
    (cut2_4_z_8s r 4 h13)
    (cut10_2_z_up r 2 4)
    (cut10_6_z_up r 2 10)
    (cut10_8_z_up r 2 6)
    (cut10_4_z_up r 2 8)
    (cut6_2_10_us r 4 h10)
    (cut6_10_z_us r 10 2 h15)
    (cut6_8_10_us r 6 h7)
    (cut6_4_10_8s r h5)
    (cut8_2_z_us r 6 4 h18)
    (cut8_10_z_up r 6 2 h20)
    (cut8_6_z_10p r 6 h19)
    (cut8_4_z_us r 6 8 h17)
    (cut4_2_8_us r 4 h12)
    (cut4_10_8_us r 2 h8)
    (cut4_6_8_10s r h6)
    (cut4_8_z_6s r 8 h9)

theorem seed27445 (r : Model) : Yes (asgn r) (seeds 27445) :=
  moveClause r 27445 (sparseMask 0x2f303d1061506c106ff078e086909c709d00ab3310d31a131a5321933453373340d354d358b38973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq7153 r) rfl
  let h8 := neg h (eq7122 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6654 r) rfl
  let h14 := neg h (eq6652 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 6 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_5_us r 2 h15)
    (cut2_6_5_10s r h7)
    (cut2_8_5_6s r h8)
    (cut2_5_z_8s r 5 h14)
    (cut10_2_z_up r 2 5)
    (cut10_6_z_up r 2 10)
    (cut10_8_z_up r 2 6)
    (cut10_5_z_up r 2 8)
    (cut6_2_10_us r 5 h12)
    (cut6_10_z_us r 10 2 h16)
    (cut6_8_10_us r 6 h9)
    (cut6_5_10_8s r h5)
    (cut8_2_z_us r 6 5 h18)
    (cut8_10_z_up r 6 2 h20)
    (cut8_6_z_10p r 6 h19)
    (cut8_5_z_us r 6 8 h17)
    (cut5_2_8_us r 5 h13)
    (cut5_10_8_us r 2 h10)
    (cut5_6_8_10s r h6)
    (cut5_8_z_6s r 8 h11)

theorem seed27446 (r : Model) : Yes (asgn r) (seeds 27446) :=
  moveClause r 27446 (sparseMask 0x2ff03d106ff077e078e07bb083a084b086908ef09c709cc09d00ab3318b31b131b5340d365b378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7257 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_7_us r 2 h11)
    (cut2_6_7_10s r h6)
    (cut2_8_7_6s r h7)
    (cut2_7_z_8s r 7 h10)
    (cut10_2_z_up r 2 7)
    (cut10_6_z_up r 2 10)
    (cut10_8_z_up r 2 6)
    (cut10_7_z_up r 2 8)
    (cut6_2_10_7s r h5)
    (cut6_10_z_us r 10 2 h12)
    (cut6_8_10_us r 6 h8)
    (cut6_7_10_8p r h18)
    (cut8_2_z_us r 6 7 h15)
    (cut8_10_z_up r 6 2 h20)
    (cut8_6_z_10p r 6 h17)
    (cut8_7_z_us r 6 8 h14)
    (cut7_2_8_us r 7 h9)
    (cut7_10_8_up r 2 h19)
    (cut7_6_8_10p r h16)
    (cut7_8_z_us r 8 6 h13)

theorem seed27447 (r : Model) : Yes (asgn r) (seeds 27447) :=
  moveClause r 27447 (sparseMask 0x93016903d1077e078e07bb083a084b086908ef09c709cc09d00ab3318b31b131b5340d365b378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7257 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 6 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_7_us r 2 h11)
    (cut2_6_7_10s r h6)
    (cut2_8_7_6s r h7)
    (cut2_7_z_8s r 7 h10)
    (cut10_2_z_up r 2 7)
    (cut10_6_z_up r 2 10)
    (cut10_8_z_up r 2 6)
    (cut10_7_z_up r 2 8)
    (cut6_2_10_7s r h5)
    (cut6_10_z_us r 10 2 h12)
    (cut6_8_10_us r 6 h8)
    (cut6_7_10_8p r h18)
    (cut8_2_z_us r 6 7 h15)
    (cut8_10_z_up r 6 2 h20)
    (cut8_6_z_10p r 6 h17)
    (cut8_7_z_us r 6 8 h14)
    (cut7_2_8_us r 7 h9)
    (cut7_10_8_up r 2 h19)
    (cut7_6_8_10p r h16)
    (cut7_8_z_us r 8 6 h13)

theorem seed27448 (r : Model) : Yes (asgn r) (seeds 27448) :=
  moveClause r 27448 (sparseMask 0x3e2041904ea06ff0901099d09c70ab30ad1314331c931cd32153219324d3295341138d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6674 r) rfl
  let h13 := neg h (eq6672 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 2 10 6 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 3 2 h16)
    (cut2_6_z_10s r 3 h11)
    (cut2_9_z_6s r 3 h14)
    (cut2_3_z_9s r 3 h13)
    (cut10_2_z_up r 2 3)
    (cut10_6_z_up r 2 10)
    (cut10_9_z_up r 2 6)
    (cut10_3_z_up r 2 9)
    (cut6_2_10_us r 3 h10)
    (cut6_10_z_us r 10 2 h15)
    (cut6_9_10_us r 6 h7)
    (cut6_3_10_9s r h5)
    (cut9_2_z_up r 6 3 h17)
    (cut9_10_z_up r 6 2)
    (cut9_6_z_10p r 6)
    (cut9_3_z_up r 6 9 h18)
    (cut3_2_9_us r 3 h12)
    (cut3_10_9_us r 2 h8)
    (cut3_6_9_10s r h6)
    (cut3_9_z_6s r 9 h9)

theorem seed27449 (r : Model) : Yes (asgn r) (seeds 27449) :=
  moveClause r 27449 (sparseMask 0x3e2052105ec06ff0901099d09c70ab30b33314331d131d53215321932c132f1341138df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6796 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6678 r) rfl
  let h13 := neg h (eq6676 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 10 6 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 4 2 h16)
    (cut2_6_z_10s r 4 h11)
    (cut2_9_z_6s r 4 h14)
    (cut2_4_z_9s r 4 h13)
    (cut10_2_z_up r 2 4)
    (cut10_6_z_up r 2 10)
    (cut10_9_z_up r 2 6)
    (cut10_4_z_up r 2 9)
    (cut6_2_10_us r 4 h10)
    (cut6_10_z_us r 10 2 h15)
    (cut6_9_10_us r 6 h7)
    (cut6_4_10_9s r h5)
    (cut9_2_z_up r 6 4 h17)
    (cut9_10_z_up r 6 2)
    (cut9_6_z_10p r 6)
    (cut9_4_z_up r 6 9 h18)
    (cut4_2_9_us r 4 h12)
    (cut4_10_9_us r 2 h8)
    (cut4_6_9_10s r h6)
    (cut4_9_z_6s r 9 h9)

theorem seed27450 (r : Model) : Yes (asgn r) (seeds 27450) :=
  moveClause r 27450 (sparseMask 0x2f303e2061b06d006ff090109c70ab3310d31d931dd3219334933873411354f358b38e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7153 r) rfl
  let h8 := neg h (eq7123 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6682 r) rfl
  let h14 := neg h (eq6680 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 10 6 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_5_us r 2 h15)
    (cut2_6_5_10s r h7)
    (cut2_9_5_6s r h8)
    (cut2_5_z_9s r 5 h14)
    (cut10_2_z_up r 2 5)
    (cut10_6_z_up r 2 10)
    (cut10_9_z_up r 2 6)
    (cut10_5_z_up r 2 9)
    (cut6_2_10_us r 5 h12)
    (cut6_10_z_us r 10 2 h16)
    (cut6_9_10_us r 6 h9)
    (cut6_5_10_9s r h5)
    (cut9_2_z_up r 6 5 h17)
    (cut9_10_z_up r 6 2)
    (cut9_6_z_10p r 6)
    (cut9_5_z_up r 6 9 h18)
    (cut5_2_9_us r 5 h13)
    (cut5_10_9_us r 2 h10)
    (cut5_6_9_10s r h6)
    (cut5_9_z_6s r 9 h11)

theorem seed27451 (r : Model) : Yes (asgn r) (seeds 27451) :=
  moveClause r 27451 (sparseMask 0x2ff03e206ff077c07c1083808560901096909c709ca0ab3318b31e931ed3411365d378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7258 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 10 6 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_7_us r 2 h11)
    (cut2_6_7_10s r h6)
    (cut2_9_7_6s r h7)
    (cut2_7_z_9s r 7 h10)
    (cut10_2_z_up r 2 7)
    (cut10_6_z_up r 2 10)
    (cut10_9_z_up r 2 6)
    (cut10_7_z_up r 2 9)
    (cut6_2_10_7s r h5)
    (cut6_10_z_us r 10 2 h12)
    (cut6_9_10_us r 6 h8)
    (cut6_7_10_9p r h16)
    (cut9_2_z_up r 6 7 h14)
    (cut9_10_z_up r 6 2)
    (cut9_6_z_10p r 6)
    (cut9_7_z_up r 6 9 h17)
    (cut7_2_9_us r 7 h9)
    (cut7_10_9_up r 2 h18)
    (cut7_6_9_10p r h15)
    (cut7_9_z_us r 9 6 h13)

theorem seed27452 (r : Model) : Yes (asgn r) (seeds 27452) :=
  moveClause r 27452 (sparseMask 0x93016903e2077c07c1083808560901096909c709ca0ab3318b31e931ed3411365d378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7258 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 2 10 6 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_7_us r 2 h11)
    (cut2_6_7_10s r h6)
    (cut2_9_7_6s r h7)
    (cut2_7_z_9s r 7 h10)
    (cut10_2_z_up r 2 7)
    (cut10_6_z_up r 2 10)
    (cut10_9_z_up r 2 6)
    (cut10_7_z_up r 2 9)
    (cut6_2_10_7s r h5)
    (cut6_10_z_us r 10 2 h12)
    (cut6_9_10_us r 6 h8)
    (cut6_7_10_9p r h16)
    (cut9_2_z_up r 6 7 h14)
    (cut9_10_z_up r 6 2)
    (cut9_6_z_10p r 6)
    (cut9_7_z_up r 6 9 h17)
    (cut7_2_9_us r 7 h9)
    (cut7_10_9_up r 2 h18)
    (cut7_6_9_10p r h15)
    (cut7_9_z_us r 9 6 h13)

theorem seed27453 (r : Model) : Yes (asgn r) (seeds 27453) :=
  moveClause r 27453 (sparseMask 0x30503d003e206ff087308de08f60901096e09c70ab331c531f13411366f384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq7267 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq1253 r) rfl
  let h12 := pos h (eq489 r) rfl
  let h13 := pos h (eq498 r) rfl
  let h14 := pos h (eq1136 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 2 10 6 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_8_us r 2 h10)
    (cut2_6_8_10s r h6)
    (cut2_9_8_6s r h7)
    (cut2_8_z_9s r 8 h9)
    (cut10_2_z_up r 2 8)
    (cut10_6_z_up r 2 10)
    (cut10_9_z_up r 2 6)
    (cut10_8_z_up r 2 9)
    (cut6_2_10_8s r h5)
    (cut6_10_z_us r 10 2 h11)
    (cut6_9_10_us r 6 h8)
    (cut6_8_10_9p r h14)
    (cut9_2_z_up r 6 8 h13)
    (cut9_10_z_up r 6 2)
    (cut9_6_z_10p r 6)
    (cut9_8_z_up r 6 9 h15)
    (cut8_2_9_up r 8 h12)
    (cut8_10_9_up r 2)
    (cut8_6_9_10p r )
    (cut8_9_z_up r 9 6 h16)

theorem seed27454 (r : Model) : Yes (asgn r) (seeds 27454) :=
  moveClause r 27454 (sparseMask 0x470097018b01ab03ba03d1084808a108ec09cd09d00ab30c4d317331853187318d31c5341334153853) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq6966 r) rfl
  let h7 := neg h (eq6965 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6642 r) rfl
  let h10 := neg h (eq6639 r) rfl
  let h11 := neg h (eq6638 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq215 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 7 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h8)
    (cut2_7_8_10s r h5)
    (cut2_0_8_7s r h6)
    (cut2_8_z_us r 8 0 h14)
    (cut10_2_z_up r 2 8)
    (cut10_7_z_up r 2 10)
    (cut10_0_z_up r 2 7)
    (cut10_8_z_up r 2 0)
    (cut7_2_10_8p r h17)
    (cut7_10_z_us r 10 2 h13)
    (cut7_0_10_us r 7 h9)
    (cut7_8_10_up r 0 h19)
    (cut0_2_7_8s r h7)
    (cut0_10_7_us r 2 h10)
    (cut0_7_z_10s r 7 h11)
    (cut0_8_7_us r 0 h12)
    (cut8_2_z_us r 0 8 h15)
    (cut8_10_z_up r 0 2 h20)
    (cut8_7_z_10p r 0 h18)
    (cut8_0_z_us r 0 7 h16)

theorem seed27455 (r : Model) : Yes (asgn r) (seeds 27455) :=
  moveClause r 27455 (sparseMask 0x375040d056307c7099d09b509cd0ab30adf0b3331533157321d322132553257326532a732a932fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6743 r) rfl
  let h11 := neg h (eq6742 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq6615 r) rfl
  let h15 := neg h (eq6613 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq691 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 2 10 7 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_z_us r 4 2 h18)
    (cut2_7_z_10s r 4 h13)
    (cut2_3_z_7s r 4 h15)
    (cut2_4_z_us r 4 3 h19)
    (cut10_2_z_up r 2 4)
    (cut10_7_z_up r 2 10)
    (cut10_3_z_up r 2 7)
    (cut10_4_z_up r 2 3)
    (cut7_2_10_us r 4 h12)
    (cut7_10_z_us r 10 2 h16)
    (cut7_3_10_us r 7 h7)
    (cut7_4_10_us r 3 h5)
    (cut3_2_7_us r 4 h14)
    (cut3_10_7_us r 2 h9)
    (cut3_7_z_10s r 7 h8)
    (cut3_4_7_us r 3 h11)
    (cut4_2_z_us r 3 4 h20)
    (cut4_10_z_us r 3 2 h17)
    (cut4_7_z_10s r 3 h6)
    (cut4_3_z_7s r 3 h10)

theorem seed27456 (r : Model) : Yes (asgn r) (seeds 27456) :=
  moveClause r 27456 (sparseMask 0x97018b03ba03d1051505db084808a108ec09cd09d00ab30b6b31c532cd32d132fb32fd375b375d3853) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq7386 r) rfl
  let h7 := neg h (eq7385 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 7 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h12)
    (cut2_7_8_10s r h5)
    (cut2_4_8_7s r h7)
    (cut2_8_z_us r 8 4 h14)
    (cut10_2_z_up r 2 8)
    (cut10_7_z_up r 2 10)
    (cut10_4_z_up r 2 7)
    (cut10_8_z_up r 2 4)
    (cut7_2_10_8p r h17)
    (cut7_10_z_us r 10 2 h13)
    (cut7_4_10_us r 7 h8)
    (cut7_8_10_up r 4 h19)
    (cut4_2_7_8s r h6)
    (cut4_10_7_us r 2 h10)
    (cut4_7_z_10s r 7 h9)
    (cut4_8_7_us r 4 h11)
    (cut8_2_z_us r 4 8 h16)
    (cut8_10_z_up r 4 2 h20)
    (cut8_7_z_10p r 4 h18)
    (cut8_4_z_us r 4 7 h15)

theorem seed27457 (r : Model) : Yes (asgn r) (seeds 27457) :=
  moveClause r 27457 (sparseMask 0x30b03b803e2051505ec07c7092f096609cd0ab30b7131f932cf32d132fb32fd376f377138c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7396 r) rfl
  let h7 := neg h (eq7395 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 2 10 7 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h12)
    (cut2_7_9_10s r h5)
    (cut2_4_9_7s r h7)
    (cut2_9_z_us r 9 4 h14)
    (cut10_2_z_up r 2 9)
    (cut10_7_z_up r 2 10)
    (cut10_4_z_up r 2 7)
    (cut10_9_z_up r 2 4)
    (cut7_2_10_9p r h15)
    (cut7_10_z_us r 10 2 h13)
    (cut7_4_10_us r 7 h8)
    (cut7_9_10_up r 4 h18)
    (cut4_2_7_9s r h6)
    (cut4_10_7_us r 2 h10)
    (cut4_7_z_10s r 7 h9)
    (cut4_9_7_us r 4 h11)
    (cut9_2_z_up r 4 9 h16)
    (cut9_10_z_up r 4 2)
    (cut9_7_z_10p r 4)
    (cut9_4_z_up r 4 7 h17)

theorem seed27458 (r : Model) : Yes (asgn r) (seeds 27458) :=
  moveClause r 27458 (sparseMask 0x9b018b03b803e2051505ec092f096609cd0ab30b7131f932cf32d132fb32fd376f377138c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7396 r) rfl
  let h7 := neg h (eq7395 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 2 10 7 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h12)
    (cut2_7_9_10s r h5)
    (cut2_4_9_7s r h7)
    (cut2_9_z_us r 9 4 h14)
    (cut10_2_z_up r 2 9)
    (cut10_7_z_up r 2 10)
    (cut10_4_z_up r 2 7)
    (cut10_9_z_up r 2 4)
    (cut7_2_10_9p r h15)
    (cut7_10_z_us r 10 2 h13)
    (cut7_4_10_us r 7 h8)
    (cut7_9_10_up r 4 h18)
    (cut4_2_7_9s r h6)
    (cut4_10_7_us r 2 h10)
    (cut4_7_z_10s r 7 h9)
    (cut4_9_7_us r 4 h11)
    (cut9_2_z_up r 4 9 h16)
    (cut9_10_z_up r 4 2)
    (cut9_7_z_10p r 4)
    (cut9_4_z_up r 4 7 h17)

theorem seed27459 (r : Model) : Yes (asgn r) (seeds 27459) :=
  moveClause r 27459 (sparseMask 0x30b03b803e2060f06d007c708fd096609cd0ab3310331f9335b335f339133933773377538c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7398 r) rfl
  let h7 := neg h (eq7397 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 2 10 7 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h12)
    (cut2_7_9_10s r h5)
    (cut2_5_9_7s r h7)
    (cut2_9_z_5s r 9 h13)
    (cut10_2_z_up r 2 9)
    (cut10_7_z_up r 2 10)
    (cut10_5_z_up r 2 7)
    (cut10_9_z_up r 2 5)
    (cut7_2_10_9p r h15)
    (cut7_10_z_us r 10 2 h14)
    (cut7_5_10_us r 7 h8)
    (cut7_9_10_up r 5 h18)
    (cut5_2_7_9s r h6)
    (cut5_10_7_us r 2 h10)
    (cut5_7_z_10s r 7 h9)
    (cut5_9_7_us r 5 h11)
    (cut9_2_z_up r 5 9 h16)
    (cut9_10_z_up r 5 2)
    (cut9_7_z_10p r 5)
    (cut9_5_z_up r 5 7 h17)

theorem seed27460 (r : Model) : Yes (asgn r) (seeds 27460) :=
  moveClause r 27460 (sparseMask 0x50f06ed07c7099d09cd0ab30b33311b311f316b316f321d322132c332c932cb32fd33e73407340936f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6716 r) rfl
  let h14 := neg h (eq6714 r) rfl
  let h15 := neg h (eq6627 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq6587 r) rfl
  let h18 := neg h (eq6585 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1232 r) rfl
  fiveTest r.q 2 10 7 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 4 2 h20)
    (cut2_7_z_10s r 4 h14)
    (cut2_6_z_7s r 4 h16)
    (cut2_4_z_6s r 4 h18)
    (cut10_2_z_up r 2 4)
    (cut10_7_z_up r 2 10)
    (cut10_6_z_up r 2 7)
    (cut10_4_z_up r 2 6)
    (cut7_2_10_us r 4 h13)
    (cut7_10_z_us r 10 2 h19)
    (cut7_6_10_us r 7 h6)
    (cut7_4_10_us r 6 h9)
    (cut6_2_7_us r 4 h15)
    (cut6_10_7_us r 2 h8)
    (cut6_7_z_10s r 7 h7)
    (cut6_4_7_us r 6 h10)
    (cut4_2_6_us r 4 h17)
    (cut4_10_6_us r 2 h12)
    (cut4_7_6_10s r h5)
    (cut4_6_z_7s r 6 h11)

theorem seed27461 (r : Model) : Yes (asgn r) (seeds 27461) :=
  moveClause r 27461 (sparseMask 0x30b03b803e206ed079e07c70901096609cd0ab3314331f933e333e7340734093777377938c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7400 r) rfl
  let h7 := neg h (eq7399 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 2 10 7 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h12)
    (cut2_7_9_10s r h5)
    (cut2_6_9_7s r h7)
    (cut2_9_z_6s r 9 h13)
    (cut10_2_z_up r 2 9)
    (cut10_7_z_up r 2 10)
    (cut10_6_z_up r 2 7)
    (cut10_9_z_up r 2 6)
    (cut7_2_10_9p r h15)
    (cut7_10_z_us r 10 2 h14)
    (cut7_6_10_us r 7 h8)
    (cut7_9_10_up r 6 h18)
    (cut6_2_7_9s r h6)
    (cut6_10_7_us r 2 h10)
    (cut6_7_z_10s r 7 h9)
    (cut6_9_7_us r 6 h11)
    (cut9_2_z_up r 6 9 h16)
    (cut9_10_z_up r 6 2)
    (cut9_7_z_10p r 6)
    (cut9_6_z_up r 6 7 h17)

theorem seed27462 (r : Model) : Yes (asgn r) (seeds 27462) :=
  moveClause r 27462 (sparseMask 0x3d1041304c204d907c70848086d08ec099d09cd09d00ab30ad1317731913195321d32213261327d3873) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq6762 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6646 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 7 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 3 2 h14)
    (cut2_7_z_10s r 3 h9)
    (cut2_8_z_7s r 3 h12)
    (cut2_3_z_8s r 3 h11)
    (cut10_2_z_up r 2 3)
    (cut10_7_z_up r 2 10)
    (cut10_8_z_up r 2 7)
    (cut10_3_z_up r 2 8)
    (cut7_2_10_us r 3 h8)
    (cut7_10_z_us r 10 2 h13)
    (cut7_8_10_up r 7 h19)
    (cut7_3_10_8p r h17)
    (cut8_2_z_us r 7 3 h16)
    (cut8_10_z_up r 7 2 h20)
    (cut8_7_z_10p r 7 h18)
    (cut8_3_z_us r 7 8 h15)
    (cut3_2_8_us r 3 h10)
    (cut3_10_8_us r 2 h6)
    (cut3_7_8_10s r h5)
    (cut3_8_z_7s r 8 h7)

theorem seed27463 (r : Model) : Yes (asgn r) (seeds 27463) :=
  moveClause r 27463 (sparseMask 0x30b03b803d003e207c70848086d08ec08f60909096e09cd09d00ab331bd31f9377b38c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7401 r) rfl
  let h7 := neg h (eq6696 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq1256 r) rfl
  let h10 := pos h (eq477 r) rfl
  let h11 := pos h (eq489 r) rfl
  let h12 := pos h (eq498 r) rfl
  let h13 := pos h (eq1061 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 7 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h7)
    (cut2_7_9_10s r h5)
    (cut2_8_9_7s r h6)
    (cut2_9_z_8s r 9 h8)
    (cut10_2_z_up r 2 9)
    (cut10_7_z_up r 2 10)
    (cut10_8_z_up r 2 7)
    (cut10_9_z_up r 2 8)
    (cut7_2_10_9p r h10)
    (cut7_10_z_us r 10 2 h9)
    (cut7_8_10_up r 7 h14)
    (cut7_9_10_8p r )
    (cut8_2_z_9p r 7 h11)
    (cut8_10_z_up r 7 2 h17)
    (cut8_7_z_10p r 7 h13)
    (cut8_9_z_up r 7 8 h16)
    (cut9_2_z_up r 8 9 h12)
    (cut9_10_z_up r 8 2)
    (cut9_7_z_10p r 8)
    (cut9_8_z_up r 8 7 h15)

theorem seed27464 (r : Model) : Yes (asgn r) (seeds 27464) :=
  moveClause r 27464 (sparseMask 0x3e2041904c004ea07c709050966099d09cd0ab30ad1318131c931cd321d32213263329538d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq6774 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6674 r) rfl
  let h11 := neg h (eq6672 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq609 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 2 10 7 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 3 2 h14)
    (cut2_7_z_10s r 3 h9)
    (cut2_9_z_7s r 3 h12)
    (cut2_3_z_9s r 3 h11)
    (cut10_2_z_up r 2 3)
    (cut10_7_z_up r 2 10)
    (cut10_9_z_up r 2 7)
    (cut10_3_z_up r 2 9)
    (cut7_2_10_us r 3 h8)
    (cut7_10_z_us r 10 2 h13)
    (cut7_9_10_up r 7 h18)
    (cut7_3_10_9p r h16)
    (cut9_2_z_up r 7 3 h15)
    (cut9_10_z_up r 7 2)
    (cut9_7_z_10p r 7)
    (cut9_3_z_up r 7 9 h17)
    (cut3_2_9_us r 3 h10)
    (cut3_10_9_us r 2 h6)
    (cut3_7_9_10s r h5)
    (cut3_9_z_7s r 9 h7)

theorem seed27465 (r : Model) : Yes (asgn r) (seeds 27465) :=
  moveClause r 27465 (sparseMask 0x3e2052105c205ec07c709050966099d09cd0ab30b33318131d131d5321d322132cf32f138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 2 10 7 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 4 2 h14)
    (cut2_7_z_10s r 4 h9)
    (cut2_9_z_7s r 4 h12)
    (cut2_4_z_9s r 4 h11)
    (cut10_2_z_up r 2 4)
    (cut10_7_z_up r 2 10)
    (cut10_9_z_up r 2 7)
    (cut10_4_z_up r 2 9)
    (cut7_2_10_us r 4 h8)
    (cut7_10_z_us r 10 2 h13)
    (cut7_9_10_up r 7 h18)
    (cut7_4_10_9p r h16)
    (cut9_2_z_up r 7 4 h15)
    (cut9_10_z_up r 7 2)
    (cut9_7_z_10p r 7)
    (cut9_4_z_up r 7 9 h17)
    (cut4_2_9_us r 4 h10)
    (cut4_10_9_us r 2 h6)
    (cut4_7_9_10s r h5)
    (cut4_9_z_7s r 9 h7)

theorem seed27466 (r : Model) : Yes (asgn r) (seeds 27466) :=
  moveClause r 27466 (sparseMask 0x2f303e2061b06aa06d007c70905096609cd0ab3310d31d931dd3221335b3387355f358d38eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7154 r) rfl
  let h7 := neg h (eq7131 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 2 10 7 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_5_us r 2 h13)
    (cut2_7_5_10s r h6)
    (cut2_9_5_7s r h7)
    (cut2_5_z_9s r 5 h12)
    (cut10_2_z_up r 2 5)
    (cut10_7_z_up r 2 10)
    (cut10_9_z_up r 2 7)
    (cut10_5_z_up r 2 9)
    (cut7_2_10_us r 5 h10)
    (cut7_10_z_us r 10 2 h14)
    (cut7_9_10_up r 7 h18)
    (cut7_5_10_9p r h16)
    (cut9_2_z_up r 7 5 h15)
    (cut9_10_z_up r 7 2)
    (cut9_7_z_10p r 7)
    (cut9_5_z_up r 7 9 h17)
    (cut5_2_9_us r 5 h11)
    (cut5_10_9_us r 2 h8)
    (cut5_7_9_10s r h5)
    (cut5_9_z_7s r 9 h9)

theorem seed27467 (r : Model) : Yes (asgn r) (seeds 27467) :=
  moveClause r 27467 (sparseMask 0x30503ba03d003e207c7087308f609050966096e09cd0ab331c531f137673853) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq7391 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq1256 r) rfl
  let h10 := pos h (eq478 r) rfl
  let h11 := pos h (eq489 r) rfl
  let h12 := pos h (eq498 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1204 r) rfl
  let h15 := pos h (eq1208 r) rfl
  fiveTest r.q 2 10 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_8_us r 2 h8)
    (cut2_7_8_10s r h5)
    (cut2_9_8_7s r h6)
    (cut2_8_z_9s r 8 h7)
    (cut10_2_z_up r 2 8)
    (cut10_7_z_up r 2 10)
    (cut10_9_z_up r 2 7)
    (cut10_8_z_up r 2 9)
    (cut7_2_10_8p r h10)
    (cut7_10_z_us r 10 2 h9)
    (cut7_9_10_up r 7 h14)
    (cut7_8_10_9p r )
    (cut9_2_z_up r 7 8 h12)
    (cut9_10_z_up r 7 2)
    (cut9_7_z_10p r 7)
    (cut9_8_z_up r 7 9 h13)
    (cut8_2_9_up r 8 h11)
    (cut8_10_9_up r 2)
    (cut8_7_9_10p r )
    (cut8_9_z_up r 9 7 h15)

theorem seed27468 (r : Model) : Yes (asgn r) (seeds 27468) :=
  moveClause r 27468 (sparseMask 0x97018b03ba03d003e2087308f609050966096e09cd0ab331c531f137673853) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq7391 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq1256 r) rfl
  let h10 := pos h (eq478 r) rfl
  let h11 := pos h (eq489 r) rfl
  let h12 := pos h (eq498 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1204 r) rfl
  let h15 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 10 7 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_8_us r 2 h8)
    (cut2_7_8_10s r h5)
    (cut2_9_8_7s r h6)
    (cut2_8_z_9s r 8 h7)
    (cut10_2_z_up r 2 8)
    (cut10_7_z_up r 2 10)
    (cut10_9_z_up r 2 7)
    (cut10_8_z_up r 2 9)
    (cut7_2_10_8p r h10)
    (cut7_10_z_us r 10 2 h9)
    (cut7_9_10_up r 7 h14)
    (cut7_8_10_9p r )
    (cut9_2_z_up r 7 8 h12)
    (cut9_10_z_up r 7 2)
    (cut9_7_z_10p r 7)
    (cut9_8_z_up r 7 9 h13)
    (cut8_2_9_up r 8 h11)
    (cut8_10_9_up r 2)
    (cut8_7_9_10p r )
    (cut8_9_z_up r 9 7 h15)

theorem seed27469 (r : Model) : Yes (asgn r) (seeds 27469) :=
  moveClause r 27469 (sparseMask 0x37503ce041304d6056305d80879099d09b509d00ab30adf0b33319131953225326b326d327d32ab32ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 8 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_z_us r 4 2 h14)
    (cut2_8_z_10s r 4 h10)
    (cut2_3_z_8s r 4 h12)
    (cut2_4_z_us r 4 3 h15)
    (cut10_2_z_up r 2 4)
    (cut10_8_z_up r 2 10)
    (cut10_3_z_up r 2 8)
    (cut10_4_z_up r 2 3)
    (cut8_2_10_up r 4 h17)
    (cut8_10_z_up r 10 2 h20)
    (cut8_3_10_up r 8 h18)
    (cut8_4_10_up r 3 h19)
    (cut3_2_8_us r 4 h11)
    (cut3_10_8_us r 2 h7)
    (cut3_8_z_10s r 8 h6)
    (cut3_4_8_us r 3 h9)
    (cut4_2_z_us r 3 4 h16)
    (cut4_10_z_us r 3 2 h13)
    (cut4_8_z_10s r 3 h5)
    (cut4_3_z_8s r 3 h8)

theorem seed27470 (r : Model) : Yes (asgn r) (seeds 27470) :=
  moveClause r 27470 (sparseMask 0x2f3038f03ce041304d6065506be087909bf09d00ab30aed310d326f3271327d32ab339735633565358f) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7155 r) rfl
  let h6 := neg h (eq7134 r) rfl
  let h7 := neg h (eq7133 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6756 r) rfl
  let h12 := neg h (eq6755 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 8 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_5_us r 2 h13)
    (cut2_8_5_10s r h5)
    (cut2_3_5_8s r h7)
    (cut2_5_z_us r 5 3 h15)
    (cut10_2_z_up r 2 5)
    (cut10_8_z_up r 2 10)
    (cut10_3_z_up r 2 8)
    (cut10_5_z_up r 2 3)
    (cut8_2_10_up r 5 h17)
    (cut8_10_z_up r 10 2 h20)
    (cut8_3_10_up r 8 h18)
    (cut8_5_10_up r 3 h19)
    (cut3_2_8_5s r h6)
    (cut3_10_8_us r 2 h10)
    (cut3_8_z_10s r 8 h9)
    (cut3_5_8_us r 3 h12)
    (cut5_2_z_us r 3 5 h16)
    (cut5_10_z_us r 3 2 h14)
    (cut5_8_z_10s r 3 h8)
    (cut5_3_z_8s r 3 h11)

theorem seed27471 (r : Model) : Yes (asgn r) (seeds 27471) :=
  moveClause r 27471 (sparseMask 0x9301a703bd03ce041304d607f3084808ec09cd09d00ab30b03318b32773279327d32ab37573759378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq7384 r) rfl
  let h7 := neg h (eq7383 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq488 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 8 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h12)
    (cut2_8_7_10s r h5)
    (cut2_3_7_8s r h7)
    (cut2_7_z_us r 7 3 h14)
    (cut10_2_z_up r 2 7)
    (cut10_8_z_up r 2 10)
    (cut10_3_z_up r 2 8)
    (cut10_7_z_up r 2 3)
    (cut8_2_10_up r 7 h16)
    (cut8_10_z_up r 10 2 h20)
    (cut8_3_10_up r 8 h17)
    (cut8_7_10_up r 3 h18)
    (cut3_2_8_7s r h6)
    (cut3_10_8_us r 2 h9)
    (cut3_8_z_10s r 8 h8)
    (cut3_7_8_us r 3 h11)
    (cut7_2_z_us r 3 7 h15)
    (cut7_10_z_us r 3 2 h13)
    (cut7_8_z_10p r 3 h19)
    (cut7_3_z_8s r 3 h10)

theorem seed27472 (r : Model) : Yes (asgn r) (seeds 27472) :=
  moveClause r 27472 (sparseMask 0x30b03e2041304d604ea0879092f09d00ab30b1131f9327b327d32ab382f383138c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq7492 r) rfl
  let h7 := neg h (eq7491 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := pos h (eq498 r) rfl
  let h14 := pos h (eq620 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 8 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h11)
    (cut2_8_9_10s r h5)
    (cut2_3_9_8s r h7)
    (cut2_9_z_us r 9 3 h12)
    (cut10_2_z_up r 2 9)
    (cut10_8_z_up r 2 10)
    (cut10_3_z_up r 2 8)
    (cut10_9_z_up r 2 3)
    (cut8_2_10_9p r )
    (cut8_10_z_up r 10 2 h16)
    (cut8_3_10_up r 8 h14)
    (cut8_9_10_up r 3)
    (cut3_2_8_9s r h6)
    (cut3_10_8_us r 2 h9)
    (cut3_8_z_10s r 8 h8)
    (cut3_9_8_us r 3 h10)
    (cut9_2_z_up r 3 9 h13)
    (cut9_10_z_up r 3 2)
    (cut9_8_z_10p r 3)
    (cut9_3_z_up r 3 8 h15)

theorem seed27473 (r : Model) : Yes (asgn r) (seeds 27473) :=
  moveClause r 27473 (sparseMask 0x30b03e2051b05d805ec0879092f09d00ab30b7131f932df32e132ff3833383538c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq7494 r) rfl
  let h7 := neg h (eq7493 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := pos h (eq498 r) rfl
  let h14 := pos h (eq749 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 8 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h11)
    (cut2_8_9_10s r h5)
    (cut2_4_9_8s r h7)
    (cut2_9_z_us r 9 4 h12)
    (cut10_2_z_up r 2 9)
    (cut10_8_z_up r 2 10)
    (cut10_4_z_up r 2 8)
    (cut10_9_z_up r 2 4)
    (cut8_2_10_9p r )
    (cut8_10_z_up r 10 2 h16)
    (cut8_4_10_up r 8 h14)
    (cut8_9_10_up r 4)
    (cut4_2_8_9s r h6)
    (cut4_10_8_us r 2 h9)
    (cut4_8_z_10s r 8 h8)
    (cut4_9_8_us r 4 h10)
    (cut9_2_z_up r 4 9 h13)
    (cut9_10_z_up r 4 2)
    (cut9_8_z_10p r 4)
    (cut9_4_z_up r 4 8 h15)

theorem seed27474 (r : Model) : Yes (asgn r) (seeds 27474) :=
  moveClause r 27474 (sparseMask 0x9b01a703e2051b05d805ec092f09d00ab30b7131f932df32e132ff3833383538c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq7494 r) rfl
  let h7 := neg h (eq7493 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := pos h (eq498 r) rfl
  let h14 := pos h (eq749 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 8 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h11)
    (cut2_8_9_10s r h5)
    (cut2_4_9_8s r h7)
    (cut2_9_z_us r 9 4 h12)
    (cut10_2_z_up r 2 9)
    (cut10_8_z_up r 2 10)
    (cut10_4_z_up r 2 8)
    (cut10_9_z_up r 2 4)
    (cut8_2_10_9p r )
    (cut8_10_z_up r 10 2 h16)
    (cut8_4_10_up r 8 h14)
    (cut8_9_10_up r 4)
    (cut4_2_8_9s r h6)
    (cut4_10_8_us r 2 h9)
    (cut4_8_z_10s r 8 h8)
    (cut4_9_8_us r 4 h10)
    (cut9_2_z_up r 4 9 h13)
    (cut9_10_z_up r 4 2)
    (cut9_8_z_10p r 4)
    (cut9_4_z_up r 4 8 h15)

theorem seed27475 (r : Model) : Yes (asgn r) (seeds 27475) :=
  moveClause r 27475 (sparseMask 0x3ce050f05d806f3078e0879099d09d00ab30b33311b311f31a931ad322532c332d732d933f5340d36f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7333 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6718 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6587 r) rfl
  let h15 := neg h (eq6585 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 8 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 4 2 h16)
    (cut2_8_z_10s r 4 h11)
    (cut2_6_z_8s r 4 h13)
    (cut2_4_z_6s r 4 h15)
    (cut10_2_z_up r 2 4)
    (cut10_8_z_up r 2 10)
    (cut10_6_z_up r 2 8)
    (cut10_4_z_up r 2 6)
    (cut8_2_10_up r 4 h17)
    (cut8_10_z_up r 10 2 h20)
    (cut8_6_10_up r 8 h19)
    (cut8_4_10_up r 6 h18)
    (cut6_2_8_us r 4 h12)
    (cut6_10_8_us r 2 h7)
    (cut6_8_z_10s r 8 h6)
    (cut6_4_8_us r 6 h8)
    (cut4_2_6_us r 4 h14)
    (cut4_10_6_us r 2 h10)
    (cut4_8_6_10s r h5)
    (cut4_6_z_8s r 6 h9)

theorem seed27476 (r : Model) : Yes (asgn r) (seeds 27476) :=
  moveClause r 27476 (sparseMask 0x2f303ce060906be06f3078e087909d00ab3310d3123312731ad334d3363336533f5340d356b358f370b) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7345 r) rfl
  let h6 := neg h (eq7155 r) rfl
  let h7 := neg h (eq7137 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6658 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6578 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 8 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_5_us r 2 h16)
    (cut2_8_5_10s r h6)
    (cut2_6_5_8s r h7)
    (cut2_5_z_6s r 5 h15)
    (cut10_2_z_up r 2 5)
    (cut10_8_z_up r 2 10)
    (cut10_6_z_up r 2 8)
    (cut10_5_z_up r 2 6)
    (cut8_2_10_up r 5 h17)
    (cut8_10_z_up r 10 2 h20)
    (cut8_6_10_up r 8 h19)
    (cut8_5_10_up r 6 h18)
    (cut6_2_8_us r 5 h13)
    (cut6_10_8_us r 2 h9)
    (cut6_8_z_10s r 8 h8)
    (cut6_5_8_us r 6 h10)
    (cut5_2_6_us r 5 h14)
    (cut5_10_6_us r 2 h12)
    (cut5_8_6_10s r h5)
    (cut5_6_z_8s r 6 h11)

theorem seed27477 (r : Model) : Yes (asgn r) (seeds 27477) :=
  moveClause r 27477 (sparseMask 0x3ce051505d807bb0848087908ec099d09cc09d00ab30b33315b315f31b131b5322532d132db32dd37e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq749 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 8 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 4 2 h14)
    (cut2_8_z_10s r 4 h9)
    (cut2_7_z_8s r 4 h11)
    (cut2_4_z_7s r 4 h13)
    (cut10_2_z_up r 2 4)
    (cut10_8_z_up r 2 10)
    (cut10_7_z_up r 2 8)
    (cut10_4_z_up r 2 7)
    (cut8_2_10_up r 4 h15)
    (cut8_10_z_up r 10 2 h20)
    (cut8_7_10_up r 8 h17)
    (cut8_4_10_up r 7 h16)
    (cut7_2_8_us r 4 h10)
    (cut7_10_8_up r 2 h19)
    (cut7_8_z_10p r 8 h18)
    (cut7_4_8_us r 7 h6)
    (cut4_2_7_us r 4 h12)
    (cut4_10_7_us r 2 h8)
    (cut4_8_7_10s r h5)
    (cut4_7_z_8s r 7 h7)

theorem seed27478 (r : Model) : Yes (asgn r) (seeds 27478) :=
  moveClause r 27478 (sparseMask 0x30b03bc03e207bb08480856087908ec0905096809cc09d00ab3318131f9383f38c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq7499 r) rfl
  let h7 := neg h (eq6696 r) rfl
  let h8 := neg h (eq6636 r) rfl
  let h9 := pos h (eq479 r) rfl
  let h10 := pos h (eq498 r) rfl
  let h11 := pos h (eq1061 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1255 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_9_us r 2 h7)
    (cut2_8_9_10s r h5)
    (cut2_7_9_8s r h6)
    (cut2_9_z_7s r 9 h8)
    (cut10_2_z_up r 2 9)
    (cut10_8_z_up r 2 10)
    (cut10_7_z_up r 2 8)
    (cut10_9_z_up r 2 7)
    (cut8_2_10_9p r )
    (cut8_10_z_up r 10 2 h16)
    (cut8_7_10_up r 8 h11)
    (cut8_9_10_up r 7)
    (cut7_2_8_9p r h9)
    (cut7_10_8_up r 2 h15)
    (cut7_8_z_10p r 8 h13)
    (cut7_9_8_up r 7 h14)
    (cut9_2_z_up r 7 9 h10)
    (cut9_10_z_up r 7 2)
    (cut9_8_z_10p r 7)
    (cut9_7_z_up r 7 8 h12)

theorem seed27479 (r : Model) : Yes (asgn r) (seeds 27479) :=
  moveClause r 27479 (sparseMask 0x3ce03e2041904ea08790909099d09d00ab30ad131bd31c931cd3225327b329538d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq6774 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6674 r) rfl
  let h10 := neg h (eq6672 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 8 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 3 2 h12)
    (cut2_8_z_10s r 3 h8)
    (cut2_9_z_8s r 3 h11)
    (cut2_3_z_9s r 3 h10)
    (cut10_2_z_up r 2 3)
    (cut10_8_z_up r 2 10)
    (cut10_9_z_up r 2 8)
    (cut10_3_z_up r 2 9)
    (cut8_2_10_up r 3 h13)
    (cut8_10_z_up r 10 2 h16)
    (cut8_9_10_up r 8)
    (cut8_3_10_9p r )
    (cut9_2_z_up r 8 3 h14)
    (cut9_10_z_up r 8 2)
    (cut9_8_z_10p r 8)
    (cut9_3_z_up r 8 9 h15)
    (cut3_2_9_us r 3 h9)
    (cut3_10_9_us r 2 h6)
    (cut3_8_9_10s r h5)
    (cut3_9_z_8s r 9 h7)

theorem seed27480 (r : Model) : Yes (asgn r) (seeds 27480) :=
  moveClause r 27480 (sparseMask 0x3ce03e2052105ec08790909099d09d00ab30b3331bd31d131d5322532df32f138e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 8 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 4 2 h12)
    (cut2_8_z_10s r 4 h8)
    (cut2_9_z_8s r 4 h11)
    (cut2_4_z_9s r 4 h10)
    (cut10_2_z_up r 2 4)
    (cut10_8_z_up r 2 10)
    (cut10_9_z_up r 2 8)
    (cut10_4_z_up r 2 9)
    (cut8_2_10_up r 4 h13)
    (cut8_10_z_up r 10 2 h16)
    (cut8_9_10_up r 8)
    (cut8_4_10_9p r )
    (cut9_2_z_up r 8 4 h14)
    (cut9_10_z_up r 8 2)
    (cut9_8_z_10p r 8)
    (cut9_4_z_up r 8 9 h15)
    (cut4_2_9_us r 4 h9)
    (cut4_10_9_us r 2 h6)
    (cut4_8_9_10s r h5)
    (cut4_9_z_8s r 9 h7)

theorem seed27481 (r : Model) : Yes (asgn r) (seeds 27481) :=
  moveClause r 27481 (sparseMask 0x2f303ce03e2061b06d00879090909d00ab3310d31d931dd336f3387356f358f38ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7155 r) rfl
  let h7 := neg h (eq7139 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 8 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_5_us r 2 h12)
    (cut2_8_5_10s r h6)
    (cut2_9_5_8s r h7)
    (cut2_5_z_9s r 5 h11)
    (cut10_2_z_up r 2 5)
    (cut10_8_z_up r 2 10)
    (cut10_9_z_up r 2 8)
    (cut10_5_z_up r 2 9)
    (cut8_2_10_up r 5 h13)
    (cut8_10_z_up r 10 2 h16)
    (cut8_9_10_up r 8)
    (cut8_5_10_9p r )
    (cut9_2_z_up r 8 5 h14)
    (cut9_10_z_up r 8 2)
    (cut9_8_z_10p r 8)
    (cut9_5_z_up r 8 9 h15)
    (cut5_2_9_us r 5 h10)
    (cut5_10_9_us r 2 h8)
    (cut5_8_9_10s r h5)
    (cut5_9_z_8s r 9 h9)

theorem seed27482 (r : Model) : Yes (asgn r) (seeds 27482) :=
  moveClause r 27482 (sparseMask 0x2f903ce03e206f9079e087908de090909d00ab3314d31e131e533f13403366f3693) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7285 r) rfl
  let h6 := neg h (eq7267 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6684 r) rfl
  let h11 := neg h (eq6610 r) rfl
  let h12 := pos h (eq488 r) rfl
  let h13 := pos h (eq498 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1136 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 8 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_6_us r 2 h11)
    (cut2_8_6_10s r h5)
    (cut2_9_6_8s r h6)
    (cut2_6_z_9s r 6 h10)
    (cut10_2_z_up r 2 6)
    (cut10_8_z_up r 2 10)
    (cut10_9_z_up r 2 8)
    (cut10_6_z_up r 2 9)
    (cut8_2_10_up r 6 h12)
    (cut8_10_z_up r 10 2 h16)
    (cut8_9_10_up r 8)
    (cut8_6_10_9p r )
    (cut9_2_z_up r 8 6 h13)
    (cut9_10_z_up r 8 2)
    (cut9_8_z_10p r 8)
    (cut9_6_z_up r 8 9 h14)
    (cut6_2_9_us r 6 h9)
    (cut6_10_9_us r 2 h7)
    (cut6_8_9_10p r h15)
    (cut6_9_z_8s r 9 h8)

theorem seed27483 (r : Model) : Yes (asgn r) (seeds 27483) :=
  moveClause r 27483 (sparseMask 0x2ff03ce03e207c1085608790909096809ca09d00ab3318b31e931ed3767378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq7391 r) rfl
  let h7 := neg h (eq6690 r) rfl
  let h8 := neg h (eq6688 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := pos h (eq488 r) rfl
  let h11 := pos h (eq498 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1205 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_7_us r 2 h9)
    (cut2_8_7_10s r h5)
    (cut2_9_7_8s r h6)
    (cut2_7_z_9s r 7 h8)
    (cut10_2_z_up r 2 7)
    (cut10_8_z_up r 2 10)
    (cut10_9_z_up r 2 8)
    (cut10_7_z_up r 2 9)
    (cut8_2_10_up r 7 h10)
    (cut8_10_z_up r 10 2 h15)
    (cut8_9_10_up r 8)
    (cut8_7_10_9p r )
    (cut9_2_z_up r 8 7 h11)
    (cut9_10_z_up r 8 2)
    (cut9_8_z_10p r 8)
    (cut9_7_z_up r 8 9 h12)
    (cut7_2_9_us r 7 h7)
    (cut7_10_9_up r 2 h14)
    (cut7_8_9_10p r )
    (cut7_9_z_8p r 9 h13)

theorem seed27484 (r : Model) : Yes (asgn r) (seeds 27484) :=
  moveClause r 27484 (sparseMask 0x5b009301bd03bd07f3096609cd0ab30c0b317b3183318b31f331f5341734193791) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq47 r) rfl
  let h4 := neg h (eq1543 r) rfl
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
  fiveTestAlt r.q 2 10 9 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h10)
    (cut2_9_7_10s r h5)
    (cut2_0_7_9s r h6)
    (cut2_7_z_us r 7 0 h14)
    (cut10_2_z_up r 2 7)
    (cut10_9_z_up r 2 10)
    (cut10_0_z_up r 2 9)
    (cut10_7_z_up r 2 0)
    (cut9_2_10_up r 7)
    (cut9_10_z_up r 10 2)
    (cut9_0_10_up r 9)
    (cut9_7_10_up r 0)
    (cut0_2_9_7s r h7)
    (cut0_10_9_us r 2 h8)
    (cut0_9_z_10s r 9 h9)
    (cut0_7_9_us r 0 h12)
    (cut7_2_z_us r 0 7 h15)
    (cut7_10_z_us r 0 2 h13)
    (cut7_9_z_10p r 0 h16)
    (cut7_0_z_9s r 0 h11)

theorem seed27485 (r : Model) : Yes (asgn r) (seeds 27485) :=
  moveClause r 27485 (sparseMask 0x5b009701aa01bd03d108a109d00ab30c4d31b731c531f331f5345b345d3855) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq47 r) rfl
  let h4 := neg h (eq1576 r) rfl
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
  fiveTestAlt r.q 2 10 9 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h10)
    (cut2_9_8_10s r h5)
    (cut2_0_8_9s r h6)
    (cut2_8_z_us r 8 0 h12)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut10_0_z_up r 2 9)
    (cut10_8_z_up r 2 0)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)
    (cut9_0_10_up r 9)
    (cut9_8_10_up r 0)
    (cut0_2_9_8s r h7)
    (cut0_10_9_us r 2 h8)
    (cut0_9_z_10s r 9 h9)
    (cut0_8_9_us r 0 h11)
    (cut8_2_z_us r 0 8 h13)
    (cut8_10_z_up r 0 2 h15)
    (cut8_9_z_10p r 0)
    (cut8_0_z_9p r 0 h14)

theorem seed27486 (r : Model) : Yes (asgn r) (seeds 27486) :=
  moveClause r 27486 (sparseMask 0x8f01bd01f703a7072f09c70a2b0ab3314d31df31e331f732273411362336253695) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1303 r) rfl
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
  fiveTestAlt r.q 2 10 9 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_6_us r 2 h13)
    (cut2_9_6_10s r h5)
    (cut2_1_6_9s r h6)
    (cut2_6_z_us r 6 1 h15)
    (cut10_2_z_up r 2 6)
    (cut10_9_z_up r 2 10)
    (cut10_1_z_up r 2 9)
    (cut10_6_z_up r 2 1)
    (cut9_2_10_up r 6)
    (cut9_10_z_up r 10 2)
    (cut9_1_10_up r 9)
    (cut9_6_10_up r 1)
    (cut1_2_9_6s r h7)
    (cut1_10_9_us r 2 h10)
    (cut1_9_z_10s r 9 h9)
    (cut1_6_9_us r 1 h12)
    (cut6_2_z_us r 1 6 h16)
    (cut6_10_z_us r 1 2 h14)
    (cut6_9_z_10s r 1 h8)
    (cut6_1_z_9s r 1 h11)

theorem seed27487 (r : Model) : Yes (asgn r) (seeds 27487) :=
  moveClause r 27487 (sparseMask 0x37504190563090f099d09b50ab30adf0b3331c931cd322932833285329532ad3301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq444 r) rfl
  fiveTest r.q 2 10 9 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_z_us r 4 2 h14)
    (cut2_9_z_10s r 4 h10)
    (cut2_3_z_9s r 4 h12)
    (cut2_4_z_us r 4 3 h15)
    (cut10_2_z_up r 2 4)
    (cut10_9_z_up r 2 10)
    (cut10_3_z_up r 2 9)
    (cut10_4_z_up r 2 3)
    (cut9_2_10_up r 4)
    (cut9_10_z_up r 10 2)
    (cut9_3_10_up r 9)
    (cut9_4_10_up r 3)
    (cut3_2_9_us r 4 h11)
    (cut3_10_9_us r 2 h7)
    (cut3_9_z_10s r 9 h6)
    (cut3_4_9_us r 3 h9)
    (cut4_2_z_us r 3 4 h16)
    (cut4_10_z_us r 3 2 h13)
    (cut4_9_z_10s r 3 h5)
    (cut4_3_z_9s r 3 h8)

theorem seed27488 (r : Model) : Yes (asgn r) (seeds 27488) :=
  moveClause r 27488 (sparseMask 0x2f3038f04190655090f09bf0ab30aed310d32873289329532ad339b357335753591) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7156 r) rfl
  let h6 := neg h (eq7142 r) rfl
  let h7 := neg h (eq7141 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  fiveTest r.q 2 10 9 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_5_us r 2 h13)
    (cut2_9_5_10s r h5)
    (cut2_3_5_9s r h7)
    (cut2_5_z_us r 5 3 h15)
    (cut10_2_z_up r 2 5)
    (cut10_9_z_up r 2 10)
    (cut10_3_z_up r 2 9)
    (cut10_5_z_up r 2 3)
    (cut9_2_10_up r 5)
    (cut9_10_z_up r 10 2)
    (cut9_3_10_up r 9)
    (cut9_5_10_up r 3)
    (cut3_2_9_5s r h6)
    (cut3_10_9_us r 2 h10)
    (cut3_9_z_10s r 9 h9)
    (cut3_5_9_us r 3 h12)
    (cut5_2_z_us r 3 5 h16)
    (cut5_10_z_us r 3 2 h14)
    (cut5_9_z_10s r 3 h8)
    (cut5_3_z_9s r 3 h11)

theorem seed27489 (r : Model) : Yes (asgn r) (seeds 27489) :=
  moveClause r 27489 (sparseMask 0x9301bd03bd041907f3096609cd0ab30b03318b328f3291329532ad376b376d3791) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7394 r) rfl
  let h7 := neg h (eq7393 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 2 10 9 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h12)
    (cut2_9_7_10s r h5)
    (cut2_3_7_9s r h7)
    (cut2_7_z_us r 7 3 h14)
    (cut10_2_z_up r 2 7)
    (cut10_9_z_up r 2 10)
    (cut10_3_z_up r 2 9)
    (cut10_7_z_up r 2 3)
    (cut9_2_10_up r 7)
    (cut9_10_z_up r 10 2)
    (cut9_3_10_up r 9)
    (cut9_7_10_up r 3)
    (cut3_2_9_7s r h6)
    (cut3_10_9_us r 2 h9)
    (cut3_9_z_10s r 9 h8)
    (cut3_7_9_us r 3 h11)
    (cut7_2_z_us r 3 7 h15)
    (cut7_10_z_us r 3 2 h13)
    (cut7_9_z_10p r 3 h16)
    (cut7_3_z_9s r 3 h10)

theorem seed27490 (r : Model) : Yes (asgn r) (seeds 27490) :=
  moveClause r 27490 (sparseMask 0x30503d1041904d808a1090f09d00ab30b0b31c53293329532ad382f38313855) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7492 r) rfl
  let h7 := neg h (eq7491 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 9 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h11)
    (cut2_9_8_10s r h5)
    (cut2_3_8_9s r h7)
    (cut2_8_z_us r 8 3 h12)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut10_3_z_up r 2 9)
    (cut10_8_z_up r 2 3)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)
    (cut9_3_10_up r 9)
    (cut9_8_10_up r 3)
    (cut3_2_9_8s r h6)
    (cut3_10_9_us r 2 h9)
    (cut3_9_z_10s r 9 h8)
    (cut3_8_9_us r 3 h10)
    (cut8_2_z_us r 3 8 h13)
    (cut8_10_z_up r 3 2 h15)
    (cut8_9_z_10p r 3)
    (cut8_3_z_9p r 3 h14)

theorem seed27491 (r : Model) : Yes (asgn r) (seeds 27491) :=
  moveClause r 27491 (sparseMask 0x9701bd03d1041904d808a109d00ab30b0b31c53293329532ad382f38313855) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7492 r) rfl
  let h7 := neg h (eq7491 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 9 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h11)
    (cut2_9_8_10s r h5)
    (cut2_3_8_9s r h7)
    (cut2_8_z_us r 8 3 h12)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut10_3_z_up r 2 9)
    (cut10_8_z_up r 2 3)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)
    (cut9_3_10_up r 9)
    (cut9_8_10_up r 3)
    (cut3_2_9_8s r h6)
    (cut3_10_9_us r 2 h9)
    (cut3_9_z_10s r 9 h8)
    (cut3_8_9_us r 3 h10)
    (cut8_2_z_us r 3 8 h13)
    (cut8_10_z_up r 3 2 h15)
    (cut8_9_z_10p r 3)
    (cut8_3_z_9p r 3 h14)

theorem seed27492 (r : Model) : Yes (asgn r) (seeds 27492) :=
  moveClause r 27492 (sparseMask 0x353045b0521090f099d09a90ab30ad10b4131d131d532293283328532ad32f13301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq427 r) rfl
  fiveTest r.q 2 10 9 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 3 2 h14)
    (cut2_9_z_10s r 3 h10)
    (cut2_4_z_9s r 3 h12)
    (cut2_3_z_us r 3 4 h15)
    (cut10_2_z_up r 2 3)
    (cut10_9_z_up r 2 10)
    (cut10_4_z_up r 2 9)
    (cut10_3_z_up r 2 4)
    (cut9_2_10_up r 3)
    (cut9_10_z_up r 10 2)
    (cut9_4_10_up r 9)
    (cut9_3_10_up r 4)
    (cut4_2_9_us r 3 h11)
    (cut4_10_9_us r 2 h6)
    (cut4_9_z_10s r 9 h5)
    (cut4_3_9_us r 4 h8)
    (cut3_2_z_us r 4 3 h16)
    (cut3_10_z_us r 4 2 h13)
    (cut3_9_z_10s r 4 h7)
    (cut3_4_z_9s r 4 h9)

theorem seed27493 (r : Model) : Yes (asgn r) (seeds 27493) :=
  moveClause r 27493 (sparseMask 0x2f3038f05210655090f09bf0ab30b4d310d32e332e532f13301339b357735793591) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7156 r) rfl
  let h6 := neg h (eq7144 r) rfl
  let h7 := neg h (eq7143 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  fiveTest r.q 2 10 9 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_5_us r 2 h13)
    (cut2_9_5_10s r h5)
    (cut2_4_5_9s r h7)
    (cut2_5_z_us r 5 4 h15)
    (cut10_2_z_up r 2 5)
    (cut10_9_z_up r 2 10)
    (cut10_4_z_up r 2 9)
    (cut10_5_z_up r 2 4)
    (cut9_2_10_up r 5)
    (cut9_10_z_up r 10 2)
    (cut9_4_10_up r 9)
    (cut9_5_10_up r 4)
    (cut4_2_9_5s r h6)
    (cut4_10_9_us r 2 h10)
    (cut4_9_z_10s r 9 h9)
    (cut4_5_9_us r 4 h12)
    (cut5_2_z_us r 4 5 h16)
    (cut5_10_z_us r 4 2 h14)
    (cut5_9_z_10s r 4 h8)
    (cut5_4_z_9s r 4 h11)

theorem seed27494 (r : Model) : Yes (asgn r) (seeds 27494) :=
  moveClause r 27494 (sparseMask 0x8b01bd038f0521065509bf0ab30b4d310d32e332e532f13301339b357735793591) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7156 r) rfl
  let h6 := neg h (eq7144 r) rfl
  let h7 := neg h (eq7143 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6814 r) rfl
  let h12 := neg h (eq6813 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  fiveTestAlt r.q 2 10 9 4 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_5_us r 2 h13)
    (cut2_9_5_10s r h5)
    (cut2_4_5_9s r h7)
    (cut2_5_z_us r 5 4 h15)
    (cut10_2_z_up r 2 5)
    (cut10_9_z_up r 2 10)
    (cut10_4_z_up r 2 9)
    (cut10_5_z_up r 2 4)
    (cut9_2_10_up r 5)
    (cut9_10_z_up r 10 2)
    (cut9_4_10_up r 9)
    (cut9_5_10_up r 4)
    (cut4_2_9_5s r h6)
    (cut4_10_9_us r 2 h10)
    (cut4_9_z_10s r 9 h9)
    (cut4_5_9_us r 4 h12)
    (cut5_2_z_us r 4 5 h16)
    (cut5_10_z_us r 4 2 h14)
    (cut5_9_z_10s r 4 h8)
    (cut5_4_z_9s r 4 h11)

theorem seed27495 (r : Model) : Yes (asgn r) (seeds 27495) :=
  moveClause r 27495 (sparseMask 0x2f903a70521072f090f09c70ab30b59314d32e732e932f133013411367736793695) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq7272 r) rfl
  let h7 := neg h (eq7271 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6816 r) rfl
  let h12 := neg h (eq6815 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq469 r) rfl
  fiveTest r.q 2 10 9 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_6_us r 2 h13)
    (cut2_9_6_10s r h5)
    (cut2_4_6_9s r h7)
    (cut2_6_z_us r 6 4 h15)
    (cut10_2_z_up r 2 6)
    (cut10_9_z_up r 2 10)
    (cut10_4_z_up r 2 9)
    (cut10_6_z_up r 2 4)
    (cut9_2_10_up r 6)
    (cut9_10_z_up r 10 2)
    (cut9_4_10_up r 9)
    (cut9_6_10_up r 4)
    (cut4_2_9_6s r h6)
    (cut4_10_9_us r 2 h10)
    (cut4_9_z_10s r 9 h9)
    (cut4_6_9_us r 4 h12)
    (cut6_2_z_us r 4 6 h16)
    (cut6_10_z_us r 4 2 h14)
    (cut6_9_z_10s r 4 h8)
    (cut6_4_z_9s r 4 h11)

theorem seed27496 (r : Model) : Yes (asgn r) (seeds 27496) :=
  moveClause r 27496 (sparseMask 0x8f01bd03a70521072f09c70ab30b59314d32e732e932f133013411367736793695) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq7272 r) rfl
  let h7 := neg h (eq7271 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6816 r) rfl
  let h12 := neg h (eq6815 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq469 r) rfl
  fiveTestAlt r.q 2 10 9 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_6_us r 2 h13)
    (cut2_9_6_10s r h5)
    (cut2_4_6_9s r h7)
    (cut2_6_z_us r 6 4 h15)
    (cut10_2_z_up r 2 6)
    (cut10_9_z_up r 2 10)
    (cut10_4_z_up r 2 9)
    (cut10_6_z_up r 2 4)
    (cut9_2_10_up r 6)
    (cut9_10_z_up r 10 2)
    (cut9_4_10_up r 9)
    (cut9_6_10_up r 4)
    (cut4_2_9_6s r h6)
    (cut4_10_9_us r 2 h10)
    (cut4_9_z_10s r 9 h9)
    (cut4_6_9_us r 4 h12)
    (cut6_2_z_us r 4 6 h16)
    (cut6_10_z_us r 4 2 h14)
    (cut6_9_z_10s r 4 h8)
    (cut6_4_z_9s r 4 h11)

theorem seed27497 (r : Model) : Yes (asgn r) (seeds 27497) :=
  moveClause r 27497 (sparseMask 0x2ff03bd052107f3090f096609cd0ab30b63318b32eb32ed32f13301376f37713791) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7396 r) rfl
  let h7 := neg h (eq7395 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6817 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 2 10 9 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h12)
    (cut2_9_7_10s r h5)
    (cut2_4_7_9s r h7)
    (cut2_7_z_us r 7 4 h14)
    (cut10_2_z_up r 2 7)
    (cut10_9_z_up r 2 10)
    (cut10_4_z_up r 2 9)
    (cut10_7_z_up r 2 4)
    (cut9_2_10_up r 7)
    (cut9_10_z_up r 10 2)
    (cut9_4_10_up r 9)
    (cut9_7_10_up r 4)
    (cut4_2_9_7s r h6)
    (cut4_10_9_us r 2 h9)
    (cut4_9_z_10s r 9 h8)
    (cut4_7_9_us r 4 h11)
    (cut7_2_z_us r 4 7 h15)
    (cut7_10_z_us r 4 2 h13)
    (cut7_9_z_10p r 4 h16)
    (cut7_4_z_9s r 4 h10)

theorem seed27498 (r : Model) : Yes (asgn r) (seeds 27498) :=
  moveClause r 27498 (sparseMask 0x9301bd03bd052107f3096609cd0ab30b63318b32eb32ed32f13301376f37713791) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7396 r) rfl
  let h7 := neg h (eq7395 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6817 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 2 10 9 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h12)
    (cut2_9_7_10s r h5)
    (cut2_4_7_9s r h7)
    (cut2_7_z_us r 7 4 h14)
    (cut10_2_z_up r 2 7)
    (cut10_9_z_up r 2 10)
    (cut10_4_z_up r 2 9)
    (cut10_7_z_up r 2 4)
    (cut9_2_10_up r 7)
    (cut9_10_z_up r 10 2)
    (cut9_4_10_up r 9)
    (cut9_7_10_up r 4)
    (cut4_2_9_7s r h6)
    (cut4_10_9_us r 2 h9)
    (cut4_9_z_10s r 9 h8)
    (cut4_7_9_us r 4 h11)
    (cut7_2_z_us r 4 7 h15)
    (cut7_10_z_us r 4 2 h13)
    (cut7_9_z_10p r 4 h16)
    (cut7_4_z_9s r 4 h10)

theorem seed27499 (r : Model) : Yes (asgn r) (seeds 27499) :=
  moveClause r 27499 (sparseMask 0x30503d1052105da08a1090f09d00ab30b6b31c532ef32f13301383338353855) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7494 r) rfl
  let h7 := neg h (eq7493 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6819 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h11)
    (cut2_9_8_10s r h5)
    (cut2_4_8_9s r h7)
    (cut2_8_z_us r 8 4 h12)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut10_4_z_up r 2 9)
    (cut10_8_z_up r 2 4)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)
    (cut9_4_10_up r 9)
    (cut9_8_10_up r 4)
    (cut4_2_9_8s r h6)
    (cut4_10_9_us r 2 h9)
    (cut4_9_z_10s r 9 h8)
    (cut4_8_9_us r 4 h10)
    (cut8_2_z_us r 4 8 h13)
    (cut8_10_z_up r 4 2 h15)
    (cut8_9_z_10p r 4)
    (cut8_4_z_9p r 4 h14)

theorem seed27500 (r : Model) : Yes (asgn r) (seeds 27500) :=
  moveClause r 27500 (sparseMask 0x9701bd03d1052105da08a109d00ab30b6b31c532ef32f13301383338353855) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7494 r) rfl
  let h7 := neg h (eq7493 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6819 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 9 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h11)
    (cut2_9_8_10s r h5)
    (cut2_4_8_9s r h7)
    (cut2_8_z_us r 8 4 h12)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut10_4_z_up r 2 9)
    (cut10_8_z_up r 2 4)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)
    (cut9_4_10_up r 9)
    (cut9_8_10_up r 4)
    (cut4_2_9_8s r h6)
    (cut4_10_9_us r 2 h9)
    (cut4_9_z_10s r 9 h8)
    (cut4_8_9_us r 4 h10)
    (cut8_2_z_us r 4 8 h13)
    (cut8_10_z_up r 4 2 h15)
    (cut8_9_z_10p r 4)
    (cut8_4_z_9p r 4 h14)

theorem seed27501 (r : Model) : Yes (asgn r) (seeds 27501) :=
  moveClause r 27501 (sparseMask 0x401061b090f099d0ab30ad130d130d531d931dd3229323b328732893387339b35cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq514 r) rfl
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
  fiveTest r.q 2 10 9 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 3 2 h16)
    (cut2_9_z_10s r 3 h11)
    (cut2_5_z_9s r 3 h13)
    (cut2_3_z_5s r 3 h15)
    (cut10_2_z_up r 2 3)
    (cut10_9_z_up r 2 10)
    (cut10_5_z_up r 2 9)
    (cut10_3_z_up r 2 5)
    (cut9_2_10_up r 3)
    (cut9_10_z_up r 10 2)
    (cut9_5_10_up r 9)
    (cut9_3_10_up r 5)
    (cut5_2_9_us r 3 h12)
    (cut5_10_9_us r 2 h7)
    (cut5_9_z_10s r 9 h6)
    (cut5_3_9_us r 5 h8)
    (cut3_2_5_us r 3 h14)
    (cut3_10_5_us r 2 h10)
    (cut3_9_5_10s r h5)
    (cut3_5_z_9s r 5 h9)

theorem seed27502 (r : Model) : Yes (asgn r) (seeds 27502) :=
  moveClause r 27502 (sparseMask 0x509061b090f099d0ab30b3330d930dd31d931dd322932b732e332e53387339b35f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq646 r) rfl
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
  fiveTest r.q 2 10 9 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 4 2 h16)
    (cut2_9_z_10s r 4 h11)
    (cut2_5_z_9s r 4 h13)
    (cut2_4_z_5s r 4 h15)
    (cut10_2_z_up r 2 4)
    (cut10_9_z_up r 2 10)
    (cut10_5_z_up r 2 9)
    (cut10_4_z_up r 2 5)
    (cut9_2_10_up r 4)
    (cut9_10_z_up r 10 2)
    (cut9_5_10_up r 9)
    (cut9_4_10_up r 5)
    (cut5_2_9_us r 4 h12)
    (cut5_10_9_us r 2 h7)
    (cut5_9_z_10s r 9 h6)
    (cut5_4_9_us r 5 h8)
    (cut4_2_5_us r 4 h14)
    (cut4_10_5_us r 2 h10)
    (cut4_9_5_10s r h5)
    (cut4_5_z_9s r 5 h9)

theorem seed27503 (r : Model) : Yes (asgn r) (seeds 27503) :=
  moveClause r 27503 (sparseMask 0x2f903a7061b06e7090f09c70ab330e5314d337733793387339b3411367b367d3695) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq7274 r) rfl
  let h7 := neg h (eq7273 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6888 r) rfl
  let h12 := neg h (eq6887 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq469 r) rfl
  fiveTest r.q 2 10 9 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_6_us r 2 h13)
    (cut2_9_6_10s r h5)
    (cut2_5_6_9s r h7)
    (cut2_6_z_5s r 6 h14)
    (cut10_2_z_up r 2 6)
    (cut10_9_z_up r 2 10)
    (cut10_5_z_up r 2 9)
    (cut10_6_z_up r 2 5)
    (cut9_2_10_up r 6)
    (cut9_10_z_up r 10 2)
    (cut9_5_10_up r 9)
    (cut9_6_10_up r 5)
    (cut5_2_9_6s r h6)
    (cut5_10_9_us r 2 h10)
    (cut5_9_z_10s r 9 h9)
    (cut5_6_9_us r 5 h12)
    (cut6_2_z_us r 5 6 h16)
    (cut6_10_z_us r 5 2 h15)
    (cut6_9_z_10s r 5 h8)
    (cut6_5_z_9s r 5 h11)

theorem seed27504 (r : Model) : Yes (asgn r) (seeds 27504) :=
  moveClause r 27504 (sparseMask 0x9301bd03bd061b07b1096609cd0ab330ef318b337d337f3387339b377337753791) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7398 r) rfl
  let h7 := neg h (eq7397 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq6563 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 2 10 9 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h12)
    (cut2_9_7_10s r h5)
    (cut2_5_7_9s r h7)
    (cut2_7_z_5s r 7 h13)
    (cut10_2_z_up r 2 7)
    (cut10_9_z_up r 2 10)
    (cut10_5_z_up r 2 9)
    (cut10_7_z_up r 2 5)
    (cut9_2_10_up r 7)
    (cut9_10_z_up r 10 2)
    (cut9_5_10_up r 9)
    (cut9_7_10_up r 5)
    (cut5_2_9_7s r h6)
    (cut5_10_9_us r 2 h9)
    (cut5_9_z_10s r 9 h8)
    (cut5_7_9_us r 5 h11)
    (cut7_2_z_us r 5 7 h15)
    (cut7_10_z_us r 5 2 h14)
    (cut7_9_z_10p r 5 h16)
    (cut7_5_z_9s r 5 h10)

theorem seed27505 (r : Model) : Yes (asgn r) (seeds 27505) :=
  moveClause r 27505 (sparseMask 0x30503d1061b06c00865090f09d00ab330f931c533833387339b383738393855) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7496 r) rfl
  let h7 := neg h (eq7495 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6893 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6568 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 2 10 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h11)
    (cut2_9_8_10s r h5)
    (cut2_5_8_9s r h7)
    (cut2_8_z_5s r 8 h12)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut10_5_z_up r 2 9)
    (cut10_8_z_up r 2 5)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)
    (cut9_5_10_up r 9)
    (cut9_8_10_up r 5)
    (cut5_2_9_8s r h6)
    (cut5_10_9_us r 2 h9)
    (cut5_9_z_10s r 9 h8)
    (cut5_8_9_us r 5 h10)
    (cut8_2_z_us r 5 8 h13)
    (cut8_10_z_up r 5 2 h15)
    (cut8_9_z_10p r 5)
    (cut8_5_z_9p r 5 h14)

theorem seed27506 (r : Model) : Yes (asgn r) (seeds 27506) :=
  moveClause r 27506 (sparseMask 0x9701bd03d1061b06c0086509d00ab330f931c533833387339b383738393855) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7496 r) rfl
  let h7 := neg h (eq7495 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6893 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6568 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 9 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h11)
    (cut2_9_8_10s r h5)
    (cut2_5_8_9s r h7)
    (cut2_8_z_5s r 8 h12)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut10_5_z_up r 2 9)
    (cut10_8_z_up r 2 5)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)
    (cut9_5_10_up r 9)
    (cut9_8_10_up r 5)
    (cut5_2_9_8s r h6)
    (cut5_10_9_us r 2 h9)
    (cut5_9_z_10s r 9 h8)
    (cut5_8_9_us r 5 h10)
    (cut8_2_z_us r 5 8 h13)
    (cut8_10_z_up r 5 2 h15)
    (cut8_9_z_10p r 5)
    (cut8_5_z_9p r 5 h14)

theorem seed27507 (r : Model) : Yes (asgn r) (seeds 27507) :=
  moveClause r 27507 (sparseMask 0x2f3060906f9090f0ab3310d3123312731e5334d3377337934033411357b3591370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq774 r) rfl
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
  fiveTest r.q 2 10 9 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_5_us r 2 h16)
    (cut2_9_5_10s r h6)
    (cut2_6_5_9s r h7)
    (cut2_5_z_6s r 5 h15)
    (cut10_2_z_up r 2 5)
    (cut10_9_z_up r 2 10)
    (cut10_6_z_up r 2 9)
    (cut10_5_z_up r 2 6)
    (cut9_2_10_up r 5)
    (cut9_10_z_up r 10 2)
    (cut9_6_10_up r 9)
    (cut9_5_10_up r 6)
    (cut6_2_9_us r 5 h13)
    (cut6_10_9_us r 2 h9)
    (cut6_9_z_10s r 9 h8)
    (cut6_5_9_us r 6 h10)
    (cut5_2_6_us r 5 h14)
    (cut5_10_6_us r 2 h12)
    (cut5_9_6_10s r h5)
    (cut5_6_z_9s r 6 h11)

theorem seed27508 (r : Model) : Yes (asgn r) (seeds 27508) :=
  moveClause r 27508 (sparseMask 0x9301bd03bd06f907b5096609cd0ab3312f318b33f933fb34033411377737793791) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7400 r) rfl
  let h7 := neg h (eq7399 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6953 r) rfl
  let h11 := neg h (eq6952 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq6595 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 2 10 9 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_7_us r 2 h12)
    (cut2_9_7_10s r h5)
    (cut2_6_7_9s r h7)
    (cut2_7_z_6s r 7 h13)
    (cut10_2_z_up r 2 7)
    (cut10_9_z_up r 2 10)
    (cut10_6_z_up r 2 9)
    (cut10_7_z_up r 2 6)
    (cut9_2_10_up r 7)
    (cut9_10_z_up r 10 2)
    (cut9_6_10_up r 9)
    (cut9_7_10_up r 6)
    (cut6_2_9_7s r h6)
    (cut6_10_9_us r 2 h9)
    (cut6_9_z_10s r 9 h8)
    (cut6_7_9_us r 6 h11)
    (cut7_2_z_us r 6 7 h15)
    (cut7_10_z_us r 6 2 h14)
    (cut7_9_z_10p r 6 h16)
    (cut7_6_z_9s r 6 h10)

theorem seed27509 (r : Model) : Yes (asgn r) (seeds 27509) :=
  moveClause r 27509 (sparseMask 0x9701bd03d106f90790086909d00ab3313931c533ff34033411383b383d3855) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7498 r) rfl
  let h7 := neg h (eq7497 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6955 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6600 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq969 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 9 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h11)
    (cut2_9_8_10s r h5)
    (cut2_6_8_9s r h7)
    (cut2_8_z_6s r 8 h12)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut10_6_z_up r 2 9)
    (cut10_8_z_up r 2 6)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)
    (cut9_6_10_up r 9)
    (cut9_8_10_up r 6)
    (cut6_2_9_8s r h6)
    (cut6_10_9_us r 2 h9)
    (cut6_9_z_10s r 9 h8)
    (cut6_8_9_us r 6 h10)
    (cut8_2_z_us r 6 8 h13)
    (cut8_10_z_up r 6 2 h15)
    (cut8_9_z_10p r 6)
    (cut8_6_z_9p r 6 h14)

theorem seed27510 (r : Model) : Yes (asgn r) (seeds 27510) :=
  moveClause r 27510 (sparseMask 0x9701bd03bc03d107c1084a086d08ee096609ca09d00ab3317731c5383f3855) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7499 r) rfl
  let h7 := neg h (eq6670 r) rfl
  let h8 := neg h (eq6631 r) rfl
  let h9 := neg h (eq490 r) rfl
  let h10 := pos h (eq479 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 10 9 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_10_8_us r 2 h7)
    (cut2_9_8_10s r h5)
    (cut2_7_8_9s r h6)
    (cut2_8_z_7s r 8 h8)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut10_7_z_up r 2 9)
    (cut10_8_z_up r 2 7)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)
    (cut9_7_10_up r 9)
    (cut9_8_10_up r 7)
    (cut7_2_9_8p r h10)
    (cut7_10_9_up r 2 h14)
    (cut7_9_z_10p r 9 h13)
    (cut7_8_9_up r 7 h12)
    (cut8_2_z_us r 7 8 h9)
    (cut8_10_z_up r 7 2 h15)
    (cut8_9_z_10p r 7)
    (cut8_7_z_9p r 7 h11)

theorem seed27511 (r : Model) : Yes (asgn r) (seeds 27511) :=
  moveClause r 27511 (sparseMask 0x3d0051b05da0873090f099d0ab30b333199319d31f1322932e132ef388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6650 r) rfl
  let h11 := neg h (eq6648 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq750 r) rfl
  fiveTest r.q 2 10 9 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_z_us r 4 2 h12)
    (cut2_9_z_10s r 4 h8)
    (cut2_8_z_9s r 4 h9)
    (cut2_4_z_8s r 4 h11)
    (cut10_2_z_up r 2 4)
    (cut10_9_z_up r 2 10)
    (cut10_8_z_up r 2 9)
    (cut10_4_z_up r 2 8)
    (cut9_2_10_up r 4)
    (cut9_10_z_up r 10 2)
    (cut9_8_10_up r 9)
    (cut9_4_10_up r 8)
    (cut8_2_9_up r 4 h13)
    (cut8_10_9_up r 2)
    (cut8_9_z_10p r 9)
    (cut8_4_9_up r 8 h14)
    (cut4_2_8_us r 4 h10)
    (cut4_10_8_us r 2 h7)
    (cut4_9_8_10s r h5)
    (cut4_8_z_9s r 8 h6)

theorem seed27512 (r : Model) : Yes (asgn r) (seeds 27512) :=
  moveClause r 27512 (sparseMask 0x2f903d006f307900873090f095c0ab3314d31a931ad33f533ff36813695) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq7276 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6658 r) rfl
  let h10 := neg h (eq6656 r) rfl
  let h11 := neg h (eq6610 r) rfl
  let h12 := pos h (eq489 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1199 r) rfl
  fiveTest r.q 2 10 9 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_10_6_us r 2 h11)
    (cut2_9_6_10s r h5)
    (cut2_8_6_9s r h6)
    (cut2_6_z_8s r 6 h10)
    (cut10_2_z_up r 2 6)
    (cut10_9_z_up r 2 10)
    (cut10_8_z_up r 2 9)
    (cut10_6_z_up r 2 8)
    (cut9_2_10_up r 6)
    (cut9_10_z_up r 10 2)
    (cut9_8_10_up r 9)
    (cut9_6_10_up r 8)
    (cut8_2_9_up r 6 h12)
    (cut8_10_9_up r 2)
    (cut8_9_z_10p r 9)
    (cut8_6_9_up r 8 h13)
    (cut6_2_8_us r 6 h9)
    (cut6_10_8_us r 2 h8)
    (cut6_9_8_10p r h14)
    (cut6_8_z_9s r 8 h7)

theorem seed27513 (r : Model) : Yes (asgn r) (seeds 27513) :=
  moveClause r 27513 (sparseMask 0x41304d905c705db060f06af06c1081b082d084b086508ef0adf0b633237326b326d3277327932b332c532c7335737973799) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7416 r) rfl
  let h6 := neg h (eq7415 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6759 r) rfl
  let h13 := neg h (eq6754 r) rfl
  let h14 := neg h (eq6753 r) rfl
  let h15 := neg h (eq6727 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTest r.q 3 4 7 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_8_us r 3 h14)
    (cut3_7_8_us r 4 h12)
    (cut3_5_8_7s r h6)
    (cut3_8_z_5s r 8 h15)
    (cut4_3_z_8s r 3 h13)
    (cut4_7_z_us r 3 4 h19)
    (cut4_5_z_7s r 3 h9)
    (cut4_8_z_5s r 3 h10)
    (cut7_3_z_8s r 4 h11)
    (cut7_4_z_us r 4 3 h23)
    (cut7_5_z_us r 4 7 h21)
    (cut7_8_z_us r 4 5 h16)
    (cut5_3_7_8s r h5)
    (cut5_4_7_us r 3 h8)
    (cut5_7_z_us r 7 4 h18)
    (cut5_8_7_us r 5 h7)
    (cut8_3_z_us r 5 8 h24)
    (cut8_4_z_us r 5 3 h22)
    (cut8_7_z_us r 5 4 h17)
    (cut8_5_z_us r 5 7 h20)

theorem seed27514 (r : Model) : Yes (asgn r) (seeds 27514) :=
  moveClause r 27514 (sparseMask 0x41904ea05c705ec060f06af06d0081b082d085608fd09690adf0b63323932833285328f329132b532c532c7335b37a737a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7424 r) rfl
  let h6 := neg h (eq7423 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6772 r) rfl
  let h12 := neg h (eq6771 r) rfl
  let h13 := neg h (eq6766 r) rfl
  let h14 := neg h (eq6765 r) rfl
  let h15 := neg h (eq6728 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 4 7 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_9_us r 3 h14)
    (cut3_7_9_us r 4 h12)
    (cut3_5_9_7s r h6)
    (cut3_9_z_5s r 9 h15)
    (cut4_3_z_9s r 3 h13)
    (cut4_7_z_us r 3 4 h18)
    (cut4_5_z_7s r 3 h9)
    (cut4_9_z_5s r 3 h10)
    (cut7_3_z_9s r 4 h11)
    (cut7_4_z_us r 4 3 h20)
    (cut7_5_z_us r 4 7 h19)
    (cut7_9_z_us r 4 5 h16)
    (cut5_3_7_9s r h5)
    (cut5_4_7_us r 3 h8)
    (cut5_7_z_us r 7 4 h17)
    (cut5_9_7_us r 5 h7)
    (cut9_3_z_up r 5 9 h21)
    (cut9_4_z_up r 5 3 h22)
    (cut9_7_z_up r 5 4 h24)
    (cut9_5_z_up r 5 7 h23)

theorem seed27515 (r : Model) : Yes (asgn r) (seeds 27515) :=
  moveClause r 27515 (sparseMask 0x41304d905c705db06ed07810791081b083d084b086908ef0adf0b63324b326b326d3277327932bf32c932cb33df379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7418 r) rfl
  let h6 := neg h (eq7417 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6759 r) rfl
  let h13 := neg h (eq6754 r) rfl
  let h14 := neg h (eq6753 r) rfl
  let h15 := neg h (eq6737 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTest r.q 3 4 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_8_us r 3 h14)
    (cut3_7_8_us r 4 h12)
    (cut3_6_8_7s r h6)
    (cut3_8_z_6s r 8 h15)
    (cut4_3_z_8s r 3 h13)
    (cut4_7_z_us r 3 4 h19)
    (cut4_6_z_7s r 3 h9)
    (cut4_8_z_6s r 3 h10)
    (cut7_3_z_8s r 4 h11)
    (cut7_4_z_us r 4 3 h23)
    (cut7_6_z_us r 4 7 h21)
    (cut7_8_z_us r 4 6 h16)
    (cut6_3_7_8s r h5)
    (cut6_4_7_us r 3 h8)
    (cut6_7_z_us r 7 4 h18)
    (cut6_8_7_us r 6 h7)
    (cut8_3_z_us r 6 8 h24)
    (cut8_4_z_us r 6 3 h22)
    (cut8_7_z_us r 6 4 h17)
    (cut8_6_z_us r 6 7 h20)

theorem seed27516 (r : Model) : Yes (asgn r) (seeds 27516) :=
  moveClause r 27516 (sparseMask 0x41904d804ea05c705db05ec081b084b0856086d08ef08f609090968096e0adf0b63327b32833285328f329132cd32df37af) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6766 r) rfl
  let h11 := neg h (eq6765 r) rfl
  let h12 := neg h (eq6761 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 4 7 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_9_us r 3 h11)
    (cut3_7_9_us r 4 h9)
    (cut3_8_9_7s r h5)
    (cut3_9_z_8s r 9 h12)
    (cut4_3_z_9s r 3 h10)
    (cut4_7_z_us r 3 4 h15)
    (cut4_8_z_7s r 3 h7)
    (cut4_9_z_8s r 3 h6)
    (cut7_3_z_9s r 4 h8)
    (cut7_4_z_us r 4 3 h17)
    (cut7_8_z_us r 4 7 h13)
    (cut7_9_z_8p r 4 h23)
    (cut8_3_z_9p r 7 h18)
    (cut8_4_z_us r 7 3 h16)
    (cut8_7_z_us r 7 4 h14)
    (cut8_9_z_up r 7 8 h24)
    (cut9_3_z_up r 8 9 h19)
    (cut9_4_z_up r 8 3 h20)
    (cut9_7_z_up r 8 4 h21)
    (cut9_8_z_up r 8 7 h22)

theorem seed27517 (r : Model) : Yes (asgn r) (seeds 27517) :=
  moveClause r 27517 (sparseMask 0x41304d804ea05c705da05ec081b084a0856087308ee08f609050969096e0adf0b63326b326d32773279329332cf32ef379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7419 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6754 r) rfl
  let h12 := neg h (eq6753 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 4 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_4_8_us r 3 h12)
    (cut3_7_8_us r 4 h10)
    (cut3_9_8_7s r h5)
    (cut3_8_z_9s r 8 h8)
    (cut4_3_z_8s r 3 h11)
    (cut4_7_z_us r 3 4 h14)
    (cut4_9_z_7s r 3 h7)
    (cut4_8_z_9s r 3 h6)
    (cut7_3_z_8s r 4 h9)
    (cut7_4_z_us r 4 3 h15)
    (cut7_9_z_us r 4 7 h13)
    (cut7_8_z_9p r 4 h22)
    (cut9_3_z_up r 7 8 h17)
    (cut9_4_z_up r 7 3 h19)
    (cut9_7_z_up r 7 4 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut8_3_9_up r 8 h16)
    (cut8_4_9_up r 3 h18)
    (cut8_7_9_up r 4 h20)
    (cut8_9_z_up r 9 7 h24)

theorem seed27518 (r : Model) : Yes (asgn r) (seeds 27518) :=
  moveClause r 27518 (sparseMask 0x41f05c705ec081b085609050969098109ca0adf0b633295329b329d32a732a932cf32f137c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6778 r) rfl
  let h11 := neg h (eq6777 r) rfl
  let h12 := neg h (eq6774 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 4 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_4_10_us r 3 h11)
    (cut3_7_10_us r 4 h9)
    (cut3_9_10_7s r h5)
    (cut3_10_z_9s r 10 h12)
    (cut4_3_z_10s r 3 h10)
    (cut4_7_z_us r 3 4 h14)
    (cut4_9_z_7s r 3 h7)
    (cut4_10_z_9s r 3 h6)
    (cut7_3_z_10s r 4 h8)
    (cut7_4_z_us r 4 3 h15)
    (cut7_9_z_us r 4 7 h13)
    (cut7_10_z_9p r 4 h18)
    (cut9_3_z_10p r 7)
    (cut9_4_z_up r 7 3 h16)
    (cut9_7_z_up r 7 4 h17)
    (cut9_10_z_up r 7 9)
    (cut10_3_z_up r 9 10)
    (cut10_4_z_up r 9 3)
    (cut10_7_z_up r 9 4)
    (cut10_9_z_up r 9 7)

theorem seed27519 (r : Model) : Yes (asgn r) (seeds 27519) :=
  moveClause r 27519 (sparseMask 0x41304d605c705d8081b0848087908ec097909cd09d00adf0b63326b326d3277327932ab32d132ff37a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7420 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6754 r) rfl
  let h12 := neg h (eq6753 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq620 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 4 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_4_8_us r 3 h12)
    (cut3_7_8_us r 4 h10)
    (cut3_10_8_7s r h5)
    (cut3_8_z_10s r 8 h8)
    (cut4_3_z_8s r 3 h11)
    (cut4_7_z_us r 3 4 h14)
    (cut4_10_z_7s r 3 h7)
    (cut4_8_z_10s r 3 h6)
    (cut7_3_z_8s r 4 h9)
    (cut7_4_z_us r 4 3 h15)
    (cut7_10_z_us r 4 7 h13)
    (cut7_8_z_10p r 4 h19)
    (cut10_3_z_up r 7 8)
    (cut10_4_z_up r 7 3)
    (cut10_7_z_up r 7 4)
    (cut10_8_z_up r 7 10)
    (cut8_3_10_up r 8 h16)
    (cut8_4_10_up r 3 h17)
    (cut8_7_10_up r 4 h18)
    (cut8_10_z_up r 10 7 h20)

end ElevenFiveSAT
