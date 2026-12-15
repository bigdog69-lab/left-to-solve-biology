import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed24164 (r : Model) : Yes (asgn r) (seeds 24164) :=
  moveClause r 24164 (sparseMask 0x25008f03a703e2072f079e096109810aaf0bc731433147314f31f331f533a933ab34033683) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq73 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7277 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6913 r) rfl
  let h8 := neg h (eq6912 r) rfl
  let h9 := neg h (eq6694 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 2 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h12)
    (cut0_2_10_6s r h8)
    (cut0_9_10_us r 2 h10)
    (cut0_10_z_9s r 10 h9)
    (cut6_0_z_10s r 0 h11)
    (cut6_2_z_us r 0 6 h16)
    (cut6_9_z_us r 0 2 h14)
    (cut6_10_z_9s r 0 h6)
    (cut2_0_6_10s r h7)
    (cut2_6_z_us r 6 0 h15)
    (cut2_9_6_us r 2 h13)
    (cut2_10_6_9s r h5)
    (cut9_0_z_10p r 2)
    (cut9_6_z_up r 2 0 h18)
    (cut9_2_z_up r 2 6 h17)
    (cut9_10_z_up r 2 9)
    (cut10_0_z_up r 9 10)
    (cut10_6_z_up r 9 0)
    (cut10_2_z_up r 9 6)
    (cut10_9_z_up r 9 2)

theorem seed24169 (r : Model) : Yes (asgn r) (seeds 24169) :=
  moveClause r 24169 (sparseMask 0x16d02f903a705270703072f098509b509c709fd0ab30bc7307d308330cb30cd314d32f732f93689368b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7281 r) rfl
  let h6 := neg h (eq7280 r) rfl
  let h7 := neg h (eq6824 r) rfl
  let h8 := neg h (eq6823 r) rfl
  let h9 := neg h (eq6610 r) rfl
  let h10 := neg h (eq6546 r) rfl
  let h11 := neg h (eq6545 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 2 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h18)
    (cut0_2_z_6s r 4 h13)
    (cut0_10_z_us r 4 2 h16)
    (cut0_4_z_10s r 4 h11)
    (cut6_0_z_us r 0 4 h20)
    (cut6_2_z_us r 0 6 h19)
    (cut6_10_z_us r 0 2 h14)
    (cut6_4_z_10s r 0 h7)
    (cut2_0_6_us r 4 h12)
    (cut2_6_z_us r 6 0 h17)
    (cut2_10_6_us r 2 h9)
    (cut2_4_6_10s r h6)
    (cut10_0_z_up r 2 4)
    (cut10_6_z_up r 2 0)
    (cut10_2_z_up r 2 6)
    (cut10_4_z_up r 2 10)
    (cut4_0_10_us r 4 h10)
    (cut4_6_10_us r 0 h8)
    (cut4_2_10_6s r h5)
    (cut4_10_z_us r 10 2 h15)

theorem seed24173 (r : Model) : Yes (asgn r) (seeds 24173) :=
  moveClause r 24173 (sparseMask 0x4702f903a7072f07c709c709cd0ab30bc731293131314d31853187318d3221339d339f340734093691) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7284 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6907 r) rfl
  let h9 := neg h (eq6906 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6639 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 0 6 2 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_7_us r 0 h16)
    (cut0_2_7_6s r h9)
    (cut0_10_7_us r 2 h12)
    (cut0_7_z_10s r 7 h13)
    (cut6_0_z_7s r 0 h15)
    (cut6_2_z_us r 0 6 h20)
    (cut6_10_z_us r 0 2 h18)
    (cut6_7_z_10s r 0 h7)
    (cut2_0_6_7s r h8)
    (cut2_6_z_us r 6 0 h19)
    (cut2_10_6_us r 2 h14)
    (cut2_7_6_10s r h5)
    (cut10_0_z_up r 2 7)
    (cut10_6_z_up r 2 0)
    (cut10_2_z_up r 2 6)
    (cut10_7_z_up r 2 10)
    (cut7_0_10_us r 7 h11)
    (cut7_6_10_us r 0 h6)
    (cut7_2_10_us r 6 h10)
    (cut7_10_z_us r 10 2 h17)

theorem seed24176 (r : Model) : Yes (asgn r) (seeds 24176) :=
  moveClause r 24176 (sparseMask 0x1f00c901c0029902d404af04ea07190745079e0913092109610a490ac30bc7309f30a531113115313d3145324d33b533b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq6919 r) rfl
  let h6 := neg h (eq6918 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6606 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6582 r) rfl
  let h11 := neg h (eq6580 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 3 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h9)
    (cut0_3_9_6s r h6)
    (cut0_1_9_us r 3 h13)
    (cut0_9_z_us r 9 1 h16)
    (cut6_0_z_9s r 0 h8)
    (cut6_3_z_us r 0 6 h19)
    (cut6_1_z_us r 0 3 h20)
    (cut6_9_z_us r 0 1 h14)
    (cut3_0_6_9s r h5)
    (cut3_6_z_us r 6 0 h17)
    (cut3_1_6_us r 3 h10)
    (cut3_9_6_us r 1 h7)
    (cut1_0_z_9s r 3 h12)
    (cut1_6_z_us r 3 0 h18)
    (cut1_3_z_6s r 3 h11)
    (cut1_9_z_us r 3 1 h15)
    (cut9_0_z_up r 1 9 h21)
    (cut9_6_z_up r 1 0 h24)
    (cut9_3_z_up r 1 6 h23)
    (cut9_1_z_up r 1 3 h22)

theorem seed24177 (r : Model) : Yes (asgn r) (seeds 24177) :=
  moveClause r 24177 (sparseMask 0x2500c9029904af071907450985099109c70a4d0ac30bc730ab30b1311131153147314f324f33b933bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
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
  fiveTestAlt r.q 0 6 3 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h9)
    (cut0_3_10_6s r h6)
    (cut0_1_10_us r 3 h13)
    (cut0_10_z_us r 10 1 h16)
    (cut6_0_z_10s r 0 h8)
    (cut6_3_z_us r 0 6 h19)
    (cut6_1_z_us r 0 3 h20)
    (cut6_10_z_us r 0 1 h14)
    (cut3_0_6_10s r h5)
    (cut3_6_z_us r 6 0 h17)
    (cut3_1_6_us r 3 h10)
    (cut3_10_6_us r 1 h7)
    (cut1_0_z_10s r 3 h12)
    (cut1_6_z_us r 3 0 h18)
    (cut1_3_z_6s r 3 h11)
    (cut1_10_z_us r 3 1 h15)
    (cut10_0_z_up r 1 10)
    (cut10_6_z_up r 1 0)
    (cut10_3_z_up r 1 6)
    (cut10_1_z_up r 1 3)

theorem seed24178 (r : Model) : Yes (asgn r) (seeds 24178) :=
  moveClause r 24178 (sparseMask 0x1f00c901c003a703e204af04ea072f0745079e0913092f09610aaf0ad10bc730a130a731133117313d3145324d33b533b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq6919 r) rfl
  let h6 := neg h (eq6918 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6606 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6583 r) rfl
  let h11 := neg h (eq6581 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 3 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h9)
    (cut0_3_9_6s r h6)
    (cut0_2_9_us r 3 h13)
    (cut0_9_z_us r 9 2 h16)
    (cut6_0_z_9s r 0 h8)
    (cut6_3_z_us r 0 6 h19)
    (cut6_2_z_us r 0 3 h20)
    (cut6_9_z_us r 0 2 h14)
    (cut3_0_6_9s r h5)
    (cut3_6_z_us r 6 0 h17)
    (cut3_2_6_us r 3 h10)
    (cut3_9_6_us r 2 h7)
    (cut2_0_z_9s r 3 h12)
    (cut2_6_z_us r 3 0 h18)
    (cut2_3_z_6s r 3 h11)
    (cut2_9_z_us r 3 2 h15)
    (cut9_0_z_up r 2 9 h21)
    (cut9_6_z_up r 2 0 h24)
    (cut9_3_z_up r 2 6 h23)
    (cut9_2_z_up r 2 3 h22)

theorem seed24179 (r : Model) : Yes (asgn r) (seeds 24179) :=
  moveClause r 24179 (sparseMask 0x2500c903a704af072f07450985099d09c70ab30ad10bc730ad30b3311331173147314f324f33b933bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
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
  fiveTestAlt r.q 0 6 3 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h9)
    (cut0_3_10_6s r h6)
    (cut0_2_10_us r 3 h13)
    (cut0_10_z_us r 10 2 h16)
    (cut6_0_z_10s r 0 h8)
    (cut6_3_z_us r 0 6 h19)
    (cut6_2_z_us r 0 3 h20)
    (cut6_10_z_us r 0 2 h14)
    (cut3_0_6_10s r h5)
    (cut3_6_z_us r 6 0 h17)
    (cut3_2_6_us r 3 h10)
    (cut3_10_6_us r 2 h7)
    (cut2_0_z_10s r 3 h12)
    (cut2_6_z_us r 3 0 h18)
    (cut2_3_z_6s r 3 h11)
    (cut2_10_z_us r 3 2 h15)
    (cut10_0_z_up r 2 10)
    (cut10_6_z_up r 2 0)
    (cut10_3_z_up r 2 6)
    (cut10_2_z_up r 2 3)

theorem seed24180 (r : Model) : Yes (asgn r) (seeds 24180) :=
  moveClause r 24180 (sparseMask 0xa30117016d0315037503a7040704af052b056305b10703072f0745075b09d10adf0b330bc7307f30853113311732413243) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6733 r) rfl
  let h6 := neg h (eq6732 r) rfl
  let h7 := neg h (eq6583 r) rfl
  let h8 := neg h (eq6581 r) rfl
  let h9 := neg h (eq6510 r) rfl
  let h10 := neg h (eq6507 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq932 r) rfl
  let h13 := neg h (eq921 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq663 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq141 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 6 3 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h14)
    (cut0_3_z_6s r 2 h10)
    (cut0_4_z_us r 2 3 h17)
    (cut0_2_z_us r 2 4 h21)
    (cut6_0_z_us r 0 2 h22)
    (cut6_3_z_us r 0 6 h18)
    (cut6_4_z_us r 0 3 h15)
    (cut6_2_z_us r 0 4 h19)
    (cut3_0_6_us r 2 h9)
    (cut3_6_z_us r 6 0 h12)
    (cut3_4_6_us r 3 h6)
    (cut3_2_6_us r 4 h7)
    (cut4_0_z_us r 3 2 h23)
    (cut4_6_z_us r 3 0 h11)
    (cut4_3_z_6s r 3 h5)
    (cut4_2_z_us r 3 4 h20)
    (cut2_0_z_us r 4 2 h24)
    (cut2_6_z_us r 4 0 h13)
    (cut2_3_z_6s r 4 h8)
    (cut2_4_z_us r 4 3 h16)

theorem seed24181 (r : Model) : Yes (asgn r) (seeds 24181) :=
  moveClause r 24181 (sparseMask 0x330145016d040704af059905b106250685069b0745075b076f0adf0b4d0bc730b730b930e1324132433245324733173319) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6840 r) rfl
  let h6 := neg h (eq6839 r) rfl
  let h7 := neg h (eq6735 r) rfl
  let h8 := neg h (eq6734 r) rfl
  let h9 := neg h (eq6733 r) rfl
  let h10 := neg h (eq6732 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6536 r) rfl
  let h13 := neg h (eq6535 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 6 3 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_5_us r 0 h11)
    (cut0_3_5_6s r h6)
    (cut0_4_5_us r 3 h13)
    (cut0_5_z_us r 5 4 h19)
    (cut6_0_z_us r 0 5 h23)
    (cut6_3_z_us r 0 6 h22)
    (cut6_4_z_us r 0 3 h20)
    (cut6_5_z_us r 0 4 h17)
    (cut3_0_6_5s r h5)
    (cut3_6_z_us r 6 0 h16)
    (cut3_4_6_us r 3 h10)
    (cut3_5_6_us r 4 h8)
    (cut4_0_z_5s r 3 h12)
    (cut4_6_z_us r 3 0 h15)
    (cut4_3_z_6s r 3 h9)
    (cut4_5_z_us r 3 4 h18)
    (cut5_0_z_us r 4 5 h24)
    (cut5_6_z_us r 4 0 h14)
    (cut5_3_z_6s r 4 h7)
    (cut5_4_z_us r 4 3 h21)

theorem seed24182 (r : Model) : Yes (asgn r) (seeds 24182) :=
  moveClause r 24182 (sparseMask 0x47018f040704af04c505b105c70745075b078107cb081b083d0adf0b630bc730bf30c13129313132413243324933ad33af) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6915 r) rfl
  let h6 := neg h (eq6914 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 6 3 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_7_us r 0 h11)
    (cut0_3_7_6s r h6)
    (cut0_4_7_us r 3 h13)
    (cut0_7_z_us r 7 4 h16)
    (cut6_0_z_7s r 0 h10)
    (cut6_3_z_us r 0 6 h23)
    (cut6_4_z_us r 0 3 h21)
    (cut6_7_z_us r 0 4 h14)
    (cut3_0_6_7s r h5)
    (cut3_6_z_us r 6 0 h19)
    (cut3_4_6_us r 3 h9)
    (cut3_7_6_us r 4 h7)
    (cut4_0_z_7s r 3 h12)
    (cut4_6_z_us r 3 0 h18)
    (cut4_3_z_6s r 3 h8)
    (cut4_7_z_us r 3 4 h15)
    (cut7_0_z_us r 4 7 h24)
    (cut7_6_z_us r 4 0 h17)
    (cut7_3_z_us r 4 6 h22)
    (cut7_4_z_us r 4 3 h20)

theorem seed24183 (r : Model) : Yes (asgn r) (seeds 24183) :=
  moveClause r 24183 (sparseMask 0x1f00c901c004af04ea05b105ec0745075b079e0913094b09610adf0b710bc730c730c9313d314532413243324d33b533b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6919 r) rfl
  let h6 := neg h (eq6918 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 3 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h11)
    (cut0_3_9_6s r h6)
    (cut0_4_9_us r 3 h13)
    (cut0_9_z_us r 9 4 h16)
    (cut6_0_z_9s r 0 h10)
    (cut6_3_z_us r 0 6 h20)
    (cut6_4_z_us r 0 3 h19)
    (cut6_9_z_us r 0 4 h14)
    (cut3_0_6_9s r h5)
    (cut3_6_z_us r 6 0 h18)
    (cut3_4_6_us r 3 h9)
    (cut3_9_6_us r 4 h7)
    (cut4_0_z_9s r 3 h12)
    (cut4_6_z_us r 3 0 h17)
    (cut4_3_z_6s r 3 h8)
    (cut4_9_z_us r 3 4 h15)
    (cut9_0_z_up r 4 9 h21)
    (cut9_6_z_up r 4 0 h24)
    (cut9_3_z_up r 4 6 h22)
    (cut9_4_z_up r 4 3 h23)

theorem seed24184 (r : Model) : Yes (asgn r) (seeds 24184) :=
  moveClause r 24184 (sparseMask 0x2500c904af05b10745075b098509b509c70adf0b750bc730cb30cd3147314f32413243324f33b933bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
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
  fiveTestAlt r.q 0 6 3 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h11)
    (cut0_3_10_6s r h6)
    (cut0_4_10_us r 3 h13)
    (cut0_10_z_us r 10 4 h16)
    (cut6_0_z_10s r 0 h10)
    (cut6_3_z_us r 0 6 h20)
    (cut6_4_z_us r 0 3 h19)
    (cut6_10_z_us r 0 4 h14)
    (cut3_0_6_10s r h5)
    (cut3_6_z_us r 6 0 h18)
    (cut3_4_6_us r 3 h9)
    (cut3_10_6_us r 4 h7)
    (cut4_0_z_10s r 3 h12)
    (cut4_6_z_us r 3 0 h17)
    (cut4_3_z_6s r 3 h8)
    (cut4_10_z_us r 3 4 h15)
    (cut10_0_z_up r 4 10)
    (cut10_6_z_up r 4 0)
    (cut10_3_z_up r 4 6)
    (cut10_4_z_up r 4 3)

theorem seed24185 (r : Model) : Yes (asgn r) (seeds 24185) :=
  moveClause r 24185 (sparseMask 0x47018f040704af04c5069b06af0745076f078107b1082d083d0aed0bc730e930eb30f1312931313245324733ad33af3597) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7159 r) rfl
  let h6 := neg h (eq6915 r) rfl
  let h7 := neg h (eq6914 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 6 3 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_7_us r 0 h11)
    (cut0_3_7_6s r h7)
    (cut0_5_7_us r 3 h14)
    (cut0_7_z_5s r 7 h13)
    (cut6_0_z_7s r 0 h10)
    (cut6_3_z_us r 0 6 h23)
    (cut6_5_z_us r 0 3 h21)
    (cut6_7_z_us r 0 5 h15)
    (cut3_0_6_7s r h6)
    (cut3_6_z_us r 6 0 h19)
    (cut3_5_6_us r 3 h9)
    (cut3_7_6_5s r h5)
    (cut5_0_z_7s r 3 h12)
    (cut5_6_z_us r 3 0 h18)
    (cut5_3_z_6s r 3 h8)
    (cut5_7_z_us r 3 5 h16)
    (cut7_0_z_us r 5 7 h24)
    (cut7_6_z_us r 5 0 h17)
    (cut7_3_z_us r 5 6 h22)
    (cut7_5_z_us r 5 3 h20)

theorem seed24186 (r : Model) : Yes (asgn r) (seeds 24186) :=
  moveClause r 24186 (sparseMask 0x1f00c901c004af04ea069b06d00745076f079e08fd095709610aed0bc730fd30ff3105313d31453245324733b533b7359b) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7161 r) rfl
  let h6 := neg h (eq6919 r) rfl
  let h7 := neg h (eq6918 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6570 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 3 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h11)
    (cut0_3_9_6s r h7)
    (cut0_5_9_us r 3 h14)
    (cut0_9_z_5s r 9 h13)
    (cut6_0_z_9s r 0 h10)
    (cut6_3_z_us r 0 6 h20)
    (cut6_5_z_us r 0 3 h19)
    (cut6_9_z_us r 0 5 h15)
    (cut3_0_6_9s r h6)
    (cut3_6_z_us r 6 0 h18)
    (cut3_5_6_us r 3 h9)
    (cut3_9_6_5s r h5)
    (cut5_0_z_9s r 3 h12)
    (cut5_6_z_us r 3 0 h17)
    (cut5_3_z_6s r 3 h8)
    (cut5_9_z_us r 3 5 h16)
    (cut9_0_z_up r 5 9 h21)
    (cut9_6_z_up r 5 0 h24)
    (cut9_3_z_up r 5 6 h22)
    (cut9_5_z_up r 5 3 h23)

theorem seed24187 (r : Model) : Yes (asgn r) (seeds 24187) :=
  moveClause r 24187 (sparseMask 0x2500c904af069b0745076f097109bf09c70aed0bc731073109310f3147314f3245324733b933bb359d) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7162 r) rfl
  let h6 := neg h (eq6921 r) rfl
  let h7 := neg h (eq6920 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6579 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 0 6 3 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h11)
    (cut0_3_10_6s r h7)
    (cut0_5_10_us r 3 h14)
    (cut0_10_z_5s r 10 h13)
    (cut6_0_z_10s r 0 h10)
    (cut6_3_z_us r 0 6 h20)
    (cut6_5_z_us r 0 3 h19)
    (cut6_10_z_us r 0 5 h15)
    (cut3_0_6_10s r h6)
    (cut3_6_z_us r 6 0 h18)
    (cut3_5_6_us r 3 h9)
    (cut3_10_6_5s r h5)
    (cut5_0_z_10s r 3 h12)
    (cut5_6_z_us r 3 0 h17)
    (cut5_3_z_6s r 3 h8)
    (cut5_10_z_us r 3 5 h16)
    (cut10_0_z_up r 5 10)
    (cut10_6_z_up r 5 0)
    (cut10_3_z_up r 5 6)
    (cut10_5_z_up r 5 3)

theorem seed24195 (r : Model) : Yes (asgn r) (seeds 24195) :=
  moveClause r 24195 (sparseMask 0x2500c904af04c507450781083d097909cd0b030bc73147314f31853187318d324933b933bb33e736a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7293 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := neg h (eq6921 r) rfl
  let h8 := neg h (eq6920 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6611 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 0 6 3 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h14)
    (cut0_3_10_6s r h8)
    (cut0_7_10_us r 3 h12)
    (cut0_10_z_7s r 10 h11)
    (cut6_0_z_10s r 0 h13)
    (cut6_3_z_us r 0 6 h20)
    (cut6_7_z_us r 0 3 h16)
    (cut6_10_z_7s r 0 h6)
    (cut3_0_6_10s r h7)
    (cut3_6_z_us r 6 0 h18)
    (cut3_7_6_us r 3 h9)
    (cut3_10_6_7s r h5)
    (cut7_0_z_10s r 3 h10)
    (cut7_6_z_us r 3 0 h17)
    (cut7_3_z_us r 3 6 h19)
    (cut7_10_z_us r 3 7 h15)
    (cut10_0_z_up r 7 10)
    (cut10_6_z_up r 7 0)
    (cut10_3_z_up r 7 6)
    (cut10_7_z_up r 7 3)

theorem seed24201 (r : Model) : Yes (asgn r) (seeds 24201) :=
  moveClause r 24201 (sparseMask 0x4701ab040704af04d90745079107bb084b08e308ef0b0b0bc731293131317131733179324b327933ad33af33eb33ed36ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6915 r) rfl
  let h9 := neg h (eq6914 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6737 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6629 r) rfl
  let h14 := neg h (eq6628 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq932 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 6 3 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_7_us r 0 h16)
    (cut0_3_7_6s r h9)
    (cut0_8_7_us r 3 h13)
    (cut0_7_z_8s r 7 h14)
    (cut6_0_z_7s r 0 h15)
    (cut6_3_z_us r 0 6 h23)
    (cut6_8_z_us r 0 3 h18)
    (cut6_7_z_8s r 0 h7)
    (cut3_0_6_7s r h8)
    (cut3_6_z_us r 6 0 h21)
    (cut3_8_6_us r 3 h11)
    (cut3_7_6_8s r h5)
    (cut8_0_z_us r 3 7 h24)
    (cut8_6_z_us r 3 0 h20)
    (cut8_3_z_us r 3 6 h22)
    (cut8_7_z_us r 3 8 h19)
    (cut7_0_8_us r 7 h12)
    (cut7_6_8_us r 0 h6)
    (cut7_3_8_us r 6 h10)
    (cut7_8_z_us r 8 3 h17)

theorem seed24203 (r : Model) : Yes (asgn r) (seeds 24203) :=
  moveClause r 24203 (sparseMask 0x1f00c901aa01c004af04d904ea07450791079e08e308f60909096e0b0b0bc7313d314531b731b9324b33b533b733f136af) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7299 r) rfl
  let h6 := neg h (eq6948 r) rfl
  let h7 := neg h (eq6919 r) rfl
  let h8 := neg h (eq6918 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 0 6 3 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h13)
    (cut0_3_9_6s r h8)
    (cut0_8_9_us r 3 h11)
    (cut0_9_z_8s r 9 h10)
    (cut6_0_z_9s r 0 h12)
    (cut6_3_z_us r 0 6 h18)
    (cut6_8_z_us r 0 3 h14)
    (cut6_9_z_8s r 0 h6)
    (cut3_0_6_9s r h7)
    (cut3_6_z_us r 6 0 h16)
    (cut3_8_6_us r 3 h9)
    (cut3_9_6_8s r h5)
    (cut8_0_z_9p r 3 h19)
    (cut8_6_z_us r 3 0 h15)
    (cut8_3_z_us r 3 6 h17)
    (cut8_9_z_up r 3 8 h24)
    (cut9_0_z_up r 8 9 h20)
    (cut9_6_z_up r 8 0 h22)
    (cut9_3_z_up r 8 6 h21)
    (cut9_8_z_up r 8 3 h23)

theorem seed24205 (r : Model) : Yes (asgn r) (seeds 24205) :=
  moveClause r 24205 (sparseMask 0x2500c901a604af04d90745079108e3097d09d00b0b0bc73147314f31bf31c1324b33b933bb33f536b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7300 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6921 r) rfl
  let h8 := neg h (eq6920 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 6 3 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h13)
    (cut0_3_10_6s r h8)
    (cut0_8_10_us r 3 h11)
    (cut0_10_z_8s r 10 h10)
    (cut6_0_z_10s r 0 h12)
    (cut6_3_z_us r 0 6 h18)
    (cut6_8_z_us r 0 3 h14)
    (cut6_10_z_8s r 0 h6)
    (cut3_0_6_10s r h7)
    (cut3_6_z_us r 6 0 h16)
    (cut3_8_6_us r 3 h9)
    (cut3_10_6_8s r h5)
    (cut8_0_z_10p r 3 h19)
    (cut8_6_z_us r 3 0 h15)
    (cut8_3_z_us r 3 6 h17)
    (cut8_10_z_up r 3 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_6_z_up r 8 0)
    (cut10_3_z_up r 8 6)
    (cut10_8_z_up r 8 3)

theorem seed24213 (r : Model) : Yes (asgn r) (seeds 24213) :=
  moveClause r 24213 (sparseMask 0x2500c904af04ea0745079e096109810b110bc73147314f31f331f5324d33b933bb340336bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7307 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6921 r) rfl
  let h8 := neg h (eq6920 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 3 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h13)
    (cut0_3_10_6s r h8)
    (cut0_9_10_us r 3 h11)
    (cut0_10_z_9s r 10 h10)
    (cut6_0_z_10s r 0 h12)
    (cut6_3_z_us r 0 6 h16)
    (cut6_9_z_us r 0 3 h14)
    (cut6_10_z_9s r 0 h6)
    (cut3_0_6_10s r h7)
    (cut3_6_z_us r 6 0 h15)
    (cut3_9_6_us r 3 h9)
    (cut3_10_6_9s r h5)
    (cut9_0_z_10p r 3)
    (cut9_6_z_up r 3 0 h18)
    (cut9_3_z_up r 3 6 h17)
    (cut9_10_z_up r 3 9)
    (cut10_0_z_up r 9 10)
    (cut10_6_z_up r 9 0)
    (cut10_3_z_up r 9 6)
    (cut10_9_z_up r 9 3)

theorem seed24221 (r : Model) : Yes (asgn r) (seeds 24221) :=
  moveClause r 24221 (sparseMask 0x5b040704af0745090f09c70b150bc7313d314531f331f5324f33b533b7341136cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6919 r) rfl
  let h8 := neg h (eq6918 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  fiveTest r.q 0 6 3 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_9_us r 0 h13)
    (cut0_3_9_6s r h8)
    (cut0_10_9_us r 3 h10)
    (cut0_9_z_10s r 9 h11)
    (cut6_0_z_9s r 0 h12)
    (cut6_3_z_us r 0 6 h16)
    (cut6_10_z_us r 0 3 h14)
    (cut6_9_z_10s r 0 h6)
    (cut3_0_6_9s r h7)
    (cut3_6_z_us r 6 0 h15)
    (cut3_10_6_us r 3 h9)
    (cut3_9_6_10s r h5)
    (cut10_0_z_up r 3 9)
    (cut10_6_z_up r 3 0)
    (cut10_3_z_up r 3 6)
    (cut10_9_z_up r 3 10)
    (cut9_0_10_up r 9)
    (cut9_6_10_up r 0)
    (cut9_3_10_up r 6)
    (cut9_10_z_up r 10 3)

theorem seed24222 (r : Model) : Yes (asgn r) (seeds 24222) :=
  moveClause r 24222 (sparseMask 0x19010301ab029902c305b105db0719075b0791087d088f08e30a410b250bc7309330993119311d3133313b32bf33c133c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq6925 r) rfl
  let h6 := neg h (eq6924 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6601 r) rfl
  let h9 := neg h (eq6597 r) rfl
  let h10 := neg h (eq6586 r) rfl
  let h11 := neg h (eq6584 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 0 6 4 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_8_us r 0 h9)
    (cut0_4_8_6s r h6)
    (cut0_1_8_us r 4 h13)
    (cut0_8_z_us r 8 1 h16)
    (cut6_0_z_8s r 0 h8)
    (cut6_4_z_us r 0 6 h21)
    (cut6_1_z_us r 0 4 h23)
    (cut6_8_z_us r 0 1 h14)
    (cut4_0_6_8s r h5)
    (cut4_6_z_us r 6 0 h18)
    (cut4_1_6_us r 4 h10)
    (cut4_8_6_us r 1 h7)
    (cut1_0_z_8s r 4 h12)
    (cut1_6_z_us r 4 0 h19)
    (cut1_4_z_6s r 4 h11)
    (cut1_8_z_us r 4 1 h15)
    (cut8_0_z_us r 1 8 h24)
    (cut8_6_z_us r 1 0 h17)
    (cut8_4_z_us r 1 6 h20)
    (cut8_1_z_us r 1 4 h22)

theorem seed24223 (r : Model) : Yes (asgn r) (seeds 24223) :=
  moveClause r 24223 (sparseMask 0x1f010301c0029902d405b105ec0719075b079e0913092109610a490b250bc7309f30a53119311d313d314532c133c533c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq6927 r) rfl
  let h6 := neg h (eq6926 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6606 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6586 r) rfl
  let h11 := neg h (eq6584 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 4 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h9)
    (cut0_4_9_6s r h6)
    (cut0_1_9_us r 4 h13)
    (cut0_9_z_us r 9 1 h16)
    (cut6_0_z_9s r 0 h8)
    (cut6_4_z_us r 0 6 h19)
    (cut6_1_z_us r 0 4 h20)
    (cut6_9_z_us r 0 1 h14)
    (cut4_0_6_9s r h5)
    (cut4_6_z_us r 6 0 h17)
    (cut4_1_6_us r 4 h10)
    (cut4_9_6_us r 1 h7)
    (cut1_0_z_9s r 4 h12)
    (cut1_6_z_us r 4 0 h18)
    (cut1_4_z_6s r 4 h11)
    (cut1_9_z_us r 4 1 h15)
    (cut9_0_z_up r 1 9 h21)
    (cut9_6_z_up r 1 0 h24)
    (cut9_4_z_up r 1 6 h23)
    (cut9_1_z_up r 1 4 h22)

theorem seed24224 (r : Model) : Yes (asgn r) (seeds 24224) :=
  moveClause r 24224 (sparseMask 0x250103029905b10719075b0985099109c70a4d0b250bc730ab30b13119311d3147314f32c333c933cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq6929 r) rfl
  let h6 := neg h (eq6928 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6611 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6586 r) rfl
  let h11 := neg h (eq6584 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 0 6 4 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h9)
    (cut0_4_10_6s r h6)
    (cut0_1_10_us r 4 h13)
    (cut0_10_z_us r 10 1 h16)
    (cut6_0_z_10s r 0 h8)
    (cut6_4_z_us r 0 6 h19)
    (cut6_1_z_us r 0 4 h20)
    (cut6_10_z_us r 0 1 h14)
    (cut4_0_6_10s r h5)
    (cut4_6_z_us r 6 0 h17)
    (cut4_1_6_us r 4 h10)
    (cut4_10_6_us r 1 h7)
    (cut1_0_z_10s r 4 h12)
    (cut1_6_z_us r 4 0 h18)
    (cut1_4_z_6s r 4 h11)
    (cut1_10_z_us r 4 1 h15)
    (cut10_0_z_up r 1 10)
    (cut10_6_z_up r 1 0)
    (cut10_4_z_up r 1 6)
    (cut10_1_z_up r 1 4)

theorem seed24225 (r : Model) : Yes (asgn r) (seeds 24225) :=
  moveClause r 24225 (sparseMask 0x6900a3016d0201022302990315033103a7050f05b107030719072f075b0a4f0a5f0b330bc730bb30bd3119311b311d311f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1329 r) rfl
  let h5 := neg h (eq6587 r) rfl
  let h6 := neg h (eq6586 r) rfl
  let h7 := neg h (eq6585 r) rfl
  let h8 := neg h (eq6584 r) rfl
  let h9 := neg h (eq6538 r) rfl
  let h10 := neg h (eq6537 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq921 r) rfl
  let h13 := neg h (eq910 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := neg h (eq410 r) rfl
  let h18 := neg h (eq396 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq83 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 6 4 2 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h14)
    (cut0_4_z_6s r 1 h10)
    (cut0_2_z_us r 1 4 h18)
    (cut0_1_z_us r 1 2 h21)
    (cut6_0_z_us r 0 1 h22)
    (cut6_4_z_us r 0 6 h15)
    (cut6_2_z_us r 0 4 h16)
    (cut6_1_z_us r 0 2 h19)
    (cut4_0_6_us r 1 h9)
    (cut4_6_z_us r 6 0 h11)
    (cut4_2_6_us r 4 h5)
    (cut4_1_6_us r 2 h6)
    (cut2_0_z_us r 4 1 h23)
    (cut2_6_z_us r 4 0 h12)
    (cut2_4_z_6s r 4 h7)
    (cut2_1_z_us r 4 2 h20)
    (cut1_0_z_us r 2 1 h24)
    (cut1_6_z_us r 2 0 h13)
    (cut1_4_z_6s r 2 h8)
    (cut1_2_z_us r 2 4 h17)

theorem seed24226 (r : Model) : Yes (asgn r) (seeds 24226) :=
  moveClause r 24226 (sparseMask 0x6900dd016d0201024502990423043f04af050f05b1070307190745075b0a4f0ac30b410bc730bb30bd3119311d32413243) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6733 r) rfl
  let h6 := neg h (eq6732 r) rfl
  let h7 := neg h (eq6586 r) rfl
  let h8 := neg h (eq6584 r) rfl
  let h9 := neg h (eq6538 r) rfl
  let h10 := neg h (eq6537 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq932 r) rfl
  let h13 := neg h (eq910 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := neg h (eq545 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 6 4 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h14)
    (cut0_4_z_6s r 1 h10)
    (cut0_3_z_us r 1 4 h18)
    (cut0_1_z_us r 1 3 h21)
    (cut6_0_z_us r 0 1 h22)
    (cut6_4_z_us r 0 6 h15)
    (cut6_3_z_us r 0 4 h16)
    (cut6_1_z_us r 0 3 h19)
    (cut4_0_6_us r 1 h9)
    (cut4_6_z_us r 6 0 h11)
    (cut4_3_6_us r 4 h5)
    (cut4_1_6_us r 3 h7)
    (cut3_0_z_us r 4 1 h23)
    (cut3_6_z_us r 4 0 h12)
    (cut3_4_z_6s r 4 h6)
    (cut3_1_z_us r 4 3 h20)
    (cut1_0_z_us r 3 1 h24)
    (cut1_6_z_us r 3 0 h13)
    (cut1_4_z_6s r 3 h8)
    (cut1_3_z_us r 3 4 h17)

theorem seed24227 (r : Model) : Yes (asgn r) (seeds 24227) :=
  moveClause r 24227 (sparseMask 0xa300dd016d0315035303a70423045b04af050f05b10703072f0745075b09d10ad10b410bc730bb30bd311b311f32413243) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6733 r) rfl
  let h6 := neg h (eq6732 r) rfl
  let h7 := neg h (eq6587 r) rfl
  let h8 := neg h (eq6585 r) rfl
  let h9 := neg h (eq6538 r) rfl
  let h10 := neg h (eq6537 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq932 r) rfl
  let h13 := neg h (eq921 r) rfl
  let h14 := neg h (eq899 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := neg h (eq559 r) rfl
  let h18 := neg h (eq531 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := neg h (eq396 r) rfl
  let h22 := neg h (eq184 r) rfl
  let h23 := neg h (eq112 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 6 4 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h14)
    (cut0_4_z_6s r 2 h10)
    (cut0_3_z_us r 2 4 h18)
    (cut0_2_z_us r 2 3 h21)
    (cut6_0_z_us r 0 2 h22)
    (cut6_4_z_us r 0 6 h15)
    (cut6_3_z_us r 0 4 h16)
    (cut6_2_z_us r 0 3 h19)
    (cut4_0_6_us r 2 h9)
    (cut4_6_z_us r 6 0 h11)
    (cut4_3_6_us r 4 h5)
    (cut4_2_6_us r 3 h7)
    (cut3_0_z_us r 4 2 h23)
    (cut3_6_z_us r 4 0 h12)
    (cut3_4_z_6s r 4 h6)
    (cut3_2_z_us r 4 3 h20)
    (cut2_0_z_us r 3 2 h24)
    (cut2_6_z_us r 3 0 h13)
    (cut2_4_z_6s r 3 h8)
    (cut2_3_z_us r 3 4 h17)

theorem seed24228 (r : Model) : Yes (asgn r) (seeds 24228) :=
  moveClause r 24228 (sparseMask 0x330145016d049704af050f05b10625066d069b0745075b076f0aed0b410bc73073307930e13241324332b932bb332b332d) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq6850 r) rfl
  let h6 := neg h (eq6849 r) rfl
  let h7 := neg h (eq6793 r) rfl
  let h8 := neg h (eq6792 r) rfl
  let h9 := neg h (eq6733 r) rfl
  let h10 := neg h (eq6732 r) rfl
  let h11 := neg h (eq6556 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 6 4 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_5_us r 0 h11)
    (cut0_4_5_6s r h6)
    (cut0_3_5_us r 4 h13)
    (cut0_5_z_us r 5 3 h19)
    (cut6_0_z_us r 0 5 h23)
    (cut6_4_z_us r 0 6 h20)
    (cut6_3_z_us r 0 4 h21)
    (cut6_5_z_us r 0 3 h17)
    (cut4_0_6_5s r h5)
    (cut4_6_z_us r 6 0 h15)
    (cut4_3_6_us r 4 h9)
    (cut4_5_6_us r 3 h8)
    (cut3_0_z_5s r 4 h12)
    (cut3_6_z_us r 4 0 h16)
    (cut3_4_z_6s r 4 h10)
    (cut3_5_z_us r 4 3 h18)
    (cut5_0_z_us r 3 5 h24)
    (cut5_6_z_us r 3 0 h14)
    (cut5_4_z_6s r 3 h7)
    (cut5_3_z_us r 3 4 h22)

theorem seed24229 (r : Model) : Yes (asgn r) (seeds 24229) :=
  moveClause r 24229 (sparseMask 0x47018f04af04c5050f05b105c70745075b078107cb0807083d0b030b410bc7308b3091312931313241324332bd33bd33bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6923 r) rfl
  let h6 := neg h (eq6922 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 6 4 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_7_us r 0 h11)
    (cut0_4_7_6s r h6)
    (cut0_3_7_us r 4 h13)
    (cut0_7_z_us r 7 3 h16)
    (cut6_0_z_7s r 0 h10)
    (cut6_4_z_us r 0 6 h21)
    (cut6_3_z_us r 0 4 h23)
    (cut6_7_z_us r 0 3 h14)
    (cut4_0_6_7s r h5)
    (cut4_6_z_us r 6 0 h18)
    (cut4_3_6_us r 4 h8)
    (cut4_7_6_us r 3 h7)
    (cut3_0_z_7s r 4 h12)
    (cut3_6_z_us r 4 0 h19)
    (cut3_4_z_6s r 4 h9)
    (cut3_7_z_us r 4 3 h15)
    (cut7_0_z_us r 3 7 h24)
    (cut7_6_z_us r 3 0 h17)
    (cut7_4_z_us r 3 6 h20)
    (cut7_3_z_us r 3 4 h22)

theorem seed24230 (r : Model) : Yes (asgn r) (seeds 24230) :=
  moveClause r 24230 (sparseMask 0x145016d01df02810299050f05b10625063d069b0703075b076f0a4f0b4d0bc7306f307530bb30bd30e332b932bb34e734e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq241 r) rfl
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
  fiveTest r.q 0 6 4 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h16)
    (cut0_4_z_6s r 1 h11)
    (cut0_5_z_us r 1 4 h19)
    (cut0_1_z_5s r 1 h13)
    (cut6_0_z_us r 0 1 h23)
    (cut6_4_z_us r 0 6 h20)
    (cut6_5_z_us r 0 4 h17)
    (cut6_1_z_us r 0 5 h21)
    (cut4_0_6_us r 1 h10)
    (cut4_6_z_us r 6 0 h15)
    (cut4_5_6_us r 4 h8)
    (cut4_1_6_5s r h5)
    (cut5_0_z_us r 4 1 h24)
    (cut5_6_z_us r 4 0 h14)
    (cut5_4_z_6s r 4 h7)
    (cut5_1_z_us r 4 5 h22)
    (cut1_0_5_us r 1 h12)
    (cut1_6_5_us r 0 h9)
    (cut1_4_5_6s r h6)
    (cut1_5_z_us r 5 4 h18)

theorem seed24231 (r : Model) : Yes (asgn r) (seeds 24231) :=
  moveClause r 24231 (sparseMask 0x145016d02f3038f03a7050f05b106250655069b0703075b076f09d10b4d0bc73071307730bb30bd30e532b932bb35473549) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq379 r) rfl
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
  fiveTest r.q 0 6 4 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h16)
    (cut0_4_z_6s r 2 h11)
    (cut0_5_z_us r 2 4 h19)
    (cut0_2_z_5s r 2 h13)
    (cut6_0_z_us r 0 2 h23)
    (cut6_4_z_us r 0 6 h20)
    (cut6_5_z_us r 0 4 h17)
    (cut6_2_z_us r 0 5 h21)
    (cut4_0_6_us r 2 h10)
    (cut4_6_z_us r 6 0 h15)
    (cut4_5_6_us r 4 h8)
    (cut4_2_6_5s r h5)
    (cut5_0_z_us r 4 2 h24)
    (cut5_6_z_us r 4 0 h14)
    (cut5_4_z_6s r 4 h7)
    (cut5_2_z_us r 4 5 h22)
    (cut2_0_5_us r 2 h12)
    (cut2_6_5_us r 0 h9)
    (cut2_4_5_6s r h6)
    (cut2_5_z_us r 5 4 h18)

theorem seed24232 (r : Model) : Yes (asgn r) (seeds 24232) :=
  moveClause r 24232 (sparseMask 0x47018f050f05b105c7069b06af075b076f078107b1082d083d0b4d0bc730e930eb30f13129313132b932bb33bd33bf35cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7187 r) rfl
  let h6 := neg h (eq6923 r) rfl
  let h7 := neg h (eq6922 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 6 4 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_7_us r 0 h11)
    (cut0_4_7_6s r h7)
    (cut0_5_7_us r 4 h14)
    (cut0_7_z_5s r 7 h13)
    (cut6_0_z_7s r 0 h10)
    (cut6_4_z_us r 0 6 h23)
    (cut6_5_z_us r 0 4 h21)
    (cut6_7_z_us r 0 5 h15)
    (cut4_0_6_7s r h6)
    (cut4_6_z_us r 6 0 h19)
    (cut4_5_6_us r 4 h9)
    (cut4_7_6_5s r h5)
    (cut5_0_z_7s r 4 h12)
    (cut5_6_z_us r 4 0 h18)
    (cut5_4_z_6s r 4 h8)
    (cut5_7_z_us r 4 5 h16)
    (cut7_0_z_us r 5 7 h24)
    (cut7_6_z_us r 5 0 h17)
    (cut7_4_z_us r 5 6 h22)
    (cut7_5_z_us r 5 4 h20)

theorem seed24233 (r : Model) : Yes (asgn r) (seeds 24233) :=
  moveClause r 24233 (sparseMask 0x5101ab050f05b105db069b06c1075b076f0791086508d508e30b4d0bc730f330f530fb3133313b32b932bb33c133c335d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7188 r) rfl
  let h6 := neg h (eq6925 r) rfl
  let h7 := neg h (eq6924 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 6 4 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_8_us r 0 h11)
    (cut0_4_8_6s r h7)
    (cut0_5_8_us r 4 h14)
    (cut0_8_z_5s r 8 h13)
    (cut6_0_z_8s r 0 h10)
    (cut6_4_z_us r 0 6 h23)
    (cut6_5_z_us r 0 4 h21)
    (cut6_8_z_us r 0 5 h15)
    (cut4_0_6_8s r h6)
    (cut4_6_z_us r 6 0 h19)
    (cut4_5_6_us r 4 h9)
    (cut4_8_6_5s r h5)
    (cut5_0_z_8s r 4 h12)
    (cut5_6_z_us r 4 0 h18)
    (cut5_4_z_6s r 4 h8)
    (cut5_8_z_us r 4 5 h16)
    (cut8_0_z_us r 5 8 h24)
    (cut8_6_z_us r 5 0 h17)
    (cut8_4_z_us r 5 6 h22)
    (cut8_5_z_us r 5 4 h20)

theorem seed24234 (r : Model) : Yes (asgn r) (seeds 24234) :=
  moveClause r 24234 (sparseMask 0x16d018f01eb02af050f05b105c70703075b078107cb07df083d0a4f0b630bc73087308d30bb30bd3169316d32bd35ff3601) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7212 r) rfl
  let h6 := neg h (eq7211 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6624 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6514 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 4 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h19)
    (cut0_4_z_6s r 1 h11)
    (cut0_7_z_us r 1 4 h16)
    (cut0_1_z_7s r 1 h13)
    (cut6_0_z_us r 0 1 h24)
    (cut6_4_z_us r 0 6 h21)
    (cut6_7_z_us r 0 4 h14)
    (cut6_1_z_7s r 0 h8)
    (cut4_0_6_us r 1 h10)
    (cut4_6_z_us r 6 0 h18)
    (cut4_7_6_us r 4 h7)
    (cut4_1_6_7s r h5)
    (cut7_0_z_us r 4 1 h23)
    (cut7_6_z_us r 4 0 h17)
    (cut7_4_z_us r 4 6 h20)
    (cut7_1_z_us r 4 7 h22)
    (cut1_0_7_us r 1 h12)
    (cut1_6_7_us r 0 h9)
    (cut1_4_7_6s r h6)
    (cut1_7_z_us r 7 4 h15)

theorem seed24235 (r : Model) : Yes (asgn r) (seeds 24235) :=
  moveClause r 24235 (sparseMask 0x16d018f02ff03bd050f05b105c70703075b078107cb07f3083d09d10b630bc73089308f30bb30bd316b316f32bd36533655) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7254 r) rfl
  let h6 := neg h (eq7253 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 4 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h19)
    (cut0_4_z_6s r 2 h11)
    (cut0_7_z_us r 2 4 h16)
    (cut0_2_z_7s r 2 h13)
    (cut6_0_z_us r 0 2 h24)
    (cut6_4_z_us r 0 6 h21)
    (cut6_7_z_us r 0 4 h14)
    (cut6_2_z_7s r 0 h8)
    (cut4_0_6_us r 2 h10)
    (cut4_6_z_us r 6 0 h18)
    (cut4_7_6_us r 4 h7)
    (cut4_2_6_7s r h5)
    (cut7_0_z_us r 4 2 h23)
    (cut7_6_z_us r 4 0 h17)
    (cut7_4_z_us r 4 6 h20)
    (cut7_2_z_us r 4 7 h22)
    (cut2_0_7_us r 2 h12)
    (cut2_6_7_us r 0 h9)
    (cut2_4_7_6s r h6)
    (cut2_7_z_us r 7 4 h15)

theorem seed24238 (r : Model) : Yes (asgn r) (seeds 24238) :=
  moveClause r 24238 (sparseMask 0x33016d018f050f05b105c7060f06af075b0781082d083d0b630bc730e130e930eb30f132bd332b332d3351335336cf36d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7316 r) rfl
  let h6 := neg h (eq7315 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6850 r) rfl
  let h10 := neg h (eq6849 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6560 r) rfl
  let h15 := neg h (eq6556 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 4 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_5_us r 0 h15)
    (cut0_4_5_6s r h10)
    (cut0_7_5_us r 4 h13)
    (cut0_5_z_7s r 5 h14)
    (cut6_0_z_us r 0 5 h24)
    (cut6_4_z_us r 0 6 h22)
    (cut6_7_z_us r 0 4 h16)
    (cut6_5_z_7s r 0 h7)
    (cut4_0_6_5s r h9)
    (cut4_6_z_us r 6 0 h19)
    (cut4_7_6_us r 4 h11)
    (cut4_5_6_7s r h6)
    (cut7_0_z_us r 4 5 h23)
    (cut7_6_z_us r 4 0 h18)
    (cut7_4_z_us r 4 6 h21)
    (cut7_5_z_us r 4 7 h20)
    (cut5_0_7_us r 5 h12)
    (cut5_6_7_us r 0 h8)
    (cut5_4_7_6s r h5)
    (cut5_7_z_us r 7 4 h17)

theorem seed24240 (r : Model) : Yes (asgn r) (seeds 24240) :=
  moveClause r 24240 (sparseMask 0x5101ab050f05b105c705db075b07810791083d084b086d08ef0b630bc73133313b31713173317932bd33c133c333df36d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7317 r) rfl
  let h6 := neg h (eq6939 r) rfl
  let h7 := neg h (eq6925 r) rfl
  let h8 := neg h (eq6924 r) rfl
  let h9 := neg h (eq6794 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq943 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 6 4 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_8_us r 0 h14)
    (cut0_4_8_6s r h8)
    (cut0_7_8_us r 4 h12)
    (cut0_8_z_7s r 8 h11)
    (cut6_0_z_8s r 0 h13)
    (cut6_4_z_us r 0 6 h23)
    (cut6_7_z_us r 0 4 h17)
    (cut6_8_z_7s r 0 h6)
    (cut4_0_6_8s r h7)
    (cut4_6_z_us r 6 0 h20)
    (cut4_7_6_us r 4 h9)
    (cut4_8_6_7s r h5)
    (cut7_0_z_8s r 4 h10)
    (cut7_6_z_us r 4 0 h19)
    (cut7_4_z_us r 4 6 h22)
    (cut7_8_z_us r 4 7 h15)
    (cut8_0_z_us r 7 8 h24)
    (cut8_6_z_us r 7 0 h18)
    (cut8_4_z_us r 7 6 h21)
    (cut8_7_z_us r 7 4 h16)

theorem seed24242 (r : Model) : Yes (asgn r) (seeds 24242) :=
  moveClause r 24242 (sparseMask 0x5b01c0050f05b105c705ec075b0781079e083d0856090509690b630bc7313d3145317b317d318332bd33c533c733e336d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7318 r) rfl
  let h6 := neg h (eq6941 r) rfl
  let h7 := neg h (eq6927 r) rfl
  let h8 := neg h (eq6926 r) rfl
  let h9 := neg h (eq6794 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6634 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq6606 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 6 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h14)
    (cut0_4_9_6s r h8)
    (cut0_7_9_us r 4 h12)
    (cut0_9_z_7s r 9 h11)
    (cut6_0_z_9s r 0 h13)
    (cut6_4_z_us r 0 6 h20)
    (cut6_7_z_us r 0 4 h16)
    (cut6_9_z_7s r 0 h6)
    (cut4_0_6_9s r h7)
    (cut4_6_z_us r 6 0 h18)
    (cut4_7_6_us r 4 h9)
    (cut4_9_6_7s r h5)
    (cut7_0_z_9s r 4 h10)
    (cut7_6_z_us r 4 0 h17)
    (cut7_4_z_us r 4 6 h19)
    (cut7_9_z_us r 4 7 h15)
    (cut9_0_z_up r 7 9 h21)
    (cut9_6_z_up r 7 0 h23)
    (cut9_4_z_up r 7 6 h22)
    (cut9_7_z_up r 7 4 h24)

theorem seed24244 (r : Model) : Yes (asgn r) (seeds 24244) :=
  moveClause r 24244 (sparseMask 0x65050f05b105c7075b0781083d097909cd0b630bc73147314f31853187318d32bd33c933cb33e736d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7319 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := neg h (eq6929 r) rfl
  let h8 := neg h (eq6928 r) rfl
  let h9 := neg h (eq6794 r) rfl
  let h10 := neg h (eq6642 r) rfl
  let h11 := neg h (eq6639 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6611 r) rfl
  let h14 := neg h (eq6607 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTest r.q 0 6 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h14)
    (cut0_4_10_6s r h8)
    (cut0_7_10_us r 4 h12)
    (cut0_10_z_7s r 10 h11)
    (cut6_0_z_10s r 0 h13)
    (cut6_4_z_us r 0 6 h20)
    (cut6_7_z_us r 0 4 h16)
    (cut6_10_z_7s r 0 h6)
    (cut4_0_6_10s r h7)
    (cut4_6_z_us r 6 0 h18)
    (cut4_7_6_us r 4 h9)
    (cut4_10_6_7s r h5)
    (cut7_0_z_10s r 4 h10)
    (cut7_6_z_us r 4 0 h17)
    (cut7_4_z_us r 4 6 h19)
    (cut7_10_z_us r 4 7 h15)
    (cut10_0_z_up r 7 10)
    (cut10_6_z_up r 7 0)
    (cut10_4_z_up r 7 6)
    (cut10_7_z_up r 7 4)

theorem seed24245 (r : Model) : Yes (asgn r) (seeds 24245) :=
  moveClause r 24245 (sparseMask 0x16d01ab030503d1050f05b105db0703075b0791087d08a108e309d10b6b0bc73095309b30bb30bd31a931ad32bf36653667) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7263 r) rfl
  let h6 := neg h (eq7262 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6658 r) rfl
  let h9 := neg h (eq6656 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 4 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h19)
    (cut0_4_z_6s r 2 h11)
    (cut0_8_z_us r 2 4 h16)
    (cut0_2_z_8s r 2 h13)
    (cut6_0_z_us r 0 2 h24)
    (cut6_4_z_us r 0 6 h21)
    (cut6_8_z_us r 0 4 h14)
    (cut6_2_z_8s r 0 h8)
    (cut4_0_6_us r 2 h10)
    (cut4_6_z_us r 6 0 h18)
    (cut4_8_6_us r 4 h7)
    (cut4_2_6_8s r h5)
    (cut8_0_z_us r 4 2 h23)
    (cut8_6_z_us r 4 0 h17)
    (cut8_4_z_us r 4 6 h20)
    (cut8_2_z_us r 4 8 h22)
    (cut2_0_8_us r 2 h12)
    (cut2_6_8_us r 0 h9)
    (cut2_4_8_6s r h6)
    (cut2_8_z_us r 8 4 h15)

theorem seed24246 (r : Model) : Yes (asgn r) (seeds 24246) :=
  moveClause r 24246 (sparseMask 0x16d01ab041304d9050f05b105db0703075b0791087d08b308e309e90b6b0bc73097309d30bb30bd3273327532bf36a536a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq523 r) rfl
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
  fiveTest r.q 0 6 4 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h19)
    (cut0_4_z_6s r 3 h11)
    (cut0_8_z_us r 3 4 h16)
    (cut0_3_z_8s r 3 h13)
    (cut6_0_z_us r 0 3 h24)
    (cut6_4_z_us r 0 6 h21)
    (cut6_8_z_us r 0 4 h14)
    (cut6_3_z_8s r 0 h8)
    (cut4_0_6_us r 3 h10)
    (cut4_6_z_us r 6 0 h18)
    (cut4_8_6_us r 4 h7)
    (cut4_3_6_8s r h5)
    (cut8_0_z_us r 4 3 h23)
    (cut8_6_z_us r 4 0 h17)
    (cut8_4_z_us r 4 6 h20)
    (cut8_3_z_us r 4 8 h22)
    (cut3_0_8_us r 3 h12)
    (cut3_6_8_us r 0 h9)
    (cut3_4_8_6s r h6)
    (cut3_8_z_us r 8 4 h15)

theorem seed24249 (r : Model) : Yes (asgn r) (seeds 24249) :=
  moveClause r 24249 (sparseMask 0x33016d01ab050f05b105db061506c1075b079108d508e30b6b0bc730e130f330f530fb32bf332b332d3363336536d936db) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7321 r) rfl
  let h6 := neg h (eq7320 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6850 r) rfl
  let h10 := neg h (eq6849 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq6556 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq730 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 4 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_5_us r 0 h15)
    (cut0_4_5_6s r h10)
    (cut0_8_5_us r 4 h13)
    (cut0_5_z_8s r 5 h14)
    (cut6_0_z_us r 0 5 h24)
    (cut6_4_z_us r 0 6 h22)
    (cut6_8_z_us r 0 4 h16)
    (cut6_5_z_8s r 0 h7)
    (cut4_0_6_5s r h9)
    (cut4_6_z_us r 6 0 h19)
    (cut4_8_6_us r 4 h11)
    (cut4_5_6_8s r h6)
    (cut8_0_z_us r 4 5 h23)
    (cut8_6_z_us r 4 0 h18)
    (cut8_4_z_us r 4 6 h21)
    (cut8_5_z_us r 4 8 h20)
    (cut5_0_8_us r 5 h12)
    (cut5_6_8_us r 0 h8)
    (cut5_4_8_6s r h5)
    (cut5_8_z_us r 8 4 h17)

theorem seed24251 (r : Model) : Yes (asgn r) (seeds 24251) :=
  moveClause r 24251 (sparseMask 0x4701ab050f05b105db075b079107bb084b08e308ef0b6b0bc73129313131713173317932bf32dd33bd33bf33eb33ed36dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7322 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6923 r) rfl
  let h9 := neg h (eq6922 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6629 r) rfl
  let h14 := neg h (eq6628 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq943 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 6 4 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_7_us r 0 h16)
    (cut0_4_7_6s r h9)
    (cut0_8_7_us r 4 h13)
    (cut0_7_z_8s r 7 h14)
    (cut6_0_z_7s r 0 h15)
    (cut6_4_z_us r 0 6 h23)
    (cut6_8_z_us r 0 4 h18)
    (cut6_7_z_8s r 0 h7)
    (cut4_0_6_7s r h8)
    (cut4_6_z_us r 6 0 h21)
    (cut4_8_6_us r 4 h11)
    (cut4_7_6_8s r h5)
    (cut8_0_z_us r 4 7 h24)
    (cut8_6_z_us r 4 0 h20)
    (cut8_4_z_us r 4 6 h22)
    (cut8_7_z_us r 4 8 h19)
    (cut7_0_8_us r 7 h12)
    (cut7_6_8_us r 0 h6)
    (cut7_4_8_us r 6 h10)
    (cut7_8_z_us r 8 4 h17)

theorem seed24253 (r : Model) : Yes (asgn r) (seeds 24253) :=
  moveClause r 24253 (sparseMask 0x5b01aa01c0050f05b105db05ec075b0791079e08e308f60909096e0b6b0bc7313d314531b731b932bf33c533c733f136df) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7323 r) rfl
  let h6 := neg h (eq6948 r) rfl
  let h7 := neg h (eq6927 r) rfl
  let h8 := neg h (eq6926 r) rfl
  let h9 := neg h (eq6795 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 4 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h13)
    (cut0_4_9_6s r h8)
    (cut0_8_9_us r 4 h11)
    (cut0_9_z_8s r 9 h10)
    (cut6_0_z_9s r 0 h12)
    (cut6_4_z_us r 0 6 h18)
    (cut6_8_z_us r 0 4 h14)
    (cut6_9_z_8s r 0 h6)
    (cut4_0_6_9s r h7)
    (cut4_6_z_us r 6 0 h16)
    (cut4_8_6_us r 4 h9)
    (cut4_9_6_8s r h5)
    (cut8_0_z_9p r 4 h19)
    (cut8_6_z_us r 4 0 h15)
    (cut8_4_z_us r 4 6 h17)
    (cut8_9_z_up r 4 8 h24)
    (cut9_0_z_up r 8 9 h20)
    (cut9_6_z_up r 8 0 h22)
    (cut9_4_z_up r 8 6 h21)
    (cut9_8_z_up r 8 4 h23)

theorem seed24255 (r : Model) : Yes (asgn r) (seeds 24255) :=
  moveClause r 24255 (sparseMask 0x25010301a605b105db075b079108e3097d09d00b6b0bc73147314f31bf31c132bf33c933cb33f536e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7324 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6929 r) rfl
  let h8 := neg h (eq6928 r) rfl
  let h9 := neg h (eq6795 r) rfl
  let h10 := neg h (eq6668 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 0 6 4 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h13)
    (cut0_4_10_6s r h8)
    (cut0_8_10_us r 4 h11)
    (cut0_10_z_8s r 10 h10)
    (cut6_0_z_10s r 0 h12)
    (cut6_4_z_us r 0 6 h18)
    (cut6_8_z_us r 0 4 h14)
    (cut6_10_z_8s r 0 h6)
    (cut4_0_6_10s r h7)
    (cut4_6_z_us r 6 0 h16)
    (cut4_8_6_us r 4 h9)
    (cut4_10_6_8s r h5)
    (cut8_0_z_10p r 4 h19)
    (cut8_6_z_us r 4 0 h15)
    (cut8_4_z_us r 4 6 h17)
    (cut8_10_z_up r 4 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_6_z_up r 8 0)
    (cut10_4_z_up r 8 6)
    (cut10_8_z_up r 8 4)

theorem seed24256 (r : Model) : Yes (asgn r) (seeds 24256) :=
  moveClause r 24256 (sparseMask 0x16d01c0030b03e2050f05b105ec0703075b079e0913092f096109d10b710bc730a130a730bb30bd31e131e532c136773679) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7272 r) rfl
  let h6 := neg h (eq7271 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6686 r) rfl
  let h9 := neg h (eq6684 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 4 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h18)
    (cut0_4_z_6s r 2 h11)
    (cut0_9_z_us r 2 4 h16)
    (cut0_2_z_9s r 2 h13)
    (cut6_0_z_us r 0 2 h20)
    (cut6_4_z_us r 0 6 h19)
    (cut6_9_z_us r 0 4 h14)
    (cut6_2_z_9s r 0 h8)
    (cut4_0_6_us r 2 h10)
    (cut4_6_z_us r 6 0 h17)
    (cut4_9_6_us r 4 h7)
    (cut4_2_6_9s r h5)
    (cut9_0_z_up r 4 2 h21)
    (cut9_6_z_up r 4 0 h24)
    (cut9_4_z_up r 4 6 h23)
    (cut9_2_z_up r 4 9 h22)
    (cut2_0_9_us r 2 h12)
    (cut2_6_9_us r 0 h9)
    (cut2_4_9_6s r h6)
    (cut2_9_z_us r 9 4 h15)

theorem seed24260 (r : Model) : Yes (asgn r) (seeds 24260) :=
  moveClause r 24260 (sparseMask 0x4701c0050f05b105ec075b079e07c10856096109690b710bc731293131317b317d318332c132ed33bd33bf33f933fb36e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7327 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6923 r) rfl
  let h9 := neg h (eq6922 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6634 r) rfl
  let h14 := neg h (eq6633 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 6 4 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_7_us r 0 h16)
    (cut0_4_7_6s r h9)
    (cut0_9_7_us r 4 h13)
    (cut0_7_z_9s r 7 h14)
    (cut6_0_z_7s r 0 h15)
    (cut6_4_z_us r 0 6 h20)
    (cut6_9_z_us r 0 4 h18)
    (cut6_7_z_9s r 0 h7)
    (cut4_0_6_7s r h8)
    (cut4_6_z_us r 6 0 h19)
    (cut4_9_6_us r 4 h11)
    (cut4_7_6_9s r h5)
    (cut9_0_z_up r 4 7 h21)
    (cut9_6_z_up r 4 0 h23)
    (cut9_4_z_up r 4 6 h22)
    (cut9_7_z_up r 4 9 h24)
    (cut7_0_9_us r 7 h12)
    (cut7_6_9_us r 0 h6)
    (cut7_4_9_us r 6 h10)
    (cut7_9_z_us r 9 4 h17)

theorem seed24263 (r : Model) : Yes (asgn r) (seeds 24263) :=
  moveClause r 24263 (sparseMask 0x25010305b105ec075b079e096109810b710bc73147314f31f331f532c133c933cb340336eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7329 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6929 r) rfl
  let h8 := neg h (eq6928 r) rfl
  let h9 := neg h (eq6796 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 4 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h13)
    (cut0_4_10_6s r h8)
    (cut0_9_10_us r 4 h11)
    (cut0_10_z_9s r 10 h10)
    (cut6_0_z_10s r 0 h12)
    (cut6_4_z_us r 0 6 h16)
    (cut6_9_z_us r 0 4 h14)
    (cut6_10_z_9s r 0 h6)
    (cut4_0_6_10s r h7)
    (cut4_6_z_us r 6 0 h15)
    (cut4_9_6_us r 4 h9)
    (cut4_10_6_9s r h5)
    (cut9_0_z_10p r 4)
    (cut9_6_z_up r 4 0 h18)
    (cut9_4_z_up r 4 6 h17)
    (cut9_10_z_up r 4 9)
    (cut10_0_z_up r 9 10)
    (cut10_6_z_up r 9 0)
    (cut10_4_z_up r 9 6)
    (cut10_9_z_up r 9 4)

theorem seed24264 (r : Model) : Yes (asgn r) (seeds 24264) :=
  moveClause r 24264 (sparseMask 0x16d0311050f05b10703075b0985099d09c709d10b750bc730ad30b330bb30bd3215321932c33689368b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7281 r) rfl
  let h6 := neg h (eq7280 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 4 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h18)
    (cut0_4_z_6s r 2 h11)
    (cut0_10_z_us r 2 4 h16)
    (cut0_2_z_10s r 2 h13)
    (cut6_0_z_us r 0 2 h20)
    (cut6_4_z_us r 0 6 h19)
    (cut6_10_z_us r 0 4 h14)
    (cut6_2_z_10s r 0 h8)
    (cut4_0_6_us r 2 h10)
    (cut4_6_z_us r 6 0 h17)
    (cut4_10_6_us r 4 h7)
    (cut4_2_6_10s r h5)
    (cut10_0_z_up r 4 2)
    (cut10_6_z_up r 4 0)
    (cut10_4_z_up r 4 6)
    (cut10_2_z_up r 4 10)
    (cut2_0_10_us r 2 h12)
    (cut2_6_10_us r 0 h9)
    (cut2_4_10_6s r h6)
    (cut2_10_z_us r 10 4 h15)

theorem seed24270 (r : Model) : Yes (asgn r) (seeds 24270) :=
  moveClause r 24270 (sparseMask 0x1f013101c001df029902d4069b06d0076f079e091309610a490bc730e3310131213125313d3145334933d533d734af34b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7044 r) rfl
  let h6 := neg h (eq7043 r) rfl
  let h7 := neg h (eq6935 r) rfl
  let h8 := neg h (eq6934 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1163 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 5 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h11)
    (cut0_5_9_6s r h8)
    (cut0_1_9_5s r h6)
    (cut0_9_z_us r 9 1 h17)
    (cut6_0_z_9s r 0 h10)
    (cut6_5_z_us r 0 6 h19)
    (cut6_1_z_us r 0 5 h20)
    (cut6_9_z_us r 0 1 h16)
    (cut5_0_6_9s r h7)
    (cut5_6_z_us r 6 0 h18)
    (cut5_1_6_us r 5 h12)
    (cut5_9_6_us r 1 h9)
    (cut1_0_5_9s r h5)
    (cut1_6_5_us r 0 h15)
    (cut1_5_z_6s r 5 h13)
    (cut1_9_5_us r 1 h14)
    (cut9_0_z_up r 1 9 h21)
    (cut9_6_z_up r 1 0 h24)
    (cut9_5_z_up r 1 6 h23)
    (cut9_1_z_up r 1 5 h22)

theorem seed24271 (r : Model) : Yes (asgn r) (seeds 24271) :=
  moveClause r 24271 (sparseMask 0x25013101df0299069b076f098509c70a4d0bc730e3310b312131253147314f334d33d933db34b334b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7046 r) rfl
  let h6 := neg h (eq7045 r) rfl
  let h7 := neg h (eq6937 r) rfl
  let h8 := neg h (eq6936 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1220 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 0 6 5 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h11)
    (cut0_5_10_6s r h8)
    (cut0_1_10_5s r h6)
    (cut0_10_z_us r 10 1 h17)
    (cut6_0_z_10s r 0 h10)
    (cut6_5_z_us r 0 6 h19)
    (cut6_1_z_us r 0 5 h20)
    (cut6_10_z_us r 0 1 h16)
    (cut5_0_6_10s r h7)
    (cut5_6_z_us r 6 0 h18)
    (cut5_1_6_us r 5 h12)
    (cut5_10_6_us r 1 h9)
    (cut1_0_5_10s r h5)
    (cut1_6_5_us r 0 h15)
    (cut1_5_z_6s r 5 h13)
    (cut1_10_5_us r 1 h14)
    (cut10_0_z_up r 1 10)
    (cut10_6_z_up r 1 0)
    (cut10_5_z_up r 1 6)
    (cut10_1_z_up r 1 5)

theorem seed24272 (r : Model) : Yes (asgn r) (seeds 24272) :=
  moveClause r 24272 (sparseMask 0x1f013101c002f303a703e2069b06d0076f079e091309610aaf0bc730e5310331233127313d3145330f3311334933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq6935 r) rfl
  let h6 := neg h (eq6934 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6836 r) rfl
  let h9 := neg h (eq6835 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1163 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 5 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h11)
    (cut0_5_9_6s r h6)
    (cut0_2_9_5s r h9)
    (cut0_9_z_us r 9 2 h17)
    (cut6_0_z_9s r 0 h10)
    (cut6_5_z_us r 0 6 h19)
    (cut6_2_z_us r 0 5 h20)
    (cut6_9_z_us r 0 2 h16)
    (cut5_0_6_9s r h5)
    (cut5_6_z_us r 6 0 h18)
    (cut5_2_6_us r 5 h12)
    (cut5_9_6_us r 2 h7)
    (cut2_0_5_9s r h8)
    (cut2_6_5_us r 0 h15)
    (cut2_5_z_6s r 5 h13)
    (cut2_9_5_us r 2 h14)
    (cut9_0_z_up r 2 9 h21)
    (cut9_6_z_up r 2 0 h24)
    (cut9_5_z_up r 2 6 h23)
    (cut9_2_z_up r 2 5 h22)

theorem seed24273 (r : Model) : Yes (asgn r) (seeds 24273) :=
  moveClause r 24273 (sparseMask 0x25013102f303a7069b076f098509c70ab30bc730e5310d312331273147314f33133315334d33d933db) (by decide +kernel) fun h =>
  let h0 := neg h (eq20 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq6937 r) rfl
  let h6 := neg h (eq6936 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6838 r) rfl
  let h9 := neg h (eq6837 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1220 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 0 6 5 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h11)
    (cut0_5_10_6s r h6)
    (cut0_2_10_5s r h9)
    (cut0_10_z_us r 10 2 h17)
    (cut6_0_z_10s r 0 h10)
    (cut6_5_z_us r 0 6 h19)
    (cut6_2_z_us r 0 5 h20)
    (cut6_10_z_us r 0 2 h16)
    (cut5_0_6_10s r h5)
    (cut5_6_z_us r 6 0 h18)
    (cut5_2_6_us r 5 h12)
    (cut5_10_6_us r 2 h7)
    (cut2_0_5_10s r h8)
    (cut2_6_5_us r 0 h15)
    (cut2_5_z_6s r 5 h13)
    (cut2_10_5_us r 2 h14)
    (cut10_0_z_up r 2 10)
    (cut10_6_z_up r 2 0)
    (cut10_5_z_up r 2 6)
    (cut10_2_z_up r 2 5)

theorem seed24274 (r : Model) : Yes (asgn r) (seeds 24274) :=
  moveClause r 24274 (sparseMask 0xa3016d031503a7040104af0609069b0703072f076f09d10ad10bc73073307930d130d530df30e731233127323332453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6725 r) rfl
  let h8 := neg h (eq6591 r) rfl
  let h9 := neg h (eq6589 r) rfl
  let h10 := neg h (eq6559 r) rfl
  let h11 := neg h (eq6555 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq6504 r) rfl
  let h15 := neg h (eq6501 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTest r.q 0 6 5 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h18)
    (cut0_5_z_6s r 2 h11)
    (cut0_3_z_5s r 2 h15)
    (cut0_2_z_us r 2 3 h22)
    (cut6_0_z_us r 0 2 h23)
    (cut6_5_z_us r 0 6 h19)
    (cut6_3_z_us r 0 5 h20)
    (cut6_2_z_us r 0 3 h21)
    (cut5_0_6_us r 2 h10)
    (cut5_6_z_us r 6 0 h16)
    (cut5_3_6_us r 5 h5)
    (cut5_2_6_us r 3 h8)
    (cut3_0_5_us r 2 h14)
    (cut3_6_5_us r 0 h7)
    (cut3_5_z_6s r 5 h6)
    (cut3_2_5_us r 3 h12)
    (cut2_0_z_us r 3 2 h24)
    (cut2_6_z_us r 3 0 h17)
    (cut2_5_z_6s r 3 h9)
    (cut2_3_z_5s r 3 h13)

theorem seed24275 (r : Model) : Yes (asgn r) (seeds 24275) :=
  moveClause r 24275 (sparseMask 0x47018f040104af04c50609069b06af076f078107cb083d0b030bc7312931313233323532453247331b331d334133cd33cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6931 r) rfl
  let h6 := neg h (eq6930 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6842 r) rfl
  let h9 := neg h (eq6841 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6726 r) rfl
  let h13 := neg h (eq6725 r) rfl
  let h14 := neg h (eq6596 r) rfl
  let h15 := neg h (eq6592 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq999 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 6 5 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_7_us r 0 h15)
    (cut0_5_7_6s r h6)
    (cut0_3_7_5s r h9)
    (cut0_7_z_us r 7 3 h17)
    (cut6_0_z_7s r 0 h14)
    (cut6_5_z_us r 0 6 h21)
    (cut6_3_z_us r 0 5 h23)
    (cut6_7_z_us r 0 3 h16)
    (cut5_0_6_7s r h5)
    (cut5_6_z_us r 6 0 h19)
    (cut5_3_6_us r 5 h10)
    (cut5_7_6_us r 3 h7)
    (cut3_0_5_7s r h8)
    (cut3_6_5_us r 0 h13)
    (cut3_5_z_6s r 5 h11)
    (cut3_7_5_us r 3 h12)
    (cut7_0_z_us r 3 7 h24)
    (cut7_6_z_us r 3 0 h18)
    (cut7_5_z_us r 3 6 h20)
    (cut7_3_z_us r 3 5 h22)

theorem seed24276 (r : Model) : Yes (asgn r) (seeds 24276) :=
  moveClause r 24276 (sparseMask 0x1f013101c0040104af04ea069b06d0076f079e091309610b110bc7313d3145323332393245324733233325334933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq17 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq6935 r) rfl
  let h6 := neg h (eq6934 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6846 r) rfl
  let h9 := neg h (eq6845 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := neg h (eq6725 r) rfl
  let h14 := neg h (eq6606 r) rfl
  let h15 := neg h (eq6602 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1163 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 0 6 5 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h15)
    (cut0_5_9_6s r h6)
    (cut0_3_9_5s r h9)
    (cut0_9_z_us r 9 3 h17)
    (cut6_0_z_9s r 0 h14)
    (cut6_5_z_us r 0 6 h19)
    (cut6_3_z_us r 0 5 h20)
    (cut6_9_z_us r 0 3 h16)
    (cut5_0_6_9s r h5)
    (cut5_6_z_us r 6 0 h18)
    (cut5_3_6_us r 5 h10)
    (cut5_9_6_us r 3 h7)
    (cut3_0_5_9s r h8)
    (cut3_6_5_us r 0 h13)
    (cut3_5_z_6s r 5 h11)
    (cut3_9_5_us r 3 h12)
    (cut9_0_z_up r 3 9 h21)
    (cut9_6_z_up r 3 0 h24)
    (cut9_5_z_up r 3 6 h23)
    (cut9_3_z_up r 3 5 h22)

theorem seed24277 (r : Model) : Yes (asgn r) (seeds 24277) :=
  moveClause r 24277 (sparseMask 0xdd016d042304af050905b10609069b07030745076f09e90b410bc730b730b930df30e7322f32313245324732af32b932bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6793 r) rfl
  let h6 := neg h (eq6792 r) rfl
  let h7 := neg h (eq6787 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6724 r) rfl
  let h11 := neg h (eq6723 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6536 r) rfl
  let h15 := neg h (eq6535 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq531 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 6 5 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h18)
    (cut0_5_z_6s r 3 h13)
    (cut0_4_z_5s r 3 h15)
    (cut0_3_z_us r 3 4 h22)
    (cut6_0_z_us r 0 3 h23)
    (cut6_5_z_us r 0 6 h19)
    (cut6_4_z_us r 0 5 h20)
    (cut6_3_z_us r 0 4 h21)
    (cut5_0_6_us r 3 h12)
    (cut5_6_z_us r 6 0 h16)
    (cut5_4_6_us r 5 h5)
    (cut5_3_6_us r 4 h8)
    (cut4_0_5_us r 3 h14)
    (cut4_6_5_us r 0 h7)
    (cut4_5_z_6s r 5 h6)
    (cut4_3_5_us r 4 h10)
    (cut3_0_z_us r 4 3 h24)
    (cut3_6_z_us r 4 0 h17)
    (cut3_5_z_6s r 4 h9)
    (cut3_4_z_5s r 4 h11)

theorem seed24278 (r : Model) : Yes (asgn r) (seeds 24278) :=
  moveClause r 24278 (sparseMask 0x16d018f01eb02af0609069b06af0703076f078107b1083d0a4f0bc73087308d30df30e730eb30ed3169316d334136033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq247 r) rfl
  let h5 := neg h (eq7214 r) rfl
  let h6 := neg h (eq7213 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6624 r) rfl
  let h10 := neg h (eq6562 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 5 7 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h19)
    (cut0_5_z_6s r 1 h13)
    (cut0_7_z_5s r 1 h11)
    (cut0_1_z_7s r 1 h15)
    (cut6_0_z_us r 0 1 h24)
    (cut6_5_z_us r 0 6 h21)
    (cut6_7_z_us r 0 5 h16)
    (cut6_1_z_7s r 0 h8)
    (cut5_0_6_us r 1 h12)
    (cut5_6_z_us r 6 0 h18)
    (cut5_7_6_us r 5 h7)
    (cut5_1_6_7s r h5)
    (cut7_0_z_us r 5 1 h23)
    (cut7_6_z_us r 5 0 h17)
    (cut7_5_z_us r 5 6 h20)
    (cut7_1_z_us r 5 7 h22)
    (cut1_0_7_us r 1 h14)
    (cut1_6_7_us r 0 h9)
    (cut1_5_7_6s r h6)
    (cut1_7_z_5s r 7 h10)

theorem seed24279 (r : Model) : Yes (asgn r) (seeds 24279) :=
  moveClause r 24279 (sparseMask 0x16d018f02ff03bd0609069b06af0703076f078107b1083d09d10bc73089308f30df30e730eb30ef316b316f334136573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6563 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 5 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h19)
    (cut0_5_z_6s r 2 h13)
    (cut0_7_z_5s r 2 h11)
    (cut0_2_z_7s r 2 h15)
    (cut6_0_z_us r 0 2 h24)
    (cut6_5_z_us r 0 6 h21)
    (cut6_7_z_us r 0 5 h16)
    (cut6_2_z_7s r 0 h8)
    (cut5_0_6_us r 2 h12)
    (cut5_6_z_us r 6 0 h18)
    (cut5_7_6_us r 5 h7)
    (cut5_2_6_7s r h5)
    (cut7_0_z_us r 5 2 h23)
    (cut7_6_z_us r 5 0 h17)
    (cut7_5_z_us r 5 6 h20)
    (cut7_2_z_us r 5 7 h22)
    (cut2_0_7_us r 2 h14)
    (cut2_6_7_us r 0 h9)
    (cut2_5_7_6s r h6)
    (cut2_7_z_5s r 7 h10)

theorem seed24280 (r : Model) : Yes (asgn r) (seeds 24280) :=
  moveClause r 24280 (sparseMask 0x16d018f040d04c50609069b06af0703076f078107b1083d09e90bc7308b309130df30e730eb3235325d325f3341369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 5 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h19)
    (cut0_5_z_6s r 3 h13)
    (cut0_7_z_5s r 3 h11)
    (cut0_3_z_7s r 3 h15)
    (cut6_0_z_us r 0 3 h24)
    (cut6_5_z_us r 0 6 h21)
    (cut6_7_z_us r 0 5 h16)
    (cut6_3_z_7s r 0 h8)
    (cut5_0_6_us r 3 h12)
    (cut5_6_z_us r 6 0 h18)
    (cut5_7_6_us r 5 h7)
    (cut5_3_6_7s r h5)
    (cut7_0_z_us r 5 3 h23)
    (cut7_6_z_us r 5 0 h17)
    (cut7_5_z_us r 5 6 h20)
    (cut7_3_z_us r 5 7 h22)
    (cut3_0_7_us r 3 h14)
    (cut3_6_7_us r 0 h9)
    (cut3_5_7_6s r h6)
    (cut3_7_z_5s r 7 h10)

theorem seed24281 (r : Model) : Yes (asgn r) (seeds 24281) :=
  moveClause r 24281 (sparseMask 0x16d018f051505c70609069b06af0703076f078107b1083d09fd0bc730bf30c130df30e730eb32b132c932cb334136cf36d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7316 r) rfl
  let h6 := neg h (eq7315 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6788 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 5 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h19)
    (cut0_5_z_6s r 4 h13)
    (cut0_7_z_5s r 4 h11)
    (cut0_4_z_7s r 4 h15)
    (cut6_0_z_us r 0 4 h24)
    (cut6_5_z_us r 0 6 h21)
    (cut6_7_z_us r 0 5 h16)
    (cut6_4_z_7s r 0 h8)
    (cut5_0_6_us r 4 h12)
    (cut5_6_z_us r 6 0 h18)
    (cut5_7_6_us r 5 h7)
    (cut5_4_6_7s r h5)
    (cut7_0_z_us r 5 4 h23)
    (cut7_6_z_us r 5 0 h17)
    (cut7_5_z_us r 5 6 h20)
    (cut7_4_z_us r 5 7 h22)
    (cut4_0_7_us r 4 h14)
    (cut4_6_7_us r 0 h9)
    (cut4_5_7_6s r h6)
    (cut4_7_z_5s r 7 h10)

theorem seed24283 (r : Model) : Yes (asgn r) (seeds 24283) :=
  moveClause r 24283 (sparseMask 0x5101ab0609069b06af06c1076f0781079107b1083d084b086d08ef0bc73133313b317331793341335533d133d333df36f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7335 r) rfl
  let h6 := neg h (eq6939 r) rfl
  let h7 := neg h (eq6933 r) rfl
  let h8 := neg h (eq6932 r) rfl
  let h9 := neg h (eq6870 r) rfl
  let h10 := neg h (eq6860 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq953 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq847 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 6 5 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_8_us r 0 h14)
    (cut0_5_8_6s r h8)
    (cut0_7_8_5s r h9)
    (cut0_8_z_7s r 8 h12)
    (cut6_0_z_8s r 0 h13)
    (cut6_5_z_us r 0 6 h23)
    (cut6_7_z_us r 0 5 h17)
    (cut6_8_z_7s r 0 h6)
    (cut5_0_6_8s r h7)
    (cut5_6_z_us r 6 0 h20)
    (cut5_7_6_us r 5 h10)
    (cut5_8_6_7s r h5)
    (cut7_0_z_8s r 5 h11)
    (cut7_6_z_us r 5 0 h19)
    (cut7_5_z_us r 5 6 h22)
    (cut7_8_z_us r 5 7 h15)
    (cut8_0_z_us r 7 8 h24)
    (cut8_6_z_us r 7 0 h18)
    (cut8_5_z_us r 7 6 h21)
    (cut8_7_z_us r 7 5 h16)

theorem seed24284 (r : Model) : Yes (asgn r) (seeds 24284) :=
  moveClause r 24284 (sparseMask 0x19013101ab069b06af06c1076f0781079107b1083d084b086d08ef0bc73133313b317331793341335533d133d333df36f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq14 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7335 r) rfl
  let h6 := neg h (eq6939 r) rfl
  let h7 := neg h (eq6933 r) rfl
  let h8 := neg h (eq6932 r) rfl
  let h9 := neg h (eq6870 r) rfl
  let h10 := neg h (eq6860 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq953 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq847 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 0 6 5 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_8_us r 0 h14)
    (cut0_5_8_6s r h8)
    (cut0_7_8_5s r h9)
    (cut0_8_z_7s r 8 h12)
    (cut6_0_z_8s r 0 h13)
    (cut6_5_z_us r 0 6 h23)
    (cut6_7_z_us r 0 5 h17)
    (cut6_8_z_7s r 0 h6)
    (cut5_0_6_8s r h7)
    (cut5_6_z_us r 6 0 h20)
    (cut5_7_6_us r 5 h10)
    (cut5_8_6_7s r h5)
    (cut7_0_z_8s r 5 h11)
    (cut7_6_z_us r 5 0 h19)
    (cut7_5_z_us r 5 6 h22)
    (cut7_8_z_us r 5 7 h15)
    (cut8_0_z_us r 7 8 h24)
    (cut8_6_z_us r 7 0 h18)
    (cut8_5_z_us r 7 6 h21)
    (cut8_7_z_us r 7 5 h16)

theorem seed24286 (r : Model) : Yes (asgn r) (seeds 24286) :=
  moveClause r 24286 (sparseMask 0x5b01c00609069b06af06d0076f0781079e07b1083d0856090509690bc7313d3145317d31833341335933d533d733e336f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7336 r) rfl
  let h6 := neg h (eq6941 r) rfl
  let h7 := neg h (eq6935 r) rfl
  let h8 := neg h (eq6934 r) rfl
  let h9 := neg h (eq6872 r) rfl
  let h10 := neg h (eq6860 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6634 r) rfl
  let h13 := neg h (eq6606 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq847 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 6 5 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h14)
    (cut0_5_9_6s r h8)
    (cut0_7_9_5s r h9)
    (cut0_9_z_7s r 9 h12)
    (cut6_0_z_9s r 0 h13)
    (cut6_5_z_us r 0 6 h20)
    (cut6_7_z_us r 0 5 h16)
    (cut6_9_z_7s r 0 h6)
    (cut5_0_6_9s r h7)
    (cut5_6_z_us r 6 0 h18)
    (cut5_7_6_us r 5 h10)
    (cut5_9_6_7s r h5)
    (cut7_0_z_9s r 5 h11)
    (cut7_6_z_us r 5 0 h17)
    (cut7_5_z_us r 5 6 h19)
    (cut7_9_z_us r 5 7 h15)
    (cut9_0_z_up r 7 9 h21)
    (cut9_6_z_up r 7 0 h23)
    (cut9_5_z_up r 7 6 h22)
    (cut9_7_z_up r 7 5 h24)

theorem seed24288 (r : Model) : Yes (asgn r) (seeds 24288) :=
  moveClause r 24288 (sparseMask 0x16d01ab01f102c30609069b06c10703076f0791086508e30a4f0bc73093309930df30e730f530f731a731ab33453619361b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq250 r) rfl
  let h5 := neg h (eq7225 r) rfl
  let h6 := neg h (eq7224 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6657 r) rfl
  let h9 := neg h (eq6655 r) rfl
  let h10 := neg h (eq6567 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6520 r) rfl
  let h15 := neg h (eq6517 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 5 8 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h19)
    (cut0_5_z_6s r 1 h13)
    (cut0_8_z_5s r 1 h11)
    (cut0_1_z_8s r 1 h15)
    (cut6_0_z_us r 0 1 h24)
    (cut6_5_z_us r 0 6 h21)
    (cut6_8_z_us r 0 5 h16)
    (cut6_1_z_8s r 0 h8)
    (cut5_0_6_us r 1 h12)
    (cut5_6_z_us r 6 0 h18)
    (cut5_8_6_us r 5 h7)
    (cut5_1_6_8s r h5)
    (cut8_0_z_us r 5 1 h23)
    (cut8_6_z_us r 5 0 h17)
    (cut8_5_z_us r 5 6 h20)
    (cut8_1_z_us r 5 8 h22)
    (cut1_0_8_us r 1 h14)
    (cut1_6_8_us r 0 h9)
    (cut1_5_8_6s r h6)
    (cut1_8_z_5s r 8 h10)

theorem seed24289 (r : Model) : Yes (asgn r) (seeds 24289) :=
  moveClause r 24289 (sparseMask 0x16d01ab030503d10609069b06c10703076f0791086508e309d10bc73095309b30df30e730f530f931a931ad33453669366b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7265 r) rfl
  let h6 := neg h (eq7264 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6658 r) rfl
  let h9 := neg h (eq6656 r) rfl
  let h10 := neg h (eq6568 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6521 r) rfl
  let h15 := neg h (eq6518 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 5 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h19)
    (cut0_5_z_6s r 2 h13)
    (cut0_8_z_5s r 2 h11)
    (cut0_2_z_8s r 2 h15)
    (cut6_0_z_us r 0 2 h24)
    (cut6_5_z_us r 0 6 h21)
    (cut6_8_z_us r 0 5 h16)
    (cut6_2_z_8s r 0 h8)
    (cut5_0_6_us r 2 h12)
    (cut5_6_z_us r 6 0 h18)
    (cut5_8_6_us r 5 h7)
    (cut5_2_6_8s r h5)
    (cut8_0_z_us r 5 2 h23)
    (cut8_6_z_us r 5 0 h17)
    (cut8_5_z_us r 5 6 h20)
    (cut8_2_z_us r 5 8 h22)
    (cut2_0_8_us r 2 h14)
    (cut2_6_8_us r 0 h9)
    (cut2_5_8_6s r h6)
    (cut2_8_z_5s r 8 h10)

theorem seed24290 (r : Model) : Yes (asgn r) (seeds 24290) :=
  moveClause r 24290 (sparseMask 0x16d01ab041304d90609069b06c10703076f0791086508e309e90bc73097309d30df30e730f5323732733275334536a936ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7297 r) rfl
  let h6 := neg h (eq7296 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6522 r) rfl
  let h15 := neg h (eq6519 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 5 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h19)
    (cut0_5_z_6s r 3 h13)
    (cut0_8_z_5s r 3 h11)
    (cut0_3_z_8s r 3 h15)
    (cut6_0_z_us r 0 3 h24)
    (cut6_5_z_us r 0 6 h21)
    (cut6_8_z_us r 0 5 h16)
    (cut6_3_z_8s r 0 h8)
    (cut5_0_6_us r 3 h12)
    (cut5_6_z_us r 6 0 h18)
    (cut5_8_6_us r 5 h7)
    (cut5_3_6_8s r h5)
    (cut8_0_z_us r 5 3 h23)
    (cut8_6_z_us r 5 0 h17)
    (cut8_5_z_us r 5 6 h20)
    (cut8_3_z_us r 5 8 h22)
    (cut3_0_8_us r 3 h14)
    (cut3_6_8_us r 0 h9)
    (cut3_5_8_6s r h6)
    (cut3_8_z_5s r 8 h10)

theorem seed24291 (r : Model) : Yes (asgn r) (seeds 24291) :=
  moveClause r 24291 (sparseMask 0x16d01ab051b05db0609069b06c10703076f0791086508e309fd0bc730c330c530df30e730f532b332d732d9334536d936db) (by decide +kernel) fun h =>
  let h0 := neg h (eq1280 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7321 r) rfl
  let h6 := neg h (eq7320 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6542 r) rfl
  let h15 := neg h (eq6541 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 5 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 4 0 h19)
    (cut0_5_z_6s r 4 h13)
    (cut0_8_z_5s r 4 h11)
    (cut0_4_z_8s r 4 h15)
    (cut6_0_z_us r 0 4 h24)
    (cut6_5_z_us r 0 6 h21)
    (cut6_8_z_us r 0 5 h16)
    (cut6_4_z_8s r 0 h8)
    (cut5_0_6_us r 4 h12)
    (cut5_6_z_us r 6 0 h18)
    (cut5_8_6_us r 5 h7)
    (cut5_4_6_8s r h5)
    (cut8_0_z_us r 5 4 h23)
    (cut8_6_z_us r 5 0 h17)
    (cut8_5_z_us r 5 6 h20)
    (cut8_4_z_us r 5 8 h22)
    (cut4_0_8_us r 4 h14)
    (cut4_6_8_us r 0 h9)
    (cut4_5_8_6s r h6)
    (cut4_8_z_5s r 8 h10)

theorem seed24293 (r : Model) : Yes (asgn r) (seeds 24293) :=
  moveClause r 24293 (sparseMask 0x4701ab0609069b06c1076f079107bb084b086508e308ef0bc7312931313171317933453367336b33cd33cf33eb33ed36fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6931 r) rfl
  let h9 := neg h (eq6930 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6879 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6632 r) rfl
  let h14 := neg h (eq6628 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq953 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq847 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 6 5 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_7_us r 0 h16)
    (cut0_5_7_6s r h9)
    (cut0_8_7_5s r h11)
    (cut0_7_z_8s r 7 h14)
    (cut6_0_z_7s r 0 h15)
    (cut6_5_z_us r 0 6 h23)
    (cut6_8_z_us r 0 5 h18)
    (cut6_7_z_8s r 0 h7)
    (cut5_0_6_7s r h8)
    (cut5_6_z_us r 6 0 h21)
    (cut5_8_6_us r 5 h12)
    (cut5_7_6_8s r h5)
    (cut8_0_z_us r 5 7 h24)
    (cut8_6_z_us r 5 0 h20)
    (cut8_5_z_us r 5 6 h22)
    (cut8_7_z_us r 5 8 h19)
    (cut7_0_8_us r 7 h13)
    (cut7_6_8_us r 0 h6)
    (cut7_5_8_us r 6 h10)
    (cut7_8_z_us r 8 5 h17)

theorem seed24295 (r : Model) : Yes (asgn r) (seeds 24295) :=
  moveClause r 24295 (sparseMask 0x5b01aa01c00609069b06c106d0076f0791079e086508e308f60909096e0bc7313d314531b93345336d33d533d733f136ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7339 r) rfl
  let h6 := neg h (eq6948 r) rfl
  let h7 := neg h (eq6935 r) rfl
  let h8 := neg h (eq6934 r) rfl
  let h9 := neg h (eq6882 r) rfl
  let h10 := neg h (eq6862 r) rfl
  let h11 := neg h (eq6664 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq847 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 5 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_9_us r 0 h13)
    (cut0_5_9_6s r h8)
    (cut0_8_9_5s r h9)
    (cut0_9_z_8s r 9 h11)
    (cut6_0_z_9s r 0 h12)
    (cut6_5_z_us r 0 6 h18)
    (cut6_8_z_us r 0 5 h14)
    (cut6_9_z_8s r 0 h6)
    (cut5_0_6_9s r h7)
    (cut5_6_z_us r 6 0 h16)
    (cut5_8_6_us r 5 h10)
    (cut5_9_6_8s r h5)
    (cut8_0_z_9p r 5 h19)
    (cut8_6_z_us r 5 0 h15)
    (cut8_5_z_us r 5 6 h17)
    (cut8_9_z_up r 5 8 h24)
    (cut9_0_z_up r 8 9 h20)
    (cut9_6_z_up r 8 0 h22)
    (cut9_5_z_up r 8 6 h21)
    (cut9_8_z_up r 8 5 h23)

theorem seed24297 (r : Model) : Yes (asgn r) (seeds 24297) :=
  moveClause r 24297 (sparseMask 0x6501a60609069b06c1076f0791086508e3097d09d00bc73147314f31c13345337133d933db33f53701) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7340 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6937 r) rfl
  let h8 := neg h (eq6936 r) rfl
  let h9 := neg h (eq6884 r) rfl
  let h10 := neg h (eq6862 r) rfl
  let h11 := neg h (eq6668 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq847 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 5 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h13)
    (cut0_5_10_6s r h8)
    (cut0_8_10_5s r h9)
    (cut0_10_z_8s r 10 h11)
    (cut6_0_z_10s r 0 h12)
    (cut6_5_z_us r 0 6 h18)
    (cut6_8_z_us r 0 5 h14)
    (cut6_10_z_8s r 0 h6)
    (cut5_0_6_10s r h7)
    (cut5_6_z_us r 6 0 h16)
    (cut5_8_6_us r 5 h10)
    (cut5_10_6_8s r h5)
    (cut8_0_z_10p r 5 h19)
    (cut8_6_z_us r 5 0 h15)
    (cut8_5_z_us r 5 6 h17)
    (cut8_10_z_up r 5 8 h20)
    (cut10_0_z_up r 8 10)
    (cut10_6_z_up r 8 0)
    (cut10_5_z_up r 8 6)
    (cut10_8_z_up r 8 5)

theorem seed24298 (r : Model) : Yes (asgn r) (seeds 24298) :=
  moveClause r 24298 (sparseMask 0x16d01c0030b03e20609069b06d00703076f079e08fd096109d10bc730a130a730df30e730ff310331e131e53349367b367d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7274 r) rfl
  let h6 := neg h (eq7273 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6686 r) rfl
  let h9 := neg h (eq6684 r) rfl
  let h10 := neg h (eq6573 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6527 r) rfl
  let h15 := neg h (eq6524 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 5 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h18)
    (cut0_5_z_6s r 2 h13)
    (cut0_9_z_5s r 2 h11)
    (cut0_2_z_9s r 2 h15)
    (cut6_0_z_us r 0 2 h20)
    (cut6_5_z_us r 0 6 h19)
    (cut6_9_z_us r 0 5 h16)
    (cut6_2_z_9s r 0 h8)
    (cut5_0_6_us r 2 h12)
    (cut5_6_z_us r 6 0 h17)
    (cut5_9_6_us r 5 h7)
    (cut5_2_6_9s r h5)
    (cut9_0_z_up r 5 2 h21)
    (cut9_6_z_up r 5 0 h24)
    (cut9_5_z_up r 5 6 h23)
    (cut9_2_z_up r 5 9 h22)
    (cut2_0_9_us r 2 h14)
    (cut2_6_9_us r 0 h9)
    (cut2_5_9_6s r h6)
    (cut2_9_z_5s r 9 h10)

theorem seed24300 (r : Model) : Yes (asgn r) (seeds 24300) :=
  moveClause r 24300 (sparseMask 0x4701c00609069b06d0076f079e07c1085608fd096109690bc731293131317b31833349337b337f33cd33cf33f933fb3703) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7341 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6931 r) rfl
  let h9 := neg h (eq6930 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6889 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6637 r) rfl
  let h14 := neg h (eq6633 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq847 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 0 6 5 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_7_us r 0 h16)
    (cut0_5_7_6s r h9)
    (cut0_9_7_5s r h11)
    (cut0_7_z_9s r 7 h14)
    (cut6_0_z_7s r 0 h15)
    (cut6_5_z_us r 0 6 h20)
    (cut6_9_z_us r 0 5 h18)
    (cut6_7_z_9s r 0 h7)
    (cut5_0_6_7s r h8)
    (cut5_6_z_us r 6 0 h19)
    (cut5_9_6_us r 5 h12)
    (cut5_7_6_9s r h5)
    (cut9_0_z_up r 5 7 h21)
    (cut9_6_z_up r 5 0 h23)
    (cut9_5_z_up r 5 6 h22)
    (cut9_7_z_up r 5 9 h24)
    (cut7_0_9_us r 7 h13)
    (cut7_6_9_us r 0 h6)
    (cut7_5_9_us r 6 h10)
    (cut7_9_z_us r 9 5 h17)

theorem seed24302 (r : Model) : Yes (asgn r) (seeds 24302) :=
  moveClause r 24302 (sparseMask 0x5101aa01c00609069b06c006d0076f0790079e087308f608fd0961096e0bc73133313b31b73349338133d133d333ff3705) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7342 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6933 r) rfl
  let h8 := neg h (eq6932 r) rfl
  let h9 := neg h (eq6892 r) rfl
  let h10 := neg h (eq6864 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 0 6 5 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_8_us r 0 h13)
    (cut0_5_8_6s r h8)
    (cut0_9_8_5s r h9)
    (cut0_8_z_9s r 8 h11)
    (cut6_0_z_8s r 0 h12)
    (cut6_5_z_us r 0 6 h16)
    (cut6_9_z_us r 0 5 h14)
    (cut6_8_z_9s r 0 h6)
    (cut5_0_6_8s r h7)
    (cut5_6_z_us r 6 0 h15)
    (cut5_9_6_us r 5 h10)
    (cut5_8_6_9s r h5)
    (cut9_0_z_up r 5 8 h18)
    (cut9_6_z_up r 5 0 h22)
    (cut9_5_z_up r 5 6 h20)
    (cut9_8_z_up r 5 9 h23)
    (cut8_0_9_up r 8 h17)
    (cut8_6_9_up r 0 h21)
    (cut8_5_9_up r 6 h19)
    (cut8_9_z_up r 9 5 h24)

theorem seed24304 (r : Model) : Yes (asgn r) (seeds 24304) :=
  moveClause r 24304 (sparseMask 0x650609069b06d0076f079e08fd096109810bc73147314f31f53349338533d933db34033707) (by decide +kernel) fun h =>
  let h0 := neg h (eq52 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7343 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6937 r) rfl
  let h8 := neg h (eq6936 r) rfl
  let h9 := neg h (eq6894 r) rfl
  let h10 := neg h (eq6864 r) rfl
  let h11 := neg h (eq6694 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 0 6 5 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_10_us r 0 h13)
    (cut0_5_10_6s r h8)
    (cut0_9_10_5s r h9)
    (cut0_10_z_9s r 10 h11)
    (cut6_0_z_10s r 0 h12)
    (cut6_5_z_us r 0 6 h16)
    (cut6_9_z_us r 0 5 h14)
    (cut6_10_z_9s r 0 h6)
    (cut5_0_6_10s r h7)
    (cut5_6_z_us r 6 0 h15)
    (cut5_9_6_us r 5 h10)
    (cut5_10_6_9s r h5)
    (cut9_0_z_10p r 5)
    (cut9_6_z_up r 5 0 h18)
    (cut9_5_z_up r 5 6 h17)
    (cut9_10_z_up r 5 9)
    (cut10_0_z_up r 9 10)
    (cut10_6_z_up r 9 0)
    (cut10_5_z_up r 9 6)
    (cut10_9_z_up r 9 5)

theorem seed24305 (r : Model) : Yes (asgn r) (seeds 24305) :=
  moveClause r 24305 (sparseMask 0x16d03110609069b0703076f097109c709d10bc730ad30b330df30e73109310d32153219334d368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6578 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6533 r) rfl
  let h15 := neg h (eq6530 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 5 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h18)
    (cut0_5_z_6s r 2 h13)
    (cut0_10_z_5s r 2 h11)
    (cut0_2_z_10s r 2 h15)
    (cut6_0_z_us r 0 2 h20)
    (cut6_5_z_us r 0 6 h19)
    (cut6_10_z_us r 0 5 h16)
    (cut6_2_z_10s r 0 h8)
    (cut5_0_6_us r 2 h12)
    (cut5_6_z_us r 6 0 h17)
    (cut5_10_6_us r 5 h7)
    (cut5_2_6_10s r h5)
    (cut10_0_z_up r 5 2)
    (cut10_6_z_up r 5 0)
    (cut10_5_z_up r 5 6)
    (cut10_2_z_up r 5 10)
    (cut2_0_10_us r 2 h14)
    (cut2_6_10_us r 0 h9)
    (cut2_5_10_6s r h6)
    (cut2_10_z_5s r 10 h10)

theorem seed24307 (r : Model) : Yes (asgn r) (seeds 24307) :=
  moveClause r 24307 (sparseMask 0x470609069b076f07c7097109c709cd0bc7312931313185318d334d338f339333cd33cf340734093709) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7344 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6931 r) rfl
  let h9 := neg h (eq6930 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6899 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6642 r) rfl
  let h14 := neg h (eq6638 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq847 r) rfl
  fiveTest r.q 0 6 5 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_7_us r 0 h16)
    (cut0_5_7_6s r h9)
    (cut0_10_7_5s r h11)
    (cut0_7_z_10s r 7 h14)
    (cut6_0_z_7s r 0 h15)
    (cut6_5_z_us r 0 6 h20)
    (cut6_10_z_us r 0 5 h18)
    (cut6_7_z_10s r 0 h7)
    (cut5_0_6_7s r h8)
    (cut5_6_z_us r 6 0 h19)
    (cut5_10_6_us r 5 h12)
    (cut5_7_6_10s r h5)
    (cut10_0_z_up r 5 7)
    (cut10_6_z_up r 5 0)
    (cut10_5_z_up r 5 6)
    (cut10_7_z_up r 5 10)
    (cut7_0_10_us r 7 h13)
    (cut7_6_10_us r 0 h6)
    (cut7_5_10_us r 6 h10)
    (cut7_10_z_us r 10 5 h17)

theorem seed24309 (r : Model) : Yes (asgn r) (seeds 24309) :=
  moveClause r 24309 (sparseMask 0x5101a60609069b06be076f078e0879097109c709d00bc73133313b31bf334d339533d133d3340d370b) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7345 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6933 r) rfl
  let h8 := neg h (eq6932 r) rfl
  let h9 := neg h (eq6902 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq212 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 0 6 5 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_8_us r 0 h13)
    (cut0_5_8_6s r h8)
    (cut0_10_8_5s r h9)
    (cut0_8_z_10s r 8 h11)
    (cut6_0_z_8s r 0 h12)
    (cut6_5_z_us r 0 6 h16)
    (cut6_10_z_us r 0 5 h14)
    (cut6_8_z_10s r 0 h6)
    (cut5_0_6_8s r h7)
    (cut5_6_z_us r 6 0 h15)
    (cut5_10_6_us r 5 h10)
    (cut5_8_6_10s r h5)
    (cut10_0_z_up r 5 8)
    (cut10_6_z_up r 5 0)
    (cut10_5_z_up r 5 6)
    (cut10_8_z_up r 5 10)
    (cut8_0_10_up r 8 h17)
    (cut8_6_10_up r 0 h19)
    (cut8_5_10_up r 6 h18)
    (cut8_10_z_up r 10 5 h20)

theorem seed24311 (r : Model) : Yes (asgn r) (seeds 24311) :=
  moveClause r 24311 (sparseMask 0x5b0609069b076f090f097109c70bc7313d314531f3334d339933d533d73411370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6935 r) rfl
  let h8 := neg h (eq6934 r) rfl
  let h9 := neg h (eq6904 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  fiveTest r.q 0 6 5 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_9_us r 0 h13)
    (cut0_5_9_6s r h8)
    (cut0_10_9_5s r h9)
    (cut0_9_z_10s r 9 h11)
    (cut6_0_z_9s r 0 h12)
    (cut6_5_z_us r 0 6 h16)
    (cut6_10_z_us r 0 5 h14)
    (cut6_9_z_10s r 0 h6)
    (cut5_0_6_9s r h7)
    (cut5_6_z_us r 6 0 h15)
    (cut5_10_6_us r 5 h10)
    (cut5_9_6_10s r h5)
    (cut10_0_z_up r 5 9)
    (cut10_6_z_up r 5 0)
    (cut10_5_z_up r 5 6)
    (cut10_9_z_up r 5 10)
    (cut9_0_10_up r 9)
    (cut9_6_10_up r 0)
    (cut9_5_10_up r 6)
    (cut9_10_z_up r 10 5)

theorem seed24312 (r : Model) : Yes (asgn r) (seeds 24312) :=
  moveClause r 24312 (sparseMask 0x330145016d018f01eb02af0625069b06af076f078107b5083d0a1d0bc730e1312d316131653169316d3341334f34a734a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7040 r) rfl
  let h6 := neg h (eq7039 r) rfl
  let h7 := neg h (eq6867 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6626 r) rfl
  let h10 := neg h (eq6624 r) rfl
  let h11 := neg h (eq6622 r) rfl
  let h12 := neg h (eq6620 r) rfl
  let h13 := neg h (eq6594 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq788 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 6 7 1 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_5_us r 0 h14)
    (cut0_7_5_6s r h7)
    (cut0_1_5_7s r h6)
    (cut0_5_z_us r 5 1 h20)
    (cut6_0_z_us r 0 5 h23)
    (cut6_7_z_us r 0 6 h15)
    (cut6_1_z_7s r 0 h9)
    (cut6_5_z_us r 0 1 h19)
    (cut7_0_z_us r 6 5 h22)
    (cut7_6_z_us r 6 0 h16)
    (cut7_1_z_us r 6 7 h21)
    (cut7_5_z_us r 6 1 h18)
    (cut1_0_7_5s r h5)
    (cut1_6_7_us r 0 h10)
    (cut1_7_z_6s r 7 h13)
    (cut1_5_7_us r 1 h12)
    (cut5_0_z_us r 1 5 h24)
    (cut5_6_z_us r 1 0 h17)
    (cut5_7_z_6s r 1 h8)
    (cut5_1_z_7s r 1 h11)

theorem seed24313 (r : Model) : Yes (asgn r) (seeds 24313) :=
  moveClause r 24313 (sparseMask 0x69016d018f0201029902af040d04c507030719078107b5083d0a4f0ac30bc7308b3091312b312d315131553249325d325f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1379 r) rfl
  let h5 := neg h (eq6747 r) rfl
  let h6 := neg h (eq6746 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6614 r) rfl
  let h9 := neg h (eq6612 r) rfl
  let h10 := neg h (eq6594 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := neg h (eq258 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTest r.q 0 6 7 3 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h17)
    (cut0_7_z_6s r 1 h11)
    (cut0_3_z_7s r 1 h13)
    (cut0_1_z_us r 1 3 h21)
    (cut6_0_z_us r 0 1 h23)
    (cut6_7_z_us r 0 6 h14)
    (cut6_3_z_7s r 0 h5)
    (cut6_1_z_us r 0 3 h20)
    (cut7_0_z_us r 6 1 h22)
    (cut7_6_z_us r 6 0 h15)
    (cut7_3_z_us r 6 7 h18)
    (cut7_1_z_us r 6 3 h19)
    (cut3_0_7_us r 1 h12)
    (cut3_6_7_us r 0 h6)
    (cut3_7_z_6s r 7 h7)
    (cut3_1_7_us r 3 h8)
    (cut1_0_z_us r 3 1 h24)
    (cut1_6_z_us r 3 0 h16)
    (cut1_7_z_6s r 3 h10)
    (cut1_3_z_7s r 3 h9)

theorem seed24314 (r : Model) : Yes (asgn r) (seeds 24314) :=
  moveClause r 24314 (sparseMask 0x330145016d018f040d04c50625069b06af076f078107b5083d0aed0bc730e132493259325b325d325f331b331d3341334f) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq6867 r) rfl
  let h6 := neg h (eq6860 r) rfl
  let h7 := neg h (eq6842 r) rfl
  let h8 := neg h (eq6841 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6745 r) rfl
  let h12 := neg h (eq6744 r) rfl
  let h13 := neg h (eq6736 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq788 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 6 7 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_5_us r 0 h14)
    (cut0_7_5_6s r h5)
    (cut0_3_5_7s r h8)
    (cut0_5_z_us r 5 3 h20)
    (cut6_0_z_us r 0 5 h23)
    (cut6_7_z_us r 0 6 h15)
    (cut6_3_z_7s r 0 h9)
    (cut6_5_z_us r 0 3 h19)
    (cut7_0_z_us r 6 5 h22)
    (cut7_6_z_us r 6 0 h16)
    (cut7_3_z_us r 6 7 h21)
    (cut7_5_z_us r 6 3 h18)
    (cut3_0_7_5s r h7)
    (cut3_6_7_us r 0 h10)
    (cut3_7_z_6s r 7 h13)
    (cut3_5_7_us r 3 h12)
    (cut5_0_z_us r 3 5 h24)
    (cut5_6_z_us r 3 0 h17)
    (cut5_7_z_6s r 3 h6)
    (cut5_3_z_7s r 3 h11)

theorem seed24315 (r : Model) : Yes (asgn r) (seeds 24315) :=
  moveClause r 24315 (sparseMask 0xdd016d018f042304af04c5051505c707030745078107b5083d09e90b410bc730bf30c1312b32493255325732bd32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1270 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6736 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6540 r) rfl
  let h13 := neg h (eq6539 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq899 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTest r.q 0 6 7 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 3 0 h17)
    (cut0_7_z_6s r 3 h11)
    (cut0_4_z_7s r 3 h13)
    (cut0_3_z_us r 3 4 h21)
    (cut6_0_z_us r 0 3 h23)
    (cut6_7_z_us r 0 6 h14)
    (cut6_4_z_7s r 0 h5)
    (cut6_3_z_us r 0 4 h20)
    (cut7_0_z_us r 6 3 h22)
    (cut7_6_z_us r 6 0 h15)
    (cut7_4_z_us r 6 7 h18)
    (cut7_3_z_us r 6 4 h19)
    (cut4_0_7_us r 3 h12)
    (cut4_6_7_us r 0 h6)
    (cut4_7_z_6s r 7 h7)
    (cut4_3_7_us r 4 h8)
    (cut3_0_z_us r 4 3 h24)
    (cut3_6_z_us r 4 0 h16)
    (cut3_7_z_6s r 4 h10)
    (cut3_4_z_7s r 4 h9)

theorem seed24316 (r : Model) : Yes (asgn r) (seeds 24316) :=
  moveClause r 24316 (sparseMask 0x330145016d018f051505c70625069b06af076f078107b5083d0b4d0bc730e132bd32c532c732c932cb332f33313341334f) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6867 r) rfl
  let h6 := neg h (eq6860 r) rfl
  let h7 := neg h (eq6852 r) rfl
  let h8 := neg h (eq6851 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6800 r) rfl
  let h11 := neg h (eq6799 r) rfl
  let h12 := neg h (eq6798 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq788 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq201 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 6 7 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_5_us r 0 h14)
    (cut0_7_5_6s r h5)
    (cut0_4_5_7s r h8)
    (cut0_5_z_us r 5 4 h20)
    (cut6_0_z_us r 0 5 h23)
    (cut6_7_z_us r 0 6 h15)
    (cut6_4_z_7s r 0 h9)
    (cut6_5_z_us r 0 4 h19)
    (cut7_0_z_us r 6 5 h22)
    (cut7_6_z_us r 6 0 h16)
    (cut7_4_z_us r 6 7 h21)
    (cut7_5_z_us r 6 4 h18)
    (cut4_0_7_5s r h7)
    (cut4_6_7_us r 0 h10)
    (cut4_7_z_6s r 7 h13)
    (cut4_5_7_us r 4 h12)
    (cut5_0_z_us r 4 5 h24)
    (cut5_6_z_us r 4 0 h17)
    (cut5_7_z_6s r 4 h6)
    (cut5_4_z_7s r 4 h11)

theorem seed24317 (r : Model) : Yes (asgn r) (seeds 24317) :=
  moveClause r 24317 (sparseMask 0x5101ab051505c705db0781079107b5083d084b087d08e308ef0b6b0bc73133313b317932bd32c932cb32cd33dd342b342d) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6978 r) rfl
  let h6 := neg h (eq6977 r) rfl
  let h7 := neg h (eq6938 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6800 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1088 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 6 7 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_6_8_us r 0 h14)
    (cut0_7_8_6s r h7)
    (cut0_4_8_7s r h6)
    (cut0_8_z_us r 8 4 h17)
    (cut6_0_z_8s r 0 h13)
    (cut6_7_z_us r 0 6 h19)
    (cut6_4_z_7s r 0 h9)
    (cut6_8_z_us r 0 4 h16)
    (cut7_0_z_8s r 6 h12)
    (cut7_6_z_us r 6 0 h21)
    (cut7_4_z_us r 6 7 h23)
    (cut7_8_z_us r 6 4 h15)
    (cut4_0_7_8s r h5)
    (cut4_6_7_us r 0 h10)
    (cut4_7_z_6s r 7 h11)
    (cut4_8_7_us r 4 h8)
    (cut8_0_z_us r 4 8 h24)
    (cut8_6_z_us r 4 0 h20)
    (cut8_7_z_us r 4 6 h18)
    (cut8_4_z_us r 4 7 h22)

theorem seed24318 (r : Model) : Yes (asgn r) (seeds 24318) :=
  moveClause r 24318 (sparseMask 0x16d018f01df029902af060f06af0703078107b5083d0a4f0bc7306f307530e330e930f1312b3161316533413351335334eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1321 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq241 r) rfl
  let h5 := neg h (eq7073 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6622 r) rfl
  let h10 := neg h (eq6620 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq6502 r) rfl
  let h16 := neg h (eq6499 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 7 5 1 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 1 0 h19)
    (cut0_7_z_6s r 1 h11)
    (cut0_5_z_7s r 1 h13)
    (cut0_1_z_5s r 1 h16)
    (cut6_0_z_us r 0 1 h24)
    (cut6_7_z_us r 0 6 h17)
    (cut6_5_z_7s r 0 h6)
    (cut6_1_z_us r 0 5 h22)
    (cut7_0_z_us r 6 1 h23)
    (cut7_6_z_us r 6 0 h18)
    (cut7_5_z_us r 6 7 h20)
    (cut7_1_z_us r 6 5 h21)
    (cut5_0_7_us r 1 h12)
    (cut5_6_7_us r 0 h7)
    (cut5_7_z_6s r 7 h8)
    (cut5_1_7_us r 5 h9)
    (cut1_0_5_us r 1 h15)
    (cut1_6_5_us r 0 h14)
    (cut1_7_5_6s r h5)
    (cut1_5_z_7s r 5 h10)

theorem seed24319 (r : Model) : Yes (asgn r) (seeds 24319) :=
  moveClause r 24319 (sparseMask 0x16d018f02f303a703bd060f06af0703078107b5083d09d10bc73071307730e530e930f1312b31633167334133513353354b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1258 r) rfl
  let h1 := neg h (eq1509 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7121 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6623 r) rfl
  let h10 := neg h (eq6621 r) rfl
  let h11 := neg h (eq6593 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq6503 r) rfl
  let h16 := neg h (eq6500 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 6 7 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut0_6_z_us r 2 0 h19)
    (cut0_7_z_6s r 2 h11)
    (cut0_5_z_7s r 2 h13)
    (cut0_2_z_5s r 2 h16)
    (cut6_0_z_us r 0 2 h24)
    (cut6_7_z_us r 0 6 h17)
    (cut6_5_z_7s r 0 h6)
    (cut6_2_z_us r 0 5 h22)
    (cut7_0_z_us r 6 2 h23)
    (cut7_6_z_us r 6 0 h18)
    (cut7_5_z_us r 6 7 h20)
    (cut7_2_z_us r 6 5 h21)
    (cut5_0_7_us r 2 h12)
    (cut5_6_7_us r 0 h7)
    (cut5_7_z_6s r 7 h8)
    (cut5_2_7_us r 5 h9)
    (cut2_0_5_us r 2 h15)
    (cut2_6_5_us r 0 h14)
    (cut2_7_5_6s r h5)
    (cut2_5_z_7s r 5 h10)

end ElevenFiveSAT
