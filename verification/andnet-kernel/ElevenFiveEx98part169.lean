import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed27040 (r : Model) : Yes (asgn r) (seeds 27040) :=
  moveClause r 27040 (sparseMask 0x3bd041f051505c707f3081b099d09a909cd0aa10ad10b75315b315f31fd320132a732a932d137b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 7 4 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 3 2 h18)
    (cut2_4_z_7s r 3 h13)
    (cut2_10_z_us r 3 4 h16)
    (cut2_3_z_10s r 3 h11)
    (cut7_2_z_us r 2 3 h20)
    (cut7_4_z_us r 2 7 h19)
    (cut7_10_z_us r 2 4 h14)
    (cut7_3_z_10s r 2 h8)
    (cut4_2_7_us r 3 h12)
    (cut4_7_z_us r 7 2 h17)
    (cut4_10_7_us r 4 h7)
    (cut4_3_7_10s r h5)
    (cut10_2_z_up r 4 3)
    (cut10_7_z_up r 4 2)
    (cut10_4_z_up r 4 7)
    (cut10_3_z_up r 4 10)
    (cut3_2_10_us r 3 h10)
    (cut3_7_10_us r 2 h9)
    (cut3_4_10_7s r h6)
    (cut3_10_z_us r 10 4 h15)

theorem seed27041 (r : Model) : Yes (asgn r) (seeds 27041) :=
  moveClause r 27041 (sparseMask 0x2f903bd051505c706ff081b09c709cd0aa10b75312f314d3215321932d1340734093653365537df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq7254 r) rfl
  let h8 := neg h (eq7253 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 7 4 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_6_us r 2 h15)
    (cut2_4_6_7s r h8)
    (cut2_10_6_us r 4 h14)
    (cut2_6_z_10s r 6 h13)
    (cut7_2_z_us r 2 6 h20)
    (cut7_4_z_us r 2 7 h19)
    (cut7_10_z_us r 2 4 h16)
    (cut7_6_z_10s r 2 h9)
    (cut4_2_7_6s r h7)
    (cut4_7_z_us r 7 2 h18)
    (cut4_10_7_us r 4 h11)
    (cut4_6_7_10s r h6)
    (cut10_2_z_up r 4 6)
    (cut10_7_z_up r 4 2)
    (cut10_4_z_up r 4 7)
    (cut10_6_z_up r 4 10)
    (cut6_2_10_us r 6 h12)
    (cut6_7_10_us r 2 h10)
    (cut6_4_10_7s r h5)
    (cut6_10_z_us r 10 4 h17)

theorem seed27042 (r : Model) : Yes (asgn r) (seeds 27042) :=
  moveClause r 27042 (sparseMask 0x30503ce051505c705d8081b0848087908ec09cd09d00aa10b7531b131b531c5322532d1375b375d37e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq7386 r) rfl
  let h7 := neg h (eq7385 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq488 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 7 4 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_8_us r 2 h12)
    (cut2_4_8_7s r h7)
    (cut2_10_8_us r 4 h10)
    (cut2_8_z_10s r 8 h9)
    (cut7_2_z_8s r 2 h11)
    (cut7_4_z_us r 2 7 h15)
    (cut7_10_z_us r 2 4 h13)
    (cut7_8_z_10p r 2 h19)
    (cut4_2_7_8s r h6)
    (cut4_7_z_us r 7 2 h14)
    (cut4_10_7_us r 4 h8)
    (cut4_8_7_10s r h5)
    (cut10_2_z_up r 4 8)
    (cut10_7_z_up r 4 2)
    (cut10_4_z_up r 4 7)
    (cut10_8_z_up r 4 10)
    (cut8_2_10_up r 8 h16)
    (cut8_7_10_up r 2 h18)
    (cut8_4_10_up r 7 h17)
    (cut8_10_z_up r 10 4 h20)

theorem seed27043 (r : Model) : Yes (asgn r) (seeds 27043) :=
  moveClause r 27043 (sparseMask 0x97010703ce05c705d8081b0848087908ec09cd09d00aa10b7531b131b531c5322532d1375b375d37e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq7386 r) rfl
  let h7 := neg h (eq7385 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq488 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 7 4 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_8_us r 2 h12)
    (cut2_4_8_7s r h7)
    (cut2_10_8_us r 4 h10)
    (cut2_8_z_10s r 8 h9)
    (cut7_2_z_8s r 2 h11)
    (cut7_4_z_us r 2 7 h15)
    (cut7_10_z_us r 2 4 h13)
    (cut7_8_z_10p r 2 h19)
    (cut4_2_7_8s r h6)
    (cut4_7_z_us r 7 2 h14)
    (cut4_10_7_us r 4 h8)
    (cut4_8_7_10s r h5)
    (cut10_2_z_up r 4 8)
    (cut10_7_z_up r 4 2)
    (cut10_4_z_up r 4 7)
    (cut10_8_z_up r 4 10)
    (cut8_2_10_up r 8 h16)
    (cut8_7_10_up r 2 h18)
    (cut8_4_10_up r 7 h17)
    (cut8_10_z_up r 10 4 h20)

theorem seed27044 (r : Model) : Yes (asgn r) (seeds 27044) :=
  moveClause r 27044 (sparseMask 0x33008f0135016d018f03a703bd06af072f0781082d083d0aa10bc730e130e930eb30f1312f330333053351335336573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq156 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1509 r) rfl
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
  fiveTestAlt r.q 2 7 5 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_6_us r 2 h11)
    (cut2_5_6_7s r h6)
    (cut2_0_6_5s r h9)
    (cut2_6_z_us r 6 0 h19)
    (cut7_2_z_us r 2 6 h21)
    (cut7_5_z_us r 2 7 h20)
    (cut7_0_z_us r 2 5 h23)
    (cut7_6_z_us r 2 0 h18)
    (cut5_2_7_6s r h5)
    (cut5_7_z_us r 7 2 h17)
    (cut5_0_7_us r 5 h12)
    (cut5_6_7_us r 0 h8)
    (cut0_2_5_6s r h10)
    (cut0_7_5_us r 2 h13)
    (cut0_5_z_7s r 5 h14)
    (cut0_6_5_us r 0 h15)
    (cut6_2_z_us r 0 6 h22)
    (cut6_7_z_us r 0 2 h16)
    (cut6_5_z_7s r 0 h7)
    (cut6_0_z_us r 0 5 h24)

theorem seed27045 (r : Model) : Yes (asgn r) (seeds 27045) :=
  moveClause r 27045 (sparseMask 0x30503d1060f06af06c106e707810791082d083d084b086908e308ef0aa1313931ad31b131b533513353356b36f7375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7388 r) rfl
  let h6 := neg h (eq7387 r) rfl
  let h7 := neg h (eq7335 r) rfl
  let h8 := neg h (eq7137 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6658 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq857 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTest r.q 2 7 5 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h12)
    (cut2_5_8_7s r h6)
    (cut2_6_8_5s r h8)
    (cut2_8_z_6s r 8 h14)
    (cut7_2_z_8s r 2 h11)
    (cut7_5_z_us r 2 7 h23)
    (cut7_6_z_us r 2 5 h21)
    (cut7_8_z_us r 2 6 h15)
    (cut5_2_7_8s r h5)
    (cut5_7_z_us r 7 2 h19)
    (cut5_6_7_us r 5 h10)
    (cut5_8_7_6s r h7)
    (cut6_2_z_8s r 5 h13)
    (cut6_7_z_us r 5 2 h18)
    (cut6_5_z_7s r 5 h9)
    (cut6_8_z_us r 5 6 h16)
    (cut8_2_z_us r 6 8 h24)
    (cut8_7_z_us r 6 2 h17)
    (cut8_5_z_us r 6 7 h22)
    (cut8_6_z_us r 6 5 h20)

theorem seed27046 (r : Model) : Yes (asgn r) (seeds 27046) :=
  moveClause r 27046 (sparseMask 0x311060f06af06e70781082d083d097509c709cd0aa1314d3219321d322133513353358b36fb37873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7408 r) rfl
  let h6 := neg h (eq7407 r) rfl
  let h7 := neg h (eq7337 r) rfl
  let h8 := neg h (eq7153 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6716 r) rfl
  let h12 := neg h (eq6714 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTest r.q 2 7 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h12)
    (cut2_5_10_7s r h6)
    (cut2_6_10_5s r h8)
    (cut2_10_z_6s r 10 h14)
    (cut7_2_z_10s r 2 h11)
    (cut7_5_z_us r 2 7 h20)
    (cut7_6_z_us r 2 5 h19)
    (cut7_10_z_us r 2 6 h15)
    (cut5_2_7_10s r h5)
    (cut5_7_z_us r 7 2 h18)
    (cut5_6_7_us r 5 h10)
    (cut5_10_7_6s r h7)
    (cut6_2_z_10s r 5 h13)
    (cut6_7_z_us r 5 2 h17)
    (cut6_5_z_7s r 5 h9)
    (cut6_10_z_us r 5 6 h16)
    (cut10_2_z_up r 6 10)
    (cut10_7_z_up r 6 2)
    (cut10_5_z_up r 6 7)
    (cut10_6_z_up r 6 5)

theorem seed27047 (r : Model) : Yes (asgn r) (seeds 27047) :=
  moveClause r 27047 (sparseMask 0x3bd03d1051b05db060f06af06c107f3082d084b086508ef0aa10b3330f9316331673199319d32b332db32dd335737c337c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7438 r) rfl
  let h6 := neg h (eq7437 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq6568 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 7 5 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 4 2 h19)
    (cut2_5_z_7s r 4 h14)
    (cut2_8_z_5s r 4 h15)
    (cut2_4_z_8s r 4 h12)
    (cut7_2_z_us r 2 4 h24)
    (cut7_5_z_us r 2 7 h21)
    (cut7_8_z_us r 2 5 h16)
    (cut7_4_z_8s r 2 h8)
    (cut5_2_7_us r 4 h13)
    (cut5_7_z_us r 7 2 h18)
    (cut5_8_7_us r 5 h7)
    (cut5_4_7_8s r h5)
    (cut8_2_z_us r 5 4 h23)
    (cut8_7_z_us r 5 2 h17)
    (cut8_5_z_us r 5 7 h20)
    (cut8_4_z_us r 5 8 h22)
    (cut4_2_8_us r 4 h11)
    (cut4_7_8_us r 2 h9)
    (cut4_5_8_7s r h6)
    (cut4_8_z_5s r 8 h10)

theorem seed27048 (r : Model) : Yes (asgn r) (seeds 27048) :=
  moveClause r 27048 (sparseMask 0x31103ce060f06af06c1082d084b086508ef097d09cc09d00aa131c5321d32213357358f3787378937ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7408 r) rfl
  let h7 := neg h (eq7407 r) rfl
  let h8 := neg h (eq7155 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1048 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 7 5 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h11)
    (cut2_5_10_7s r h7)
    (cut2_8_10_5s r h8)
    (cut2_10_z_8s r 10 h12)
    (cut7_2_z_10s r 2 h10)
    (cut7_5_z_us r 2 7 h17)
    (cut7_8_z_us r 2 5 h13)
    (cut7_10_z_8p r 2 h19)
    (cut5_2_7_10s r h6)
    (cut5_7_z_us r 7 2 h15)
    (cut5_8_7_us r 5 h9)
    (cut5_10_7_8s r h5)
    (cut8_2_z_10p r 5 h18)
    (cut8_7_z_us r 5 2 h14)
    (cut8_5_z_us r 5 7 h16)
    (cut8_10_z_up r 5 8 h20)
    (cut10_2_z_up r 8 10)
    (cut10_7_z_up r 8 2)
    (cut10_5_z_up r 8 7)
    (cut10_8_z_up r 8 5)

theorem seed27049 (r : Model) : Yes (asgn r) (seeds 27049) :=
  moveClause r 27049 (sparseMask 0x3bd03e2041904ea060f06af06d007f3082d085608fd09690aa10ad131033163316731c931cd3239328f3291335b37a737a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7424 r) rfl
  let h6 := neg h (eq7423 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 5 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 3 2 h18)
    (cut2_5_z_7s r 3 h14)
    (cut2_9_z_5s r 3 h15)
    (cut2_3_z_9s r 3 h12)
    (cut7_2_z_us r 2 3 h20)
    (cut7_5_z_us r 2 7 h19)
    (cut7_9_z_us r 2 5 h16)
    (cut7_3_z_9s r 2 h8)
    (cut5_2_7_us r 3 h13)
    (cut5_7_z_us r 7 2 h17)
    (cut5_9_7_us r 5 h7)
    (cut5_3_7_9s r h5)
    (cut9_2_z_up r 5 3 h21)
    (cut9_7_z_up r 5 2 h24)
    (cut9_5_z_up r 5 7 h23)
    (cut9_3_z_up r 5 9 h22)
    (cut3_2_9_us r 3 h11)
    (cut3_7_9_us r 2 h9)
    (cut3_5_9_7s r h6)
    (cut3_9_z_5s r 9 h10)

theorem seed27050 (r : Model) : Yes (asgn r) (seeds 27050) :=
  moveClause r 27050 (sparseMask 0x3bd03e2052105ec060f06af06d007f3082d085608fd09690aa10b3331033163316731d131d532b532eb32ed335b37cf37d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7444 r) rfl
  let h6 := neg h (eq7443 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6790 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 5 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 4 2 h18)
    (cut2_5_z_7s r 4 h14)
    (cut2_9_z_5s r 4 h15)
    (cut2_4_z_9s r 4 h12)
    (cut7_2_z_us r 2 4 h20)
    (cut7_5_z_us r 2 7 h19)
    (cut7_9_z_us r 2 5 h16)
    (cut7_4_z_9s r 2 h8)
    (cut5_2_7_us r 4 h13)
    (cut5_7_z_us r 7 2 h17)
    (cut5_9_7_us r 5 h7)
    (cut5_4_7_9s r h5)
    (cut9_2_z_up r 5 4 h21)
    (cut9_7_z_up r 5 2 h24)
    (cut9_5_z_up r 5 7 h23)
    (cut9_4_z_up r 5 9 h22)
    (cut4_2_9_us r 4 h11)
    (cut4_7_9_us r 2 h9)
    (cut4_5_9_7s r h6)
    (cut4_9_z_5s r 9 h10)

theorem seed27051 (r : Model) : Yes (asgn r) (seeds 27051) :=
  moveClause r 27051 (sparseMask 0x3bd041f060f06af07f3082d097109cd0aa10ad1310d3163316731fd3201323b32a732a9335f37b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 7 5 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 3 2 h18)
    (cut2_5_z_7s r 3 h14)
    (cut2_10_z_5s r 3 h15)
    (cut2_3_z_10s r 3 h12)
    (cut7_2_z_us r 2 3 h20)
    (cut7_5_z_us r 2 7 h19)
    (cut7_10_z_us r 2 5 h16)
    (cut7_3_z_10s r 2 h8)
    (cut5_2_7_us r 3 h13)
    (cut5_7_z_us r 7 2 h17)
    (cut5_10_7_us r 5 h7)
    (cut5_3_7_10s r h5)
    (cut10_2_z_up r 5 3)
    (cut10_7_z_up r 5 2)
    (cut10_5_z_up r 5 7)
    (cut10_3_z_up r 5 10)
    (cut3_2_10_us r 3 h11)
    (cut3_7_10_us r 2 h9)
    (cut3_5_10_7s r h6)
    (cut3_10_z_5s r 10 h10)

theorem seed27052 (r : Model) : Yes (asgn r) (seeds 27052) :=
  moveClause r 27052 (sparseMask 0x3bd0527060f06af07f3082d097109cd0aa10b33310d316331673205320932b732fb32fd335f37db37dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7450 r) rfl
  let h6 := neg h (eq7449 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 7 5 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 4 2 h18)
    (cut2_5_z_7s r 4 h14)
    (cut2_10_z_5s r 4 h15)
    (cut2_4_z_10s r 4 h12)
    (cut7_2_z_us r 2 4 h20)
    (cut7_5_z_us r 2 7 h19)
    (cut7_10_z_us r 2 5 h16)
    (cut7_4_z_10s r 2 h8)
    (cut5_2_7_us r 4 h13)
    (cut5_7_z_us r 7 2 h17)
    (cut5_10_7_us r 5 h7)
    (cut5_4_7_10s r h5)
    (cut10_2_z_up r 5 4)
    (cut10_7_z_up r 5 2)
    (cut10_5_z_up r 5 7)
    (cut10_4_z_up r 5 10)
    (cut4_2_10_us r 4 h11)
    (cut4_7_10_us r 2 h9)
    (cut4_5_10_7s r h6)
    (cut4_10_z_5s r 10 h10)

theorem seed27053 (r : Model) : Yes (asgn r) (seeds 27053) :=
  moveClause r 27053 (sparseMask 0x30b060f06af082d090f0966097109cd0aa131e931ed3229335f35813773377537fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq7398 r) rfl
  let h7 := neg h (eq7397 r) rfl
  let h8 := neg h (eq7148 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6688 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 2 7 5 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_9_us r 2 h12)
    (cut2_5_9_7s r h7)
    (cut2_10_9_5s r h8)
    (cut2_9_z_10s r 9 h10)
    (cut7_2_z_9s r 2 h11)
    (cut7_5_z_us r 2 7 h15)
    (cut7_10_z_us r 2 5 h13)
    (cut7_9_z_10p r 2 h16)
    (cut5_2_7_9s r h6)
    (cut5_7_z_us r 7 2 h14)
    (cut5_10_7_us r 5 h9)
    (cut5_9_7_10s r h5)
    (cut10_2_z_up r 5 9)
    (cut10_7_z_up r 5 2)
    (cut10_5_z_up r 5 7)
    (cut10_9_z_up r 5 10)
    (cut9_2_10_up r 9)
    (cut9_7_10_up r 2)
    (cut9_5_10_up r 7)
    (cut9_10_z_up r 10 5)

theorem seed27054 (r : Model) : Yes (asgn r) (seeds 27054) :=
  moveClause r 27054 (sparseMask 0x3d008b015d018f038f03bd065506af0781082d083d0aa10b8130df30e730ef3129312b3131316f3303330533513353355b) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7129 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6830 r) rfl
  let h9 := neg h (eq6829 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6596 r) rfl
  let h12 := neg h (eq6593 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 2 7 6 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_5_us r 2 h14)
    (cut2_6_5_7s r h5)
    (cut2_0_5_6s r h8)
    (cut2_5_z_us r 5 0 h21)
    (cut7_2_z_us r 2 5 h22)
    (cut7_6_z_us r 2 7 h19)
    (cut7_0_z_us r 2 6 h24)
    (cut7_5_z_us r 2 0 h20)
    (cut6_2_7_us r 5 h10)
    (cut6_7_z_us r 7 2 h17)
    (cut6_0_7_us r 6 h11)
    (cut6_5_7_us r 0 h6)
    (cut0_2_6_5s r h9)
    (cut0_7_6_us r 2 h12)
    (cut0_6_z_7s r 6 h13)
    (cut0_5_6_us r 0 h16)
    (cut5_2_z_us r 0 5 h23)
    (cut5_7_z_us r 0 2 h18)
    (cut5_6_z_7s r 0 h7)
    (cut5_0_z_6s r 0 h15)

theorem seed27055 (r : Model) : Yes (asgn r) (seeds 27055) :=
  moveClause r 27055 (sparseMask 0x3d0097015d018f01ab03d107810791083d084b08a108ef0aa10c4d3129312b3131313531b131b533a133a333df37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1576 r) rfl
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
  fiveTestAlt r.q 2 7 6 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h11)
    (cut2_6_8_7s r h6)
    (cut2_0_8_6s r h8)
    (cut2_8_z_us r 8 0 h17)
    (cut7_2_z_8s r 2 h10)
    (cut7_6_z_us r 2 7 h21)
    (cut7_0_z_us r 2 6 h24)
    (cut7_8_z_us r 2 0 h16)
    (cut6_2_7_8s r h5)
    (cut6_7_z_us r 7 2 h19)
    (cut6_0_7_us r 6 h13)
    (cut6_8_7_us r 0 h7)
    (cut0_2_6_8s r h9)
    (cut0_7_6_us r 2 h14)
    (cut0_6_z_7s r 6 h15)
    (cut0_8_6_us r 0 h12)
    (cut8_2_z_us r 0 8 h22)
    (cut8_7_z_us r 0 2 h18)
    (cut8_6_z_us r 0 7 h20)
    (cut8_0_z_us r 0 6 h23)

theorem seed27056 (r : Model) : Yes (asgn r) (seeds 27056) :=
  moveClause r 27056 (sparseMask 0x97015d01e502af02c303d107810791083d084b08a108ef0a410aa1312d31373169316d31b131b533df360d360f37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq7219 r) rfl
  let h8 := neg h (eq7218 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 2 7 6 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h11)
    (cut2_6_8_7s r h6)
    (cut2_1_8_6s r h7)
    (cut2_8_z_us r 8 1 h17)
    (cut7_2_z_8s r 2 h10)
    (cut7_6_z_us r 2 7 h21)
    (cut7_1_z_us r 2 6 h24)
    (cut7_8_z_us r 2 1 h16)
    (cut6_2_7_8s r h5)
    (cut6_7_z_us r 7 2 h19)
    (cut6_1_7_us r 6 h12)
    (cut6_8_7_us r 1 h9)
    (cut1_2_6_8s r h8)
    (cut1_7_6_us r 2 h15)
    (cut1_6_z_7s r 6 h13)
    (cut1_8_6_us r 1 h14)
    (cut8_2_z_us r 1 8 h22)
    (cut8_7_z_us r 1 2 h18)
    (cut8_6_z_us r 1 7 h20)
    (cut8_1_z_us r 1 6 h23)

theorem seed27057 (r : Model) : Yes (asgn r) (seeds 27057) :=
  moveClause r 27057 (sparseMask 0x9f015d01e502af0781083d099d09cd0a4d0aa1312d314b3169316d321d322133e73639363b378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7241 r) rfl
  let h8 := neg h (eq7240 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 2 7 6 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h11)
    (cut2_6_10_7s r h6)
    (cut2_1_10_6s r h7)
    (cut2_10_z_us r 10 1 h17)
    (cut7_2_z_10s r 2 h10)
    (cut7_6_z_us r 2 7 h19)
    (cut7_1_z_us r 2 6 h20)
    (cut7_10_z_us r 2 1 h16)
    (cut6_2_7_10s r h5)
    (cut6_7_z_us r 7 2 h18)
    (cut6_1_7_us r 6 h12)
    (cut6_10_7_us r 1 h9)
    (cut1_2_6_10s r h8)
    (cut1_7_6_us r 2 h15)
    (cut1_6_z_7s r 6 h13)
    (cut1_10_6_us r 1 h14)
    (cut10_2_z_up r 1 10)
    (cut10_7_z_up r 1 2)
    (cut10_6_z_up r 1 7)
    (cut10_1_z_up r 1 6)

theorem seed27058 (r : Model) : Yes (asgn r) (seeds 27058) :=
  moveClause r 27058 (sparseMask 0x97015d03d1050f05c705db07810791083d084b08a108ef0aa10b6b31b131b532bd32bf32c932cb33df3665366737633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq7263 r) rfl
  let h8 := neg h (eq7262 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq6662 r) rfl
  let h15 := neg h (eq6660 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 7 6 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h15)
    (cut2_6_8_7s r h6)
    (cut2_4_8_6s r h8)
    (cut2_8_z_us r 8 4 h17)
    (cut7_2_z_8s r 2 h14)
    (cut7_6_z_us r 2 7 h21)
    (cut7_4_z_us r 2 6 h23)
    (cut7_8_z_us r 2 4 h16)
    (cut6_2_7_8s r h5)
    (cut6_7_z_us r 7 2 h19)
    (cut6_4_7_us r 6 h10)
    (cut6_8_7_us r 4 h9)
    (cut4_2_6_8s r h7)
    (cut4_7_6_us r 2 h13)
    (cut4_6_z_7s r 6 h11)
    (cut4_8_6_us r 4 h12)
    (cut8_2_z_us r 4 8 h24)
    (cut8_7_z_us r 4 2 h18)
    (cut8_6_z_us r 4 7 h20)
    (cut8_4_z_us r 4 6 h22)

theorem seed27059 (r : Model) : Yes (asgn r) (seeds 27059) :=
  moveClause r 27059 (sparseMask 0x9b015d03e2050f05c705ec0781079e083d0856092f09690aa10b7131e931ed32bd32c132c932cb33e33677367937773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq7272 r) rfl
  let h8 := neg h (eq7271 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq6690 r) rfl
  let h15 := neg h (eq6688 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 7 6 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_9_us r 2 h15)
    (cut2_6_9_7s r h6)
    (cut2_4_9_6s r h8)
    (cut2_9_z_us r 9 4 h17)
    (cut7_2_z_9s r 2 h14)
    (cut7_6_z_us r 2 7 h19)
    (cut7_4_z_us r 2 6 h20)
    (cut7_9_z_us r 2 4 h16)
    (cut6_2_7_9s r h5)
    (cut6_7_z_us r 7 2 h18)
    (cut6_4_7_us r 6 h10)
    (cut6_9_7_us r 4 h9)
    (cut4_2_6_9s r h7)
    (cut4_7_6_us r 2 h13)
    (cut4_6_z_7s r 6 h11)
    (cut4_9_6_us r 4 h12)
    (cut9_2_z_up r 4 9 h21)
    (cut9_7_z_up r 4 2 h24)
    (cut9_6_z_up r 4 7 h23)
    (cut9_4_z_up r 4 6 h22)

theorem seed27060 (r : Model) : Yes (asgn r) (seeds 27060) :=
  moveClause r 27060 (sparseMask 0x3bd03e2041904ea06ed0781079e07f3083d0856090109690aa10ad13143316b316f31c931cd324d328f329133e337ab37ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7426 r) rfl
  let h6 := neg h (eq7425 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6605 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 6 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 3 2 h18)
    (cut2_6_z_7s r 3 h14)
    (cut2_9_z_6s r 3 h15)
    (cut2_3_z_9s r 3 h12)
    (cut7_2_z_us r 2 3 h20)
    (cut7_6_z_us r 2 7 h19)
    (cut7_9_z_us r 2 6 h16)
    (cut7_3_z_9s r 2 h8)
    (cut6_2_7_us r 3 h13)
    (cut6_7_z_us r 7 2 h17)
    (cut6_9_7_us r 6 h7)
    (cut6_3_7_9s r h5)
    (cut9_2_z_up r 6 3 h21)
    (cut9_7_z_up r 6 2 h24)
    (cut9_6_z_up r 6 7 h23)
    (cut9_3_z_up r 6 9 h22)
    (cut3_2_9_us r 3 h11)
    (cut3_7_9_us r 2 h9)
    (cut3_6_9_7s r h6)
    (cut3_9_z_6s r 9 h10)

theorem seed27061 (r : Model) : Yes (asgn r) (seeds 27061) :=
  moveClause r 27061 (sparseMask 0x97015d03d003e207810790079e083d084a0856087308e208ee08f609010969096e0aa131b131b531f133e3366f37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq7267 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq489 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1138 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 7 6 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_8_us r 2 h11)
    (cut2_6_8_7s r h6)
    (cut2_9_8_6s r h7)
    (cut2_8_z_9s r 8 h9)
    (cut7_2_z_8s r 2 h10)
    (cut7_6_z_us r 2 7 h14)
    (cut7_9_z_us r 2 6 h12)
    (cut7_8_z_9p r 2 h22)
    (cut6_2_7_8s r h5)
    (cut6_7_z_us r 7 2 h13)
    (cut6_9_7_us r 6 h8)
    (cut6_8_7_9p r h21)
    (cut9_2_z_up r 6 8 h16)
    (cut9_7_z_up r 6 2 h20)
    (cut9_6_z_up r 6 7 h18)
    (cut9_8_z_up r 6 9 h23)
    (cut8_2_9_up r 8 h15)
    (cut8_7_9_up r 2 h19)
    (cut8_6_9_up r 7 h17)
    (cut8_9_z_up r 9 6 h24)

theorem seed27062 (r : Model) : Yes (asgn r) (seeds 27062) :=
  moveClause r 27062 (sparseMask 0x31106ed0781079e083d085609010969098109c409ca0aa131f9321d322133e33695378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7286 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq1251 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 7 6 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h10)
    (cut2_6_10_7s r h6)
    (cut2_9_10_6s r h7)
    (cut2_10_z_9s r 10 h11)
    (cut7_2_z_10s r 2 h9)
    (cut7_6_z_us r 2 7 h14)
    (cut7_9_z_us r 2 6 h12)
    (cut7_10_z_9p r 2 h18)
    (cut6_2_7_10s r h5)
    (cut6_7_z_us r 7 2 h13)
    (cut6_9_7_us r 6 h8)
    (cut6_10_7_9p r h17)
    (cut9_2_z_10p r 6)
    (cut9_7_z_up r 6 2 h16)
    (cut9_6_z_up r 6 7 h15)
    (cut9_10_z_up r 6 9)
    (cut10_2_z_up r 9 10)
    (cut10_7_z_up r 9 2)
    (cut10_6_z_up r 9 7)
    (cut10_9_z_up r 9 6)

theorem seed27063 (r : Model) : Yes (asgn r) (seeds 27063) :=
  moveClause r 27063 (sparseMask 0x97015d03ce0781078e083d0848087908e008ec097509cd09d00aa131b131b5322533e7367137633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq7268 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1137 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 7 6 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_8_us r 2 h11)
    (cut2_6_8_7s r h6)
    (cut2_10_8_6s r h7)
    (cut2_8_z_10s r 8 h9)
    (cut7_2_z_8s r 2 h10)
    (cut7_6_z_us r 2 7 h14)
    (cut7_10_z_us r 2 6 h12)
    (cut7_8_z_10p r 2 h19)
    (cut6_2_7_8s r h5)
    (cut6_7_z_us r 7 2 h13)
    (cut6_10_7_us r 6 h8)
    (cut6_8_7_10p r h18)
    (cut10_2_z_up r 6 8)
    (cut10_7_z_up r 6 2)
    (cut10_6_z_up r 6 7)
    (cut10_8_z_up r 6 10)
    (cut8_2_10_up r 8 h15)
    (cut8_7_10_up r 2 h17)
    (cut8_6_10_up r 7 h16)
    (cut8_10_z_up r 10 6 h20)

theorem seed27064 (r : Model) : Yes (asgn r) (seeds 27064) :=
  moveClause r 27064 (sparseMask 0x2f903a703bd03d1041304d9072f07810791083d084b086d08ef0aa10af9312f3261327332753277327933df365b36613663) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7261 r) rfl
  let h6 := neg h (eq7260 r) rfl
  let h7 := neg h (eq7257 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6758 r) rfl
  let h12 := neg h (eq6757 r) rfl
  let h13 := neg h (eq6748 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq921 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTest r.q 2 7 8 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_6_us r 2 h14)
    (cut2_8_6_7s r h7)
    (cut2_3_6_8s r h6)
    (cut2_6_z_us r 6 3 h20)
    (cut7_2_z_us r 2 6 h23)
    (cut7_8_z_us r 2 7 h15)
    (cut7_3_z_8s r 2 h9)
    (cut7_6_z_us r 2 3 h19)
    (cut8_2_z_us r 7 6 h22)
    (cut8_7_z_us r 7 2 h16)
    (cut8_3_z_us r 7 8 h21)
    (cut8_6_z_us r 7 3 h18)
    (cut3_2_8_6s r h5)
    (cut3_7_8_us r 2 h10)
    (cut3_8_z_7s r 8 h13)
    (cut3_6_8_us r 3 h12)
    (cut6_2_z_us r 3 6 h24)
    (cut6_7_z_us r 3 2 h17)
    (cut6_8_z_7s r 3 h8)
    (cut6_3_z_8s r 3 h11)

theorem seed27065 (r : Model) : Yes (asgn r) (seeds 27065) :=
  moveClause r 27065 (sparseMask 0x30b03d003e2051b05db05ec084b0856086d08ef08f6092f0969096e0aa10b7131e931ed32cd32db32dd32df377b38333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7494 r) rfl
  let h6 := neg h (eq7493 r) rfl
  let h7 := neg h (eq7401 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 7 8 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_9_us r 2 h13)
    (cut2_8_9_7s r h7)
    (cut2_4_9_8s r h6)
    (cut2_9_z_us r 9 4 h15)
    (cut7_2_z_9s r 2 h12)
    (cut7_8_z_us r 2 7 h16)
    (cut7_4_z_8s r 2 h9)
    (cut7_9_z_us r 2 4 h14)
    (cut8_2_z_9p r 7 h19)
    (cut8_7_z_us r 7 2 h17)
    (cut8_4_z_us r 7 8 h18)
    (cut8_9_z_up r 7 4 h24)
    (cut4_2_8_9s r h5)
    (cut4_7_8_us r 2 h10)
    (cut4_8_z_7s r 8 h11)
    (cut4_9_8_us r 4 h8)
    (cut9_2_z_up r 4 9 h20)
    (cut9_7_z_up r 4 2 h22)
    (cut9_8_z_up r 4 7 h23)
    (cut9_4_z_up r 4 8 h21)

theorem seed27066 (r : Model) : Yes (asgn r) (seeds 27066) :=
  moveClause r 27066 (sparseMask 0x3bd03d103e2052105da05ec07f3084b0856086d08ef08f609090968096e0aa10b33317731bd31d131d532df32eb32ed37d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7447 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 7 8 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 4 2 h15)
    (cut2_8_z_7s r 4 h12)
    (cut2_9_z_8s r 4 h11)
    (cut2_4_z_9s r 4 h10)
    (cut7_2_z_us r 2 4 h17)
    (cut7_8_z_us r 2 7 h13)
    (cut7_9_z_8p r 2 h23)
    (cut7_4_z_9s r 2 h6)
    (cut8_2_z_us r 7 4 h16)
    (cut8_7_z_us r 7 2 h14)
    (cut8_9_z_up r 7 8 h24)
    (cut8_4_z_9p r 7 h19)
    (cut9_2_z_up r 8 4 h18)
    (cut9_7_z_up r 8 2 h21)
    (cut9_8_z_up r 8 7 h22)
    (cut9_4_z_up r 8 9 h20)
    (cut4_2_9_us r 4 h9)
    (cut4_7_9_us r 2 h7)
    (cut4_8_9_7s r h5)
    (cut4_9_z_8s r 9 h8)

theorem seed27067 (r : Model) : Yes (asgn r) (seeds 27067) :=
  moveClause r 27067 (sparseMask 0x3bd03d1052705d807f3084b086d08ef097d09cc09d00aa10b33317731c53205320932e132fb32fd37e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 7 8 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 4 2 h15)
    (cut2_8_z_7s r 4 h12)
    (cut2_10_z_8s r 4 h11)
    (cut2_4_z_10s r 4 h10)
    (cut7_2_z_us r 2 4 h17)
    (cut7_8_z_us r 2 7 h13)
    (cut7_10_z_8p r 2 h19)
    (cut7_4_z_10s r 2 h6)
    (cut8_2_z_us r 7 4 h16)
    (cut8_7_z_us r 7 2 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut8_4_z_10p r 7 h18)
    (cut10_2_z_up r 8 4)
    (cut10_7_z_up r 8 2)
    (cut10_8_z_up r 8 7)
    (cut10_4_z_up r 8 10)
    (cut4_2_10_us r 4 h9)
    (cut4_7_10_us r 2 h7)
    (cut4_8_10_7s r h5)
    (cut4_10_z_8s r 10 h8)

theorem seed27068 (r : Model) : Yes (asgn r) (seeds 27068) :=
  moveClause r 27068 (sparseMask 0x30b03d0084b086d08ef090f0966097d09cc09d00aa131e931ed3229377b3841) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7500 r) rfl
  let h6 := neg h (eq7401 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq1145 r) rfl
  let h11 := neg h (eq1063 r) rfl
  let h12 := pos h (eq489 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1255 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 2 7 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_9_us r 2 h9)
    (cut2_8_9_7s r h6)
    (cut2_10_9_8s r h5)
    (cut2_9_z_10s r 9 h7)
    (cut7_2_z_9s r 2 h8)
    (cut7_8_z_us r 2 7 h10)
    (cut7_10_z_8p r 2 h14)
    (cut7_9_z_10p r 2 h13)
    (cut8_2_z_9p r 7 h12)
    (cut8_7_z_us r 7 2 h11)
    (cut8_10_z_up r 7 8 h15)
    (cut8_9_z_10p r 7)
    (cut10_2_z_up r 8 9)
    (cut10_7_z_up r 8 2)
    (cut10_8_z_up r 8 7)
    (cut10_9_z_up r 8 10)
    (cut9_2_10_up r 9)
    (cut9_7_10_up r 2)
    (cut9_8_10_up r 7)
    (cut9_10_z_up r 10 8)

theorem seed27069 (r : Model) : Yes (asgn r) (seeds 27069) :=
  moveClause r 27069 (sparseMask 0x37503bd03e2041904ea056305c705ec07f3081b0856090509690aa10adf0b33318131c931cd326332833285328f329132cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6803 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq444 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 9 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_z_us r 4 2 h16)
    (cut2_9_z_7s r 4 h13)
    (cut2_3_z_9s r 4 h12)
    (cut2_4_z_us r 4 3 h18)
    (cut7_2_z_us r 2 4 h19)
    (cut7_9_z_us r 2 7 h14)
    (cut7_3_z_9s r 2 h6)
    (cut7_4_z_us r 2 3 h17)
    (cut9_2_z_up r 7 4 h21)
    (cut9_7_z_up r 7 2 h24)
    (cut9_3_z_up r 7 9 h22)
    (cut9_4_z_up r 7 3 h23)
    (cut3_2_9_us r 4 h11)
    (cut3_7_9_us r 2 h7)
    (cut3_9_z_7s r 9 h10)
    (cut3_4_9_us r 3 h9)
    (cut4_2_z_us r 3 4 h20)
    (cut4_7_z_us r 3 2 h15)
    (cut4_9_z_7s r 3 h5)
    (cut4_3_z_9s r 3 h8)

theorem seed27070 (r : Model) : Yes (asgn r) (seeds 27070) :=
  moveClause r 27070 (sparseMask 0x2f903a703bd03e2041904ea072f0781079e083d0856090509690aa10af9312f3263328b328d328f329133e3365d36733675) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7270 r) rfl
  let h6 := neg h (eq7269 r) rfl
  let h7 := neg h (eq7258 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6770 r) rfl
  let h12 := neg h (eq6769 r) rfl
  let h13 := neg h (eq6749 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 9 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_6_us r 2 h14)
    (cut2_9_6_7s r h7)
    (cut2_3_6_9s r h6)
    (cut2_6_z_us r 6 3 h18)
    (cut7_2_z_us r 2 6 h19)
    (cut7_9_z_us r 2 7 h15)
    (cut7_3_z_9s r 2 h9)
    (cut7_6_z_us r 2 3 h17)
    (cut9_2_z_up r 7 6 h21)
    (cut9_7_z_up r 7 2 h24)
    (cut9_3_z_up r 7 9 h22)
    (cut9_6_z_up r 7 3 h23)
    (cut3_2_9_6s r h5)
    (cut3_7_9_us r 2 h10)
    (cut3_9_z_7s r 9 h13)
    (cut3_6_9_us r 3 h12)
    (cut6_2_z_us r 3 6 h20)
    (cut6_7_z_us r 3 2 h16)
    (cut6_9_z_7s r 3 h8)
    (cut6_3_z_9s r 3 h11)

theorem seed27071 (r : Model) : Yes (asgn r) (seeds 27071) :=
  moveClause r 27071 (sparseMask 0x30503d103e2041904d804ea084b085608a108ef08f609050969096e0aa10b0b31b131b53263328f329132933767382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7492 r) rfl
  let h6 := neg h (eq7491 r) rfl
  let h7 := neg h (eq7391 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 7 9 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h13)
    (cut2_9_8_7s r h7)
    (cut2_3_8_9s r h6)
    (cut2_8_z_us r 8 3 h16)
    (cut7_2_z_8s r 2 h12)
    (cut7_9_z_us r 2 7 h14)
    (cut7_3_z_9s r 2 h9)
    (cut7_8_z_us r 2 3 h15)
    (cut9_2_z_up r 7 8 h19)
    (cut9_7_z_up r 7 2 h22)
    (cut9_3_z_up r 7 9 h21)
    (cut9_8_z_up r 7 3 h23)
    (cut3_2_9_8s r h5)
    (cut3_7_9_us r 2 h10)
    (cut3_9_z_7s r 9 h11)
    (cut3_8_9_us r 3 h8)
    (cut8_2_z_us r 3 8 h18)
    (cut8_7_z_us r 3 2 h17)
    (cut8_9_z_up r 3 7 h24)
    (cut8_3_z_9p r 3 h20)

theorem seed27072 (r : Model) : Yes (asgn r) (seeds 27072) :=
  moveClause r 27072 (sparseMask 0x311041904ea085609050969099d09cd0aa10b15321d32213263328f32913295379138b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq7412 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 9 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h13)
    (cut2_9_10_7s r h7)
    (cut2_3_10_9s r h6)
    (cut2_10_z_us r 10 3 h15)
    (cut7_2_z_10s r 2 h12)
    (cut7_9_z_us r 2 7 h16)
    (cut7_3_z_9s r 2 h9)
    (cut7_10_z_us r 2 3 h14)
    (cut9_2_z_10p r 7)
    (cut9_7_z_up r 7 2 h18)
    (cut9_3_z_up r 7 9 h17)
    (cut9_10_z_up r 7 3)
    (cut3_2_9_10s r h5)
    (cut3_7_9_us r 2 h10)
    (cut3_9_z_7s r 9 h11)
    (cut3_10_9_us r 3 h8)
    (cut10_2_z_up r 3 10)
    (cut10_7_z_up r 3 2)
    (cut10_9_z_up r 3 7)
    (cut10_3_z_up r 3 9)

theorem seed27073 (r : Model) : Yes (asgn r) (seeds 27073) :=
  moveClause r 27073 (sparseMask 0x30503d103e2052105da05ec084b085608a108ef08f609050969096e0aa10b6b31b131b532cf32eb32ed32ef376738333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7494 r) rfl
  let h6 := neg h (eq7493 r) rfl
  let h7 := neg h (eq7391 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 7 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h13)
    (cut2_9_8_7s r h7)
    (cut2_4_8_9s r h6)
    (cut2_8_z_us r 8 4 h16)
    (cut7_2_z_8s r 2 h12)
    (cut7_9_z_us r 2 7 h14)
    (cut7_4_z_9s r 2 h9)
    (cut7_8_z_us r 2 4 h15)
    (cut9_2_z_up r 7 8 h19)
    (cut9_7_z_up r 7 2 h22)
    (cut9_4_z_up r 7 9 h21)
    (cut9_8_z_up r 7 4 h23)
    (cut4_2_9_8s r h5)
    (cut4_7_9_us r 2 h10)
    (cut4_9_z_7s r 9 h11)
    (cut4_8_9_us r 4 h8)
    (cut8_2_z_us r 4 8 h18)
    (cut8_7_z_us r 4 2 h17)
    (cut8_9_z_up r 4 7 h24)
    (cut8_4_z_9p r 4 h20)

theorem seed27074 (r : Model) : Yes (asgn r) (seeds 27074) :=
  moveClause r 27074 (sparseMask 0x311052105ec085609050969099d09cd0aa10b75321d322132cf32eb32ed32f1379138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq7412 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h13)
    (cut2_9_10_7s r h7)
    (cut2_4_10_9s r h6)
    (cut2_10_z_us r 10 4 h15)
    (cut7_2_z_10s r 2 h12)
    (cut7_9_z_us r 2 7 h16)
    (cut7_4_z_9s r 2 h9)
    (cut7_10_z_us r 2 4 h14)
    (cut9_2_z_10p r 7)
    (cut9_7_z_up r 7 2 h18)
    (cut9_4_z_up r 7 9 h17)
    (cut9_10_z_up r 7 4)
    (cut4_2_9_10s r h5)
    (cut4_7_9_us r 2 h10)
    (cut4_9_z_7s r 9 h11)
    (cut4_10_9_us r 4 h8)
    (cut10_2_z_up r 4 10)
    (cut10_7_z_up r 4 2)
    (cut10_9_z_up r 4 7)
    (cut10_4_z_up r 4 9)

theorem seed27075 (r : Model) : Yes (asgn r) (seeds 27075) :=
  moveClause r 27075 (sparseMask 0x311061b06d0085609050969097109cd0aa1310d321d3221335b337d337f3387379138bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq7412 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h13)
    (cut2_9_10_7s r h7)
    (cut2_5_10_9s r h6)
    (cut2_10_z_5s r 10 h14)
    (cut7_2_z_10s r 2 h12)
    (cut7_9_z_us r 2 7 h16)
    (cut7_5_z_9s r 2 h9)
    (cut7_10_z_us r 2 5 h15)
    (cut9_2_z_10p r 7)
    (cut9_7_z_up r 7 2 h18)
    (cut9_5_z_up r 7 9 h17)
    (cut9_10_z_up r 7 5)
    (cut5_2_9_10s r h5)
    (cut5_7_9_us r 2 h10)
    (cut5_9_z_7s r 9 h11)
    (cut5_10_9_us r 5 h8)
    (cut10_2_z_up r 5 10)
    (cut10_7_z_up r 5 2)
    (cut10_9_z_up r 5 7)
    (cut10_5_z_up r 5 9)

theorem seed27076 (r : Model) : Yes (asgn r) (seeds 27076) :=
  moveClause r 27076 (sparseMask 0x31106f9079e085609050969097509cd0aa1314d321d322133e333f933fb3403379138c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq7412 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h13)
    (cut2_9_10_7s r h7)
    (cut2_6_10_9s r h6)
    (cut2_10_z_6s r 10 h14)
    (cut7_2_z_10s r 2 h12)
    (cut7_9_z_us r 2 7 h16)
    (cut7_6_z_9s r 2 h9)
    (cut7_10_z_us r 2 6 h15)
    (cut9_2_z_10p r 7)
    (cut9_7_z_up r 7 2 h18)
    (cut9_6_z_up r 7 9 h17)
    (cut9_10_z_up r 7 6)
    (cut6_2_9_10s r h5)
    (cut6_7_9_us r 2 h10)
    (cut6_9_z_7s r 9 h11)
    (cut6_10_9_us r 6 h8)
    (cut10_2_z_up r 6 10)
    (cut10_7_z_up r 6 2)
    (cut10_9_z_up r 6 7)
    (cut10_6_z_up r 6 9)

theorem seed27077 (r : Model) : Yes (asgn r) (seeds 27077) :=
  moveClause r 27077 (sparseMask 0x3bd03d003e2051b05da05ec07f3084a0856087308ee08f609050969096e0aa10b3331813199319d31f132db32dd32ef37cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7441 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6650 r) rfl
  let h11 := neg h (eq6648 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 7 9 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 4 2 h14)
    (cut2_9_z_7s r 4 h12)
    (cut2_8_z_9s r 4 h9)
    (cut2_4_z_8s r 4 h11)
    (cut7_2_z_us r 2 4 h15)
    (cut7_9_z_us r 2 7 h13)
    (cut7_8_z_9p r 2 h22)
    (cut7_4_z_8s r 2 h7)
    (cut9_2_z_up r 7 4 h17)
    (cut9_7_z_up r 7 2 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut9_4_z_up r 7 8 h19)
    (cut8_2_9_up r 4 h16)
    (cut8_7_9_up r 2 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut8_4_9_up r 8 h18)
    (cut4_2_8_us r 4 h10)
    (cut4_7_8_us r 2 h8)
    (cut4_9_8_7s r h5)
    (cut4_8_z_9s r 8 h6)

theorem seed27078 (r : Model) : Yes (asgn r) (seeds 27078) :=
  moveClause r 27078 (sparseMask 0x311084a0856087308ee08f609050969096e097d09cc0aa131c5321d3221379138c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq7412 r) rfl
  let h7 := neg h (eq6716 r) rfl
  let h8 := neg h (eq6714 r) rfl
  let h9 := neg h (eq6670 r) rfl
  let h10 := neg h (eq1206 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTest r.q 2 7 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h8)
    (cut2_9_10_7s r h6)
    (cut2_8_10_9s r h5)
    (cut2_10_z_8s r 10 h9)
    (cut7_2_z_10s r 2 h7)
    (cut7_9_z_us r 2 7 h10)
    (cut7_8_z_9p r 2 h13)
    (cut7_10_z_8p r 2 h16)
    (cut9_2_z_10p r 7)
    (cut9_7_z_up r 7 2 h12)
    (cut9_8_z_up r 7 9 h14)
    (cut9_10_z_up r 7 8)
    (cut8_2_9_10p r )
    (cut8_7_9_up r 2 h11)
    (cut8_9_z_up r 9 7 h15)
    (cut8_10_9_up r 8)
    (cut10_2_z_up r 8 10)
    (cut10_7_z_up r 8 2)
    (cut10_9_z_up r 8 7)
    (cut10_8_z_up r 8 9)

theorem seed27079 (r : Model) : Yes (asgn r) (seeds 27079) :=
  moveClause r 27079 (sparseMask 0x3bd03e2052707f3085609050969098109ca0aa10b33318131f93205320932f132fb32fd37e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7454 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 7 9 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 4 2 h14)
    (cut2_9_z_7s r 4 h12)
    (cut2_10_z_9s r 4 h11)
    (cut2_4_z_10s r 4 h10)
    (cut7_2_z_us r 2 4 h15)
    (cut7_9_z_us r 2 7 h13)
    (cut7_10_z_9p r 2 h18)
    (cut7_4_z_10s r 2 h6)
    (cut9_2_z_up r 7 4 h16)
    (cut9_7_z_up r 7 2 h17)
    (cut9_10_z_up r 7 9)
    (cut9_4_z_10p r 7)
    (cut10_2_z_up r 9 4)
    (cut10_7_z_up r 9 2)
    (cut10_9_z_up r 9 7)
    (cut10_4_z_up r 9 10)
    (cut4_2_10_us r 4 h9)
    (cut4_7_10_us r 2 h7)
    (cut4_9_10_7s r h5)
    (cut4_10_z_9s r 10 h8)

theorem seed27080 (r : Model) : Yes (asgn r) (seeds 27080) :=
  moveClause r 27080 (sparseMask 0x2f303bd03e20621085609050969098109ca0aa130ef320d3211338733913393355f358137fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq7148 r) rfl
  let h7 := neg h (eq7131 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6563 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 7 9 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_5_us r 2 h13)
    (cut2_9_5_7s r h7)
    (cut2_10_5_9s r h6)
    (cut2_5_z_10s r 5 h12)
    (cut7_2_z_us r 2 5 h15)
    (cut7_9_z_us r 2 7 h14)
    (cut7_10_z_9p r 2 h18)
    (cut7_5_z_10s r 2 h8)
    (cut9_2_z_up r 7 5 h16)
    (cut9_7_z_up r 7 2 h17)
    (cut9_10_z_up r 7 9)
    (cut9_5_z_10p r 7)
    (cut10_2_z_up r 9 5)
    (cut10_7_z_up r 9 2)
    (cut10_9_z_up r 9 7)
    (cut10_5_z_up r 9 10)
    (cut5_2_10_us r 5 h11)
    (cut5_7_10_us r 2 h9)
    (cut5_9_10_7s r h5)
    (cut5_10_z_9s r 10 h10)

theorem seed27081 (r : Model) : Yes (asgn r) (seeds 27081) :=
  moveClause r 27081 (sparseMask 0x37503bd041f056305c707f3081b097909cd0aa10adf0b33318b31fd32013265329b329d32a732a932d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6804 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq691 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq444 r) rfl
  fiveTest r.q 2 7 10 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_z_us r 4 2 h16)
    (cut2_10_z_7s r 4 h13)
    (cut2_3_z_10s r 4 h12)
    (cut2_4_z_us r 4 3 h18)
    (cut7_2_z_us r 2 4 h19)
    (cut7_10_z_us r 2 7 h14)
    (cut7_3_z_10s r 2 h6)
    (cut7_4_z_us r 2 3 h17)
    (cut10_2_z_up r 7 4)
    (cut10_7_z_up r 7 2)
    (cut10_3_z_up r 7 10)
    (cut10_4_z_up r 7 3)
    (cut3_2_10_us r 4 h11)
    (cut3_7_10_us r 2 h7)
    (cut3_10_z_7s r 10 h10)
    (cut3_4_10_us r 3 h9)
    (cut4_2_z_us r 3 4 h20)
    (cut4_7_z_us r 3 2 h15)
    (cut4_10_z_7s r 3 h5)
    (cut4_3_z_10s r 3 h8)

theorem seed27082 (r : Model) : Yes (asgn r) (seeds 27082) :=
  moveClause r 27082 (sparseMask 0x2f3038f03bd041f065506af082d097909cd0aa10aed30ef3265329f32a132a732a9335f356135833585) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7150 r) rfl
  let h6 := neg h (eq7149 r) rfl
  let h7 := neg h (eq7132 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6750 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 2 7 10 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_5_us r 2 h14)
    (cut2_10_5_7s r h7)
    (cut2_3_5_10s r h6)
    (cut2_5_z_us r 5 3 h18)
    (cut7_2_z_us r 2 5 h19)
    (cut7_10_z_us r 2 7 h15)
    (cut7_3_z_10s r 2 h9)
    (cut7_5_z_us r 2 3 h17)
    (cut10_2_z_up r 7 5)
    (cut10_7_z_up r 7 2)
    (cut10_3_z_up r 7 10)
    (cut10_5_z_up r 7 3)
    (cut3_2_10_5s r h5)
    (cut3_7_10_us r 2 h10)
    (cut3_10_z_7s r 10 h13)
    (cut3_5_10_us r 3 h12)
    (cut5_2_z_us r 3 5 h20)
    (cut5_7_z_us r 3 2 h16)
    (cut5_10_z_7s r 3 h8)
    (cut5_3_z_10s r 3 h11)

theorem seed27083 (r : Model) : Yes (asgn r) (seeds 27083) :=
  moveClause r 27083 (sparseMask 0x2f903a703bd041f072f0781083d097909cd0aa10af9312f326532a332a532a732a933e7365f36853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7279 r) rfl
  let h6 := neg h (eq7278 r) rfl
  let h7 := neg h (eq7259 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6782 r) rfl
  let h12 := neg h (eq6781 r) rfl
  let h13 := neg h (eq6750 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 7 10 3 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_6_us r 2 h14)
    (cut2_10_6_7s r h7)
    (cut2_3_6_10s r h6)
    (cut2_6_z_us r 6 3 h18)
    (cut7_2_z_us r 2 6 h19)
    (cut7_10_z_us r 2 7 h15)
    (cut7_3_z_10s r 2 h9)
    (cut7_6_z_us r 2 3 h17)
    (cut10_2_z_up r 7 6)
    (cut10_7_z_up r 7 2)
    (cut10_3_z_up r 7 10)
    (cut10_6_z_up r 7 3)
    (cut3_2_10_6s r h5)
    (cut3_7_10_us r 2 h10)
    (cut3_10_z_7s r 10 h13)
    (cut3_6_10_us r 3 h12)
    (cut6_2_z_us r 3 6 h20)
    (cut6_7_z_us r 3 2 h16)
    (cut6_10_z_7s r 3 h8)
    (cut6_3_z_10s r 3 h11)

theorem seed27084 (r : Model) : Yes (asgn r) (seeds 27084) :=
  moveClause r 27084 (sparseMask 0x30503d1041f04d6084b08a108ef097909cd09d00aa10b0b31b131b5326532a732a932ab376938433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq7392 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 7 10 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h13)
    (cut2_10_8_7s r h7)
    (cut2_3_8_10s r h6)
    (cut2_8_z_us r 8 3 h16)
    (cut7_2_z_8s r 2 h12)
    (cut7_10_z_us r 2 7 h14)
    (cut7_3_z_10s r 2 h9)
    (cut7_8_z_us r 2 3 h15)
    (cut10_2_z_up r 7 8)
    (cut10_7_z_up r 7 2)
    (cut10_3_z_up r 7 10)
    (cut10_8_z_up r 7 3)
    (cut3_2_10_8s r h5)
    (cut3_7_10_us r 2 h10)
    (cut3_10_z_7s r 10 h11)
    (cut3_8_10_us r 3 h8)
    (cut8_2_z_us r 3 8 h18)
    (cut8_7_z_us r 3 2 h17)
    (cut8_10_z_up r 3 7 h20)
    (cut8_3_z_10p r 3 h19)

theorem seed27085 (r : Model) : Yes (asgn r) (seeds 27085) :=
  moveClause r 27085 (sparseMask 0x30b03e205270856092f0969097909cd0aa10b7131e931ed32d132fb32fd3301377d38bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq7402 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_9_us r 2 h13)
    (cut2_10_9_7s r h7)
    (cut2_4_9_10s r h6)
    (cut2_9_z_us r 9 4 h16)
    (cut7_2_z_9s r 2 h12)
    (cut7_10_z_us r 2 7 h14)
    (cut7_4_z_10s r 2 h9)
    (cut7_9_z_us r 2 4 h15)
    (cut10_2_z_up r 7 9)
    (cut10_7_z_up r 7 2)
    (cut10_4_z_up r 7 10)
    (cut10_9_z_up r 7 4)
    (cut4_2_10_9s r h5)
    (cut4_7_10_us r 2 h10)
    (cut4_10_z_7s r 10 h11)
    (cut4_9_10_us r 4 h8)
    (cut9_2_z_up r 4 9 h17)
    (cut9_7_z_up r 4 2 h18)
    (cut9_10_z_up r 4 7)
    (cut9_4_z_10p r 4)

theorem seed27086 (r : Model) : Yes (asgn r) (seeds 27086) :=
  moveClause r 27086 (sparseMask 0x2f303bd060906af06ff097909cd0aa130ef3123312732193341338b338d33e7340734093561358b36fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7337 r) rfl
  let h6 := neg h (eq7153 r) rfl
  let h7 := neg h (eq7132 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6898 r) rfl
  let h12 := neg h (eq6897 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6712 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6563 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 7 10 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_5_us r 2 h17)
    (cut2_10_5_7s r h7)
    (cut2_6_5_10s r h6)
    (cut2_5_z_6s r 5 h16)
    (cut7_2_z_us r 2 5 h20)
    (cut7_10_z_us r 2 7 h18)
    (cut7_6_z_10s r 2 h8)
    (cut7_5_z_us r 2 6 h19)
    (cut10_2_z_up r 7 5)
    (cut10_7_z_up r 7 2)
    (cut10_6_z_up r 7 10)
    (cut10_5_z_up r 7 6)
    (cut6_2_10_us r 5 h14)
    (cut6_7_10_us r 2 h9)
    (cut6_10_z_7s r 10 h10)
    (cut6_5_10_us r 6 h11)
    (cut5_2_6_us r 5 h15)
    (cut5_7_6_us r 2 h13)
    (cut5_10_6_7s r h5)
    (cut5_6_z_10s r 6 h12)

theorem seed27087 (r : Model) : Yes (asgn r) (seeds 27087) :=
  moveClause r 27087 (sparseMask 0x30b03e206ff085609010969097909cd0aa1314331e931ed33e7340734093411377d38c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq7402 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6943 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_9_us r 2 h13)
    (cut2_10_9_7s r h7)
    (cut2_6_9_10s r h6)
    (cut2_9_z_6s r 9 h14)
    (cut7_2_z_9s r 2 h12)
    (cut7_10_z_us r 2 7 h15)
    (cut7_6_z_10s r 2 h9)
    (cut7_9_z_us r 2 6 h16)
    (cut10_2_z_up r 7 9)
    (cut10_7_z_up r 7 2)
    (cut10_6_z_up r 7 10)
    (cut10_9_z_up r 7 6)
    (cut6_2_10_9s r h5)
    (cut6_7_10_us r 2 h10)
    (cut6_10_z_7s r 10 h11)
    (cut6_9_10_us r 6 h8)
    (cut9_2_z_up r 6 9 h17)
    (cut9_7_z_up r 6 2 h18)
    (cut9_10_z_up r 6 7)
    (cut9_6_z_10p r 6)

theorem seed27088 (r : Model) : Yes (asgn r) (seeds 27088) :=
  moveClause r 27088 (sparseMask 0x3bd03ce041304d607f30848087908ec097909cd09d00aa10ad1318b3191319532253277327932ab37a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7420 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6646 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq488 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 7 10 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 3 2 h14)
    (cut2_10_z_7s r 3 h12)
    (cut2_8_z_10s r 3 h9)
    (cut2_3_z_8s r 3 h11)
    (cut7_2_z_us r 2 3 h15)
    (cut7_10_z_us r 2 7 h13)
    (cut7_8_z_10p r 2 h19)
    (cut7_3_z_8s r 2 h7)
    (cut10_2_z_up r 7 3)
    (cut10_7_z_up r 7 2)
    (cut10_8_z_up r 7 10)
    (cut10_3_z_up r 7 8)
    (cut8_2_10_up r 3 h16)
    (cut8_7_10_up r 2 h18)
    (cut8_10_z_up r 10 7 h20)
    (cut8_3_10_up r 8 h17)
    (cut3_2_8_us r 3 h10)
    (cut3_7_8_us r 2 h8)
    (cut3_10_8_7s r h5)
    (cut3_8_z_10s r 8 h6)

theorem seed27089 (r : Model) : Yes (asgn r) (seeds 27089) :=
  moveClause r 27089 (sparseMask 0x30b03e208480856087908ec09090968097909cd09d00aa131bd31e931ed377d38c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq7402 r) rfl
  let h7 := neg h (eq6690 r) rfl
  let h8 := neg h (eq6688 r) rfl
  let h9 := neg h (eq6666 r) rfl
  let h10 := neg h (eq1256 r) rfl
  let h11 := pos h (eq498 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 2 7 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_9_us r 2 h8)
    (cut2_10_9_7s r h6)
    (cut2_8_9_10s r h5)
    (cut2_9_z_8s r 9 h9)
    (cut7_2_z_9s r 2 h7)
    (cut7_10_z_us r 2 7 h10)
    (cut7_8_z_10p r 2 h14)
    (cut7_9_z_8p r 2 h15)
    (cut10_2_z_up r 7 9)
    (cut10_7_z_up r 7 2)
    (cut10_8_z_up r 7 10)
    (cut10_9_z_up r 7 8)
    (cut8_2_10_9p r )
    (cut8_7_10_up r 2 h12)
    (cut8_10_z_up r 10 7 h16)
    (cut8_9_10_up r 8)
    (cut9_2_z_up r 8 9 h11)
    (cut9_7_z_up r 8 2 h13)
    (cut9_10_z_up r 8 7)
    (cut9_8_z_10p r 8)

theorem seed27090 (r : Model) : Yes (asgn r) (seeds 27090) :=
  moveClause r 27090 (sparseMask 0x3bd041907f3090f0966097909cd0aa10ad1318b31c931cd3229328f329132ad37b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7428 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6674 r) rfl
  let h11 := neg h (eq6672 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 2 7 10 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 3 2 h14)
    (cut2_10_z_7s r 3 h12)
    (cut2_9_z_10s r 3 h9)
    (cut2_3_z_9s r 3 h11)
    (cut7_2_z_us r 2 3 h15)
    (cut7_10_z_us r 2 7 h13)
    (cut7_9_z_10p r 2 h16)
    (cut7_3_z_9s r 2 h7)
    (cut10_2_z_up r 7 3)
    (cut10_7_z_up r 7 2)
    (cut10_9_z_up r 7 10)
    (cut10_3_z_up r 7 9)
    (cut9_2_10_up r 3)
    (cut9_7_10_up r 2)
    (cut9_10_z_up r 10 7)
    (cut9_3_10_up r 9)
    (cut3_2_9_us r 3 h10)
    (cut3_7_9_us r 2 h8)
    (cut3_10_9_7s r h5)
    (cut3_9_z_10s r 9 h6)

theorem seed27091 (r : Model) : Yes (asgn r) (seeds 27091) :=
  moveClause r 27091 (sparseMask 0x3bd052107f3090f0966097909cd0aa10b33318b31d131d5322932eb32ed330137d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7448 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 2 7 10 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 4 2 h14)
    (cut2_10_z_7s r 4 h12)
    (cut2_9_z_10s r 4 h9)
    (cut2_4_z_9s r 4 h11)
    (cut7_2_z_us r 2 4 h15)
    (cut7_10_z_us r 2 7 h13)
    (cut7_9_z_10p r 2 h16)
    (cut7_4_z_9s r 2 h7)
    (cut10_2_z_up r 7 4)
    (cut10_7_z_up r 7 2)
    (cut10_9_z_up r 7 10)
    (cut10_4_z_up r 7 9)
    (cut9_2_10_up r 4)
    (cut9_7_10_up r 2)
    (cut9_10_z_up r 10 7)
    (cut9_4_10_up r 9)
    (cut4_2_9_us r 4 h10)
    (cut4_7_9_us r 2 h8)
    (cut4_10_9_7s r h5)
    (cut4_9_z_10s r 9 h6)

theorem seed27092 (r : Model) : Yes (asgn r) (seeds 27092) :=
  moveClause r 27092 (sparseMask 0x2f303bd061b090f0966097909cd0aa130ef31d931dd337d337f339b3561359137f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7462 r) rfl
  let h6 := neg h (eq7156 r) rfl
  let h7 := neg h (eq7132 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6563 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 2 7 10 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_5_us r 2 h13)
    (cut2_10_5_7s r h7)
    (cut2_9_5_10s r h6)
    (cut2_5_z_9s r 5 h12)
    (cut7_2_z_us r 2 5 h15)
    (cut7_10_z_us r 2 7 h14)
    (cut7_9_z_10p r 2 h16)
    (cut7_5_z_9s r 2 h9)
    (cut10_2_z_up r 7 5)
    (cut10_7_z_up r 7 2)
    (cut10_9_z_up r 7 10)
    (cut10_5_z_up r 7 9)
    (cut9_2_10_up r 5)
    (cut9_7_10_up r 2)
    (cut9_10_z_up r 10 7)
    (cut9_5_10_up r 9)
    (cut5_2_9_us r 5 h11)
    (cut5_7_9_us r 2 h10)
    (cut5_10_9_7s r h5)
    (cut5_9_z_10s r 9 h8)

theorem seed27093 (r : Model) : Yes (asgn r) (seeds 27093) :=
  moveClause r 27093 (sparseMask 0x19009301ab02af02c303bd03d107df07f3084b087d088f08ef09e10a370aa9309330993171317731793251325334133415) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq6966 r) rfl
  let h6 := neg h (eq6965 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6632 r) rfl
  let h10 := neg h (eq6631 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6520 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 2 8 0 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_7_us r 2 h10)
    (cut2_0_7_8s r h5)
    (cut2_1_7_us r 0 h7)
    (cut2_7_z_us r 7 1 h18)
    (cut8_2_z_us r 2 7 h20)
    (cut8_0_z_us r 2 8 h24)
    (cut8_1_z_us r 2 0 h22)
    (cut8_7_z_us r 2 1 h17)
    (cut0_2_8_7s r h6)
    (cut0_8_z_us r 8 2 h16)
    (cut0_1_8_us r 0 h13)
    (cut0_7_8_us r 1 h11)
    (cut1_2_z_7s r 0 h8)
    (cut1_8_z_us r 0 2 h15)
    (cut1_0_z_8s r 0 h12)
    (cut1_7_z_us r 0 1 h19)
    (cut7_2_z_us r 1 7 h21)
    (cut7_8_z_us r 1 2 h14)
    (cut7_0_z_8s r 1 h9)
    (cut7_1_z_us r 1 0 h23)

theorem seed27094 (r : Model) : Yes (asgn r) (seeds 27094) :=
  moveClause r 27094 (sparseMask 0x19008b01ab038f03d1049704d90655066d06c1087d08b308d50aa90ac10aed3097309d30d130d530f330f930fb330b330d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq6834 r) rfl
  let h6 := neg h (eq6833 r) rfl
  let h7 := neg h (eq6569 r) rfl
  let h8 := neg h (eq6568 r) rfl
  let h9 := neg h (eq6565 r) rfl
  let h10 := neg h (eq6550 r) rfl
  let h11 := neg h (eq6548 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 2 8 0 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_5_us r 2 h8)
    (cut2_0_5_8s r h5)
    (cut2_3_5_us r 0 h11)
    (cut2_5_z_us r 5 3 h19)
    (cut8_2_z_us r 2 5 h22)
    (cut8_0_z_us r 2 8 h24)
    (cut8_3_z_us r 2 0 h20)
    (cut8_5_z_us r 2 3 h17)
    (cut0_2_8_5s r h6)
    (cut0_8_z_us r 8 2 h16)
    (cut0_3_8_us r 0 h13)
    (cut0_5_8_us r 3 h9)
    (cut3_2_z_5s r 0 h10)
    (cut3_8_z_us r 0 2 h15)
    (cut3_0_z_8s r 0 h12)
    (cut3_5_z_us r 0 3 h18)
    (cut5_2_z_us r 3 5 h23)
    (cut5_8_z_us r 3 2 h14)
    (cut5_0_z_8s r 3 h7)
    (cut5_3_z_us r 3 0 h21)

theorem seed27095 (r : Model) : Yes (asgn r) (seeds 27095) :=
  moveClause r 27095 (sparseMask 0x19008b01ab038f03d1059905db0655068506c1087d08c508d50aa90b230b4d30c330c530d930dd30f330f930fb330b330d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6834 r) rfl
  let h6 := neg h (eq6833 r) rfl
  let h7 := neg h (eq6569 r) rfl
  let h8 := neg h (eq6568 r) rfl
  let h9 := neg h (eq6565 r) rfl
  let h10 := neg h (eq6554 r) rfl
  let h11 := neg h (eq6552 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 2 8 0 4 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_5_us r 2 h8)
    (cut2_0_5_8s r h5)
    (cut2_4_5_us r 0 h11)
    (cut2_5_z_us r 5 4 h19)
    (cut8_2_z_us r 2 5 h22)
    (cut8_0_z_us r 2 8 h24)
    (cut8_4_z_us r 2 0 h20)
    (cut8_5_z_us r 2 4 h17)
    (cut0_2_8_5s r h6)
    (cut0_8_z_us r 8 2 h16)
    (cut0_4_8_us r 0 h13)
    (cut0_5_8_us r 4 h9)
    (cut4_2_z_5s r 0 h10)
    (cut4_8_z_us r 0 2 h15)
    (cut4_0_z_8s r 0 h12)
    (cut4_5_z_us r 0 4 h18)
    (cut5_2_z_us r 4 5 h23)
    (cut5_8_z_us r 4 2 h14)
    (cut5_0_z_8s r 4 h7)
    (cut5_4_z_us r 4 0 h21)

theorem seed27096 (r : Model) : Yes (asgn r) (seeds 27096) :=
  moveClause r 27096 (sparseMask 0x19008b01ab03bd03d1060f06af06c1082d084b087d08ef0aa90c0b30ef30f93163316731713179330b330d335734373439) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6984 r) rfl
  let h6 := neg h (eq6983 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6834 r) rfl
  let h9 := neg h (eq6833 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1088 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 2 8 0 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_5_us r 2 h14)
    (cut2_0_5_8s r h8)
    (cut2_7_5_us r 0 h15)
    (cut2_5_z_7s r 5 h13)
    (cut8_2_z_us r 2 5 h22)
    (cut8_0_z_us r 2 8 h24)
    (cut8_7_z_us r 2 0 h18)
    (cut8_5_z_us r 2 7 h20)
    (cut0_2_8_5s r h9)
    (cut0_8_z_us r 8 2 h17)
    (cut0_7_8_us r 0 h11)
    (cut0_5_8_7s r h6)
    (cut7_2_z_us r 0 5 h23)
    (cut7_8_z_us r 0 2 h16)
    (cut7_0_z_8s r 0 h10)
    (cut7_5_z_us r 0 7 h21)
    (cut5_2_7_us r 5 h12)
    (cut5_8_7_us r 2 h7)
    (cut5_0_7_8s r h5)
    (cut5_7_z_us r 7 0 h19)

theorem seed27097 (r : Model) : Yes (asgn r) (seeds 27097) :=
  moveClause r 27097 (sparseMask 0x4b008b014501ab02c3038f03d10625065506c1087d088f08d50a4f0aa90b81307130773093309930f9319f31a335073509) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7088 r) rfl
  let h6 := neg h (eq7087 r) rfl
  let h7 := neg h (eq6653 r) rfl
  let h8 := neg h (eq6651 r) rfl
  let h9 := neg h (eq6568 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6517 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq457 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 2 8 1 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_5_us r 2 h9)
    (cut2_1_5_8s r h5)
    (cut2_0_5_us r 1 h12)
    (cut2_5_z_us r 5 0 h18)
    (cut8_2_z_us r 2 5 h20)
    (cut8_1_z_us r 2 8 h22)
    (cut8_0_z_us r 2 1 h23)
    (cut8_5_z_us r 2 0 h17)
    (cut1_2_8_5s r h6)
    (cut1_8_z_us r 8 2 h15)
    (cut1_0_8_us r 1 h10)
    (cut1_5_8_us r 0 h8)
    (cut0_2_z_5s r 1 h13)
    (cut0_8_z_us r 1 2 h16)
    (cut0_1_z_8s r 1 h11)
    (cut0_5_z_us r 1 0 h19)
    (cut5_2_z_us r 0 5 h21)
    (cut5_8_z_us r 0 2 h14)
    (cut5_1_z_8s r 0 h7)
    (cut5_0_z_us r 0 1 h24)

theorem seed27098 (r : Model) : Yes (asgn r) (seeds 27098) :=
  moveClause r 27098 (sparseMask 0x4b008f016d01ab02c303a703d10703072f0791087d088f08e30a4f0aa90bc7307d308330933099313931a731ab360d360f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7219 r) rfl
  let h6 := neg h (eq7218 r) rfl
  let h7 := neg h (eq6657 r) rfl
  let h8 := neg h (eq6655 r) rfl
  let h9 := neg h (eq6600 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6517 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 2 8 1 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_6_us r 2 h9)
    (cut2_1_6_8s r h5)
    (cut2_0_6_us r 1 h12)
    (cut2_6_z_us r 6 0 h18)
    (cut8_2_z_us r 2 6 h20)
    (cut8_1_z_us r 2 8 h22)
    (cut8_0_z_us r 2 1 h23)
    (cut8_6_z_us r 2 0 h17)
    (cut1_2_8_6s r h6)
    (cut1_8_z_us r 8 2 h15)
    (cut1_0_8_us r 1 h10)
    (cut1_6_8_us r 0 h8)
    (cut0_2_z_6s r 1 h13)
    (cut0_8_z_us r 1 2 h16)
    (cut0_1_z_8s r 1 h11)
    (cut0_6_z_us r 1 0 h19)
    (cut6_2_z_us r 0 6 h21)
    (cut6_8_z_us r 0 2 h14)
    (cut6_1_z_8s r 0 h7)
    (cut6_0_z_us r 0 1 h24)

theorem seed27099 (r : Model) : Yes (asgn r) (seeds 27099) :=
  moveClause r 27099 (sparseMask 0x4b0093018f01ab02c303bd03d107cb07f3084b087d088f08ef0a4f0aa90c0b3089308f30933099317731af31b3370f3711) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7348 r) rfl
  let h6 := neg h (eq7347 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6631 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6517 r) rfl
  let h12 := neg h (eq6515 r) rfl
  let h13 := neg h (eq6512 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 2 8 1 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_7_us r 2 h9)
    (cut2_1_7_8s r h5)
    (cut2_0_7_us r 1 h12)
    (cut2_7_z_us r 7 0 h18)
    (cut8_2_z_us r 2 7 h20)
    (cut8_1_z_us r 2 8 h22)
    (cut8_0_z_us r 2 1 h23)
    (cut8_7_z_us r 2 0 h17)
    (cut1_2_8_7s r h6)
    (cut1_8_z_us r 8 2 h15)
    (cut1_0_8_us r 1 h10)
    (cut1_7_8_us r 0 h8)
    (cut0_2_z_7s r 1 h13)
    (cut0_8_z_us r 1 2 h16)
    (cut0_1_z_8s r 1 h11)
    (cut0_7_z_us r 1 0 h19)
    (cut7_2_z_us r 0 7 h21)
    (cut7_8_z_us r 0 2 h14)
    (cut7_1_z_8s r 0 h7)
    (cut7_0_z_us r 0 1 h24)

theorem seed27100 (r : Model) : Yes (asgn r) (seeds 27100) :=
  moveClause r 27100 (sparseMask 0x4b008b02c3038f03d1049704d90655066d06c1088f08b308d509f90aa90aed30d130d530f9318f3193319f31a335073509) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7088 r) rfl
  let h6 := neg h (eq7087 r) rfl
  let h7 := neg h (eq6653 r) rfl
  let h8 := neg h (eq6651 r) rfl
  let h9 := neg h (eq6645 r) rfl
  let h10 := neg h (eq6643 r) rfl
  let h11 := neg h (eq6568 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 2 8 1 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_5_us r 2 h11)
    (cut2_1_5_8s r h5)
    (cut2_3_5_us r 1 h13)
    (cut2_5_z_us r 5 3 h19)
    (cut8_2_z_us r 2 5 h22)
    (cut8_1_z_us r 2 8 h24)
    (cut8_3_z_us r 2 1 h20)
    (cut8_5_z_us r 2 3 h17)
    (cut1_2_8_5s r h6)
    (cut1_8_z_us r 8 2 h16)
    (cut1_3_8_us r 1 h10)
    (cut1_5_8_us r 3 h8)
    (cut3_2_z_5s r 1 h12)
    (cut3_8_z_us r 1 2 h15)
    (cut3_1_z_8s r 1 h9)
    (cut3_5_z_us r 1 3 h18)
    (cut5_2_z_us r 3 5 h23)
    (cut5_8_z_us r 3 2 h14)
    (cut5_1_z_8s r 3 h7)
    (cut5_3_z_us r 3 1 h21)

theorem seed27101 (r : Model) : Yes (asgn r) (seeds 27101) :=
  moveClause r 27101 (sparseMask 0x4b008f02c303a703d104af04d9072f07450791088f08b308e309f90aa90af9311331173139318f319331a731ab360d360f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7219 r) rfl
  let h6 := neg h (eq7218 r) rfl
  let h7 := neg h (eq6657 r) rfl
  let h8 := neg h (eq6655 r) rfl
  let h9 := neg h (eq6645 r) rfl
  let h10 := neg h (eq6643 r) rfl
  let h11 := neg h (eq6600 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 2 8 1 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_6_us r 2 h11)
    (cut2_1_6_8s r h5)
    (cut2_3_6_us r 1 h13)
    (cut2_6_z_us r 6 3 h19)
    (cut8_2_z_us r 2 6 h22)
    (cut8_1_z_us r 2 8 h24)
    (cut8_3_z_us r 2 1 h20)
    (cut8_6_z_us r 2 3 h17)
    (cut1_2_8_6s r h6)
    (cut1_8_z_us r 8 2 h16)
    (cut1_3_8_us r 1 h10)
    (cut1_6_8_us r 3 h8)
    (cut3_2_z_6s r 1 h12)
    (cut3_8_z_us r 1 2 h15)
    (cut3_1_z_8s r 1 h9)
    (cut3_6_z_us r 1 3 h18)
    (cut6_2_z_us r 3 6 h23)
    (cut6_8_z_us r 3 2 h14)
    (cut6_1_z_8s r 3 h7)
    (cut6_3_z_us r 3 1 h21)

theorem seed27102 (r : Model) : Yes (asgn r) (seeds 27102) :=
  moveClause r 27102 (sparseMask 0x4b009302c303bd03d104c504d907f30807084b088f08b308ef09f90aa90b03315331573177318f319331af31b3370f3711) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7348 r) rfl
  let h6 := neg h (eq7347 r) rfl
  let h7 := neg h (eq6661 r) rfl
  let h8 := neg h (eq6659 r) rfl
  let h9 := neg h (eq6645 r) rfl
  let h10 := neg h (eq6643 r) rfl
  let h11 := neg h (eq6631 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 2 8 1 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_7_us r 2 h11)
    (cut2_1_7_8s r h5)
    (cut2_3_7_us r 1 h13)
    (cut2_7_z_us r 7 3 h19)
    (cut8_2_z_us r 2 7 h22)
    (cut8_1_z_us r 2 8 h24)
    (cut8_3_z_us r 2 1 h20)
    (cut8_7_z_us r 2 3 h17)
    (cut1_2_8_7s r h6)
    (cut1_8_z_us r 8 2 h16)
    (cut1_3_8_us r 1 h10)
    (cut1_7_8_us r 3 h8)
    (cut3_2_z_7s r 1 h12)
    (cut3_8_z_us r 1 2 h15)
    (cut3_1_z_8s r 1 h9)
    (cut3_7_z_us r 1 3 h18)
    (cut7_2_z_us r 3 7 h23)
    (cut7_8_z_us r 3 2 h14)
    (cut7_1_z_8s r 3 h7)
    (cut7_3_z_us r 3 1 h21)

theorem seed27103 (r : Model) : Yes (asgn r) (seeds 27103) :=
  moveClause r 27103 (sparseMask 0x4b008b02c3038f03d1059905db0655068506c1088f08c508d50a0d0aa90b4d30d930dd30f93197319b319f31a335073509) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7088 r) rfl
  let h6 := neg h (eq7087 r) rfl
  let h7 := neg h (eq6653 r) rfl
  let h8 := neg h (eq6651 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6568 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 2 8 1 4 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_5_us r 2 h11)
    (cut2_1_5_8s r h5)
    (cut2_4_5_us r 1 h13)
    (cut2_5_z_us r 5 4 h19)
    (cut8_2_z_us r 2 5 h22)
    (cut8_1_z_us r 2 8 h24)
    (cut8_4_z_us r 2 1 h20)
    (cut8_5_z_us r 2 4 h17)
    (cut1_2_8_5s r h6)
    (cut1_8_z_us r 8 2 h16)
    (cut1_4_8_us r 1 h10)
    (cut1_5_8_us r 4 h8)
    (cut4_2_z_5s r 1 h12)
    (cut4_8_z_us r 1 2 h15)
    (cut4_1_z_8s r 1 h9)
    (cut4_5_z_us r 1 4 h18)
    (cut5_2_z_us r 4 5 h23)
    (cut5_8_z_us r 4 2 h14)
    (cut5_1_z_8s r 4 h7)
    (cut5_4_z_us r 4 1 h21)

theorem seed27104 (r : Model) : Yes (asgn r) (seeds 27104) :=
  moveClause r 27104 (sparseMask 0x4b008f02c303a703d105b105db072f075b0791088f08c508e30a0d0aa90b59311b311f31393197319b31a731ab360d360f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7219 r) rfl
  let h6 := neg h (eq7218 r) rfl
  let h7 := neg h (eq6657 r) rfl
  let h8 := neg h (eq6655 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6600 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 2 8 1 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_6_us r 2 h11)
    (cut2_1_6_8s r h5)
    (cut2_4_6_us r 1 h13)
    (cut2_6_z_us r 6 4 h19)
    (cut8_2_z_us r 2 6 h22)
    (cut8_1_z_us r 2 8 h24)
    (cut8_4_z_us r 2 1 h20)
    (cut8_6_z_us r 2 4 h17)
    (cut1_2_8_6s r h6)
    (cut1_8_z_us r 8 2 h16)
    (cut1_4_8_us r 1 h10)
    (cut1_6_8_us r 4 h8)
    (cut4_2_z_6s r 1 h12)
    (cut4_8_z_us r 1 2 h15)
    (cut4_1_z_8s r 1 h9)
    (cut4_6_z_us r 1 4 h18)
    (cut6_2_z_us r 4 6 h23)
    (cut6_8_z_us r 4 2 h14)
    (cut6_1_z_8s r 4 h7)
    (cut6_4_z_us r 4 1 h21)

theorem seed27105 (r : Model) : Yes (asgn r) (seeds 27105) :=
  moveClause r 27105 (sparseMask 0x4b008f02c303a703d1069b06c106e7076f0791088f08d508e30a1d0aa930e5312331273139319f31a331ab3513360d360f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7219 r) rfl
  let h6 := neg h (eq7218 r) rfl
  let h7 := neg h (eq7093 r) rfl
  let h8 := neg h (eq6657 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6600 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 2 8 1 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_6_us r 2 h11)
    (cut2_1_6_8s r h5)
    (cut2_5_6_us r 1 h13)
    (cut2_6_z_5s r 6 h14)
    (cut8_2_z_us r 2 6 h22)
    (cut8_1_z_us r 2 8 h24)
    (cut8_5_z_us r 2 1 h20)
    (cut8_6_z_us r 2 5 h18)
    (cut1_2_8_6s r h6)
    (cut1_8_z_us r 8 2 h17)
    (cut1_5_8_us r 1 h10)
    (cut1_6_8_5s r h7)
    (cut5_2_z_6s r 1 h12)
    (cut5_8_z_us r 1 2 h16)
    (cut5_1_z_8s r 1 h9)
    (cut5_6_z_us r 1 5 h19)
    (cut6_2_z_us r 5 6 h23)
    (cut6_8_z_us r 5 2 h15)
    (cut6_1_z_8s r 5 h8)
    (cut6_5_z_us r 5 1 h21)

theorem seed27106 (r : Model) : Yes (asgn r) (seeds 27106) :=
  moveClause r 27106 (sparseMask 0x4b009302c303bd03d106af06c107b1082d084b088f08d508ef0a1d0aa930ef316331673177319f31a331b33515370f3711) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7348 r) rfl
  let h6 := neg h (eq7347 r) rfl
  let h7 := neg h (eq7094 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6631 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 2 8 1 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_7_us r 2 h11)
    (cut2_1_7_8s r h5)
    (cut2_5_7_us r 1 h13)
    (cut2_7_z_5s r 7 h14)
    (cut8_2_z_us r 2 7 h22)
    (cut8_1_z_us r 2 8 h24)
    (cut8_5_z_us r 2 1 h20)
    (cut8_7_z_us r 2 5 h18)
    (cut1_2_8_7s r h6)
    (cut1_8_z_us r 8 2 h17)
    (cut1_5_8_us r 1 h10)
    (cut1_7_8_5s r h7)
    (cut5_2_z_7s r 1 h12)
    (cut5_8_z_us r 1 2 h16)
    (cut5_1_z_8s r 1 h9)
    (cut5_7_z_us r 1 5 h19)
    (cut7_2_z_us r 5 7 h23)
    (cut7_8_z_us r 5 2 h15)
    (cut7_1_z_8s r 5 h8)
    (cut7_5_z_us r 5 1 h21)

theorem seed27107 (r : Model) : Yes (asgn r) (seeds 27107) :=
  moveClause r 27107 (sparseMask 0x4b009302c303bd03d10781079107b5083d084b088f08e308ef0a2b0aa9312f316b316f317731a731ab31b3361d370f3711) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7348 r) rfl
  let h6 := neg h (eq7347 r) rfl
  let h7 := neg h (eq7226 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6631 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 2 8 1 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_7_us r 2 h11)
    (cut2_1_7_8s r h5)
    (cut2_6_7_us r 1 h13)
    (cut2_7_z_6s r 7 h14)
    (cut8_2_z_us r 2 7 h22)
    (cut8_1_z_us r 2 8 h24)
    (cut8_6_z_us r 2 1 h20)
    (cut8_7_z_us r 2 6 h18)
    (cut1_2_8_7s r h6)
    (cut1_8_z_us r 8 2 h17)
    (cut1_6_8_us r 1 h10)
    (cut1_7_8_6s r h7)
    (cut6_2_z_7s r 1 h12)
    (cut6_8_z_us r 1 2 h16)
    (cut6_1_z_8s r 1 h9)
    (cut6_7_z_us r 1 6 h19)
    (cut7_2_z_us r 6 7 h23)
    (cut7_8_z_us r 6 2 h15)
    (cut7_1_z_8s r 6 h8)
    (cut7_6_z_us r 6 1 h21)

theorem seed27108 (r : Model) : Yes (asgn r) (seeds 27108) :=
  moveClause r 27108 (sparseMask 0x4b009302ae02c302d403d103e207c1084a0856088f08ee08f60969096e0a490aa93177318131bb31e931ed370f37113813) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7348 r) rfl
  let h7 := neg h (eq7347 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 8 1 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_7_us r 2 h12)
    (cut2_1_7_8s r h6)
    (cut2_9_7_us r 1 h11)
    (cut2_7_z_9s r 7 h9)
    (cut8_2_z_us r 2 7 h15)
    (cut8_1_z_us r 2 8 h16)
    (cut8_9_z_up r 2 1 h24)
    (cut8_7_z_9p r 2 h20)
    (cut1_2_8_7s r h7)
    (cut1_8_z_us r 8 2 h14)
    (cut1_9_8_us r 1 h10)
    (cut1_7_8_9s r h5)
    (cut9_2_z_up r 1 7 h19)
    (cut9_8_z_up r 1 2 h23)
    (cut9_1_z_up r 1 8 h18)
    (cut9_7_z_up r 1 9 h21)
    (cut7_2_9_us r 7 h8)
    (cut7_8_9_up r 2 h22)
    (cut7_1_9_8p r h17)
    (cut7_9_z_us r 9 1 h13)

theorem seed27109 (r : Model) : Yes (asgn r) (seeds 27109) :=
  moveClause r 27109 (sparseMask 0x4b008b02c303d1062106be088f09bf09d00a4d0aa930f9310d31c3320d321133973507350938233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7088 r) rfl
  let h8 := neg h (eq7087 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 8 1 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_5_us r 2 h14)
    (cut2_1_5_8s r h7)
    (cut2_10_5_us r 1 h13)
    (cut2_5_z_10s r 5 h11)
    (cut8_2_z_us r 2 5 h17)
    (cut8_1_z_us r 2 8 h18)
    (cut8_10_z_up r 2 1 h20)
    (cut8_5_z_10p r 2 h19)
    (cut1_2_8_5s r h8)
    (cut1_8_z_us r 8 2 h16)
    (cut1_10_8_us r 1 h12)
    (cut1_5_8_10s r h6)
    (cut10_2_z_up r 1 5)
    (cut10_8_z_up r 1 2)
    (cut10_1_z_up r 1 8)
    (cut10_5_z_up r 1 10)
    (cut5_2_10_us r 5 h10)
    (cut5_8_10_us r 2 h9)
    (cut5_1_10_8s r h5)
    (cut5_10_z_us r 10 1 h15)

theorem seed27110 (r : Model) : Yes (asgn r) (seeds 27110) :=
  moveClause r 27110 (sparseMask 0x4b008f02c303d106ff078e088f09c709d00a4d0aa93139314d31c332153219340d360d360f38273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7219 r) rfl
  let h8 := neg h (eq7218 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 8 1 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_6_us r 2 h14)
    (cut2_1_6_8s r h7)
    (cut2_10_6_us r 1 h13)
    (cut2_6_z_10s r 6 h11)
    (cut8_2_z_us r 2 6 h17)
    (cut8_1_z_us r 2 8 h18)
    (cut8_10_z_up r 2 1 h20)
    (cut8_6_z_10p r 2 h19)
    (cut1_2_8_6s r h8)
    (cut1_8_z_us r 8 2 h16)
    (cut1_10_8_us r 1 h12)
    (cut1_6_8_10s r h6)
    (cut10_2_z_up r 1 6)
    (cut10_8_z_up r 1 2)
    (cut10_1_z_up r 1 8)
    (cut10_6_z_up r 1 10)
    (cut6_2_10_us r 6 h10)
    (cut6_8_10_us r 2 h9)
    (cut6_1_10_8s r h5)
    (cut6_10_z_us r 10 1 h15)

theorem seed27111 (r : Model) : Yes (asgn r) (seeds 27111) :=
  moveClause r 27111 (sparseMask 0x4b009302ac02c303d107c70848088f08ec09cd09d00a4d0aa93177318b31c3321d3221370f3711382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7348 r) rfl
  let h7 := neg h (eq7347 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 8 1 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_7_us r 2 h12)
    (cut2_1_7_8s r h6)
    (cut2_10_7_us r 1 h11)
    (cut2_7_z_10s r 7 h9)
    (cut8_2_z_us r 2 7 h15)
    (cut8_1_z_us r 2 8 h16)
    (cut8_10_z_up r 2 1 h20)
    (cut8_7_z_10p r 2 h18)
    (cut1_2_8_7s r h7)
    (cut1_8_z_us r 8 2 h14)
    (cut1_10_8_us r 1 h10)
    (cut1_7_8_10s r h5)
    (cut10_2_z_up r 1 7)
    (cut10_8_z_up r 1 2)
    (cut10_1_z_up r 1 8)
    (cut10_7_z_up r 1 10)
    (cut7_2_10_us r 7 h8)
    (cut7_8_10_up r 2 h19)
    (cut7_1_10_8p r h17)
    (cut7_10_z_us r 10 1 h13)

theorem seed27112 (r : Model) : Yes (asgn r) (seeds 27112) :=
  moveClause r 27112 (sparseMask 0x4b009b02c303d0088f090f09d00a4d0aa931c331f131f9322937ff3801382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq7468 r) rfl
  let h7 := neg h (eq7467 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1097 r) rfl
  let h13 := neg h (eq355 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 8 1 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_9_us r 2 h10)
    (cut2_1_9_8s r h6)
    (cut2_10_9_us r 1 h9)
    (cut2_9_z_10s r 9 h8)
    (cut8_2_z_9p r 2 h14)
    (cut8_1_z_us r 2 8 h13)
    (cut8_10_z_up r 2 1 h15)
    (cut8_9_z_10p r 2)
    (cut1_2_8_9s r h7)
    (cut1_8_z_us r 8 2 h12)
    (cut1_10_8_us r 1 h11)
    (cut1_9_8_10s r h5)
    (cut10_2_z_up r 1 9)
    (cut10_8_z_up r 1 2)
    (cut10_1_z_up r 1 8)
    (cut10_9_z_up r 1 10)
    (cut9_2_10_up r 9)
    (cut9_8_10_up r 2)
    (cut9_1_10_up r 8)
    (cut9_10_z_up r 10 1)

theorem seed27113 (r : Model) : Yes (asgn r) (seeds 27113) :=
  moveClause r 27113 (sparseMask 0x8f00d1016d01ab03a703d104d90703072f0791087d08b308e309e90aa90bc7307d30833097309d31393273327536613663) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7261 r) rfl
  let h6 := neg h (eq7260 r) rfl
  let h7 := neg h (eq6758 r) rfl
  let h8 := neg h (eq6757 r) rfl
  let h9 := neg h (eq6600 r) rfl
  let h10 := neg h (eq6522 r) rfl
  let h11 := neg h (eq6519 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 2 8 3 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_6_us r 2 h9)
    (cut2_3_6_8s r h6)
    (cut2_0_6_us r 3 h12)
    (cut2_6_z_us r 6 0 h18)
    (cut8_2_z_us r 2 6 h21)
    (cut8_3_z_us r 2 8 h20)
    (cut8_0_z_us r 2 3 h23)
    (cut8_6_z_us r 2 0 h17)
    (cut3_2_8_6s r h5)
    (cut3_8_z_us r 8 2 h15)
    (cut3_0_8_us r 3 h10)
    (cut3_6_8_us r 0 h8)
    (cut0_2_z_6s r 3 h13)
    (cut0_8_z_us r 3 2 h16)
    (cut0_3_z_8s r 3 h11)
    (cut0_6_z_us r 3 0 h19)
    (cut6_2_z_us r 0 6 h22)
    (cut6_8_z_us r 0 2 h14)
    (cut6_3_z_8s r 0 h7)
    (cut6_0_z_us r 0 3 h24)

theorem seed27114 (r : Model) : Yes (asgn r) (seeds 27114) :=
  moveClause r 27114 (sparseMask 0x9300d1018f01ab03bd03d104d907cb07f3084b087d08b308ef09e90aa90c0b3089308f3097309d31773277327937573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1543 r) rfl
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
  fiveTestAlt r.q 2 8 3 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_7_us r 2 h9)
    (cut2_3_7_8s r h6)
    (cut2_0_7_us r 3 h12)
    (cut2_7_z_us r 7 0 h18)
    (cut8_2_z_us r 2 7 h21)
    (cut8_3_z_us r 2 8 h20)
    (cut8_0_z_us r 2 3 h23)
    (cut8_7_z_us r 2 0 h17)
    (cut3_2_8_7s r h5)
    (cut3_8_z_us r 8 2 h15)
    (cut3_0_8_us r 3 h10)
    (cut3_7_8_us r 0 h8)
    (cut0_2_z_7s r 3 h13)
    (cut0_8_z_us r 3 2 h16)
    (cut0_3_z_8s r 3 h11)
    (cut0_7_z_us r 3 0 h19)
    (cut7_2_z_us r 0 7 h22)
    (cut7_8_z_us r 0 2 h14)
    (cut7_3_z_8s r 0 h7)
    (cut7_0_z_us r 0 3 h24)

theorem seed27115 (r : Model) : Yes (asgn r) (seeds 27115) :=
  moveClause r 27115 (sparseMask 0x9f00d102c303ce04d9088f08b30991099d09d00a4d0aa90ac3318f31933225327d3297329938433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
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
  fiveTestAlt r.q 2 8 3 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h10)
    (cut2_3_10_8s r h6)
    (cut2_1_10_us r 3 h7)
    (cut2_10_z_us r 10 1 h13)
    (cut8_2_z_10p r 2 h19)
    (cut8_3_z_us r 2 8 h17)
    (cut8_1_z_us r 2 3 h18)
    (cut8_10_z_up r 2 1 h20)
    (cut3_2_8_10s r h5)
    (cut3_8_z_us r 8 2 h15)
    (cut3_1_8_us r 3 h11)
    (cut3_10_8_us r 1 h9)
    (cut1_2_z_10s r 3 h8)
    (cut1_8_z_us r 3 2 h16)
    (cut1_3_z_8s r 3 h12)
    (cut1_10_z_us r 3 1 h14)
    (cut10_2_z_up r 1 10)
    (cut10_8_z_up r 1 2)
    (cut10_3_z_up r 1 8)
    (cut10_1_z_up r 1 3)

theorem seed27116 (r : Model) : Yes (asgn r) (seeds 27116) :=
  moveClause r 27116 (sparseMask 0x9b00d103d003e204d904ea05db05ec08b308c508f6092f094b096e0aa90adf0b7131d131d531f1326b326d327b382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7492 r) rfl
  let h6 := neg h (eq7491 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 8 3 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_9_us r 2 h10)
    (cut2_3_9_8s r h6)
    (cut2_4_9_us r 3 h12)
    (cut2_9_z_us r 9 4 h14)
    (cut8_2_z_9p r 2 h19)
    (cut8_3_z_us r 2 8 h18)
    (cut8_4_z_us r 2 3 h17)
    (cut8_9_z_up r 2 4 h24)
    (cut3_2_8_9s r h5)
    (cut3_8_z_us r 8 2 h16)
    (cut3_4_8_us r 3 h9)
    (cut3_9_8_us r 4 h7)
    (cut4_2_z_9s r 3 h11)
    (cut4_8_z_us r 3 2 h15)
    (cut4_3_z_8s r 3 h8)
    (cut4_9_z_us r 3 4 h13)
    (cut9_2_z_up r 4 9 h20)
    (cut9_8_z_up r 4 2 h23)
    (cut9_3_z_up r 4 8 h21)
    (cut9_4_z_up r 4 3 h22)

theorem seed27117 (r : Model) : Yes (asgn r) (seeds 27117) :=
  moveClause r 27117 (sparseMask 0x31103ce041304d905db08b308c5099d09b509d00aa90adf0b75320532093225326b326d327d38433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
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
  fiveTest r.q 2 8 3 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h10)
    (cut2_3_10_8s r h6)
    (cut2_4_10_us r 3 h12)
    (cut2_10_z_us r 10 4 h14)
    (cut8_2_z_10p r 2 h19)
    (cut8_3_z_us r 2 8 h18)
    (cut8_4_z_us r 2 3 h17)
    (cut8_10_z_up r 2 4 h20)
    (cut3_2_8_10s r h5)
    (cut3_8_z_us r 8 2 h16)
    (cut3_4_8_us r 3 h9)
    (cut3_10_8_us r 4 h7)
    (cut4_2_z_10s r 3 h11)
    (cut4_8_z_us r 3 2 h15)
    (cut4_3_z_8s r 3 h8)
    (cut4_10_z_us r 3 4 h13)
    (cut10_2_z_up r 4 10)
    (cut10_8_z_up r 4 2)
    (cut10_3_z_up r 4 8)
    (cut10_4_z_up r 4 3)

theorem seed27118 (r : Model) : Yes (asgn r) (seeds 27118) :=
  moveClause r 27118 (sparseMask 0x9f00d103ce04d905db08b308c5099d09b509d00aa90adf0b75320532093225326b326d327d38433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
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
  fiveTestAlt r.q 2 8 3 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h10)
    (cut2_3_10_8s r h6)
    (cut2_4_10_us r 3 h12)
    (cut2_10_z_us r 10 4 h14)
    (cut8_2_z_10p r 2 h19)
    (cut8_3_z_us r 2 8 h18)
    (cut8_4_z_us r 2 3 h17)
    (cut8_10_z_up r 2 4 h20)
    (cut3_2_8_10s r h5)
    (cut3_8_z_us r 8 2 h16)
    (cut3_4_8_us r 3 h9)
    (cut3_10_8_us r 4 h7)
    (cut4_2_z_10s r 3 h11)
    (cut4_8_z_us r 3 2 h15)
    (cut4_3_z_8s r 3 h8)
    (cut4_10_z_us r 3 4 h13)
    (cut10_2_z_up r 4 10)
    (cut10_8_z_up r 4 2)
    (cut10_3_z_up r 4 8)
    (cut10_4_z_up r 4 3)

theorem seed27119 (r : Model) : Yes (asgn r) (seeds 27119) :=
  moveClause r 27119 (sparseMask 0x30b03d003e2041304d904ea06c106d008b308d508f608fd0957096e0aa90aed310331d931dd31f1326f327135b3382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7492 r) rfl
  let h6 := neg h (eq7491 r) rfl
  let h7 := neg h (eq7173 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 3 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_9_us r 2 h10)
    (cut2_3_9_8s r h6)
    (cut2_5_9_us r 3 h12)
    (cut2_9_z_5s r 9 h13)
    (cut8_2_z_9p r 2 h19)
    (cut8_3_z_us r 2 8 h18)
    (cut8_5_z_us r 2 3 h17)
    (cut8_9_z_up r 2 5 h24)
    (cut3_2_8_9s r h5)
    (cut3_8_z_us r 8 2 h16)
    (cut3_5_8_us r 3 h9)
    (cut3_9_8_5s r h7)
    (cut5_2_z_9s r 3 h11)
    (cut5_8_z_us r 3 2 h15)
    (cut5_3_z_8s r 3 h8)
    (cut5_9_z_us r 3 5 h14)
    (cut9_2_z_up r 5 9 h20)
    (cut9_8_z_up r 5 2 h23)
    (cut9_3_z_up r 5 8 h21)
    (cut9_5_z_up r 5 3 h22)

theorem seed27120 (r : Model) : Yes (asgn r) (seeds 27120) :=
  moveClause r 27120 (sparseMask 0x31103ce041304d906c108b308d5097109bf09d00aa90aed310d320d32113225326f327135b538433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq7174 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 3 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h10)
    (cut2_3_10_8s r h6)
    (cut2_5_10_us r 3 h12)
    (cut2_10_z_5s r 10 h13)
    (cut8_2_z_10p r 2 h19)
    (cut8_3_z_us r 2 8 h18)
    (cut8_5_z_us r 2 3 h17)
    (cut8_10_z_up r 2 5 h20)
    (cut3_2_8_10s r h5)
    (cut3_8_z_us r 8 2 h16)
    (cut3_5_8_us r 3 h9)
    (cut3_10_8_5s r h7)
    (cut5_2_z_10s r 3 h11)
    (cut5_8_z_us r 3 2 h15)
    (cut5_3_z_8s r 3 h8)
    (cut5_10_z_us r 3 5 h14)
    (cut10_2_z_up r 5 10)
    (cut10_8_z_up r 5 2)
    (cut10_3_z_up r 5 8)
    (cut10_5_z_up r 5 3)

theorem seed27121 (r : Model) : Yes (asgn r) (seeds 27121) :=
  moveClause r 27121 (sparseMask 0x3a703d1041304d9050f05b105db072f075b079108a108b308e30aa90af90b33311b311f319131953273327532bf36a536a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7295 r) rfl
  let h6 := neg h (eq7294 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6646 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTest r.q 2 8 3 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 4 2 h16)
    (cut2_3_z_8s r 4 h11)
    (cut2_6_z_us r 4 3 h19)
    (cut2_4_z_6s r 4 h13)
    (cut8_2_z_us r 2 4 h23)
    (cut8_3_z_us r 2 8 h22)
    (cut8_6_z_us r 2 3 h17)
    (cut8_4_z_us r 2 6 h20)
    (cut3_2_8_us r 4 h10)
    (cut3_8_z_us r 8 2 h15)
    (cut3_6_8_us r 3 h9)
    (cut3_4_8_6s r h6)
    (cut6_2_z_us r 3 4 h24)
    (cut6_8_z_us r 3 2 h14)
    (cut6_3_z_8s r 3 h8)
    (cut6_4_z_us r 3 6 h21)
    (cut4_2_6_us r 4 h12)
    (cut4_8_6_us r 2 h7)
    (cut4_3_6_8s r h5)
    (cut4_6_z_us r 6 3 h18)

theorem seed27122 (r : Model) : Yes (asgn r) (seeds 27122) :=
  moveClause r 27122 (sparseMask 0x31103ce041304d9079108b308e3097509c709d00aa90af9314d3215321932253273327536b138433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq7300 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 3 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h10)
    (cut2_3_10_8s r h6)
    (cut2_6_10_us r 3 h12)
    (cut2_10_z_6s r 10 h13)
    (cut8_2_z_10p r 2 h19)
    (cut8_3_z_us r 2 8 h18)
    (cut8_6_z_us r 2 3 h17)
    (cut8_10_z_up r 2 6 h20)
    (cut3_2_8_10s r h5)
    (cut3_8_z_us r 8 2 h16)
    (cut3_6_8_us r 3 h9)
    (cut3_10_8_6s r h7)
    (cut6_2_z_10s r 3 h11)
    (cut6_8_z_us r 3 2 h15)
    (cut6_3_z_8s r 3 h8)
    (cut6_10_z_us r 3 6 h14)
    (cut10_2_z_up r 6 10)
    (cut10_8_z_up r 6 2)
    (cut10_3_z_up r 6 8)
    (cut10_6_z_up r 6 3)

theorem seed27123 (r : Model) : Yes (asgn r) (seeds 27123) :=
  moveClause r 27123 (sparseMask 0x30b03d003e2041304d904ea084b085608b308ef08f609050969096e0aa90b03318131e931ed31f132773279379f382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7492 r) rfl
  let h6 := neg h (eq7491 r) rfl
  let h7 := neg h (eq7419 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6688 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 3 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_9_us r 2 h10)
    (cut2_3_9_8s r h6)
    (cut2_7_9_us r 3 h12)
    (cut2_9_z_7s r 9 h13)
    (cut8_2_z_9p r 2 h19)
    (cut8_3_z_us r 2 8 h18)
    (cut8_7_z_us r 2 3 h17)
    (cut8_9_z_up r 2 7 h24)
    (cut3_2_8_9s r h5)
    (cut3_8_z_us r 8 2 h16)
    (cut3_7_8_us r 3 h9)
    (cut3_9_8_7s r h7)
    (cut7_2_z_9s r 3 h11)
    (cut7_8_z_us r 3 2 h15)
    (cut7_3_z_8s r 3 h8)
    (cut7_9_z_us r 3 7 h14)
    (cut9_2_z_up r 7 9 h20)
    (cut9_8_z_up r 7 2 h23)
    (cut9_3_z_up r 7 8 h21)
    (cut9_7_z_up r 7 3 h22)

theorem seed27124 (r : Model) : Yes (asgn r) (seeds 27124) :=
  moveClause r 27124 (sparseMask 0x9b00d103d003e204d904ea084b085608b308ef08f609050969096e0aa90b03318131e931ed31f132773279379f382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7492 r) rfl
  let h6 := neg h (eq7491 r) rfl
  let h7 := neg h (eq7419 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6688 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 8 3 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_9_us r 2 h10)
    (cut2_3_9_8s r h6)
    (cut2_7_9_us r 3 h12)
    (cut2_9_z_7s r 9 h13)
    (cut8_2_z_9p r 2 h19)
    (cut8_3_z_us r 2 8 h18)
    (cut8_7_z_us r 2 3 h17)
    (cut8_9_z_up r 2 7 h24)
    (cut3_2_8_9s r h5)
    (cut3_8_z_us r 8 2 h16)
    (cut3_7_8_us r 3 h9)
    (cut3_9_8_7s r h7)
    (cut7_2_z_9s r 3 h11)
    (cut7_8_z_us r 3 2 h15)
    (cut7_3_z_8s r 3 h8)
    (cut7_9_z_us r 3 7 h14)
    (cut9_2_z_up r 7 9 h20)
    (cut9_8_z_up r 7 2 h23)
    (cut9_3_z_up r 7 8 h21)
    (cut9_7_z_up r 7 3 h22)

theorem seed27125 (r : Model) : Yes (asgn r) (seeds 27125) :=
  moveClause r 27125 (sparseMask 0x31103ce041304d9084b08b308ef097909cd09d00aa90b03318b321d322132253277327937a138433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq7420 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6716 r) rfl
  let h12 := neg h (eq6714 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 3 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h10)
    (cut2_3_10_8s r h6)
    (cut2_7_10_us r 3 h12)
    (cut2_10_z_7s r 10 h13)
    (cut8_2_z_10p r 2 h19)
    (cut8_3_z_us r 2 8 h18)
    (cut8_7_z_us r 2 3 h17)
    (cut8_10_z_up r 2 7 h20)
    (cut3_2_8_10s r h5)
    (cut3_8_z_us r 8 2 h16)
    (cut3_7_8_us r 3 h9)
    (cut3_10_8_7s r h7)
    (cut7_2_z_10s r 3 h11)
    (cut7_8_z_us r 3 2 h15)
    (cut7_3_z_8s r 3 h8)
    (cut7_10_z_us r 3 7 h14)
    (cut10_2_z_up r 7 10)
    (cut10_8_z_up r 7 2)
    (cut10_3_z_up r 7 8)
    (cut10_7_z_up r 7 3)

theorem seed27126 (r : Model) : Yes (asgn r) (seeds 27126) :=
  moveClause r 27126 (sparseMask 0x3d103e2041304d904ea052105da05ec08a108b308f6092f094b096e0aa90b110b333191319531d131d5327b32ef38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 3 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 4 2 h16)
    (cut2_3_z_8s r 4 h12)
    (cut2_9_z_us r 4 3 h14)
    (cut2_4_z_9s r 4 h10)
    (cut8_2_z_us r 2 4 h18)
    (cut8_3_z_us r 2 8 h17)
    (cut8_9_z_up r 2 3 h24)
    (cut8_4_z_9p r 2 h21)
    (cut3_2_8_us r 4 h11)
    (cut3_8_z_us r 8 2 h15)
    (cut3_9_8_us r 3 h8)
    (cut3_4_8_9s r h6)
    (cut9_2_z_up r 3 4 h19)
    (cut9_8_z_up r 3 2 h23)
    (cut9_3_z_up r 3 8 h20)
    (cut9_4_z_up r 3 9 h22)
    (cut4_2_9_us r 4 h9)
    (cut4_8_9_us r 2 h7)
    (cut4_3_9_8s r h5)
    (cut4_9_z_us r 9 3 h13)

theorem seed27127 (r : Model) : Yes (asgn r) (seeds 27127) :=
  moveClause r 27127 (sparseMask 0x2f303d103e2041304d904ea061b06c006d008b308f60957096e0aa90b1130f9310331d931dd327b338335633565385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7514 r) rfl
  let h6 := neg h (eq7513 r) rfl
  let h7 := neg h (eq7134 r) rfl
  let h8 := neg h (eq7133 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 3 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_5_us r 2 h14)
    (cut2_3_5_8s r h8)
    (cut2_9_5_us r 3 h13)
    (cut2_5_z_9s r 5 h12)
    (cut8_2_z_us r 2 5 h18)
    (cut8_3_z_us r 2 8 h17)
    (cut8_9_z_up r 2 3 h24)
    (cut8_5_z_9p r 2 h21)
    (cut3_2_8_5s r h7)
    (cut3_8_z_us r 8 2 h16)
    (cut3_9_8_us r 3 h10)
    (cut3_5_8_9s r h6)
    (cut9_2_z_up r 3 5 h19)
    (cut9_8_z_up r 3 2 h23)
    (cut9_3_z_up r 3 8 h20)
    (cut9_5_z_up r 3 9 h22)
    (cut5_2_9_us r 5 h11)
    (cut5_8_9_us r 2 h9)
    (cut5_3_9_8s r h5)
    (cut5_9_z_us r 9 3 h15)

theorem seed27128 (r : Model) : Yes (asgn r) (seeds 27128) :=
  moveClause r 27128 (sparseMask 0x31103ce041304d904ea08b308f6096e09810aa90b1131f932253229327b384338453865) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq7502 r) rfl
  let h7 := neg h (eq7501 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq488 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 3 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h10)
    (cut2_3_10_8s r h7)
    (cut2_9_10_us r 3 h9)
    (cut2_10_z_9s r 10 h11)
    (cut8_2_z_10p r 2 h14)
    (cut8_3_z_us r 2 8 h13)
    (cut8_9_z_up r 2 3 h17)
    (cut8_10_z_9p r 2)
    (cut3_2_8_10s r h6)
    (cut3_8_z_us r 8 2 h12)
    (cut3_9_8_us r 3 h8)
    (cut3_10_8_9s r h5)
    (cut9_2_z_10p r 3)
    (cut9_8_z_up r 3 2 h16)
    (cut9_3_z_up r 3 8 h15)
    (cut9_10_z_up r 3 9)
    (cut10_2_z_up r 9 10)
    (cut10_8_z_up r 9 2)
    (cut10_3_z_up r 9 8)
    (cut10_9_z_up r 9 3)

theorem seed27129 (r : Model) : Yes (asgn r) (seeds 27129) :=
  moveClause r 27129 (sparseMask 0x3d1041304d9052705d808a108b3099d09b509d00aa90b150b333191319532053209327d32ff38673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq661 r) rfl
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
  fiveTest r.q 2 8 3 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 4 2 h16)
    (cut2_3_z_8s r 4 h12)
    (cut2_10_z_us r 4 3 h14)
    (cut2_4_z_10s r 4 h10)
    (cut8_2_z_us r 2 4 h18)
    (cut8_3_z_us r 2 8 h17)
    (cut8_10_z_up r 2 3 h20)
    (cut8_4_z_10p r 2 h19)
    (cut3_2_8_us r 4 h11)
    (cut3_8_z_us r 8 2 h15)
    (cut3_10_8_us r 3 h8)
    (cut3_4_8_10s r h6)
    (cut10_2_z_up r 3 4)
    (cut10_8_z_up r 3 2)
    (cut10_3_z_up r 3 8)
    (cut10_4_z_up r 3 10)
    (cut4_2_10_us r 4 h9)
    (cut4_8_10_us r 2 h7)
    (cut4_3_10_8s r h5)
    (cut4_10_z_us r 10 3 h13)

theorem seed27130 (r : Model) : Yes (asgn r) (seeds 27130) :=
  moveClause r 27130 (sparseMask 0x2f303d1041304d9062106be08b309bf09d00aa90b1530f9310d320d3211327d339735633565386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq7134 r) rfl
  let h8 := neg h (eq7133 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 3 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_5_us r 2 h14)
    (cut2_3_5_8s r h8)
    (cut2_10_5_us r 3 h13)
    (cut2_5_z_10s r 5 h12)
    (cut8_2_z_us r 2 5 h18)
    (cut8_3_z_us r 2 8 h17)
    (cut8_10_z_up r 2 3 h20)
    (cut8_5_z_10p r 2 h19)
    (cut3_2_8_5s r h7)
    (cut3_8_z_us r 8 2 h16)
    (cut3_10_8_us r 3 h10)
    (cut3_5_8_10s r h6)
    (cut10_2_z_up r 3 5)
    (cut10_8_z_up r 3 2)
    (cut10_3_z_up r 3 8)
    (cut10_5_z_up r 3 10)
    (cut5_2_10_us r 5 h11)
    (cut5_8_10_us r 2 h9)
    (cut5_3_10_8s r h5)
    (cut5_10_z_us r 10 3 h15)

theorem seed27131 (r : Model) : Yes (asgn r) (seeds 27131) :=
  moveClause r 27131 (sparseMask 0x30b03d0041304d908b3090f09d00aa90b1531f131f93229327d382f38313875) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7492 r) rfl
  let h7 := neg h (eq7491 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 3 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_9_us r 2 h11)
    (cut2_3_9_8s r h7)
    (cut2_10_9_us r 3 h10)
    (cut2_9_z_10s r 9 h9)
    (cut8_2_z_9p r 2 h14)
    (cut8_3_z_us r 2 8 h13)
    (cut8_10_z_up r 2 3 h15)
    (cut8_9_z_10p r 2)
    (cut3_2_8_9s r h6)
    (cut3_8_z_us r 8 2 h12)
    (cut3_10_8_us r 3 h8)
    (cut3_9_8_10s r h5)
    (cut10_2_z_up r 3 9)
    (cut10_8_z_up r 3 2)
    (cut10_3_z_up r 3 8)
    (cut10_9_z_up r 3 10)
    (cut9_2_10_up r 9)
    (cut9_8_10_up r 2)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)

theorem seed27132 (r : Model) : Yes (asgn r) (seeds 27132) :=
  moveClause r 27132 (sparseMask 0x9b00d103d004d908b3090f09d00aa90b1531f131f93229327d382f38313875) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7526 r) rfl
  let h6 := neg h (eq7492 r) rfl
  let h7 := neg h (eq7491 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 8 3 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_9_us r 2 h11)
    (cut2_3_9_8s r h7)
    (cut2_10_9_us r 3 h10)
    (cut2_9_z_10s r 9 h9)
    (cut8_2_z_9p r 2 h14)
    (cut8_3_z_us r 2 8 h13)
    (cut8_10_z_up r 2 3 h15)
    (cut8_9_z_10p r 2)
    (cut3_2_8_9s r h6)
    (cut3_8_z_us r 8 2 h12)
    (cut3_10_8_us r 3 h8)
    (cut3_9_8_10s r h5)
    (cut10_2_z_up r 3 9)
    (cut10_8_z_up r 3 2)
    (cut10_3_z_up r 3 8)
    (cut10_9_z_up r 3 10)
    (cut9_2_10_up r 9)
    (cut9_8_10_up r 2)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)

theorem seed27133 (r : Model) : Yes (asgn r) (seeds 27133) :=
  moveClause r 27133 (sparseMask 0x8b010b014501ab038f03d105db0625065506c1087d08c508d509fd0aa90b813071307730c330c530f932d332d535673569) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq135 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1474 r) rfl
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
  fiveTestAlt r.q 2 8 4 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_5_us r 2 h9)
    (cut2_4_5_8s r h6)
    (cut2_0_5_us r 4 h12)
    (cut2_5_z_us r 5 0 h18)
    (cut8_2_z_us r 2 5 h21)
    (cut8_4_z_us r 2 8 h20)
    (cut8_0_z_us r 2 4 h23)
    (cut8_5_z_us r 2 0 h17)
    (cut4_2_8_5s r h5)
    (cut4_8_z_us r 8 2 h15)
    (cut4_0_8_us r 4 h10)
    (cut4_5_8_us r 0 h8)
    (cut0_2_z_5s r 4 h13)
    (cut0_8_z_us r 4 2 h16)
    (cut0_4_z_8s r 4 h11)
    (cut0_5_z_us r 4 0 h19)
    (cut5_2_z_us r 0 5 h22)
    (cut5_8_z_us r 0 2 h14)
    (cut5_4_z_8s r 0 h7)
    (cut5_0_z_us r 0 4 h24)

theorem seed27134 (r : Model) : Yes (asgn r) (seeds 27134) :=
  moveClause r 27134 (sparseMask 0x8f010b016d01ab03a703d105db0703072f0791087d08c508e309fd0aa90bc7307d308330c330c5313932d732d936653667) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq135 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7263 r) rfl
  let h6 := neg h (eq7262 r) rfl
  let h7 := neg h (eq6808 r) rfl
  let h8 := neg h (eq6807 r) rfl
  let h9 := neg h (eq6600 r) rfl
  let h10 := neg h (eq6542 r) rfl
  let h11 := neg h (eq6541 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 2 8 4 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_6_us r 2 h9)
    (cut2_4_6_8s r h6)
    (cut2_0_6_us r 4 h12)
    (cut2_6_z_us r 6 0 h18)
    (cut8_2_z_us r 2 6 h21)
    (cut8_4_z_us r 2 8 h20)
    (cut8_0_z_us r 2 4 h23)
    (cut8_6_z_us r 2 0 h17)
    (cut4_2_8_6s r h5)
    (cut4_8_z_us r 8 2 h15)
    (cut4_0_8_us r 4 h10)
    (cut4_6_8_us r 0 h8)
    (cut0_2_z_6s r 4 h13)
    (cut0_8_z_us r 4 2 h16)
    (cut0_4_z_8s r 4 h11)
    (cut0_6_z_us r 4 0 h19)
    (cut6_2_z_us r 0 6 h22)
    (cut6_8_z_us r 0 2 h14)
    (cut6_4_z_8s r 0 h7)
    (cut6_0_z_us r 0 4 h24)

theorem seed27135 (r : Model) : Yes (asgn r) (seeds 27135) :=
  moveClause r 27135 (sparseMask 0x30b03d003e204d904ea051b05db05ec08b308c508f6092f093d096e0aa90b110b4131c931cd31f1326b326d32df38333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7494 r) rfl
  let h6 := neg h (eq7493 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 4 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_9_us r 2 h10)
    (cut2_4_9_8s r h6)
    (cut2_3_9_us r 4 h12)
    (cut2_9_z_us r 9 3 h14)
    (cut8_2_z_9p r 2 h19)
    (cut8_4_z_us r 2 8 h17)
    (cut8_3_z_us r 2 4 h18)
    (cut8_9_z_up r 2 3 h24)
    (cut4_2_8_9s r h5)
    (cut4_8_z_us r 8 2 h15)
    (cut4_3_8_us r 4 h8)
    (cut4_9_8_us r 3 h7)
    (cut3_2_z_9s r 4 h11)
    (cut3_8_z_us r 4 2 h16)
    (cut3_4_z_8s r 4 h9)
    (cut3_9_z_us r 4 3 h13)
    (cut9_2_z_up r 3 9 h20)
    (cut9_8_z_up r 3 2 h23)
    (cut9_4_z_up r 3 8 h22)
    (cut9_3_z_up r 3 4 h21)

theorem seed27136 (r : Model) : Yes (asgn r) (seeds 27136) :=
  moveClause r 27136 (sparseMask 0x31103ce04d9051b05db08b308c5099d09a909d00aa90b150b4131fd32013225326b326d32e138473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7504 r) rfl
  let h6 := neg h (eq7503 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 4 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h10)
    (cut2_4_10_8s r h6)
    (cut2_3_10_us r 4 h12)
    (cut2_10_z_us r 10 3 h14)
    (cut8_2_z_10p r 2 h19)
    (cut8_4_z_us r 2 8 h17)
    (cut8_3_z_us r 2 4 h18)
    (cut8_10_z_up r 2 3 h20)
    (cut4_2_8_10s r h5)
    (cut4_8_z_us r 8 2 h15)
    (cut4_3_8_us r 4 h8)
    (cut4_10_8_us r 3 h7)
    (cut3_2_z_10s r 4 h11)
    (cut3_8_z_us r 4 2 h16)
    (cut3_4_z_8s r 4 h9)
    (cut3_10_z_us r 4 3 h13)
    (cut10_2_z_up r 3 10)
    (cut10_8_z_up r 3 2)
    (cut10_4_z_up r 3 8)
    (cut10_3_z_up r 3 4)

theorem seed27137 (r : Model) : Yes (asgn r) (seeds 27137) :=
  moveClause r 27137 (sparseMask 0x2f903a703d1051b05db069b06c106e7076f079108c508d508e30aa90b4d30e531233127313932d332d532d935df36653667) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7263 r) rfl
  let h6 := neg h (eq7262 r) rfl
  let h7 := neg h (eq7195 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6600 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTest r.q 2 8 4 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_6_us r 2 h11)
    (cut2_4_6_8s r h6)
    (cut2_5_6_us r 4 h13)
    (cut2_6_z_5s r 6 h14)
    (cut8_2_z_us r 2 6 h23)
    (cut8_4_z_us r 2 8 h22)
    (cut8_5_z_us r 2 4 h20)
    (cut8_6_z_us r 2 5 h18)
    (cut4_2_8_6s r h5)
    (cut4_8_z_us r 8 2 h17)
    (cut4_5_8_us r 4 h10)
    (cut4_6_8_5s r h7)
    (cut5_2_z_6s r 4 h12)
    (cut5_8_z_us r 4 2 h16)
    (cut5_4_z_8s r 4 h9)
    (cut5_6_z_us r 4 5 h19)
    (cut6_2_z_us r 5 6 h24)
    (cut6_8_z_us r 5 2 h15)
    (cut6_4_z_8s r 5 h8)
    (cut6_5_z_us r 5 4 h21)

theorem seed27138 (r : Model) : Yes (asgn r) (seeds 27138) :=
  moveClause r 27138 (sparseMask 0x30b03d003e2051b05db05ec06c106d008c508d508f608fd0957096e0aa90b4d310331d931dd31f132d332d535e338333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7494 r) rfl
  let h6 := neg h (eq7493 r) rfl
  let h7 := neg h (eq7197 r) rfl
  let h8 := neg h (eq6806 r) rfl
  let h9 := neg h (eq6805 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 4 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_9_us r 2 h10)
    (cut2_4_9_8s r h6)
    (cut2_5_9_us r 4 h12)
    (cut2_9_z_5s r 9 h13)
    (cut8_2_z_9p r 2 h19)
    (cut8_4_z_us r 2 8 h18)
    (cut8_5_z_us r 2 4 h17)
    (cut8_9_z_up r 2 5 h24)
    (cut4_2_8_9s r h5)
    (cut4_8_z_us r 8 2 h16)
    (cut4_5_8_us r 4 h9)
    (cut4_9_8_5s r h7)
    (cut5_2_z_9s r 4 h11)
    (cut5_8_z_us r 4 2 h15)
    (cut5_4_z_8s r 4 h8)
    (cut5_9_z_us r 4 5 h14)
    (cut9_2_z_up r 5 9 h20)
    (cut9_8_z_up r 5 2 h23)
    (cut9_4_z_up r 5 8 h21)
    (cut9_5_z_up r 5 4 h22)

theorem seed27139 (r : Model) : Yes (asgn r) (seeds 27139) :=
  moveClause r 27139 (sparseMask 0x3bd03d1040d04c504d9051b05db07f30807084b08a108c508ef0aa90ad10b63315331573199319d326132db32dd37933795) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7414 r) rfl
  let h6 := neg h (eq7413 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq6650 r) rfl
  let h11 := neg h (eq6648 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 8 4 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 3 2 h16)
    (cut2_4_z_8s r 3 h11)
    (cut2_7_z_us r 3 4 h19)
    (cut2_3_z_7s r 3 h13)
    (cut8_2_z_us r 2 3 h23)
    (cut8_4_z_us r 2 8 h20)
    (cut8_7_z_us r 2 4 h17)
    (cut8_3_z_us r 2 7 h21)
    (cut4_2_8_us r 3 h10)
    (cut4_8_z_us r 8 2 h15)
    (cut4_7_8_us r 4 h8)
    (cut4_3_8_7s r h5)
    (cut7_2_z_us r 4 3 h24)
    (cut7_8_z_us r 4 2 h14)
    (cut7_4_z_8s r 4 h7)
    (cut7_3_z_us r 4 7 h22)
    (cut3_2_7_us r 3 h12)
    (cut3_8_7_us r 2 h9)
    (cut3_4_7_8s r h6)
    (cut3_7_z_us r 7 4 h18)

theorem seed27140 (r : Model) : Yes (asgn r) (seeds 27140) :=
  moveClause r 27140 (sparseMask 0x2f303bd03d1051b05db060f06af06c1082d084b08c508ef0aa90b6330ef30f93163316732db32dd33573567356937c337c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7438 r) rfl
  let h6 := neg h (eq7437 r) rfl
  let h7 := neg h (eq7136 r) rfl
  let h8 := neg h (eq7135 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 8 4 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_5_us r 2 h14)
    (cut2_4_5_8s r h8)
    (cut2_7_5_us r 4 h15)
    (cut2_5_z_7s r 5 h13)
    (cut8_2_z_us r 2 5 h23)
    (cut8_4_z_us r 2 8 h22)
    (cut8_7_z_us r 2 4 h18)
    (cut8_5_z_us r 2 7 h20)
    (cut4_2_8_5s r h7)
    (cut4_8_z_us r 8 2 h17)
    (cut4_7_8_us r 4 h11)
    (cut4_5_8_7s r h6)
    (cut7_2_z_us r 4 5 h24)
    (cut7_8_z_us r 4 2 h16)
    (cut7_4_z_8s r 4 h10)
    (cut7_5_z_us r 4 7 h21)
    (cut5_2_7_us r 5 h12)
    (cut5_8_7_us r 2 h9)
    (cut5_4_7_8s r h5)
    (cut5_7_z_us r 7 4 h19)

theorem seed27141 (r : Model) : Yes (asgn r) (seeds 27141) :=
  moveClause r 27141 (sparseMask 0x30b03d003e2051b05db05ec084b085608c508ef08f609050969096e0aa90b63318131e931ed31f132db32dd37cb38333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7494 r) rfl
  let h6 := neg h (eq7493 r) rfl
  let h7 := neg h (eq7441 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6688 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_9_us r 2 h10)
    (cut2_4_9_8s r h6)
    (cut2_7_9_us r 4 h12)
    (cut2_9_z_7s r 9 h13)
    (cut8_2_z_9p r 2 h19)
    (cut8_4_z_us r 2 8 h18)
    (cut8_7_z_us r 2 4 h17)
    (cut8_9_z_up r 2 7 h24)
    (cut4_2_8_9s r h5)
    (cut4_8_z_us r 8 2 h16)
    (cut4_7_8_us r 4 h9)
    (cut4_9_8_7s r h7)
    (cut7_2_z_9s r 4 h11)
    (cut7_8_z_us r 4 2 h15)
    (cut7_4_z_8s r 4 h8)
    (cut7_9_z_us r 4 7 h14)
    (cut9_2_z_up r 7 9 h20)
    (cut9_8_z_up r 7 2 h23)
    (cut9_4_z_up r 7 8 h21)
    (cut9_7_z_up r 7 4 h22)

theorem seed27142 (r : Model) : Yes (asgn r) (seeds 27142) :=
  moveClause r 27142 (sparseMask 0x31103ce051b05db084b08c508ef097909cd09d00aa90b63318b321d3221322532db32dd37cd38473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7504 r) rfl
  let h6 := neg h (eq7503 r) rfl
  let h7 := neg h (eq7442 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6716 r) rfl
  let h12 := neg h (eq6714 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h10)
    (cut2_4_10_8s r h6)
    (cut2_7_10_us r 4 h12)
    (cut2_10_z_7s r 10 h13)
    (cut8_2_z_10p r 2 h19)
    (cut8_4_z_us r 2 8 h18)
    (cut8_7_z_us r 2 4 h17)
    (cut8_10_z_up r 2 7 h20)
    (cut4_2_8_10s r h5)
    (cut4_8_z_us r 8 2 h16)
    (cut4_7_8_us r 4 h9)
    (cut4_10_8_7s r h7)
    (cut7_2_z_10s r 4 h11)
    (cut7_8_z_us r 4 2 h15)
    (cut7_4_z_8s r 4 h8)
    (cut7_10_z_us r 4 7 h14)
    (cut10_2_z_up r 7 10)
    (cut10_8_z_up r 7 2)
    (cut10_4_z_up r 7 8)
    (cut10_7_z_up r 7 4)

theorem seed27143 (r : Model) : Yes (asgn r) (seeds 27143) :=
  moveClause r 27143 (sparseMask 0x3d103e2041904d804ea051b05db05ec08a108c508f6092f093d096e0aa90ad10b713199319d31c931cd329332df38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6674 r) rfl
  let h10 := neg h (eq6672 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 4 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 3 2 h16)
    (cut2_4_z_8s r 3 h12)
    (cut2_9_z_us r 3 4 h14)
    (cut2_3_z_9s r 3 h10)
    (cut8_2_z_us r 2 3 h18)
    (cut8_4_z_us r 2 8 h17)
    (cut8_9_z_up r 2 4 h24)
    (cut8_3_z_9p r 2 h20)
    (cut4_2_8_us r 3 h11)
    (cut4_8_z_us r 8 2 h15)
    (cut4_9_8_us r 4 h7)
    (cut4_3_8_9s r h5)
    (cut9_2_z_up r 4 3 h19)
    (cut9_8_z_up r 4 2 h23)
    (cut9_4_z_up r 4 8 h22)
    (cut9_3_z_up r 4 9 h21)
    (cut3_2_9_us r 3 h9)
    (cut3_8_9_us r 2 h8)
    (cut3_4_9_8s r h6)
    (cut3_9_z_us r 9 4 h13)

theorem seed27144 (r : Model) : Yes (asgn r) (seeds 27144) :=
  moveClause r 27144 (sparseMask 0x2f303d103e2051b05db05ec061b06c006d008c508f60957096e0aa90b7130f9310331d931dd32df33833567356938773879) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7528 r) rfl
  let h6 := neg h (eq7527 r) rfl
  let h7 := neg h (eq7136 r) rfl
  let h8 := neg h (eq7135 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 4 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_5_us r 2 h14)
    (cut2_4_5_8s r h8)
    (cut2_9_5_us r 4 h13)
    (cut2_5_z_9s r 5 h12)
    (cut8_2_z_us r 2 5 h18)
    (cut8_4_z_us r 2 8 h17)
    (cut8_9_z_up r 2 4 h24)
    (cut8_5_z_9p r 2 h21)
    (cut4_2_8_5s r h7)
    (cut4_8_z_us r 8 2 h16)
    (cut4_9_8_us r 4 h10)
    (cut4_5_8_9s r h6)
    (cut9_2_z_up r 4 5 h19)
    (cut9_8_z_up r 4 2 h23)
    (cut9_4_z_up r 4 8 h20)
    (cut9_5_z_up r 4 9 h22)
    (cut5_2_9_us r 5 h11)
    (cut5_8_9_us r 2 h9)
    (cut5_4_9_8s r h5)
    (cut5_9_z_us r 9 4 h15)

theorem seed27145 (r : Model) : Yes (asgn r) (seeds 27145) :=
  moveClause r 27145 (sparseMask 0x31103ce051b05db05ec08c508f6096e09810aa90b7131f93225322932df384738493881) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq7504 r) rfl
  let h7 := neg h (eq7503 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq488 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 4 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h10)
    (cut2_4_10_8s r h7)
    (cut2_9_10_us r 4 h9)
    (cut2_10_z_9s r 10 h11)
    (cut8_2_z_10p r 2 h14)
    (cut8_4_z_us r 2 8 h13)
    (cut8_9_z_up r 2 4 h17)
    (cut8_10_z_9p r 2)
    (cut4_2_8_10s r h6)
    (cut4_8_z_us r 8 2 h12)
    (cut4_9_8_us r 4 h8)
    (cut4_10_8_9s r h5)
    (cut9_2_z_10p r 4)
    (cut9_8_z_up r 4 2 h16)
    (cut9_4_z_up r 4 8 h15)
    (cut9_10_z_up r 4 9)
    (cut10_2_z_up r 9 10)
    (cut10_8_z_up r 9 2)
    (cut10_4_z_up r 9 8)
    (cut10_9_z_up r 9 4)

theorem seed27146 (r : Model) : Yes (asgn r) (seeds 27146) :=
  moveClause r 27146 (sparseMask 0x3d1041f04d6051b05db08a108c5099d09a909d00aa90ad10b753199319d31fd320132ab32e138673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq529 r) rfl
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
  fiveTest r.q 2 8 4 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 3 2 h16)
    (cut2_4_z_8s r 3 h12)
    (cut2_10_z_us r 3 4 h14)
    (cut2_3_z_10s r 3 h10)
    (cut8_2_z_us r 2 3 h18)
    (cut8_4_z_us r 2 8 h17)
    (cut8_10_z_up r 2 4 h20)
    (cut8_3_z_10p r 2 h19)
    (cut4_2_8_us r 3 h11)
    (cut4_8_z_us r 8 2 h15)
    (cut4_10_8_us r 4 h7)
    (cut4_3_8_10s r h5)
    (cut10_2_z_up r 4 3)
    (cut10_8_z_up r 4 2)
    (cut10_4_z_up r 4 8)
    (cut10_3_z_up r 4 10)
    (cut3_2_10_us r 3 h9)
    (cut3_8_10_us r 2 h8)
    (cut3_4_10_8s r h6)
    (cut3_10_z_us r 10 4 h13)

theorem seed27147 (r : Model) : Yes (asgn r) (seeds 27147) :=
  moveClause r 27147 (sparseMask 0x2f303d1051b05db062106be08c509bf09d00aa90b7530f9310d320d321132e133973567356938833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq7136 r) rfl
  let h8 := neg h (eq7135 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6812 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 4 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_5_us r 2 h14)
    (cut2_4_5_8s r h8)
    (cut2_10_5_us r 4 h13)
    (cut2_5_z_10s r 5 h12)
    (cut8_2_z_us r 2 5 h18)
    (cut8_4_z_us r 2 8 h17)
    (cut8_10_z_up r 2 4 h20)
    (cut8_5_z_10p r 2 h19)
    (cut4_2_8_5s r h7)
    (cut4_8_z_us r 8 2 h16)
    (cut4_10_8_us r 4 h10)
    (cut4_5_8_10s r h6)
    (cut10_2_z_up r 4 5)
    (cut10_8_z_up r 4 2)
    (cut10_4_z_up r 4 8)
    (cut10_5_z_up r 4 10)
    (cut5_2_10_us r 5 h11)
    (cut5_8_10_us r 2 h9)
    (cut5_4_10_8s r h5)
    (cut5_10_z_us r 10 4 h15)

theorem seed27148 (r : Model) : Yes (asgn r) (seeds 27148) :=
  moveClause r 27148 (sparseMask 0x2f903d1051b05db06ff078e08c509c709d00aa90b753139314d3215321932e1340d3665366738873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq7263 r) rfl
  let h8 := neg h (eq7262 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6812 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 4 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_6_us r 2 h14)
    (cut2_4_6_8s r h8)
    (cut2_10_6_us r 4 h13)
    (cut2_6_z_10s r 6 h12)
    (cut8_2_z_us r 2 6 h18)
    (cut8_4_z_us r 2 8 h17)
    (cut8_10_z_up r 2 4 h20)
    (cut8_6_z_10p r 2 h19)
    (cut4_2_8_6s r h7)
    (cut4_8_z_us r 8 2 h16)
    (cut4_10_8_us r 4 h10)
    (cut4_6_8_10s r h6)
    (cut10_2_z_up r 4 6)
    (cut10_8_z_up r 4 2)
    (cut10_4_z_up r 4 8)
    (cut10_6_z_up r 4 10)
    (cut6_2_10_us r 6 h11)
    (cut6_8_10_us r 2 h9)
    (cut6_4_10_8s r h5)
    (cut6_10_z_us r 10 4 h15)

theorem seed27149 (r : Model) : Yes (asgn r) (seeds 27149) :=
  moveClause r 27149 (sparseMask 0x2ff03d1051b05c405db07c7084808c508ec09cd09d00aa90b753177318b321d322132e1375b375d388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7386 r) rfl
  let h7 := neg h (eq7385 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1124 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 4 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_7_us r 2 h12)
    (cut2_4_7_8s r h7)
    (cut2_10_7_us r 4 h11)
    (cut2_7_z_10s r 7 h10)
    (cut8_2_z_us r 2 7 h16)
    (cut8_4_z_us r 2 8 h15)
    (cut8_10_z_up r 2 4 h20)
    (cut8_7_z_10p r 2 h18)
    (cut4_2_8_7s r h6)
    (cut4_8_z_us r 8 2 h14)
    (cut4_10_8_us r 4 h8)
    (cut4_7_8_10s r h5)
    (cut10_2_z_up r 4 7)
    (cut10_8_z_up r 4 2)
    (cut10_4_z_up r 4 8)
    (cut10_7_z_up r 4 10)
    (cut7_2_10_us r 7 h9)
    (cut7_8_10_up r 2 h19)
    (cut7_4_10_8p r h17)
    (cut7_10_z_us r 10 4 h13)

theorem seed27150 (r : Model) : Yes (asgn r) (seeds 27150) :=
  moveClause r 27150 (sparseMask 0x30b03d0051b05db08c5090f09d00aa90b7531f131f9322932e138333835388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq7494 r) rfl
  let h7 := neg h (eq7493 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq1124 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 4 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_9_us r 2 h11)
    (cut2_4_9_8s r h7)
    (cut2_10_9_us r 4 h10)
    (cut2_9_z_10s r 9 h9)
    (cut8_2_z_9p r 2 h14)
    (cut8_4_z_us r 2 8 h13)
    (cut8_10_z_up r 2 4 h15)
    (cut8_9_z_10p r 2)
    (cut4_2_8_9s r h6)
    (cut4_8_z_us r 8 2 h12)
    (cut4_10_8_us r 4 h8)
    (cut4_9_8_10s r h5)
    (cut10_2_z_up r 4 9)
    (cut10_8_z_up r 4 2)
    (cut10_4_z_up r 4 8)
    (cut10_9_z_up r 4 10)
    (cut9_2_10_up r 9)
    (cut9_8_10_up r 2)
    (cut9_4_10_up r 8)
    (cut9_10_z_up r 10 4)

theorem seed27151 (r : Model) : Yes (asgn r) (seeds 27151) :=
  moveClause r 27151 (sparseMask 0x33008f0139016d01ab03a703d106c1072f079108d508e30aa90bc730e130f330f530fb313933033305336333653669366b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq158 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7265 r) rfl
  let h6 := neg h (eq7264 r) rfl
  let h7 := neg h (eq6878 r) rfl
  let h8 := neg h (eq6877 r) rfl
  let h9 := neg h (eq6830 r) rfl
  let h10 := neg h (eq6829 r) rfl
  let h11 := neg h (eq6600 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6566 r) rfl
  let h14 := neg h (eq6565 r) rfl
  let h15 := neg h (eq6556 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 2 8 5 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_6_us r 2 h11)
    (cut2_5_6_8s r h6)
    (cut2_0_6_5s r h9)
    (cut2_6_z_us r 6 0 h19)
    (cut8_2_z_us r 2 6 h21)
    (cut8_5_z_us r 2 8 h20)
    (cut8_0_z_us r 2 5 h23)
    (cut8_6_z_us r 2 0 h18)
    (cut5_2_8_6s r h5)
    (cut5_8_z_us r 8 2 h17)
    (cut5_0_8_us r 5 h12)
    (cut5_6_8_us r 0 h8)
    (cut0_2_5_6s r h10)
    (cut0_8_5_us r 2 h13)
    (cut0_5_z_8s r 5 h14)
    (cut0_6_5_us r 0 h15)
    (cut6_2_z_us r 0 6 h22)
    (cut6_8_z_us r 0 2 h16)
    (cut6_5_z_8s r 0 h7)
    (cut6_0_z_us r 0 5 h24)

theorem seed27152 (r : Model) : Yes (asgn r) (seeds 27152) :=
  moveClause r 27152 (sparseMask 0x31103ce040104d9061506c108d5099d09d00aa90b1532253237323b326f3271337335833585384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq7150 r) rfl
  let h8 := neg h (eq7149 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq6718 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 5 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h14)
    (cut2_5_10_8s r h6)
    (cut2_3_10_5s r h8)
    (cut2_10_z_us r 10 3 h15)
    (cut8_2_z_10p r 2 h19)
    (cut8_5_z_us r 2 8 h17)
    (cut8_3_z_us r 2 5 h18)
    (cut8_10_z_up r 2 3 h20)
    (cut5_2_8_10s r h5)
    (cut5_8_z_us r 8 2 h16)
    (cut5_3_8_us r 5 h10)
    (cut5_10_8_us r 3 h9)
    (cut3_2_5_10s r h7)
    (cut3_8_5_us r 2 h13)
    (cut3_5_z_8s r 5 h11)
    (cut3_10_5_us r 3 h12)
    (cut10_2_z_up r 3 10)
    (cut10_8_z_up r 3 2)
    (cut10_5_z_up r 3 8)
    (cut10_3_z_up r 3 5)

theorem seed27153 (r : Model) : Yes (asgn r) (seeds 27153) :=
  moveClause r 27153 (sparseMask 0x3bd03d1040d04c504d9061506c107b1084b08a108d508ef0aa90ad130ef3153315731a131a5323532613369336b37973799) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7416 r) rfl
  let h6 := neg h (eq7415 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6652 r) rfl
  let h13 := neg h (eq6615 r) rfl
  let h14 := neg h (eq6613 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1106 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 8 5 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 3 2 h18)
    (cut2_5_z_8s r 3 h12)
    (cut2_7_z_5s r 3 h15)
    (cut2_3_z_7s r 3 h14)
    (cut8_2_z_us r 2 3 h23)
    (cut8_5_z_us r 2 8 h20)
    (cut8_7_z_us r 2 5 h19)
    (cut8_3_z_us r 2 7 h21)
    (cut5_2_8_us r 3 h11)
    (cut5_8_z_us r 8 2 h17)
    (cut5_7_8_us r 5 h8)
    (cut5_3_8_7s r h5)
    (cut7_2_z_us r 5 3 h24)
    (cut7_8_z_us r 5 2 h16)
    (cut7_5_z_8s r 5 h7)
    (cut7_3_z_us r 5 7 h22)
    (cut3_2_7_us r 3 h13)
    (cut3_8_7_us r 2 h9)
    (cut3_5_7_8s r h6)
    (cut3_7_z_5s r 7 h10)

theorem seed27154 (r : Model) : Yes (asgn r) (seeds 27154) :=
  moveClause r 27154 (sparseMask 0x2f903bd03d1061506c106ed0781079107b1083d084b08d508ef0aa93139316b316f3369336b33df354b3669366b37e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq7265 r) rfl
  let h8 := neg h (eq7264 r) rfl
  let h9 := neg h (eq7121 r) rfl
  let h10 := neg h (eq6939 r) rfl
  let h11 := neg h (eq6881 r) rfl
  let h12 := neg h (eq6880 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6600 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 8 5 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_6_us r 2 h15)
    (cut2_5_6_8s r h8)
    (cut2_7_6_5s r h9)
    (cut2_6_z_7s r 6 h14)
    (cut8_2_z_us r 2 6 h23)
    (cut8_5_z_us r 2 8 h22)
    (cut8_7_z_us r 2 5 h18)
    (cut8_6_z_us r 2 7 h20)
    (cut5_2_8_6s r h7)
    (cut5_8_z_us r 8 2 h17)
    (cut5_7_8_us r 5 h12)
    (cut5_6_8_7s r h6)
    (cut7_2_z_us r 5 6 h24)
    (cut7_8_z_us r 5 2 h16)
    (cut7_5_z_8s r 5 h11)
    (cut7_6_z_us r 5 7 h21)
    (cut6_2_7_us r 6 h13)
    (cut6_8_7_us r 2 h10)
    (cut6_5_7_8s r h5)
    (cut6_7_z_us r 7 5 h19)

theorem seed27155 (r : Model) : Yes (asgn r) (seeds 27155) :=
  moveClause r 27155 (sparseMask 0x3d103e2041904d804ea061506c106d008a108d508f608fd096e0aa90ad1310331a131a531c931cd32393293336f385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7514 r) rfl
  let h6 := neg h (eq7513 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6674 r) rfl
  let h11 := neg h (eq6672 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 5 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 3 2 h16)
    (cut2_5_z_8s r 3 h13)
    (cut2_9_z_5s r 3 h14)
    (cut2_3_z_9s r 3 h11)
    (cut8_2_z_us r 2 3 h18)
    (cut8_5_z_us r 2 8 h17)
    (cut8_9_z_up r 2 5 h24)
    (cut8_3_z_9p r 2 h20)
    (cut5_2_8_us r 3 h12)
    (cut5_8_z_us r 8 2 h15)
    (cut5_9_8_us r 5 h7)
    (cut5_3_8_9s r h5)
    (cut9_2_z_up r 5 3 h19)
    (cut9_8_z_up r 5 2 h23)
    (cut9_5_z_up r 5 8 h22)
    (cut9_3_z_up r 5 9 h21)
    (cut3_2_9_us r 3 h10)
    (cut3_8_9_us r 2 h8)
    (cut3_5_9_8s r h6)
    (cut3_9_z_5s r 9 h9)

theorem seed27156 (r : Model) : Yes (asgn r) (seeds 27156) :=
  moveClause r 27156 (sparseMask 0x3d103e2052105da05ec061506c106d008a108d508f608fd096e0aa90b33310331a131a531d131d532b532ef336f38773879) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7528 r) rfl
  let h6 := neg h (eq7527 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 5 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 4 2 h16)
    (cut2_5_z_8s r 4 h13)
    (cut2_9_z_5s r 4 h14)
    (cut2_4_z_9s r 4 h11)
    (cut8_2_z_us r 2 4 h18)
    (cut8_5_z_us r 2 8 h17)
    (cut8_9_z_up r 2 5 h24)
    (cut8_4_z_9p r 2 h20)
    (cut5_2_8_us r 4 h12)
    (cut5_8_z_us r 8 2 h15)
    (cut5_9_8_us r 5 h7)
    (cut5_4_8_9s r h5)
    (cut9_2_z_up r 5 4 h19)
    (cut9_8_z_up r 5 2 h23)
    (cut9_5_z_up r 5 8 h22)
    (cut9_4_z_up r 5 9 h21)
    (cut4_2_9_us r 4 h10)
    (cut4_8_9_us r 2 h8)
    (cut4_5_9_8s r h6)
    (cut4_9_z_5s r 9 h9)

theorem seed27157 (r : Model) : Yes (asgn r) (seeds 27157) :=
  moveClause r 27157 (sparseMask 0x31103ce061506c106d008d508f608fd096e09810aa931f93225336f3591384b384d3895) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7506 r) rfl
  let h7 := neg h (eq7505 r) rfl
  let h8 := neg h (eq7156 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq488 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 5 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h10)
    (cut2_5_10_8s r h7)
    (cut2_9_10_5s r h8)
    (cut2_10_z_9s r 10 h11)
    (cut8_2_z_10p r 2 h14)
    (cut8_5_z_us r 2 8 h13)
    (cut8_9_z_up r 2 5 h17)
    (cut8_10_z_9p r 2)
    (cut5_2_8_10s r h6)
    (cut5_8_z_us r 8 2 h12)
    (cut5_9_8_us r 5 h9)
    (cut5_10_8_9s r h5)
    (cut9_2_z_10p r 5)
    (cut9_8_z_up r 5 2 h16)
    (cut9_5_z_up r 5 8 h15)
    (cut9_10_z_up r 5 9)
    (cut10_2_z_up r 9 10)
    (cut10_8_z_up r 9 2)
    (cut10_5_z_up r 9 8)
    (cut10_9_z_up r 9 5)

theorem seed27158 (r : Model) : Yes (asgn r) (seeds 27158) :=
  moveClause r 27158 (sparseMask 0x3d1041f04d6061506c108a108d5097109d00aa90ad1310d31a131a531fd3201323b32ab3373386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6729 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 5 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 3 2 h16)
    (cut2_5_z_8s r 3 h13)
    (cut2_10_z_5s r 3 h14)
    (cut2_3_z_10s r 3 h11)
    (cut8_2_z_us r 2 3 h18)
    (cut8_5_z_us r 2 8 h17)
    (cut8_10_z_up r 2 5 h20)
    (cut8_3_z_10p r 2 h19)
    (cut5_2_8_us r 3 h12)
    (cut5_8_z_us r 8 2 h15)
    (cut5_10_8_us r 5 h7)
    (cut5_3_8_10s r h5)
    (cut10_2_z_up r 5 3)
    (cut10_8_z_up r 5 2)
    (cut10_5_z_up r 5 8)
    (cut10_3_z_up r 5 10)
    (cut3_2_10_us r 3 h10)
    (cut3_8_10_us r 2 h8)
    (cut3_5_10_8s r h6)
    (cut3_10_z_5s r 10 h9)

theorem seed27159 (r : Model) : Yes (asgn r) (seeds 27159) :=
  moveClause r 27159 (sparseMask 0x3d1052705d8061506c108a108d5097109d00aa90b33310d31a131a53205320932b732ff337338833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 5 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 4 2 h16)
    (cut2_5_z_8s r 4 h13)
    (cut2_10_z_5s r 4 h14)
    (cut2_4_z_10s r 4 h11)
    (cut8_2_z_us r 2 4 h18)
    (cut8_5_z_us r 2 8 h17)
    (cut8_10_z_up r 2 5 h20)
    (cut8_4_z_10p r 2 h19)
    (cut5_2_8_us r 4 h12)
    (cut5_8_z_us r 8 2 h15)
    (cut5_10_8_us r 5 h7)
    (cut5_4_8_10s r h5)
    (cut10_2_z_up r 5 4)
    (cut10_8_z_up r 5 2)
    (cut10_5_z_up r 5 8)
    (cut10_4_z_up r 5 10)
    (cut4_2_10_us r 4 h10)
    (cut4_8_10_us r 2 h8)
    (cut4_5_10_8s r h6)
    (cut4_10_z_5s r 10 h9)

theorem seed27160 (r : Model) : Yes (asgn r) (seeds 27160) :=
  moveClause r 27160 (sparseMask 0x30b03d0061506c108d5090f097109d00aa931f132293373358138373839389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7496 r) rfl
  let h7 := neg h (eq7495 r) rfl
  let h8 := neg h (eq7148 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 5 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_9_us r 2 h11)
    (cut2_5_9_8s r h7)
    (cut2_10_9_5s r h8)
    (cut2_9_z_10s r 9 h10)
    (cut8_2_z_9p r 2 h14)
    (cut8_5_z_us r 2 8 h13)
    (cut8_10_z_up r 2 5 h15)
    (cut8_9_z_10p r 2)
    (cut5_2_8_9s r h6)
    (cut5_8_z_us r 8 2 h12)
    (cut5_10_8_us r 5 h9)
    (cut5_9_8_10s r h5)
    (cut10_2_z_up r 5 9)
    (cut10_8_z_up r 5 2)
    (cut10_5_z_up r 5 8)
    (cut10_9_z_up r 5 10)
    (cut9_2_10_up r 9)
    (cut9_8_10_up r 2)
    (cut9_5_10_up r 8)
    (cut9_10_z_up r 10 5)

theorem seed27161 (r : Model) : Yes (asgn r) (seeds 27161) :=
  moveClause r 27161 (sparseMask 0x8b016101e502c3038f03d1065506c1079108d508e30a1d0aa930f931213125313731a731ab31ad3363336534df34e1356b) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7137 r) rfl
  let h6 := neg h (eq7068 r) rfl
  let h7 := neg h (eq7067 r) rfl
  let h8 := neg h (eq6878 r) rfl
  let h9 := neg h (eq6877 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq6599 r) rfl
  let h14 := neg h (eq6590 r) rfl
  let h15 := neg h (eq6588 r) rfl
  let h16 := neg h (eq6568 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 2 8 6 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_5_us r 2 h16)
    (cut2_6_5_8s r h5)
    (cut2_1_5_6s r h6)
    (cut2_5_z_us r 5 1 h21)
    (cut8_2_z_us r 2 5 h22)
    (cut8_6_z_us r 2 8 h19)
    (cut8_1_z_us r 2 6 h24)
    (cut8_5_z_us r 2 1 h20)
    (cut6_2_8_us r 5 h10)
    (cut6_8_z_us r 8 2 h17)
    (cut6_1_8_us r 6 h11)
    (cut6_5_8_us r 1 h8)
    (cut1_2_6_5s r h7)
    (cut1_8_6_us r 2 h13)
    (cut1_6_z_8s r 6 h12)
    (cut1_5_6_us r 1 h15)
    (cut5_2_z_us r 1 5 h23)
    (cut5_8_z_us r 1 2 h18)
    (cut5_6_z_8s r 1 h9)
    (cut5_1_z_6s r 1 h14)

theorem seed27162 (r : Model) : Yes (asgn r) (seeds 27162) :=
  moveClause r 27162 (sparseMask 0x8b0161038f03d1040704d9065506c1079108d508e30aa90aed30f931ad32453247324b327332753363336535433545356b) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7137 r) rfl
  let h6 := neg h (eq7118 r) rfl
  let h7 := neg h (eq7117 r) rfl
  let h8 := neg h (eq6878 r) rfl
  let h9 := neg h (eq6877 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6737 r) rfl
  let h13 := neg h (eq6735 r) rfl
  let h14 := neg h (eq6734 r) rfl
  let h15 := neg h (eq6658 r) rfl
  let h16 := neg h (eq6568 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq457 r) rfl
  fiveTestAlt r.q 2 8 6 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_5_us r 2 h16)
    (cut2_6_5_8s r h5)
    (cut2_3_5_6s r h7)
    (cut2_5_z_us r 5 3 h21)
    (cut8_2_z_us r 2 5 h23)
    (cut8_6_z_us r 2 8 h19)
    (cut8_3_z_us r 2 6 h22)
    (cut8_5_z_us r 2 3 h20)
    (cut6_2_8_us r 5 h15)
    (cut6_8_z_us r 8 2 h17)
    (cut6_3_8_us r 6 h10)
    (cut6_5_8_us r 3 h8)
    (cut3_2_6_5s r h6)
    (cut3_8_6_us r 2 h12)
    (cut3_6_z_8s r 6 h11)
    (cut3_5_6_us r 3 h14)
    (cut5_2_z_us r 3 5 h24)
    (cut5_8_z_us r 3 2 h18)
    (cut5_6_z_8s r 3 h9)
    (cut5_3_z_6s r 3 h13)

theorem seed27163 (r : Model) : Yes (asgn r) (seeds 27163) :=
  moveClause r 27163 (sparseMask 0x31103ce040704d906f3079108e3099d09d00aa90b153225324b324f3273327533f536853687384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq7279 r) rfl
  let h8 := neg h (eq7278 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6718 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 6 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h14)
    (cut2_6_10_8s r h6)
    (cut2_3_10_6s r h8)
    (cut2_10_z_us r 10 3 h15)
    (cut8_2_z_10p r 2 h19)
    (cut8_6_z_us r 2 8 h17)
    (cut8_3_z_us r 2 6 h18)
    (cut8_10_z_up r 2 3 h20)
    (cut6_2_8_10s r h5)
    (cut6_8_z_us r 8 2 h16)
    (cut6_3_8_us r 6 h10)
    (cut6_10_8_us r 3 h9)
    (cut3_2_6_10s r h7)
    (cut3_8_6_us r 2 h13)
    (cut3_6_z_8s r 6 h11)
    (cut3_10_6_us r 3 h12)
    (cut10_2_z_up r 3 10)
    (cut10_8_z_up r 3 2)
    (cut10_6_z_up r 3 8)
    (cut10_3_z_up r 3 6)

theorem seed27164 (r : Model) : Yes (asgn r) (seeds 27164) :=
  moveClause r 27164 (sparseMask 0x9b016103d003e2050f05db05ec0791079e08e308f6092f096e0aa90b7131f132bf32c132d732d933f136773679383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq7272 r) rfl
  let h8 := neg h (eq7271 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq6692 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 8 6 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_9_us r 2 h14)
    (cut2_6_9_8s r h6)
    (cut2_4_9_6s r h8)
    (cut2_9_z_us r 9 4 h15)
    (cut8_2_z_9p r 2 h19)
    (cut8_6_z_us r 2 8 h17)
    (cut8_4_z_us r 2 6 h18)
    (cut8_9_z_up r 2 4 h24)
    (cut6_2_8_9s r h5)
    (cut6_8_z_us r 8 2 h16)
    (cut6_4_8_us r 6 h10)
    (cut6_9_8_us r 4 h9)
    (cut4_2_6_9s r h7)
    (cut4_8_6_us r 2 h13)
    (cut4_6_z_8s r 6 h11)
    (cut4_9_6_us r 4 h12)
    (cut9_2_z_up r 4 9 h20)
    (cut9_8_z_up r 4 2 h23)
    (cut9_6_z_up r 4 8 h22)
    (cut9_4_z_up r 4 6 h21)

theorem seed27165 (r : Model) : Yes (asgn r) (seeds 27165) :=
  moveClause r 27165 (sparseMask 0x93016103bd03d1060906af06c1079107b1084b08e308ef0aa930ef3177334133453363336533eb33ed3657365937633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq178 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq7256 r) rfl
  let h8 := neg h (eq7255 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6860 r) rfl
  let h15 := neg h (eq6631 r) rfl
  let h16 := neg h (eq6563 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 2 8 6 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_7_us r 2 h15)
    (cut2_6_7_8s r h6)
    (cut2_5_7_6s r h8)
    (cut2_7_z_5s r 7 h16)
    (cut8_2_z_us r 2 7 h23)
    (cut8_6_z_us r 2 8 h20)
    (cut8_5_z_us r 2 6 h21)
    (cut8_7_z_us r 2 5 h19)
    (cut6_2_8_7s r h5)
    (cut6_8_z_us r 8 2 h18)
    (cut6_5_8_us r 6 h11)
    (cut6_7_8_us r 5 h10)
    (cut5_2_6_7s r h7)
    (cut5_8_6_us r 2 h13)
    (cut5_6_z_8s r 6 h12)
    (cut5_7_6_us r 5 h14)
    (cut7_2_z_us r 5 7 h24)
    (cut7_8_z_us r 5 2 h17)
    (cut7_6_z_8s r 5 h9)
    (cut7_5_z_us r 5 6 h22)

theorem seed27166 (r : Model) : Yes (asgn r) (seeds 27166) :=
  moveClause r 27166 (sparseMask 0x31103ce060906c106f3079108e3097109d00aa9310d32253345334d3363336533f5368d368f384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq7283 r) rfl
  let h8 := neg h (eq7282 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6718 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 6 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h14)
    (cut2_6_10_8s r h6)
    (cut2_5_10_6s r h8)
    (cut2_10_z_5s r 10 h15)
    (cut8_2_z_10p r 2 h19)
    (cut8_6_z_us r 2 8 h17)
    (cut8_5_z_us r 2 6 h18)
    (cut8_10_z_up r 2 5 h20)
    (cut6_2_8_10s r h5)
    (cut6_8_z_us r 8 2 h16)
    (cut6_5_8_us r 6 h10)
    (cut6_10_8_us r 5 h9)
    (cut5_2_6_10s r h7)
    (cut5_8_6_us r 2 h13)
    (cut5_6_z_8s r 6 h11)
    (cut5_10_6_us r 5 h12)
    (cut10_2_z_up r 5 10)
    (cut10_8_z_up r 5 2)
    (cut10_6_z_up r 5 8)
    (cut10_5_z_up r 5 6)

theorem seed27167 (r : Model) : Yes (asgn r) (seeds 27167) :=
  moveClause r 27167 (sparseMask 0x30b03d003e206f30791079e07b5084b085608e308ef08f6090509600969096e0aa9318131ed31f133eb33ed367f383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq7275 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1201 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 6 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_9_us r 2 h10)
    (cut2_6_9_8s r h6)
    (cut2_7_9_6s r h7)
    (cut2_9_z_7s r 9 h12)
    (cut8_2_z_9p r 2 h18)
    (cut8_6_z_us r 2 8 h17)
    (cut8_7_z_us r 2 6 h16)
    (cut8_9_z_up r 2 7 h24)
    (cut6_2_8_9s r h5)
    (cut6_8_z_us r 8 2 h15)
    (cut6_7_8_us r 6 h9)
    (cut6_9_8_7p r h23)
    (cut7_2_z_9s r 6 h11)
    (cut7_8_z_us r 6 2 h14)
    (cut7_6_z_8s r 6 h8)
    (cut7_9_z_us r 6 7 h13)
    (cut9_2_z_up r 7 9 h19)
    (cut9_8_z_up r 7 2 h22)
    (cut9_6_z_up r 7 8 h20)
    (cut9_7_z_up r 7 6 h21)

theorem seed27168 (r : Model) : Yes (asgn r) (seeds 27168) :=
  moveClause r 27168 (sparseMask 0x31103ce06f3079107b5084b08e308ef097909c609cd09d00aa9318b3221322533eb33ed3691384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq7284 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6716 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h10)
    (cut2_6_10_8s r h6)
    (cut2_7_10_6s r h7)
    (cut2_10_z_7s r 10 h12)
    (cut8_2_z_10p r 2 h18)
    (cut8_6_z_us r 2 8 h17)
    (cut8_7_z_us r 2 6 h16)
    (cut8_10_z_up r 2 7 h20)
    (cut6_2_8_10s r h5)
    (cut6_8_z_us r 8 2 h15)
    (cut6_7_8_us r 6 h9)
    (cut6_10_8_7p r h19)
    (cut7_2_z_10s r 6 h11)
    (cut7_8_z_us r 6 2 h14)
    (cut7_6_z_8s r 6 h8)
    (cut7_10_z_us r 6 7 h13)
    (cut10_2_z_up r 7 10)
    (cut10_8_z_up r 7 2)
    (cut10_6_z_up r 7 8)
    (cut10_7_z_up r 7 6)

theorem seed27169 (r : Model) : Yes (asgn r) (seeds 27169) :=
  moveClause r 27169 (sparseMask 0x2f303d103e2061b06c006d006f30791079e08e308f60901096e0aa930f931ad31d931dd3349338333f1354f356b388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7137 r) rfl
  let h8 := neg h (eq7123 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6893 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6658 r) rfl
  let h15 := neg h (eq6568 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 6 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_5_us r 2 h15)
    (cut2_6_5_8s r h7)
    (cut2_9_5_6s r h8)
    (cut2_5_z_9s r 5 h13)
    (cut8_2_z_us r 2 5 h18)
    (cut8_6_z_us r 2 8 h17)
    (cut8_9_z_up r 2 6 h24)
    (cut8_5_z_9p r 2 h20)
    (cut6_2_8_us r 5 h14)
    (cut6_8_z_us r 8 2 h16)
    (cut6_9_8_us r 6 h9)
    (cut6_5_8_9s r h5)
    (cut9_2_z_up r 6 5 h19)
    (cut9_8_z_up r 6 2 h23)
    (cut9_6_z_up r 6 8 h22)
    (cut9_5_z_up r 6 9 h21)
    (cut5_2_9_us r 5 h12)
    (cut5_8_9_us r 2 h10)
    (cut5_6_9_8s r h6)
    (cut5_9_z_6s r 9 h11)

theorem seed27170 (r : Model) : Yes (asgn r) (seeds 27170) :=
  moveClause r 27170 (sparseMask 0x31103ce06f30791079e08e308f60901096e098109c20aa931f9322533f13695384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq7286 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq1139 r) rfl
  let h12 := neg h (eq970 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1250 r) rfl
  fiveTest r.q 2 8 6 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h9)
    (cut2_6_10_8s r h6)
    (cut2_9_10_6s r h7)
    (cut2_10_z_9s r 10 h10)
    (cut8_2_z_10p r 2 h13)
    (cut8_6_z_us r 2 8 h12)
    (cut8_9_z_up r 2 6 h16)
    (cut8_10_z_9p r 2)
    (cut6_2_8_10s r h5)
    (cut6_8_z_us r 8 2 h11)
    (cut6_9_8_us r 6 h8)
    (cut6_10_8_9p r h17)
    (cut9_2_z_10p r 6)
    (cut9_8_z_up r 6 2 h15)
    (cut9_6_z_up r 6 8 h14)
    (cut9_10_z_up r 6 9)
    (cut10_2_z_up r 9 10)
    (cut10_8_z_up r 9 2)
    (cut10_6_z_up r 9 8)
    (cut10_9_z_up r 9 6)

theorem seed27171 (r : Model) : Yes (asgn r) (seeds 27171) :=
  moveClause r 27171 (sparseMask 0x47008b018301ab038f03d1065506c1084b08d508ef0aa90b8130e930f130f931713173317931b5330733093369336b356d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7138 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6832 r) rfl
  let h9 := neg h (eq6831 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq6564 r) rfl
  let h16 := neg h (eq6560 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 2 8 7 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_5_us r 2 h14)
    (cut2_7_5_8s r h5)
    (cut2_0_5_7s r h8)
    (cut2_5_z_us r 5 0 h21)
    (cut8_2_z_us r 2 5 h22)
    (cut8_7_z_us r 2 8 h19)
    (cut8_0_z_us r 2 7 h24)
    (cut8_5_z_us r 2 0 h20)
    (cut7_2_8_us r 5 h10)
    (cut7_8_z_us r 8 2 h17)
    (cut7_0_8_us r 7 h11)
    (cut7_5_8_us r 0 h6)
    (cut0_2_7_5s r h9)
    (cut0_8_7_us r 2 h12)
    (cut0_7_z_8s r 7 h13)
    (cut0_5_7_us r 0 h16)
    (cut5_2_z_us r 0 5 h23)
    (cut5_8_z_us r 0 2 h18)
    (cut5_7_z_8s r 0 h7)
    (cut5_0_z_7s r 0 h15)

theorem seed27172 (r : Model) : Yes (asgn r) (seeds 27172) :=
  moveClause r 27172 (sparseMask 0x47008f018301ab03a703d1072f0791084b08e308ef0aa90bc731293131313931713173317931b5339d339f33eb33ed366d) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7266 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6907 r) rfl
  let h9 := neg h (eq6906 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6629 r) rfl
  let h13 := neg h (eq6628 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq921 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 2 8 7 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_6_us r 2 h14)
    (cut2_7_6_8s r h5)
    (cut2_0_6_7s r h8)
    (cut2_6_z_us r 6 0 h21)
    (cut8_2_z_us r 2 6 h22)
    (cut8_7_z_us r 2 8 h19)
    (cut8_0_z_us r 2 7 h24)
    (cut8_6_z_us r 2 0 h20)
    (cut7_2_8_us r 6 h10)
    (cut7_8_z_us r 8 2 h17)
    (cut7_0_8_us r 7 h11)
    (cut7_6_8_us r 0 h6)
    (cut0_2_7_6s r h9)
    (cut0_8_7_us r 2 h12)
    (cut0_7_z_8s r 7 h13)
    (cut0_6_7_us r 0 h16)
    (cut6_2_z_us r 0 6 h23)
    (cut6_8_z_us r 0 2 h18)
    (cut6_7_z_8s r 0 h7)
    (cut6_0_z_7s r 0 h15)

theorem seed27173 (r : Model) : Yes (asgn r) (seeds 27173) :=
  moveClause r 27173 (sparseMask 0x47009b018301ab01c003bc03d003e2084b085608ef08f6092f0968096e0aa90c8d317131733179317d31f134173419383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq6968 r) rfl
  let h7 := neg h (eq6967 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6634 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6629 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1145 r) rfl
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
  fiveTestAlt r.q 2 8 7 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_9_us r 2 h8)
    (cut2_7_9_8s r h5)
    (cut2_0_9_7s r h6)
    (cut2_9_z_us r 9 0 h13)
    (cut8_2_z_9p r 2 h19)
    (cut8_7_z_us r 2 8 h15)
    (cut8_0_z_us r 2 7 h16)
    (cut8_9_z_up r 2 0 h24)
    (cut7_2_8_9p r h18)
    (cut7_8_z_us r 8 2 h14)
    (cut7_0_8_us r 7 h10)
    (cut7_9_8_up r 0 h23)
    (cut0_2_7_9s r h7)
    (cut0_8_7_us r 2 h11)
    (cut0_7_z_8s r 7 h12)
    (cut0_9_7_us r 0 h9)
    (cut9_2_z_up r 0 9 h20)
    (cut9_8_z_up r 0 2 h22)
    (cut9_7_z_up r 0 8 h21)
    (cut9_0_z_up r 0 7 h17)

theorem seed27174 (r : Model) : Yes (asgn r) (seeds 27174) :=
  moveClause r 27174 (sparseMask 0x9b018303bc03d003e2051505db05ec084b085608ef08f6092f0968096e0aa90b7131f132cd32cf32db32dd376f3771383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq7396 r) rfl
  let h7 := neg h (eq7395 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6803 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6692 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 8 7 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_9_us r 2 h12)
    (cut2_7_9_8s r h5)
    (cut2_4_9_7s r h7)
    (cut2_9_z_us r 9 4 h13)
    (cut8_2_z_9p r 2 h18)
    (cut8_7_z_us r 2 8 h15)
    (cut8_4_z_us r 2 7 h16)
    (cut8_9_z_up r 2 4 h24)
    (cut7_2_8_9p r h17)
    (cut7_8_z_us r 8 2 h14)
    (cut7_4_8_us r 7 h8)
    (cut7_9_8_up r 4 h23)
    (cut4_2_7_9s r h6)
    (cut4_8_7_us r 2 h11)
    (cut4_7_z_8s r 7 h9)
    (cut4_9_7_us r 4 h10)
    (cut9_2_z_up r 4 9 h19)
    (cut9_8_z_up r 4 2 h22)
    (cut9_7_z_up r 4 8 h21)
    (cut9_4_z_up r 4 7 h20)

theorem seed27175 (r : Model) : Yes (asgn r) (seeds 27175) :=
  moveClause r 27175 (sparseMask 0x9f018303ba03ce051505db084b08ef099d09cc09d00aa90b75322532cd32d132db32dd378337853853) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq7406 r) rfl
  let h7 := neg h (eq7405 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6718 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 8 7 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h12)
    (cut2_7_10_8s r h5)
    (cut2_4_10_7s r h7)
    (cut2_10_z_us r 10 4 h13)
    (cut8_2_z_10p r 2 h18)
    (cut8_7_z_us r 2 8 h15)
    (cut8_4_z_us r 2 7 h16)
    (cut8_10_z_up r 2 4 h20)
    (cut7_2_8_10p r h17)
    (cut7_8_z_us r 8 2 h14)
    (cut7_4_8_us r 7 h8)
    (cut7_10_8_up r 4 h19)
    (cut4_2_7_10s r h6)
    (cut4_8_7_us r 2 h11)
    (cut4_7_z_8s r 7 h9)
    (cut4_10_7_us r 4 h10)
    (cut10_2_z_up r 4 10)
    (cut10_8_z_up r 4 2)
    (cut10_7_z_up r 4 8)
    (cut10_4_z_up r 4 7)

theorem seed27176 (r : Model) : Yes (asgn r) (seeds 27176) :=
  moveClause r 27176 (sparseMask 0x3d1040104d9060f06c107bb084b08a108ef0aa90ad130d130d53163316731b131b532373259325b327933573369336b35b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7172 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6727 r) rfl
  let h13 := neg h (eq6662 r) rfl
  let h14 := neg h (eq6660 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq6550 r) rfl
  let h18 := neg h (eq6548 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1106 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTest r.q 2 8 7 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 3 2 h20)
    (cut2_7_z_8s r 3 h14)
    (cut2_5_z_7s r 3 h16)
    (cut2_3_z_5s r 3 h18)
    (cut8_2_z_us r 2 3 h24)
    (cut8_7_z_us r 2 8 h21)
    (cut8_5_z_us r 2 7 h22)
    (cut8_3_z_us r 2 5 h23)
    (cut7_2_8_us r 3 h13)
    (cut7_8_z_us r 8 2 h19)
    (cut7_5_8_us r 7 h6)
    (cut7_3_8_us r 5 h9)
    (cut5_2_7_us r 3 h15)
    (cut5_8_7_us r 2 h8)
    (cut5_7_z_8s r 7 h7)
    (cut5_3_7_us r 5 h10)
    (cut3_2_5_us r 3 h17)
    (cut3_8_5_us r 2 h12)
    (cut3_7_5_8s r h5)
    (cut3_5_z_7s r 5 h11)

theorem seed27177 (r : Model) : Yes (asgn r) (seeds 27177) :=
  moveClause r 27177 (sparseMask 0x3d103e2041904c404d804ea07bb084b085608a108ef08f609050968096e0aa90ad1318131b131b531c931cd326332933863) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6674 r) rfl
  let h9 := neg h (eq6672 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 7 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 3 2 h14)
    (cut2_7_z_8s r 3 h11)
    (cut2_9_z_7s r 3 h12)
    (cut2_3_z_9s r 3 h9)
    (cut8_2_z_us r 2 3 h16)
    (cut8_7_z_us r 2 8 h15)
    (cut8_9_z_up r 2 7 h24)
    (cut8_3_z_9p r 2 h19)
    (cut7_2_8_us r 3 h10)
    (cut7_8_z_us r 8 2 h13)
    (cut7_9_8_up r 7 h23)
    (cut7_3_8_9p r h18)
    (cut9_2_z_up r 7 3 h17)
    (cut9_8_z_up r 7 2 h22)
    (cut9_7_z_up r 7 8 h21)
    (cut9_3_z_up r 7 9 h20)
    (cut3_2_9_us r 3 h8)
    (cut3_8_9_us r 2 h6)
    (cut3_7_9_8s r h5)
    (cut3_9_z_7s r 9 h7)

theorem seed27178 (r : Model) : Yes (asgn r) (seeds 27178) :=
  moveClause r 27178 (sparseMask 0x31103ba03ce07bb084b085608ef08f609050968096e09810aa931f9322537913853) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq7412 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6696 r) rfl
  let h9 := neg h (eq1145 r) rfl
  let h10 := neg h (eq1063 r) rfl
  let h11 := pos h (eq478 r) rfl
  let h12 := pos h (eq488 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h7)
    (cut2_7_10_8s r h5)
    (cut2_9_10_7s r h6)
    (cut2_10_z_9s r 10 h8)
    (cut8_2_z_10p r 2 h12)
    (cut8_7_z_us r 2 8 h10)
    (cut8_9_z_up r 2 7 h16)
    (cut8_10_z_9p r 2)
    (cut7_2_8_10p r h11)
    (cut7_8_z_us r 8 2 h9)
    (cut7_9_8_up r 7 h15)
    (cut7_10_8_9p r )
    (cut9_2_z_10p r 7)
    (cut9_8_z_up r 7 2 h14)
    (cut9_7_z_up r 7 8 h13)
    (cut9_10_z_up r 7 9)
    (cut10_2_z_up r 9 10)
    (cut10_8_z_up r 9 2)
    (cut10_7_z_up r 9 8)
    (cut10_9_z_up r 9 7)

theorem seed27179 (r : Model) : Yes (asgn r) (seeds 27179) :=
  moveClause r 27179 (sparseMask 0x3d1041f04c204d607bb084b08a108ef097909cc09d00aa90ad1318b31b131b531fd3201326532ab3873) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 7 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 3 2 h14)
    (cut2_7_z_8s r 3 h11)
    (cut2_10_z_7s r 3 h12)
    (cut2_3_z_10s r 3 h9)
    (cut8_2_z_us r 2 3 h16)
    (cut8_7_z_us r 2 8 h15)
    (cut8_10_z_up r 2 7 h20)
    (cut8_3_z_10p r 2 h18)
    (cut7_2_8_us r 3 h10)
    (cut7_8_z_us r 8 2 h13)
    (cut7_10_8_up r 7 h19)
    (cut7_3_8_10p r h17)
    (cut10_2_z_up r 7 3)
    (cut10_8_z_up r 7 2)
    (cut10_7_z_up r 7 8)
    (cut10_3_z_up r 7 10)
    (cut3_2_10_us r 3 h8)
    (cut3_8_10_us r 2 h6)
    (cut3_7_10_8s r h5)
    (cut3_10_z_7s r 10 h7)

theorem seed27180 (r : Model) : Yes (asgn r) (seeds 27180) :=
  moveClause r 27180 (sparseMask 0x3d1052705c405d807bb084b08a108ef097909cc09d00aa90b33318b31b131b53205320932d132ff388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 7 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 4 2 h14)
    (cut2_7_z_8s r 4 h11)
    (cut2_10_z_7s r 4 h12)
    (cut2_4_z_10s r 4 h9)
    (cut8_2_z_us r 2 4 h16)
    (cut8_7_z_us r 2 8 h15)
    (cut8_10_z_up r 2 7 h20)
    (cut8_4_z_10p r 2 h18)
    (cut7_2_8_us r 4 h10)
    (cut7_8_z_us r 8 2 h13)
    (cut7_10_8_up r 7 h19)
    (cut7_4_8_10p r h17)
    (cut10_2_z_up r 7 4)
    (cut10_8_z_up r 7 2)
    (cut10_7_z_up r 7 8)
    (cut10_4_z_up r 7 10)
    (cut4_2_10_us r 4 h8)
    (cut4_8_10_us r 2 h6)
    (cut4_7_10_8s r h5)
    (cut4_10_z_7s r 10 h7)

theorem seed27181 (r : Model) : Yes (asgn r) (seeds 27181) :=
  moveClause r 27181 (sparseMask 0x8f018303d106ff077e078e083a084b08ef097909cc09d00aa9313931b53215321933e7340d365f366d) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7266 r) rfl
  let h6 := neg h (eq7259 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6710 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6600 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 8 7 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_6_us r 2 h12)
    (cut2_7_6_8s r h5)
    (cut2_10_6_7s r h6)
    (cut2_6_z_10s r 6 h10)
    (cut8_2_z_us r 2 6 h15)
    (cut8_7_z_us r 2 8 h14)
    (cut8_10_z_up r 2 7 h20)
    (cut8_6_z_10p r 2 h17)
    (cut7_2_8_us r 6 h11)
    (cut7_8_z_us r 8 2 h13)
    (cut7_10_8_up r 7 h19)
    (cut7_6_8_10p r h16)
    (cut10_2_z_up r 7 6)
    (cut10_8_z_up r 7 2)
    (cut10_7_z_up r 7 8)
    (cut10_6_z_up r 7 10)
    (cut6_2_10_us r 6 h9)
    (cut6_8_10_us r 2 h7)
    (cut6_7_10_8p r h18)
    (cut6_10_z_7s r 10 h8)

theorem seed27182 (r : Model) : Yes (asgn r) (seeds 27182) :=
  moveClause r 27182 (sparseMask 0x9b018303bc03d0084b08ef090f097909cc09d00aa931f13229377d383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq7402 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq1145 r) rfl
  let h10 := neg h (eq1063 r) rfl
  let h11 := pos h (eq479 r) rfl
  let h12 := pos h (eq489 r) rfl
  let h13 := pos h (eq1255 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 8 7 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_9_us r 2 h8)
    (cut2_7_9_8s r h5)
    (cut2_10_9_7s r h6)
    (cut2_9_z_10s r 9 h7)
    (cut8_2_z_9p r 2 h12)
    (cut8_7_z_us r 2 8 h10)
    (cut8_10_z_up r 2 7 h14)
    (cut8_9_z_10p r 2)
    (cut7_2_8_9p r h11)
    (cut7_8_z_us r 8 2 h9)
    (cut7_10_8_up r 7 h13)
    (cut7_9_8_10p r )
    (cut10_2_z_up r 7 9)
    (cut10_8_z_up r 7 2)
    (cut10_7_z_up r 7 8)
    (cut10_9_z_up r 7 10)
    (cut9_2_10_up r 9)
    (cut9_8_10_up r 2)
    (cut9_7_10_up r 8)
    (cut9_10_z_up r 10 7)

theorem seed27183 (r : Model) : Yes (asgn r) (seeds 27183) :=
  moveClause r 27183 (sparseMask 0x2f3038f03d103e2041904d804ea065506c106d008d508f60909096e0aa90aed30f9327b328732893293336f356f35733575) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7142 r) rfl
  let h6 := neg h (eq7141 r) rfl
  let h7 := neg h (eq7139 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6768 r) rfl
  let h11 := neg h (eq6767 r) rfl
  let h12 := neg h (eq6761 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq457 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 9 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_5_us r 2 h13)
    (cut2_9_5_8s r h7)
    (cut2_3_5_9s r h6)
    (cut2_5_z_us r 5 3 h16)
    (cut8_2_z_us r 2 5 h17)
    (cut8_9_z_up r 2 8 h24)
    (cut8_3_z_9p r 2 h20)
    (cut8_5_z_us r 2 3 h15)
    (cut9_2_z_up r 8 5 h19)
    (cut9_8_z_up r 8 2 h23)
    (cut9_3_z_up r 8 9 h21)
    (cut9_5_z_up r 8 3 h22)
    (cut3_2_9_5s r h5)
    (cut3_8_9_us r 2 h9)
    (cut3_9_z_8s r 9 h12)
    (cut3_5_9_us r 3 h11)
    (cut5_2_z_us r 3 5 h18)
    (cut5_8_z_us r 3 2 h14)
    (cut5_9_z_8s r 3 h8)
    (cut5_3_z_9s r 3 h10)

theorem seed27184 (r : Model) : Yes (asgn r) (seeds 27184) :=
  moveClause r 27184 (sparseMask 0x2ff03bd03d103e2041904d804ea07f3084b085608ef08f609090968096e0aa90b033177327b328f329132933767376b376d) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7394 r) rfl
  let h6 := neg h (eq7393 r) rfl
  let h7 := neg h (eq7391 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 9 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_7_us r 2 h12)
    (cut2_9_7_8s r h7)
    (cut2_3_7_9s r h6)
    (cut2_7_z_us r 7 3 h15)
    (cut8_2_z_us r 2 7 h16)
    (cut8_9_z_up r 2 8 h24)
    (cut8_3_z_9p r 2 h19)
    (cut8_7_z_us r 2 3 h14)
    (cut9_2_z_up r 8 7 h18)
    (cut9_8_z_up r 8 2 h22)
    (cut9_3_z_up r 8 9 h20)
    (cut9_7_z_up r 8 3 h21)
    (cut3_2_9_7s r h5)
    (cut3_8_9_us r 2 h8)
    (cut3_9_z_8s r 9 h11)
    (cut3_7_9_us r 3 h10)
    (cut7_2_z_us r 3 7 h17)
    (cut7_8_z_us r 3 2 h13)
    (cut7_9_z_8p r 3 h23)
    (cut7_3_z_9s r 3 h9)

theorem seed27185 (r : Model) : Yes (asgn r) (seeds 27185) :=
  moveClause r 27185 (sparseMask 0x31103ce041904d804ea08f60909096e099d09d00aa90b153225327b32933295385538b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq7510 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6718 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 9 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h11)
    (cut2_9_10_8s r h7)
    (cut2_3_10_9s r h6)
    (cut2_10_z_us r 10 3 h12)
    (cut8_2_z_10p r 2 h13)
    (cut8_9_z_up r 2 8 h17)
    (cut8_3_z_9p r 2 h14)
    (cut8_10_z_up r 2 3 h18)
    (cut9_2_z_10p r 8)
    (cut9_8_z_up r 8 2 h16)
    (cut9_3_z_up r 8 9 h15)
    (cut9_10_z_up r 8 3)
    (cut3_2_9_10s r h5)
    (cut3_8_9_us r 2 h9)
    (cut3_9_z_8s r 9 h10)
    (cut3_10_9_us r 3 h8)
    (cut10_2_z_up r 3 10)
    (cut10_8_z_up r 3 2)
    (cut10_9_z_up r 3 8)
    (cut10_3_z_up r 3 9)

theorem seed27186 (r : Model) : Yes (asgn r) (seeds 27186) :=
  moveClause r 27186 (sparseMask 0x31103ce052105da05ec08f60909096e099d09d00aa90b75322532df32ef32f1385538bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq7510 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6718 r) rfl
  let h12 := neg h (eq1232 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h11)
    (cut2_9_10_8s r h7)
    (cut2_4_10_9s r h6)
    (cut2_10_z_us r 10 4 h12)
    (cut8_2_z_10p r 2 h13)
    (cut8_9_z_up r 2 8 h17)
    (cut8_4_z_9p r 2 h14)
    (cut8_10_z_up r 2 4 h18)
    (cut9_2_z_10p r 8)
    (cut9_8_z_up r 8 2 h16)
    (cut9_4_z_up r 8 9 h15)
    (cut9_10_z_up r 8 4)
    (cut4_2_9_10s r h5)
    (cut4_8_9_us r 2 h9)
    (cut4_9_z_8s r 9 h10)
    (cut4_10_9_us r 4 h8)
    (cut10_2_z_up r 4 10)
    (cut10_8_z_up r 4 2)
    (cut10_9_z_up r 4 8)
    (cut10_4_z_up r 4 9)

theorem seed27187 (r : Model) : Yes (asgn r) (seeds 27187) :=
  moveClause r 27187 (sparseMask 0x2f903a703d103e2061b06c006d006e70791079e08e308f60909096e0aa930e53139336f33773379338333f1366f367b367d) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7274 r) rfl
  let h6 := neg h (eq7273 r) rfl
  let h7 := neg h (eq7267 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6883 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 9 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_6_us r 2 h13)
    (cut2_9_6_8s r h7)
    (cut2_5_6_9s r h6)
    (cut2_6_z_5s r 6 h14)
    (cut8_2_z_us r 2 6 h17)
    (cut8_9_z_up r 2 8 h24)
    (cut8_5_z_9p r 2 h20)
    (cut8_6_z_us r 2 5 h16)
    (cut9_2_z_up r 8 6 h19)
    (cut9_8_z_up r 8 2 h23)
    (cut9_5_z_up r 8 9 h21)
    (cut9_6_z_up r 8 5 h22)
    (cut5_2_9_6s r h5)
    (cut5_8_9_us r 2 h9)
    (cut5_9_z_8s r 9 h12)
    (cut5_6_9_us r 5 h11)
    (cut6_2_z_us r 5 6 h18)
    (cut6_8_z_us r 5 2 h15)
    (cut6_9_z_8s r 5 h8)
    (cut6_5_z_9s r 5 h10)

theorem seed27188 (r : Model) : Yes (asgn r) (seeds 27188) :=
  moveClause r 27188 (sparseMask 0x3d103e2051505db05ec07c1084a085608a108ee08f609090968096e0aa90b33315b315f31bd31e931ed32cd32eb32ed37cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7441 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 8 9 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 4 2 h14)
    (cut2_9_z_8s r 4 h11)
    (cut2_7_z_9s r 4 h10)
    (cut2_4_z_7s r 4 h13)
    (cut8_2_z_us r 2 4 h16)
    (cut8_9_z_up r 2 8 h24)
    (cut8_7_z_9p r 2 h19)
    (cut8_4_z_us r 2 7 h15)
    (cut9_2_z_up r 8 4 h17)
    (cut9_8_z_up r 8 2 h22)
    (cut9_7_z_up r 8 9 h20)
    (cut9_4_z_up r 8 7 h18)
    (cut7_2_9_us r 4 h9)
    (cut7_8_9_up r 2 h21)
    (cut7_9_z_8p r 9 h23)
    (cut7_4_9_us r 7 h6)
    (cut4_2_7_us r 4 h12)
    (cut4_8_7_us r 2 h8)
    (cut4_9_7_8s r h5)
    (cut4_7_z_9s r 7 h7)

theorem seed27189 (r : Model) : Yes (asgn r) (seeds 27189) :=
  moveClause r 27189 (sparseMask 0x31103b803ce07c1084a085608ee08f609090968096e097909ca09d00aa9318b3225385538c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7510 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6641 r) rfl
  let h9 := pos h (eq477 r) rfl
  let h10 := pos h (eq488 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_10_us r 2 h7)
    (cut2_9_10_8s r h6)
    (cut2_7_10_9s r h5)
    (cut2_10_z_7s r 10 h8)
    (cut8_2_z_10p r 2 h10)
    (cut8_9_z_up r 2 8 h16)
    (cut8_7_z_9p r 2 h11)
    (cut8_10_z_up r 2 7 h18)
    (cut9_2_z_10p r 8)
    (cut9_8_z_up r 8 2 h14)
    (cut9_7_z_up r 8 9 h12)
    (cut9_10_z_up r 8 7)
    (cut7_2_9_10p r h9)
    (cut7_8_9_up r 2 h13)
    (cut7_9_z_8p r 9 h15)
    (cut7_10_9_up r 7 h17)
    (cut10_2_z_up r 7 10)
    (cut10_8_z_up r 7 2)
    (cut10_9_z_up r 7 8)
    (cut10_7_z_up r 7 9)

theorem seed27190 (r : Model) : Yes (asgn r) (seeds 27190) :=
  moveClause r 27190 (sparseMask 0x37503d1041f04d6056305db08a108c5097d09d00aa90adf0b3331c531fd3201327d329b329d32ab32e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6812 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq444 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 10 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_z_us r 4 2 h14)
    (cut2_10_z_8s r 4 h12)
    (cut2_3_z_10s r 4 h11)
    (cut2_4_z_us r 4 3 h16)
    (cut8_2_z_us r 2 4 h17)
    (cut8_10_z_up r 2 8 h20)
    (cut8_3_z_10p r 2 h19)
    (cut8_4_z_us r 2 3 h15)
    (cut10_2_z_up r 8 4)
    (cut10_8_z_up r 8 2)
    (cut10_3_z_up r 8 10)
    (cut10_4_z_up r 8 3)
    (cut3_2_10_us r 4 h10)
    (cut3_8_10_us r 2 h6)
    (cut3_10_z_8s r 10 h9)
    (cut3_4_10_us r 3 h8)
    (cut4_2_z_us r 3 4 h18)
    (cut4_8_z_us r 3 2 h13)
    (cut4_10_z_8s r 3 h5)
    (cut4_3_z_10s r 3 h7)

theorem seed27191 (r : Model) : Yes (asgn r) (seeds 27191) :=
  moveClause r 27191 (sparseMask 0x2f3038f03d1041f04d6065506c108d5097d09d00aa90aed30f9327d329f32a132ab3373357135833585) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7150 r) rfl
  let h6 := neg h (eq7149 r) rfl
  let h7 := neg h (eq7140 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6762 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq457 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 10 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_5_us r 2 h13)
    (cut2_10_5_8s r h7)
    (cut2_3_5_10s r h6)
    (cut2_5_z_us r 5 3 h16)
    (cut8_2_z_us r 2 5 h17)
    (cut8_10_z_up r 2 8 h20)
    (cut8_3_z_10p r 2 h19)
    (cut8_5_z_us r 2 3 h15)
    (cut10_2_z_up r 8 5)
    (cut10_8_z_up r 8 2)
    (cut10_3_z_up r 8 10)
    (cut10_5_z_up r 8 3)
    (cut3_2_10_5s r h5)
    (cut3_8_10_us r 2 h9)
    (cut3_10_z_8s r 10 h12)
    (cut3_5_10_us r 3 h11)
    (cut5_2_z_us r 3 5 h18)
    (cut5_8_z_us r 3 2 h14)
    (cut5_10_z_8s r 3 h8)
    (cut5_3_z_10s r 3 h10)

theorem seed27192 (r : Model) : Yes (asgn r) (seeds 27192) :=
  moveClause r 27192 (sparseMask 0x30b03d003e2041f04d608f6092f096e097d09d00aa90b1131f1327d32ab32ad384138b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq7500 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 10 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_9_us r 2 h11)
    (cut2_10_9_8s r h7)
    (cut2_3_9_10s r h6)
    (cut2_9_z_us r 9 3 h12)
    (cut8_2_z_9p r 2 h13)
    (cut8_10_z_up r 2 8 h18)
    (cut8_3_z_10p r 2 h15)
    (cut8_9_z_up r 2 3 h17)
    (cut10_2_z_up r 8 9)
    (cut10_8_z_up r 8 2)
    (cut10_3_z_up r 8 10)
    (cut10_9_z_up r 8 3)
    (cut3_2_10_9s r h5)
    (cut3_8_10_us r 2 h9)
    (cut3_10_z_8s r 10 h10)
    (cut3_9_10_us r 3 h8)
    (cut9_2_z_up r 3 9 h14)
    (cut9_8_z_up r 3 2 h16)
    (cut9_10_z_up r 3 8)
    (cut9_3_z_10p r 3)

theorem seed27193 (r : Model) : Yes (asgn r) (seeds 27193) :=
  moveClause r 27193 (sparseMask 0x30b03d003e2052705d808f6092f096e097d09d00aa90b7131f132e132ff3301384138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq7500 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6812 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_9_us r 2 h11)
    (cut2_10_9_8s r h7)
    (cut2_4_9_10s r h6)
    (cut2_9_z_us r 9 4 h12)
    (cut8_2_z_9p r 2 h13)
    (cut8_10_z_up r 2 8 h18)
    (cut8_4_z_10p r 2 h15)
    (cut8_9_z_up r 2 4 h17)
    (cut10_2_z_up r 8 9)
    (cut10_8_z_up r 8 2)
    (cut10_4_z_up r 8 10)
    (cut10_9_z_up r 8 4)
    (cut4_2_10_9s r h5)
    (cut4_8_10_us r 2 h9)
    (cut4_10_z_8s r 10 h10)
    (cut4_9_10_us r 4 h8)
    (cut9_2_z_up r 4 9 h14)
    (cut9_8_z_up r 4 2 h16)
    (cut9_10_z_up r 4 8)
    (cut9_4_z_10p r 4)

theorem seed27194 (r : Model) : Yes (asgn r) (seeds 27194) :=
  moveClause r 27194 (sparseMask 0x2f903a703d1062106be06e7079108e3097d09d00aa930e531393373338b338d339733f53671368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq7268 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6885 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 10 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_8_6_us r 2 h13)
    (cut2_10_6_8s r h7)
    (cut2_5_6_10s r h6)
    (cut2_6_z_5s r 6 h14)
    (cut8_2_z_us r 2 6 h17)
    (cut8_10_z_up r 2 8 h20)
    (cut8_5_z_10p r 2 h19)
    (cut8_6_z_us r 2 5 h16)
    (cut10_2_z_up r 8 6)
    (cut10_8_z_up r 8 2)
    (cut10_5_z_up r 8 10)
    (cut10_6_z_up r 8 5)
    (cut5_2_10_6s r h5)
    (cut5_8_10_us r 2 h9)
    (cut5_10_z_8s r 10 h12)
    (cut5_6_10_us r 5 h11)
    (cut6_2_z_us r 5 6 h18)
    (cut6_8_z_us r 5 2 h15)
    (cut6_10_z_8s r 5 h8)
    (cut6_5_z_10s r 5 h10)

theorem seed27195 (r : Model) : Yes (asgn r) (seeds 27195) :=
  moveClause r 27195 (sparseMask 0x2f303d1060906c106ff078e097d09d00aa930f93123312732193345338b338d33f5340d3571358b3701) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7340 r) rfl
  let h6 := neg h (eq7153 r) rfl
  let h7 := neg h (eq7140 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6568 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 10 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_5_us r 2 h16)
    (cut2_10_5_8s r h7)
    (cut2_6_5_10s r h6)
    (cut2_5_z_6s r 5 h15)
    (cut8_2_z_us r 2 5 h18)
    (cut8_10_z_up r 2 8 h20)
    (cut8_6_z_10p r 2 h19)
    (cut8_5_z_us r 2 6 h17)
    (cut10_2_z_up r 8 5)
    (cut10_8_z_up r 8 2)
    (cut10_6_z_up r 8 10)
    (cut10_5_z_up r 8 6)
    (cut6_2_10_us r 5 h13)
    (cut6_8_10_us r 2 h8)
    (cut6_10_z_8s r 10 h9)
    (cut6_5_10_us r 6 h10)
    (cut5_2_6_us r 5 h14)
    (cut5_8_6_us r 2 h12)
    (cut5_10_6_8s r h5)
    (cut5_6_z_10s r 6 h11)

theorem seed27196 (r : Model) : Yes (asgn r) (seeds 27196) :=
  moveClause r 27196 (sparseMask 0x3d1051505db07c7084808a108ec097d09cc09d00aa90b33315b315f31c5321d322132cd32fb32fd37cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7442 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 10 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 4 2 h14)
    (cut2_10_z_8s r 4 h11)
    (cut2_7_z_10s r 4 h10)
    (cut2_4_z_7s r 4 h13)
    (cut8_2_z_us r 2 4 h16)
    (cut8_10_z_up r 2 8 h20)
    (cut8_7_z_10p r 2 h17)
    (cut8_4_z_us r 2 7 h15)
    (cut10_2_z_up r 8 4)
    (cut10_8_z_up r 8 2)
    (cut10_7_z_up r 8 10)
    (cut10_4_z_up r 8 7)
    (cut7_2_10_us r 4 h9)
    (cut7_8_10_up r 2 h18)
    (cut7_10_z_8p r 10 h19)
    (cut7_4_10_us r 7 h6)
    (cut4_2_7_us r 4 h12)
    (cut4_8_7_us r 2 h8)
    (cut4_10_7_8s r h5)
    (cut4_7_z_10s r 7 h7)

theorem seed27197 (r : Model) : Yes (asgn r) (seeds 27197) :=
  moveClause r 27197 (sparseMask 0x2f903d106ed079107c7084808ec097d09c609cc09d00aa93139316b316f322133df3407340936713691) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7284 r) rfl
  let h6 := neg h (eq7268 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6627 r) rfl
  let h12 := neg h (eq6625 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1143 r) rfl
  let h18 := pos h (eq1252 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_6_us r 2 h13)
    (cut2_10_6_8s r h6)
    (cut2_7_6_10s r h5)
    (cut2_6_z_7s r 6 h12)
    (cut8_2_z_us r 2 6 h15)
    (cut8_10_z_up r 2 8 h20)
    (cut8_7_z_10p r 2 h16)
    (cut8_6_z_us r 2 7 h14)
    (cut10_2_z_up r 8 6)
    (cut10_8_z_up r 8 2)
    (cut10_7_z_up r 8 10)
    (cut10_6_z_up r 8 7)
    (cut7_2_10_us r 6 h10)
    (cut7_8_10_up r 2 h17)
    (cut7_10_z_8p r 10 h19)
    (cut7_6_10_us r 7 h7)
    (cut6_2_7_us r 6 h11)
    (cut6_8_7_us r 2 h9)
    (cut6_10_7_8p r h18)
    (cut6_7_z_10s r 7 h8)

theorem seed27198 (r : Model) : Yes (asgn r) (seeds 27198) :=
  moveClause r 27198 (sparseMask 0x3d1041904d808a1090f097d09d00aa90ad131c531c931cd3229329332ad3865) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7518 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6674 r) rfl
  let h10 := neg h (eq6672 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 10 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 3 2 h12)
    (cut2_10_z_8s r 3 h11)
    (cut2_9_z_10s r 3 h8)
    (cut2_3_z_9s r 3 h10)
    (cut8_2_z_us r 2 3 h13)
    (cut8_10_z_up r 2 8 h15)
    (cut8_9_z_10p r 2)
    (cut8_3_z_9p r 2 h14)
    (cut10_2_z_up r 8 3)
    (cut10_8_z_up r 8 2)
    (cut10_9_z_up r 8 10)
    (cut10_3_z_up r 8 9)
    (cut9_2_10_up r 3)
    (cut9_8_10_up r 2)
    (cut9_10_z_up r 10 8)
    (cut9_3_10_up r 9)
    (cut3_2_9_us r 3 h9)
    (cut3_8_9_us r 2 h7)
    (cut3_10_9_8s r h5)
    (cut3_9_z_10s r 9 h6)

theorem seed27199 (r : Model) : Yes (asgn r) (seeds 27199) :=
  moveClause r 27199 (sparseMask 0x3d1052105da08a1090f097d09d00aa90b3331c531d131d5322932ef33013881) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 2 8 10 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_8_z_us r 4 2 h12)
    (cut2_10_z_8s r 4 h11)
    (cut2_9_z_10s r 4 h8)
    (cut2_4_z_9s r 4 h10)
    (cut8_2_z_us r 2 4 h13)
    (cut8_10_z_up r 2 8 h15)
    (cut8_9_z_10p r 2)
    (cut8_4_z_9p r 2 h14)
    (cut10_2_z_up r 8 4)
    (cut10_8_z_up r 8 2)
    (cut10_9_z_up r 8 10)
    (cut10_4_z_up r 8 9)
    (cut9_2_10_up r 4)
    (cut9_8_10_up r 2)
    (cut9_10_z_up r 10 8)
    (cut9_4_10_up r 9)
    (cut4_2_9_us r 4 h9)
    (cut4_8_9_us r 2 h7)
    (cut4_10_9_8s r h5)
    (cut4_9_z_10s r 9 h6)

end ElevenFiveSAT
