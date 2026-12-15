import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed22159 (r : Model) : Yes (asgn r) (seeds 22159) :=
  moveClause r 22159 (sparseMask 0x33014502230267028103310375038f0547056305990625063d0655068509e109e30a7d0b4d306f30713075307730b730b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq27 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6536 r) rfl
  let h6 := neg h (eq6535 r) rfl
  let h7 := neg h (eq6503 r) rfl
  let h8 := neg h (eq6502 r) rfl
  let h9 := neg h (eq6500 r) rfl
  let h10 := neg h (eq6499 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq812 r) rfl
  let h13 := neg h (eq800 r) rfl
  let h14 := neg h (eq788 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq677 r) rfl
  let h18 := neg h (eq457 r) rfl
  let h19 := neg h (eq444 r) rfl
  let h20 := neg h (eq410 r) rfl
  let h21 := neg h (eq322 r) rfl
  let h22 := neg h (eq309 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTest r.q 0 1 2 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_5_us r 0 h10)
    (cut0_2_5_us r 1 h9)
    (cut0_4_5_us r 2 h6)
    (cut0_5_z_us r 5 4 h14)
    (cut1_0_z_5s r 0 h8)
    (cut1_2_z_us r 0 1 h20)
    (cut1_4_z_us r 0 2 h17)
    (cut1_5_z_us r 0 4 h13)
    (cut2_0_z_5s r 1 h7)
    (cut2_1_z_us r 1 0 h23)
    (cut2_4_z_us r 1 2 h16)
    (cut2_5_z_us r 1 4 h12)
    (cut4_0_z_5s r 2 h5)
    (cut4_1_z_us r 2 0 h22)
    (cut4_2_z_us r 2 1 h19)
    (cut4_5_z_us r 2 4 h11)
    (cut5_0_z_us r 4 5 h24)
    (cut5_1_z_us r 4 0 h21)
    (cut5_2_z_us r 4 1 h18)
    (cut5_4_z_us r 4 2 h15)

theorem seed22172 (r : Model) : Yes (asgn r) (seeds 22172) :=
  moveClause r 22172 (sparseMask 0x5b01c00223026702d40331037503e20547056305ec09130921092f094b09e109e30a7d0b71309f30a130a530a730c730c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq47 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6544 r) rfl
  let h6 := neg h (eq6543 r) rfl
  let h7 := neg h (eq6527 r) rfl
  let h8 := neg h (eq6526 r) rfl
  let h9 := neg h (eq6524 r) rfl
  let h10 := neg h (eq6523 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq444 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq309 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 0 1 2 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_9_us r 0 h10)
    (cut0_2_9_us r 1 h9)
    (cut0_4_9_us r 2 h6)
    (cut0_9_z_us r 9 4 h14)
    (cut1_0_z_9s r 0 h8)
    (cut1_2_z_us r 0 1 h18)
    (cut1_4_z_us r 0 2 h16)
    (cut1_9_z_us r 0 4 h13)
    (cut2_0_z_9s r 1 h7)
    (cut2_1_z_us r 1 0 h20)
    (cut2_4_z_us r 1 2 h15)
    (cut2_9_z_us r 1 4 h12)
    (cut4_0_z_9s r 2 h5)
    (cut4_1_z_us r 2 0 h19)
    (cut4_2_z_us r 2 1 h17)
    (cut4_9_z_us r 2 4 h11)
    (cut9_0_z_up r 4 9 h21)
    (cut9_1_z_up r 4 0 h22)
    (cut9_2_z_up r 4 1 h23)
    (cut9_4_z_up r 4 2 h24)

theorem seed22195 (r : Model) : Yes (asgn r) (seeds 22195) :=
  moveClause r 22195 (sparseMask 0x3d016d0223028102990331038f03a7063d0655069b06e7076f09e109e30a8b307b307d3081308330df30e130e330e530e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq32 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6559 r) rfl
  let h6 := neg h (eq6558 r) rfl
  let h7 := neg h (eq6557 r) rfl
  let h8 := neg h (eq6556 r) rfl
  let h9 := neg h (eq6555 r) rfl
  let h10 := neg h (eq6509 r) rfl
  let h11 := neg h (eq6508 r) rfl
  let h12 := neg h (eq6506 r) rfl
  let h13 := neg h (eq6505 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq410 r) rfl
  let h21 := neg h (eq334 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTest r.q 0 1 2 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_6_us r 0 h13)
    (cut0_2_6_us r 1 h12)
    (cut0_5_6_us r 2 h9)
    (cut0_6_z_5s r 6 h8)
    (cut1_0_z_6s r 0 h11)
    (cut1_2_z_us r 0 1 h20)
    (cut1_5_z_us r 0 2 h17)
    (cut1_6_z_5s r 0 h7)
    (cut2_0_z_6s r 1 h10)
    (cut2_1_z_us r 1 0 h23)
    (cut2_5_z_us r 1 2 h16)
    (cut2_6_z_5s r 1 h6)
    (cut5_0_z_6s r 2 h5)
    (cut5_1_z_us r 2 0 h22)
    (cut5_2_z_us r 2 1 h19)
    (cut5_6_z_us r 2 5 h14)
    (cut6_0_z_us r 5 6 h24)
    (cut6_1_z_us r 5 0 h21)
    (cut6_2_z_us r 5 1 h18)
    (cut6_5_z_us r 5 2 h15)

theorem seed22204 (r : Model) : Yes (asgn r) (seeds 22204) :=
  moveClause r 22204 (sparseMask 0x47018f0223028102af0331038f03bd063d065506af07b1082d09e109e30a8b30873089308d308f30e930eb30ed30ef30f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq37 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6564 r) rfl
  let h6 := neg h (eq6563 r) rfl
  let h7 := neg h (eq6562 r) rfl
  let h8 := neg h (eq6561 r) rfl
  let h9 := neg h (eq6560 r) rfl
  let h10 := neg h (eq6515 r) rfl
  let h11 := neg h (eq6514 r) rfl
  let h12 := neg h (eq6512 r) rfl
  let h13 := neg h (eq6511 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq480 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq410 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTest r.q 0 1 2 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_7_us r 0 h13)
    (cut0_2_7_us r 1 h12)
    (cut0_5_7_us r 2 h9)
    (cut0_7_z_5s r 7 h8)
    (cut1_0_z_7s r 0 h11)
    (cut1_2_z_us r 0 1 h20)
    (cut1_5_z_us r 0 2 h17)
    (cut1_7_z_5s r 0 h7)
    (cut2_0_z_7s r 1 h10)
    (cut2_1_z_us r 1 0 h23)
    (cut2_5_z_us r 1 2 h16)
    (cut2_7_z_5s r 1 h6)
    (cut5_0_z_7s r 2 h5)
    (cut5_1_z_us r 2 0 h22)
    (cut5_2_z_us r 2 1 h19)
    (cut5_7_z_us r 2 5 h14)
    (cut7_0_z_us r 5 7 h24)
    (cut7_1_z_us r 5 0 h21)
    (cut7_2_z_us r 5 1 h18)
    (cut7_5_z_us r 5 2 h15)

theorem seed22210 (r : Model) : Yes (asgn r) (seeds 22210) :=
  moveClause r 22210 (sparseMask 0x5101ab0223028102c30331038f03d1063d065506c1086508d509e109e30a8b309330953099309b30f330f530f730f930fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq42 r) rfl
  let h1 := neg h (eq1266 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6569 r) rfl
  let h6 := neg h (eq6568 r) rfl
  let h7 := neg h (eq6567 r) rfl
  let h8 := neg h (eq6566 r) rfl
  let h9 := neg h (eq6565 r) rfl
  let h10 := neg h (eq6521 r) rfl
  let h11 := neg h (eq6520 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq6517 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq410 r) rfl
  let h21 := neg h (eq355 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq275 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTest r.q 0 1 2 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut0_1_8_us r 0 h13)
    (cut0_2_8_us r 1 h12)
    (cut0_5_8_us r 2 h9)
    (cut0_8_z_5s r 8 h8)
    (cut1_0_z_8s r 0 h11)
    (cut1_2_z_us r 0 1 h20)
    (cut1_5_z_us r 0 2 h17)
    (cut1_8_z_5s r 0 h7)
    (cut2_0_z_8s r 1 h10)
    (cut2_1_z_us r 1 0 h23)
    (cut2_5_z_us r 1 2 h16)
    (cut2_8_z_5s r 1 h6)
    (cut5_0_z_8s r 2 h5)
    (cut5_1_z_us r 2 0 h22)
    (cut5_2_z_us r 2 1 h19)
    (cut5_8_z_us r 2 5 h14)
    (cut8_0_z_us r 5 8 h24)
    (cut8_1_z_us r 5 0 h21)
    (cut8_2_z_us r 5 1 h18)
    (cut8_5_z_us r 5 2 h15)

end ElevenFiveSAT
