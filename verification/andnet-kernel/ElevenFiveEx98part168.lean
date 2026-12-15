import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed26880 (r : Model) : Yes (asgn r) (seeds 26880) :=
  moveClause r 26880 (sparseMask 0x30503d1041f04d606c108a108d5097109bf09d00a8b0b0b31a131a5323b329f32a132ab357138433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq7140 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 5 10 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_8_us r 2 h13)
    (cut2_10_8_5s r h7)
    (cut2_3_8_10s r h6)
    (cut2_8_z_us r 8 3 h16)
    (cut5_2_z_8s r 2 h12)
    (cut5_10_z_us r 2 5 h14)
    (cut5_3_z_10s r 2 h9)
    (cut5_8_z_us r 2 3 h15)
    (cut10_2_z_up r 5 8)
    (cut10_5_z_up r 5 2)
    (cut10_3_z_up r 5 10)
    (cut10_8_z_up r 5 3)
    (cut3_2_10_8s r h5)
    (cut3_5_10_us r 2 h10)
    (cut3_10_z_5s r 10 h11)
    (cut3_8_10_us r 3 h8)
    (cut8_2_z_us r 3 8 h18)
    (cut8_5_z_us r 3 2 h17)
    (cut8_10_z_up r 3 5 h20)
    (cut8_3_z_10p r 3 h19)

theorem seed26881 (r : Model) : Yes (asgn r) (seeds 26881) :=
  moveClause r 26881 (sparseMask 0x30b03e2041f06d0092f0957097109bf0a8b0b1131d931dd323b329f32a132ad358138b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq7148 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6729 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 5 10 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_9_us r 2 h13)
    (cut2_10_9_5s r h7)
    (cut2_3_9_10s r h6)
    (cut2_9_z_us r 9 3 h16)
    (cut5_2_z_9s r 2 h12)
    (cut5_10_z_us r 2 5 h14)
    (cut5_3_z_10s r 2 h9)
    (cut5_9_z_us r 2 3 h15)
    (cut10_2_z_up r 5 9)
    (cut10_5_z_up r 5 2)
    (cut10_3_z_up r 5 10)
    (cut10_9_z_up r 5 3)
    (cut3_2_10_9s r h5)
    (cut3_5_10_us r 2 h10)
    (cut3_10_z_5s r 10 h11)
    (cut3_9_10_us r 3 h8)
    (cut9_2_z_up r 3 9 h17)
    (cut9_5_z_up r 3 2 h18)
    (cut9_10_z_up r 3 5)
    (cut9_3_z_10p r 3)

theorem seed26882 (r : Model) : Yes (asgn r) (seeds 26882) :=
  moveClause r 26882 (sparseMask 0x353038f045b049705270655066d097109bf0a8b0ad10b41310d32053209323b329b329d32b732f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 2 5 10 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h16)
    (cut2_10_z_5s r 3 h13)
    (cut2_4_z_10s r 3 h12)
    (cut2_3_z_us r 3 4 h18)
    (cut5_2_z_us r 2 3 h19)
    (cut5_10_z_us r 2 5 h14)
    (cut5_4_z_10s r 2 h5)
    (cut5_3_z_us r 2 4 h17)
    (cut10_2_z_up r 5 3)
    (cut10_5_z_up r 5 2)
    (cut10_4_z_up r 5 10)
    (cut10_3_z_up r 5 4)
    (cut4_2_10_us r 3 h11)
    (cut4_5_10_us r 2 h6)
    (cut4_10_z_5s r 10 h7)
    (cut4_3_10_us r 4 h8)
    (cut3_2_z_us r 4 3 h20)
    (cut3_5_z_us r 4 2 h15)
    (cut3_10_z_5s r 4 h10)
    (cut3_4_z_10s r 4 h9)

theorem seed26883 (r : Model) : Yes (asgn r) (seeds 26883) :=
  moveClause r 26883 (sparseMask 0x2f903a70527069b072f076f097109bf09c70a8b0b593123312732b732f332f532f732f935513689368b) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7281 r) rfl
  let h6 := neg h (eq7280 r) rfl
  let h7 := neg h (eq7124 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6591 r) rfl
  let h14 := neg h (eq6589 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 5 10 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_6_us r 2 h14)
    (cut2_10_6_5s r h7)
    (cut2_4_6_10s r h6)
    (cut2_6_z_us r 6 4 h18)
    (cut5_2_z_6s r 2 h13)
    (cut5_10_z_us r 2 5 h16)
    (cut5_4_z_10s r 2 h10)
    (cut5_6_z_us r 2 4 h17)
    (cut10_2_z_up r 5 6)
    (cut10_5_z_up r 5 2)
    (cut10_4_z_up r 5 10)
    (cut10_6_z_up r 5 4)
    (cut4_2_10_6s r h5)
    (cut4_5_10_us r 2 h11)
    (cut4_10_z_5s r 10 h12)
    (cut4_6_10_us r 4 h9)
    (cut6_2_z_us r 4 6 h20)
    (cut6_5_z_us r 4 2 h19)
    (cut6_10_z_us r 4 5 h15)
    (cut6_4_z_10s r 4 h8)

theorem seed26884 (r : Model) : Yes (asgn r) (seeds 26884) :=
  moveClause r 26884 (sparseMask 0x2ff03bd052706af07f3082d097109bf09cd0a8b0b633163316732b732f332f532fb32fd356137833785) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7406 r) rfl
  let h6 := neg h (eq7405 r) rfl
  let h7 := neg h (eq7132 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 5 10 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_7_us r 2 h14)
    (cut2_10_7_5s r h7)
    (cut2_4_7_10s r h6)
    (cut2_7_z_us r 7 4 h18)
    (cut5_2_z_7s r 2 h13)
    (cut5_10_z_us r 2 5 h16)
    (cut5_4_z_10s r 2 h10)
    (cut5_7_z_us r 2 4 h17)
    (cut10_2_z_up r 5 7)
    (cut10_5_z_up r 5 2)
    (cut10_4_z_up r 5 10)
    (cut10_7_z_up r 5 4)
    (cut4_2_10_7s r h5)
    (cut4_5_10_us r 2 h11)
    (cut4_10_z_5s r 10 h12)
    (cut4_7_10_us r 4 h9)
    (cut7_2_z_us r 4 7 h20)
    (cut7_5_z_us r 4 2 h19)
    (cut7_10_z_us r 4 5 h15)
    (cut7_4_z_10s r 4 h8)

theorem seed26885 (r : Model) : Yes (asgn r) (seeds 26885) :=
  moveClause r 26885 (sparseMask 0x30503d1052705d806c108a108d5097109bf09d00a8b0b6b31a131a532b732f332f532ff357138473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7504 r) rfl
  let h6 := neg h (eq7503 r) rfl
  let h7 := neg h (eq7140 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 5 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_8_us r 2 h13)
    (cut2_10_8_5s r h7)
    (cut2_4_8_10s r h6)
    (cut2_8_z_us r 8 4 h16)
    (cut5_2_z_8s r 2 h12)
    (cut5_10_z_us r 2 5 h14)
    (cut5_4_z_10s r 2 h9)
    (cut5_8_z_us r 2 4 h15)
    (cut10_2_z_up r 5 8)
    (cut10_5_z_up r 5 2)
    (cut10_4_z_up r 5 10)
    (cut10_8_z_up r 5 4)
    (cut4_2_10_8s r h5)
    (cut4_5_10_us r 2 h10)
    (cut4_10_z_5s r 10 h11)
    (cut4_8_10_us r 4 h8)
    (cut8_2_z_us r 4 8 h18)
    (cut8_5_z_us r 4 2 h17)
    (cut8_10_z_up r 4 5 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed26886 (r : Model) : Yes (asgn r) (seeds 26886) :=
  moveClause r 26886 (sparseMask 0x30b03e2052706d0092f0957097109bf0a8b0b7131d931dd32b732f332f53301358138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq7148 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 5 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_9_us r 2 h13)
    (cut2_10_9_5s r h7)
    (cut2_4_9_10s r h6)
    (cut2_9_z_us r 9 4 h16)
    (cut5_2_z_9s r 2 h12)
    (cut5_10_z_us r 2 5 h14)
    (cut5_4_z_10s r 2 h9)
    (cut5_9_z_us r 2 4 h15)
    (cut10_2_z_up r 5 9)
    (cut10_5_z_up r 5 2)
    (cut10_4_z_up r 5 10)
    (cut10_9_z_up r 5 4)
    (cut4_2_10_9s r h5)
    (cut4_5_10_us r 2 h10)
    (cut4_10_z_5s r 10 h11)
    (cut4_9_10_us r 4 h8)
    (cut9_2_z_up r 4 9 h17)
    (cut9_5_z_up r 4 2 h18)
    (cut9_10_z_up r 4 5)
    (cut9_4_z_10p r 4)

theorem seed26887 (r : Model) : Yes (asgn r) (seeds 26887) :=
  moveClause r 26887 (sparseMask 0x2ff03bd06af06ff07b5097109bf09c709cd0a8b312f316331673341338b338d340734093561378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7132 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 5 10 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_7_us r 2 h14)
    (cut2_10_7_5s r h7)
    (cut2_6_7_10s r h6)
    (cut2_7_z_6s r 7 h15)
    (cut5_2_z_7s r 2 h13)
    (cut5_10_z_us r 2 5 h18)
    (cut5_6_z_10s r 2 h11)
    (cut5_7_z_6s r 2 h12)
    (cut10_2_z_up r 5 7)
    (cut10_5_z_up r 5 2)
    (cut10_6_z_up r 5 10)
    (cut10_7_z_up r 5 6)
    (cut6_2_10_7s r h5)
    (cut6_5_10_us r 2 h10)
    (cut6_10_z_us r 10 5 h17)
    (cut6_7_10_us r 6 h9)
    (cut7_2_z_us r 6 7 h20)
    (cut7_5_z_us r 6 2 h19)
    (cut7_10_z_us r 6 5 h16)
    (cut7_6_z_10s r 6 h8)

theorem seed26888 (r : Model) : Yes (asgn r) (seeds 26888) :=
  moveClause r 26888 (sparseMask 0x30503d106c106ff078e0869097109bf09c709d00a8b313931a131a53345338b338d340d3571384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq7140 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 5 10 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_8_us r 2 h13)
    (cut2_10_8_5s r h7)
    (cut2_6_8_10s r h6)
    (cut2_8_z_6s r 8 h14)
    (cut5_2_z_8s r 2 h12)
    (cut5_10_z_us r 2 5 h16)
    (cut5_6_z_10s r 2 h10)
    (cut5_8_z_6s r 2 h11)
    (cut10_2_z_up r 5 8)
    (cut10_5_z_up r 5 2)
    (cut10_6_z_up r 5 10)
    (cut10_8_z_up r 5 6)
    (cut6_2_10_8s r h5)
    (cut6_5_10_us r 2 h9)
    (cut6_10_z_us r 10 5 h15)
    (cut6_8_10_us r 6 h8)
    (cut8_2_z_us r 6 8 h18)
    (cut8_5_z_us r 6 2 h17)
    (cut8_10_z_up r 6 5 h20)
    (cut8_6_z_10p r 6 h19)

theorem seed26889 (r : Model) : Yes (asgn r) (seeds 26889) :=
  moveClause r 26889 (sparseMask 0x30b03e206d006ff0901097109bf09c70a8b314331d931dd3349338b338d3411358138c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq7148 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 5 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_9_us r 2 h13)
    (cut2_10_9_5s r h7)
    (cut2_6_9_10s r h6)
    (cut2_9_z_6s r 9 h14)
    (cut5_2_z_9s r 2 h12)
    (cut5_10_z_us r 2 5 h16)
    (cut5_6_z_10s r 2 h10)
    (cut5_9_z_6s r 2 h11)
    (cut10_2_z_up r 5 9)
    (cut10_5_z_up r 5 2)
    (cut10_6_z_up r 5 10)
    (cut10_9_z_up r 5 6)
    (cut6_2_10_9s r h5)
    (cut6_5_10_us r 2 h9)
    (cut6_10_z_us r 10 5 h15)
    (cut6_9_10_us r 6 h8)
    (cut9_2_z_up r 6 9 h17)
    (cut9_5_z_up r 6 2 h18)
    (cut9_10_z_up r 6 5)
    (cut9_6_z_10p r 6)

theorem seed26890 (r : Model) : Yes (asgn r) (seeds 26890) :=
  moveClause r 26890 (sparseMask 0x38f040d065507c7097109bf09cd0a8b0ad1310d31533157321d32213259325b32a732a93391339335a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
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
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq6615 r) rfl
  let h15 := neg h (eq6613 r) rfl
  let h16 := neg h (eq6578 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 2 5 10 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h19)
    (cut2_10_z_5s r 3 h16)
    (cut2_7_z_10s r 3 h13)
    (cut2_3_z_7s r 3 h15)
    (cut5_2_z_us r 2 3 h20)
    (cut5_10_z_us r 2 5 h18)
    (cut5_7_z_10s r 2 h7)
    (cut5_3_z_7s r 2 h10)
    (cut10_2_z_up r 5 3)
    (cut10_5_z_up r 5 2)
    (cut10_7_z_up r 5 10)
    (cut10_3_z_up r 5 7)
    (cut7_2_10_us r 3 h12)
    (cut7_5_10_us r 2 h6)
    (cut7_10_z_us r 10 5 h17)
    (cut7_3_10_us r 7 h8)
    (cut3_2_7_us r 3 h14)
    (cut3_5_7_us r 2 h11)
    (cut3_10_7_5s r h5)
    (cut3_7_z_10s r 7 h9)

theorem seed26891 (r : Model) : Yes (asgn r) (seeds 26891) :=
  moveClause r 26891 (sparseMask 0x30b03b803e206d007c709050966097109bf09cd0a8b318131d931dd335b33913393358138c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7148 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 2 5 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_5_9_us r 2 h11)
    (cut2_10_9_5s r h6)
    (cut2_7_9_10s r h5)
    (cut2_9_z_7s r 9 h12)
    (cut5_2_z_9s r 2 h10)
    (cut5_10_z_us r 2 5 h14)
    (cut5_7_z_10s r 2 h8)
    (cut5_9_z_7s r 2 h9)
    (cut10_2_z_up r 5 9)
    (cut10_5_z_up r 5 2)
    (cut10_7_z_up r 5 10)
    (cut10_9_z_up r 5 7)
    (cut7_2_10_9p r h15)
    (cut7_5_10_us r 2 h7)
    (cut7_10_z_us r 10 5 h13)
    (cut7_9_10_up r 7 h18)
    (cut9_2_z_up r 7 9 h16)
    (cut9_5_z_up r 7 2 h17)
    (cut9_10_z_up r 7 5)
    (cut9_7_z_10p r 7)

theorem seed26892 (r : Model) : Yes (asgn r) (seeds 26892) :=
  moveClause r 26892 (sparseMask 0x2f903ce06be06f3078e0879097109bf09d00a8b3123312731a931ad33633365339733f5340d35513693) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7285 r) rfl
  let h6 := neg h (eq7124 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 5 10 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_6_us r 2 h15)
    (cut2_10_6_5s r h6)
    (cut2_8_6_10s r h5)
    (cut2_6_z_8s r 6 h13)
    (cut5_2_z_6s r 2 h14)
    (cut5_10_z_us r 2 5 h16)
    (cut5_8_z_10s r 2 h9)
    (cut5_6_z_8s r 2 h11)
    (cut10_2_z_up r 5 6)
    (cut10_5_z_up r 5 2)
    (cut10_8_z_up r 5 10)
    (cut10_6_z_up r 5 8)
    (cut8_2_10_up r 6 h17)
    (cut8_5_10_up r 2 h18)
    (cut8_10_z_up r 10 5 h20)
    (cut8_6_10_up r 8 h19)
    (cut6_2_8_us r 6 h12)
    (cut6_5_8_us r 2 h10)
    (cut6_10_8_us r 5 h8)
    (cut6_8_z_10s r 8 h7)

theorem seed26893 (r : Model) : Yes (asgn r) (seeds 26893) :=
  moveClause r 26893 (sparseMask 0x2ff03ce06be07bb0848087908ec097109bf09cc09d00a8b3163316731b131b53369336b33973561378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq7132 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 5 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_7_us r 2 h13)
    (cut2_10_7_5s r h6)
    (cut2_8_7_10s r h5)
    (cut2_7_z_8s r 7 h11)
    (cut5_2_z_7s r 2 h12)
    (cut5_10_z_us r 2 5 h14)
    (cut5_8_z_10s r 2 h7)
    (cut5_7_z_8s r 2 h9)
    (cut10_2_z_up r 5 7)
    (cut10_5_z_up r 5 2)
    (cut10_8_z_up r 5 10)
    (cut10_7_z_up r 5 8)
    (cut8_2_10_up r 7 h15)
    (cut8_5_10_up r 2 h16)
    (cut8_10_z_up r 10 5 h20)
    (cut8_7_10_up r 8 h17)
    (cut7_2_8_us r 7 h10)
    (cut7_5_8_us r 2 h8)
    (cut7_10_8_up r 5 h19)
    (cut7_8_z_10p r 8 h18)

theorem seed26894 (r : Model) : Yes (asgn r) (seeds 26894) :=
  moveClause r 26894 (sparseMask 0x38f04190655090f097109bf0a8b0ad1310d31c931cd32293287328932ad339b35c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7180 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq812 r) rfl
  let h16 := neg h (eq457 r) rfl
  fiveTest r.q 2 5 10 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_z_us r 3 2 h15)
    (cut2_10_z_5s r 3 h13)
    (cut2_9_z_10s r 3 h10)
    (cut2_3_z_9s r 3 h12)
    (cut5_2_z_us r 2 3 h16)
    (cut5_10_z_us r 2 5 h14)
    (cut5_9_z_10s r 2 h6)
    (cut5_3_z_9s r 2 h8)
    (cut10_2_z_up r 5 3)
    (cut10_5_z_up r 5 2)
    (cut10_9_z_up r 5 10)
    (cut10_3_z_up r 5 9)
    (cut9_2_10_up r 3)
    (cut9_5_10_up r 2)
    (cut9_10_z_up r 10 5)
    (cut9_3_10_up r 9)
    (cut3_2_9_us r 3 h11)
    (cut3_5_9_us r 2 h9)
    (cut3_10_9_5s r h5)
    (cut3_9_z_10s r 9 h7)

theorem seed26895 (r : Model) : Yes (asgn r) (seeds 26895) :=
  moveClause r 26895 (sparseMask 0x2f906f9090f097109bf0a8b3123312731e131e533773379339b3403341135513695) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq7124 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq1249 r) rfl
  fiveTest r.q 2 5 10 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_6_us r 2 h15)
    (cut2_10_6_5s r h6)
    (cut2_9_6_10s r h5)
    (cut2_6_z_9s r 6 h13)
    (cut5_2_z_6s r 2 h14)
    (cut5_10_z_us r 2 5 h16)
    (cut5_9_z_10s r 2 h9)
    (cut5_6_z_9s r 2 h11)
    (cut10_2_z_up r 5 6)
    (cut10_5_z_up r 5 2)
    (cut10_9_z_up r 5 10)
    (cut10_6_z_up r 5 9)
    (cut9_2_10_up r 6)
    (cut9_5_10_up r 2)
    (cut9_10_z_up r 10 5)
    (cut9_6_10_up r 9)
    (cut6_2_9_us r 6 h12)
    (cut6_5_9_us r 2 h10)
    (cut6_10_9_us r 5 h8)
    (cut6_9_z_10s r 9 h7)

theorem seed26896 (r : Model) : Yes (asgn r) (seeds 26896) :=
  moveClause r 26896 (sparseMask 0x2ff07c1090f0966097109bf09ca0a8b3163316731e931ed337d337f339b35613791) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7132 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 2 5 10 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_5_7_us r 2 h13)
    (cut2_10_7_5s r h6)
    (cut2_9_7_10s r h5)
    (cut2_7_z_9s r 7 h11)
    (cut5_2_z_7s r 2 h12)
    (cut5_10_z_us r 2 5 h14)
    (cut5_9_z_10s r 2 h7)
    (cut5_7_z_9s r 2 h9)
    (cut10_2_z_up r 5 7)
    (cut10_5_z_up r 5 2)
    (cut10_9_z_up r 5 10)
    (cut10_7_z_up r 5 9)
    (cut9_2_10_up r 7)
    (cut9_5_10_up r 2)
    (cut9_10_z_up r 10 5)
    (cut9_7_10_up r 9)
    (cut7_2_9_us r 7 h10)
    (cut7_5_9_us r 2 h8)
    (cut7_10_9_up r 5 h16)
    (cut7_9_z_10p r 9 h15)

theorem seed26897 (r : Model) : Yes (asgn r) (seeds 26897) :=
  moveClause r 26897 (sparseMask 0x37008b0145016d0299038f03a706250655069b07030719076f0a4f0a970b8130713077307b308130e53121312534df34e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq29 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1474 r) rfl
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
  fiveTestAlt r.q 2 6 1 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_5_us r 2 h9)
    (cut2_1_5_6s r h5)
    (cut2_0_5_us r 1 h12)
    (cut2_5_z_us r 5 0 h18)
    (cut6_2_z_us r 2 5 h20)
    (cut6_1_z_us r 2 6 h22)
    (cut6_0_z_us r 2 1 h23)
    (cut6_5_z_us r 2 0 h17)
    (cut1_2_6_5s r h6)
    (cut1_6_z_us r 6 2 h15)
    (cut1_0_6_us r 1 h10)
    (cut1_5_6_us r 0 h8)
    (cut0_2_z_5s r 1 h13)
    (cut0_6_z_us r 1 2 h16)
    (cut0_1_z_6s r 1 h11)
    (cut0_5_z_us r 1 0 h19)
    (cut5_2_z_us r 0 5 h21)
    (cut5_6_z_us r 0 2 h14)
    (cut5_1_z_6s r 0 h7)
    (cut5_0_z_us r 0 1 h24)

theorem seed26898 (r : Model) : Yes (asgn r) (seeds 26898) :=
  moveClause r 26898 (sparseMask 0x370093029902af03bd04af04c507190745078107f30807083d09f90a970b0331113115312d31533157316b316f35f735f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq29 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7208 r) rfl
  let h6 := neg h (eq7207 r) rfl
  let h7 := neg h (eq6627 r) rfl
  let h8 := neg h (eq6625 r) rfl
  let h9 := neg h (eq6615 r) rfl
  let h10 := neg h (eq6613 r) rfl
  let h11 := neg h (eq6594 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 2 6 1 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_7_us r 2 h8)
    (cut2_1_7_6s r h5)
    (cut2_3_7_us r 1 h10)
    (cut2_7_z_us r 7 3 h16)
    (cut6_2_z_7s r 2 h7)
    (cut6_1_z_us r 2 6 h24)
    (cut6_3_z_us r 2 1 h21)
    (cut6_7_z_us r 2 3 h14)
    (cut1_2_6_7s r h6)
    (cut1_6_z_us r 6 2 h19)
    (cut1_3_6_us r 1 h13)
    (cut1_7_6_us r 3 h11)
    (cut3_2_z_7s r 1 h9)
    (cut3_6_z_us r 1 2 h18)
    (cut3_1_z_6s r 1 h12)
    (cut3_7_z_us r 1 3 h15)
    (cut7_2_z_us r 3 7 h22)
    (cut7_6_z_us r 3 2 h17)
    (cut7_1_z_us r 3 6 h23)
    (cut7_3_z_us r 3 1 h20)

theorem seed26899 (r : Model) : Yes (asgn r) (seeds 26899) :=
  moveClause r 26899 (sparseMask 0x37008b0299038f03a7059905b106550685069b0719075b076f0a0d0a970b4d30d930dd30e53119311d3121312534df34e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq29 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7068 r) rfl
  let h6 := neg h (eq7067 r) rfl
  let h7 := neg h (eq6590 r) rfl
  let h8 := neg h (eq6588 r) rfl
  let h9 := neg h (eq6586 r) rfl
  let h10 := neg h (eq6584 r) rfl
  let h11 := neg h (eq6558 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 2 6 1 4 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_5_us r 2 h11)
    (cut2_1_5_6s r h5)
    (cut2_4_5_us r 1 h13)
    (cut2_5_z_us r 5 4 h19)
    (cut6_2_z_us r 2 5 h22)
    (cut6_1_z_us r 2 6 h24)
    (cut6_4_z_us r 2 1 h20)
    (cut6_5_z_us r 2 4 h17)
    (cut1_2_6_5s r h6)
    (cut1_6_z_us r 6 2 h16)
    (cut1_4_6_us r 1 h10)
    (cut1_5_6_us r 4 h8)
    (cut4_2_z_5s r 1 h12)
    (cut4_6_z_us r 1 2 h15)
    (cut4_1_z_6s r 1 h9)
    (cut4_5_z_us r 1 4 h18)
    (cut5_2_z_us r 4 5 h23)
    (cut5_6_z_us r 4 2 h14)
    (cut5_1_z_6s r 4 h7)
    (cut5_4_z_us r 4 1 h21)

theorem seed26900 (r : Model) : Yes (asgn r) (seeds 26900) :=
  moveClause r 26900 (sparseMask 0x37008b029902d403a703e2061b06d00719079e095709610a490a9730e53103314131d931dd3377337934df34e1362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq29 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7236 r) rfl
  let h6 := neg h (eq7235 r) rfl
  let h7 := neg h (eq7068 r) rfl
  let h8 := neg h (eq7067 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 2 6 1 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_5_us r 2 h15)
    (cut2_1_5_6s r h7)
    (cut2_9_5_us r 1 h14)
    (cut2_5_z_9s r 5 h12)
    (cut6_2_z_us r 2 5 h19)
    (cut6_1_z_us r 2 6 h20)
    (cut6_9_z_us r 2 1 h16)
    (cut6_5_z_9s r 2 h9)
    (cut1_2_6_5s r h8)
    (cut1_6_z_us r 6 2 h18)
    (cut1_9_6_us r 1 h13)
    (cut1_5_6_9s r h6)
    (cut9_2_z_up r 1 5 h22)
    (cut9_6_z_up r 1 2 h24)
    (cut9_1_z_up r 1 6 h21)
    (cut9_5_z_up r 1 9 h23)
    (cut5_2_9_us r 5 h11)
    (cut5_6_9_us r 2 h10)
    (cut5_1_9_6s r h5)
    (cut5_9_z_us r 9 1 h17)

theorem seed26901 (r : Model) : Yes (asgn r) (seeds 26901) :=
  moveClause r 26901 (sparseMask 0x37008b029903a70621071909bf09c70a4d0a9730e5310d314b320d3211338b338d34df34e136453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq29 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq7068 r) rfl
  let h8 := neg h (eq7067 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 2 6 1 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_5_us r 2 h15)
    (cut2_1_5_6s r h7)
    (cut2_10_5_us r 1 h14)
    (cut2_5_z_10s r 5 h12)
    (cut6_2_z_us r 2 5 h19)
    (cut6_1_z_us r 2 6 h20)
    (cut6_10_z_us r 2 1 h16)
    (cut6_5_z_10s r 2 h9)
    (cut1_2_6_5s r h8)
    (cut1_6_z_us r 6 2 h18)
    (cut1_10_6_us r 1 h13)
    (cut1_5_6_10s r h6)
    (cut10_2_z_up r 1 5)
    (cut10_6_z_up r 1 2)
    (cut10_1_z_up r 1 6)
    (cut10_5_z_up r 1 10)
    (cut5_2_10_us r 5 h11)
    (cut5_6_10_us r 2 h10)
    (cut5_1_10_6s r h5)
    (cut5_10_z_us r 10 1 h17)

theorem seed26902 (r : Model) : Yes (asgn r) (seeds 26902) :=
  moveClause r 26902 (sparseMask 0x8b00c90145016d038f03a704af06250655069b07030745076f09e90a970b8130713077307f308530e53245324735433545) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7118 r) rfl
  let h6 := neg h (eq7117 r) rfl
  let h7 := neg h (eq6735 r) rfl
  let h8 := neg h (eq6734 r) rfl
  let h9 := neg h (eq6558 r) rfl
  let h10 := neg h (eq6510 r) rfl
  let h11 := neg h (eq6507 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq899 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq184 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 2 6 3 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_5_us r 2 h9)
    (cut2_3_5_6s r h6)
    (cut2_0_5_us r 3 h12)
    (cut2_5_z_us r 5 0 h18)
    (cut6_2_z_us r 2 5 h21)
    (cut6_3_z_us r 2 6 h20)
    (cut6_0_z_us r 2 3 h23)
    (cut6_5_z_us r 2 0 h17)
    (cut3_2_6_5s r h5)
    (cut3_6_z_us r 6 2 h15)
    (cut3_0_6_us r 3 h10)
    (cut3_5_6_us r 0 h8)
    (cut0_2_z_5s r 3 h13)
    (cut0_6_z_us r 3 2 h16)
    (cut0_3_z_6s r 3 h11)
    (cut0_5_z_us r 3 0 h19)
    (cut5_2_z_us r 0 5 h22)
    (cut5_6_z_us r 0 2 h14)
    (cut5_3_z_6s r 0 h7)
    (cut5_0_z_us r 0 3 h24)

theorem seed26903 (r : Model) : Yes (asgn r) (seeds 26903) :=
  moveClause r 26903 (sparseMask 0x9300c9016d018f03bd04af04c507030745078107cb07f3083d09e90a970c0b307f30853089308f316b316f3249364f3651) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7252 r) rfl
  let h6 := neg h (eq7251 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6515 r) rfl
  let h11 := neg h (eq6512 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 2 6 3 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_7_us r 2 h9)
    (cut2_3_7_6s r h6)
    (cut2_0_7_us r 3 h10)
    (cut2_7_z_us r 7 0 h15)
    (cut6_2_z_7s r 2 h8)
    (cut6_3_z_us r 2 6 h21)
    (cut6_0_z_us r 2 3 h24)
    (cut6_7_z_us r 2 0 h14)
    (cut3_2_6_7s r h5)
    (cut3_6_z_us r 6 2 h18)
    (cut3_0_6_us r 3 h12)
    (cut3_7_6_us r 0 h7)
    (cut0_2_z_7s r 3 h11)
    (cut0_6_z_us r 3 2 h19)
    (cut0_3_z_6s r 3 h13)
    (cut0_7_z_us r 3 0 h16)
    (cut7_2_z_us r 0 7 h22)
    (cut7_6_z_us r 0 2 h17)
    (cut7_3_z_us r 0 6 h20)
    (cut7_0_z_us r 0 3 h23)

theorem seed26904 (r : Model) : Yes (asgn r) (seeds 26904) :=
  moveClause r 26904 (sparseMask 0x9700c9016d01ab03d104af04d9070307450791087d08a108e309e90a970c4d307f30853095309b31a931ad324b36613663) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7261 r) rfl
  let h6 := neg h (eq7260 r) rfl
  let h7 := neg h (eq6737 r) rfl
  let h8 := neg h (eq6658 r) rfl
  let h9 := neg h (eq6656 r) rfl
  let h10 := neg h (eq6521 r) rfl
  let h11 := neg h (eq6518 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 2 6 3 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_8_us r 2 h9)
    (cut2_3_8_6s r h6)
    (cut2_0_8_us r 3 h10)
    (cut2_8_z_us r 8 0 h15)
    (cut6_2_z_8s r 2 h8)
    (cut6_3_z_us r 2 6 h21)
    (cut6_0_z_us r 2 3 h24)
    (cut6_8_z_us r 2 0 h14)
    (cut3_2_6_8s r h5)
    (cut3_6_z_us r 6 2 h18)
    (cut3_0_6_us r 3 h12)
    (cut3_8_6_us r 0 h7)
    (cut0_2_z_8s r 3 h11)
    (cut0_6_z_us r 3 2 h19)
    (cut0_3_z_6s r 3 h13)
    (cut0_8_z_us r 3 0 h16)
    (cut8_2_z_us r 0 8 h22)
    (cut8_6_z_us r 0 2 h17)
    (cut8_3_z_us r 0 6 h20)
    (cut8_0_z_us r 0 3 h23)

theorem seed26905 (r : Model) : Yes (asgn r) (seeds 26905) :=
  moveClause r 26905 (sparseMask 0x9b00c9016d01c003e204af04ea07030745079e0913092f096109e90a970c8d307f308530a130a731e131e5324d36733675) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7270 r) rfl
  let h6 := neg h (eq7269 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6686 r) rfl
  let h9 := neg h (eq6684 r) rfl
  let h10 := neg h (eq6527 r) rfl
  let h11 := neg h (eq6524 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 2 6 3 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_9_us r 2 h9)
    (cut2_3_9_6s r h6)
    (cut2_0_9_us r 3 h10)
    (cut2_9_z_us r 9 0 h15)
    (cut6_2_z_9s r 2 h8)
    (cut6_3_z_us r 2 6 h19)
    (cut6_0_z_us r 2 3 h20)
    (cut6_9_z_us r 2 0 h14)
    (cut3_2_6_9s r h5)
    (cut3_6_z_us r 6 2 h17)
    (cut3_0_6_us r 3 h12)
    (cut3_9_6_us r 0 h7)
    (cut0_2_z_9s r 3 h11)
    (cut0_6_z_us r 3 2 h18)
    (cut0_3_z_6s r 3 h13)
    (cut0_9_z_us r 3 0 h16)
    (cut9_2_z_up r 0 9 h22)
    (cut9_6_z_up r 0 2 h24)
    (cut9_3_z_up r 0 6 h23)
    (cut9_0_z_up r 0 3 h21)

theorem seed26906 (r : Model) : Yes (asgn r) (seeds 26906) :=
  moveClause r 26906 (sparseMask 0x9f00c9016d04af070307450985099d09c709e90a970ccb307f308530ad30b332153219324f36853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7279 r) rfl
  let h6 := neg h (eq7278 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6533 r) rfl
  let h11 := neg h (eq6530 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq184 r) rfl
  fiveTestAlt r.q 2 6 3 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h9)
    (cut2_3_10_6s r h6)
    (cut2_0_10_us r 3 h10)
    (cut2_10_z_us r 10 0 h15)
    (cut6_2_z_10s r 2 h8)
    (cut6_3_z_us r 2 6 h19)
    (cut6_0_z_us r 2 3 h20)
    (cut6_10_z_us r 2 0 h14)
    (cut3_2_6_10s r h5)
    (cut3_6_z_us r 6 2 h17)
    (cut3_0_6_us r 3 h12)
    (cut3_10_6_us r 0 h7)
    (cut0_2_z_10s r 3 h11)
    (cut0_6_z_us r 3 2 h18)
    (cut0_3_z_6s r 3 h13)
    (cut0_10_z_us r 3 0 h16)
    (cut10_2_z_up r 0 10)
    (cut10_6_z_up r 0 2)
    (cut10_3_z_up r 0 6)
    (cut10_0_z_up r 0 3)

theorem seed26907 (r : Model) : Yes (asgn r) (seeds 26907) :=
  moveClause r 26907 (sparseMask 0x9300c9029902af03bd04af04c507190745078107df07f3083d0a370a970ac331113115316b316f324932513253364f3651) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7252 r) rfl
  let h6 := neg h (eq7251 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 2 6 3 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_7_us r 2 h11)
    (cut2_3_7_6s r h6)
    (cut2_1_7_us r 3 h7)
    (cut2_7_z_us r 7 1 h15)
    (cut6_2_z_7s r 2 h10)
    (cut6_3_z_us r 2 6 h21)
    (cut6_1_z_us r 2 3 h24)
    (cut6_7_z_us r 2 1 h14)
    (cut3_2_6_7s r h5)
    (cut3_6_z_us r 6 2 h18)
    (cut3_1_6_us r 3 h12)
    (cut3_7_6_us r 1 h9)
    (cut1_2_z_7s r 3 h8)
    (cut1_6_z_us r 3 2 h19)
    (cut1_3_z_6s r 3 h13)
    (cut1_7_z_us r 3 1 h16)
    (cut7_2_z_us r 1 7 h22)
    (cut7_6_z_us r 1 2 h17)
    (cut7_3_z_us r 1 6 h20)
    (cut7_1_z_us r 1 3 h23)

theorem seed26908 (r : Model) : Yes (asgn r) (seeds 26908) :=
  moveClause r 26908 (sparseMask 0x9700c9029902c303d104af04d9071907450791088f08a108e30a410a970ac33111311531a931ad324b3267326936613663) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7261 r) rfl
  let h6 := neg h (eq7260 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 2 6 3 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_8_us r 2 h11)
    (cut2_3_8_6s r h6)
    (cut2_1_8_us r 3 h7)
    (cut2_8_z_us r 8 1 h15)
    (cut6_2_z_8s r 2 h10)
    (cut6_3_z_us r 2 6 h21)
    (cut6_1_z_us r 2 3 h24)
    (cut6_8_z_us r 2 1 h14)
    (cut3_2_6_8s r h5)
    (cut3_6_z_us r 6 2 h18)
    (cut3_1_6_us r 3 h12)
    (cut3_8_6_us r 1 h9)
    (cut1_2_z_8s r 3 h8)
    (cut1_6_z_us r 3 2 h19)
    (cut1_3_z_6s r 3 h13)
    (cut1_8_z_us r 3 1 h16)
    (cut8_2_z_us r 1 8 h22)
    (cut8_6_z_us r 1 2 h17)
    (cut8_3_z_us r 1 6 h20)
    (cut8_1_z_us r 1 3 h23)

theorem seed26909 (r : Model) : Yes (asgn r) (seeds 26909) :=
  moveClause r 26909 (sparseMask 0x9f00c9029904af071907450991099d09c70a4d0a970ac33111311532153219324f3297329936853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7279 r) rfl
  let h6 := neg h (eq7278 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 2 6 3 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h11)
    (cut2_3_10_6s r h6)
    (cut2_1_10_us r 3 h7)
    (cut2_10_z_us r 10 1 h15)
    (cut6_2_z_10s r 2 h10)
    (cut6_3_z_us r 2 6 h19)
    (cut6_1_z_us r 2 3 h20)
    (cut6_10_z_us r 2 1 h14)
    (cut3_2_6_10s r h5)
    (cut3_6_z_us r 6 2 h17)
    (cut3_1_6_us r 3 h12)
    (cut3_10_6_us r 1 h9)
    (cut1_2_z_10s r 3 h8)
    (cut1_6_z_us r 3 2 h18)
    (cut1_3_z_6s r 3 h13)
    (cut1_10_z_us r 3 1 h16)
    (cut10_2_z_up r 1 10)
    (cut10_6_z_up r 1 2)
    (cut10_3_z_up r 1 6)
    (cut10_1_z_up r 1 3)

theorem seed26910 (r : Model) : Yes (asgn r) (seeds 26910) :=
  moveClause r 26910 (sparseMask 0x9700c903d104af04d905b105db0745075b079108a108c508e30a970adf0b6b3199319d31a931ad32413243324b36613663) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7261 r) rfl
  let h6 := neg h (eq7260 r) rfl
  let h7 := neg h (eq6737 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6650 r) rfl
  let h13 := neg h (eq6648 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 6 3 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_8_us r 2 h11)
    (cut2_3_8_6s r h6)
    (cut2_4_8_us r 3 h13)
    (cut2_8_z_us r 8 4 h16)
    (cut6_2_z_8s r 2 h10)
    (cut6_3_z_us r 2 6 h23)
    (cut6_4_z_us r 2 3 h21)
    (cut6_8_z_us r 2 4 h14)
    (cut3_2_6_8s r h5)
    (cut3_6_z_us r 6 2 h19)
    (cut3_4_6_us r 3 h9)
    (cut3_8_6_us r 4 h7)
    (cut4_2_z_8s r 3 h12)
    (cut4_6_z_us r 3 2 h18)
    (cut4_3_z_6s r 3 h8)
    (cut4_8_z_us r 3 4 h15)
    (cut8_2_z_us r 4 8 h24)
    (cut8_6_z_us r 4 2 h17)
    (cut8_3_z_us r 4 6 h22)
    (cut8_4_z_us r 4 3 h20)

theorem seed26911 (r : Model) : Yes (asgn r) (seeds 26911) :=
  moveClause r 26911 (sparseMask 0x9b00c903e204af04ea05b105ec0745075b079e092f094b09610a970adf0b7131d131d531e131e532413243324d36733675) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7270 r) rfl
  let h6 := neg h (eq7269 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6686 r) rfl
  let h11 := neg h (eq6684 r) rfl
  let h12 := neg h (eq6678 r) rfl
  let h13 := neg h (eq6676 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 2 6 3 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_9_us r 2 h11)
    (cut2_3_9_6s r h6)
    (cut2_4_9_us r 3 h13)
    (cut2_9_z_us r 9 4 h16)
    (cut6_2_z_9s r 2 h10)
    (cut6_3_z_us r 2 6 h20)
    (cut6_4_z_us r 2 3 h19)
    (cut6_9_z_us r 2 4 h14)
    (cut3_2_6_9s r h5)
    (cut3_6_z_us r 6 2 h18)
    (cut3_4_6_us r 3 h9)
    (cut3_9_6_us r 4 h7)
    (cut4_2_z_9s r 3 h12)
    (cut4_6_z_us r 3 2 h17)
    (cut4_3_z_6s r 3 h8)
    (cut4_9_z_us r 3 4 h15)
    (cut9_2_z_up r 4 9 h21)
    (cut9_6_z_up r 4 2 h24)
    (cut9_3_z_up r 4 6 h22)
    (cut9_4_z_up r 4 3 h23)

theorem seed26912 (r : Model) : Yes (asgn r) (seeds 26912) :=
  moveClause r 26912 (sparseMask 0x9300c903bd04af04c5069b06af0745076f078107b1082d083d0a970aed30ef31633167316b316f324532473597364f3651) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7252 r) rfl
  let h6 := neg h (eq7251 r) rfl
  let h7 := neg h (eq7159 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 2 6 3 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_7_us r 2 h11)
    (cut2_3_7_6s r h6)
    (cut2_5_7_us r 3 h13)
    (cut2_7_z_5s r 7 h14)
    (cut6_2_z_7s r 2 h10)
    (cut6_3_z_us r 2 6 h23)
    (cut6_5_z_us r 2 3 h21)
    (cut6_7_z_us r 2 5 h15)
    (cut3_2_6_7s r h5)
    (cut3_6_z_us r 6 2 h19)
    (cut3_5_6_us r 3 h9)
    (cut3_7_6_5s r h7)
    (cut5_2_z_7s r 3 h12)
    (cut5_6_z_us r 3 2 h18)
    (cut5_3_z_6s r 3 h8)
    (cut5_7_z_us r 3 5 h16)
    (cut7_2_z_us r 5 7 h24)
    (cut7_6_z_us r 5 2 h17)
    (cut7_3_z_us r 5 6 h22)
    (cut7_5_z_us r 5 3 h20)

theorem seed26913 (r : Model) : Yes (asgn r) (seeds 26913) :=
  moveClause r 26913 (sparseMask 0x9700c903d104af04d9069b06c10745076f0791086508d508e30a970aed30f931a131a531a931ad32453247359936613663) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7261 r) rfl
  let h6 := neg h (eq7260 r) rfl
  let h7 := neg h (eq7160 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 6 3 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_8_us r 2 h11)
    (cut2_3_8_6s r h6)
    (cut2_5_8_us r 3 h13)
    (cut2_8_z_5s r 8 h14)
    (cut6_2_z_8s r 2 h10)
    (cut6_3_z_us r 2 6 h23)
    (cut6_5_z_us r 2 3 h21)
    (cut6_8_z_us r 2 5 h15)
    (cut3_2_6_8s r h5)
    (cut3_6_z_us r 6 2 h19)
    (cut3_5_6_us r 3 h9)
    (cut3_8_6_5s r h7)
    (cut5_2_z_8s r 3 h12)
    (cut5_6_z_us r 3 2 h18)
    (cut5_3_z_6s r 3 h8)
    (cut5_8_z_us r 3 5 h16)
    (cut8_2_z_us r 5 8 h24)
    (cut8_6_z_us r 5 2 h17)
    (cut8_3_z_us r 5 6 h22)
    (cut8_5_z_us r 5 3 h20)

theorem seed26914 (r : Model) : Yes (asgn r) (seeds 26914) :=
  moveClause r 26914 (sparseMask 0x9f00c904af069b0745076f097109bf09c70a970aed310d320d32113215321932453247359d36853687) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7279 r) rfl
  let h6 := neg h (eq7278 r) rfl
  let h7 := neg h (eq7162 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 2 6 3 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h11)
    (cut2_3_10_6s r h6)
    (cut2_5_10_us r 3 h13)
    (cut2_10_z_5s r 10 h14)
    (cut6_2_z_10s r 2 h10)
    (cut6_3_z_us r 2 6 h20)
    (cut6_5_z_us r 2 3 h19)
    (cut6_10_z_us r 2 5 h15)
    (cut3_2_6_10s r h5)
    (cut3_6_z_us r 6 2 h18)
    (cut3_5_6_us r 3 h9)
    (cut3_10_6_5s r h7)
    (cut5_2_z_10s r 3 h12)
    (cut5_6_z_us r 3 2 h17)
    (cut5_3_z_6s r 3 h8)
    (cut5_10_z_us r 3 5 h16)
    (cut10_2_z_up r 5 10)
    (cut10_6_z_up r 5 2)
    (cut10_3_z_up r 5 6)
    (cut10_5_z_up r 5 3)

theorem seed26915 (r : Model) : Yes (asgn r) (seeds 26915) :=
  moveClause r 26915 (sparseMask 0x9300c903d104af04d90745079107bb084b08e308ef0a970b0b316b316f317731b131b5324b327933eb33ed364f365136ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq7252 r) rfl
  let h7 := neg h (eq7251 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6737 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq6631 r) rfl
  let h15 := neg h (eq6627 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq932 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 6 3 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_7_us r 2 h16)
    (cut2_3_7_6s r h7)
    (cut2_8_7_us r 3 h14)
    (cut2_7_z_8s r 7 h13)
    (cut6_2_z_7s r 2 h15)
    (cut6_3_z_us r 2 6 h23)
    (cut6_8_z_us r 2 3 h18)
    (cut6_7_z_8s r 2 h9)
    (cut3_2_6_7s r h6)
    (cut3_6_z_us r 6 2 h21)
    (cut3_8_6_us r 3 h11)
    (cut3_7_6_8s r h5)
    (cut8_2_z_us r 3 7 h24)
    (cut8_6_z_us r 3 2 h20)
    (cut8_3_z_us r 3 6 h22)
    (cut8_7_z_us r 3 8 h19)
    (cut7_2_8_us r 7 h12)
    (cut7_6_8_us r 2 h8)
    (cut7_3_8_us r 6 h10)
    (cut7_8_z_us r 8 3 h17)

theorem seed26916 (r : Model) : Yes (asgn r) (seeds 26916) :=
  moveClause r 26916 (sparseMask 0x31103ce040704af04d90745079108e3097d09d00a970b0b31c5321532193225324b33f53685368736b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7300 r) rfl
  let h6 := neg h (eq7279 r) rfl
  let h7 := neg h (eq7278 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6670 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 6 3 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h12)
    (cut2_3_10_6s r h7)
    (cut2_8_10_us r 3 h10)
    (cut2_10_z_8s r 10 h13)
    (cut6_2_z_10s r 2 h11)
    (cut6_3_z_us r 2 6 h18)
    (cut6_8_z_us r 2 3 h14)
    (cut6_10_z_8s r 2 h8)
    (cut3_2_6_10s r h6)
    (cut3_6_z_us r 6 2 h16)
    (cut3_8_6_us r 3 h9)
    (cut3_10_6_8s r h5)
    (cut8_2_z_10p r 3 h19)
    (cut8_6_z_us r 3 2 h15)
    (cut8_3_z_us r 3 6 h17)
    (cut8_10_z_up r 3 8 h20)
    (cut10_2_z_up r 8 10)
    (cut10_6_z_up r 8 2)
    (cut10_3_z_up r 8 6)
    (cut10_8_z_up r 8 3)

theorem seed26917 (r : Model) : Yes (asgn r) (seeds 26917) :=
  moveClause r 26917 (sparseMask 0x9300c903e204af04ea0745079e07c10856096109690a970b11316b316f318131e931ed324d329133f933fb364f365136bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7305 r) rfl
  let h6 := neg h (eq7252 r) rfl
  let h7 := neg h (eq7251 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq6636 r) rfl
  let h15 := neg h (eq6627 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 6 3 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_7_us r 2 h16)
    (cut2_3_7_6s r h7)
    (cut2_9_7_us r 3 h14)
    (cut2_7_z_9s r 7 h13)
    (cut6_2_z_7s r 2 h15)
    (cut6_3_z_us r 2 6 h20)
    (cut6_9_z_us r 2 3 h18)
    (cut6_7_z_9s r 2 h9)
    (cut3_2_6_7s r h6)
    (cut3_6_z_us r 6 2 h19)
    (cut3_9_6_us r 3 h11)
    (cut3_7_6_9s r h5)
    (cut9_2_z_up r 3 7 h21)
    (cut9_6_z_up r 3 2 h23)
    (cut9_3_z_up r 3 6 h22)
    (cut9_7_z_up r 3 9 h24)
    (cut7_2_9_us r 7 h12)
    (cut7_6_9_us r 2 h8)
    (cut7_3_9_us r 6 h10)
    (cut7_9_z_us r 9 3 h17)

theorem seed26918 (r : Model) : Yes (asgn r) (seeds 26918) :=
  moveClause r 26918 (sparseMask 0x9700c903d003e204af04d804ea07450790079e087308f60961096e0a970b1131a931ad31bd31f1324d33ff3661366336bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq7261 r) rfl
  let h7 := neg h (eq7260 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 6 3 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_8_us r 2 h13)
    (cut2_3_8_6s r h7)
    (cut2_9_8_us r 3 h11)
    (cut2_8_z_9s r 8 h10)
    (cut6_2_z_8s r 2 h12)
    (cut6_3_z_us r 2 6 h16)
    (cut6_9_z_us r 2 3 h14)
    (cut6_8_z_9s r 2 h8)
    (cut3_2_6_8s r h6)
    (cut3_6_z_us r 6 2 h15)
    (cut3_9_6_us r 3 h9)
    (cut3_8_6_9s r h5)
    (cut9_2_z_up r 3 8 h18)
    (cut9_6_z_up r 3 2 h22)
    (cut9_3_z_up r 3 6 h20)
    (cut9_8_z_up r 3 9 h23)
    (cut8_2_9_up r 8 h17)
    (cut8_6_9_up r 2 h21)
    (cut8_3_9_up r 6 h19)
    (cut8_9_z_up r 9 3 h24)

theorem seed26919 (r : Model) : Yes (asgn r) (seeds 26919) :=
  moveClause r 26919 (sparseMask 0x2f303a7040704af0621074509bf09c70a970b1530e5310d320d3211324f338b338d3543354536c536c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7311 r) rfl
  let h6 := neg h (eq7310 r) rfl
  let h7 := neg h (eq7118 r) rfl
  let h8 := neg h (eq7117 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 6 3 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_5_us r 2 h15)
    (cut2_3_5_6s r h8)
    (cut2_10_5_us r 3 h14)
    (cut2_5_z_10s r 5 h13)
    (cut6_2_z_us r 2 5 h20)
    (cut6_3_z_us r 2 6 h19)
    (cut6_10_z_us r 2 3 h16)
    (cut6_5_z_10s r 2 h9)
    (cut3_2_6_5s r h7)
    (cut3_6_z_us r 6 2 h18)
    (cut3_10_6_us r 3 h11)
    (cut3_5_6_10s r h6)
    (cut10_2_z_up r 3 5)
    (cut10_6_z_up r 3 2)
    (cut10_3_z_up r 3 6)
    (cut10_5_z_up r 3 10)
    (cut5_2_10_us r 5 h12)
    (cut5_6_10_us r 2 h10)
    (cut5_3_10_6s r h5)
    (cut5_10_z_us r 10 3 h17)

theorem seed26920 (r : Model) : Yes (asgn r) (seeds 26920) :=
  moveClause r 26920 (sparseMask 0x9300c904af074507c709c709cd0a970b15316b316f318b321d3221324f32a934073409364f365136c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq7252 r) rfl
  let h7 := neg h (eq7251 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq6641 r) rfl
  let h15 := neg h (eq6627 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 2 6 3 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_7_us r 2 h16)
    (cut2_3_7_6s r h7)
    (cut2_10_7_us r 3 h14)
    (cut2_7_z_10s r 7 h13)
    (cut6_2_z_7s r 2 h15)
    (cut6_3_z_us r 2 6 h20)
    (cut6_10_z_us r 2 3 h18)
    (cut6_7_z_10s r 2 h9)
    (cut3_2_6_7s r h6)
    (cut3_6_z_us r 6 2 h19)
    (cut3_10_6_us r 3 h11)
    (cut3_7_6_10s r h5)
    (cut10_2_z_up r 3 7)
    (cut10_6_z_up r 3 2)
    (cut10_3_z_up r 3 6)
    (cut10_7_z_up r 3 10)
    (cut7_2_10_us r 7 h12)
    (cut7_6_10_us r 2 h8)
    (cut7_3_10_us r 6 h10)
    (cut7_10_z_us r 10 3 h17)

theorem seed26921 (r : Model) : Yes (asgn r) (seeds 26921) :=
  moveClause r 26921 (sparseMask 0x9700c903ce04af04d60745078e087909c709d00a970b1531a931ad31c53225324f340d3661366336cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7313 r) rfl
  let h6 := neg h (eq7261 r) rfl
  let h7 := neg h (eq7260 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6739 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 6 3 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_8_us r 2 h13)
    (cut2_3_8_6s r h7)
    (cut2_10_8_us r 3 h11)
    (cut2_8_z_10s r 8 h10)
    (cut6_2_z_8s r 2 h12)
    (cut6_3_z_us r 2 6 h16)
    (cut6_10_z_us r 2 3 h14)
    (cut6_8_z_10s r 2 h8)
    (cut3_2_6_8s r h6)
    (cut3_6_z_us r 6 2 h15)
    (cut3_10_6_us r 3 h9)
    (cut3_8_6_10s r h5)
    (cut10_2_z_up r 3 8)
    (cut10_6_z_up r 3 2)
    (cut10_3_z_up r 3 6)
    (cut10_8_z_up r 3 10)
    (cut8_2_10_up r 8 h17)
    (cut8_6_10_up r 2 h19)
    (cut8_3_10_up r 6 h18)
    (cut8_10_z_up r 10 3 h20)

theorem seed26922 (r : Model) : Yes (asgn r) (seeds 26922) :=
  moveClause r 26922 (sparseMask 0x8b01030145016d038f03a705b106250655069b0703075b076f09fd0a970b813071307730bb30bd30e532b932bb35473549) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1474 r) rfl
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
  fiveTestAlt r.q 2 6 4 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_5_us r 2 h9)
    (cut2_4_5_6s r h6)
    (cut2_0_5_us r 4 h12)
    (cut2_5_z_us r 5 0 h18)
    (cut6_2_z_us r 2 5 h21)
    (cut6_4_z_us r 2 6 h20)
    (cut6_0_z_us r 2 4 h23)
    (cut6_5_z_us r 2 0 h17)
    (cut4_2_6_5s r h5)
    (cut4_6_z_us r 6 2 h15)
    (cut4_0_6_us r 4 h10)
    (cut4_5_6_us r 0 h8)
    (cut0_2_z_5s r 4 h13)
    (cut0_6_z_us r 4 2 h16)
    (cut0_4_z_6s r 4 h11)
    (cut0_5_z_us r 4 0 h19)
    (cut5_2_z_us r 0 5 h22)
    (cut5_6_z_us r 0 2 h14)
    (cut5_4_z_6s r 0 h7)
    (cut5_0_z_us r 0 4 h24)

theorem seed26923 (r : Model) : Yes (asgn r) (seeds 26923) :=
  moveClause r 26923 (sparseMask 0x930103016d018f03bd05b105c70703075b078107cb07f3083d09fd0a970c0b3089308f30bb30bd316b316f32bd36533655) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1543 r) rfl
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
  fiveTestAlt r.q 2 6 4 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_7_us r 2 h9)
    (cut2_4_7_6s r h6)
    (cut2_0_7_us r 4 h12)
    (cut2_7_z_us r 7 0 h15)
    (cut6_2_z_7s r 2 h8)
    (cut6_4_z_us r 2 6 h21)
    (cut6_0_z_us r 2 4 h24)
    (cut6_7_z_us r 2 0 h14)
    (cut4_2_6_7s r h5)
    (cut4_6_z_us r 6 2 h18)
    (cut4_0_6_us r 4 h10)
    (cut4_7_6_us r 0 h7)
    (cut0_2_z_7s r 4 h13)
    (cut0_6_z_us r 4 2 h19)
    (cut0_4_z_6s r 4 h11)
    (cut0_7_z_us r 4 0 h16)
    (cut7_2_z_us r 0 7 h22)
    (cut7_6_z_us r 0 2 h17)
    (cut7_4_z_us r 0 6 h20)
    (cut7_0_z_us r 0 4 h23)

theorem seed26924 (r : Model) : Yes (asgn r) (seeds 26924) :=
  moveClause r 26924 (sparseMask 0x970103016d01ab03d105b105db0703075b0791087d08a108e309fd0a970c4d3095309b30bb30bd31a931ad32bf36653667) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1576 r) rfl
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
  fiveTestAlt r.q 2 6 4 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_8_us r 2 h9)
    (cut2_4_8_6s r h6)
    (cut2_0_8_us r 4 h12)
    (cut2_8_z_us r 8 0 h15)
    (cut6_2_z_8s r 2 h8)
    (cut6_4_z_us r 2 6 h21)
    (cut6_0_z_us r 2 4 h24)
    (cut6_8_z_us r 2 0 h14)
    (cut4_2_6_8s r h5)
    (cut4_6_z_us r 6 2 h18)
    (cut4_0_6_us r 4 h10)
    (cut4_8_6_us r 0 h7)
    (cut0_2_z_8s r 4 h13)
    (cut0_6_z_us r 4 2 h19)
    (cut0_4_z_6s r 4 h11)
    (cut0_8_z_us r 4 0 h16)
    (cut8_2_z_us r 0 8 h22)
    (cut8_6_z_us r 0 2 h17)
    (cut8_4_z_us r 0 6 h20)
    (cut8_0_z_us r 0 4 h23)

theorem seed26925 (r : Model) : Yes (asgn r) (seeds 26925) :=
  moveClause r 26925 (sparseMask 0x9b0103016d01c003e205b105ec0703075b079e0913092f096109fd0a970c8d30a130a730bb30bd31e131e532c136773679) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1608 r) rfl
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
  fiveTestAlt r.q 2 6 4 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_9_us r 2 h9)
    (cut2_4_9_6s r h6)
    (cut2_0_9_us r 4 h12)
    (cut2_9_z_us r 9 0 h15)
    (cut6_2_z_9s r 2 h8)
    (cut6_4_z_us r 2 6 h19)
    (cut6_0_z_us r 2 4 h20)
    (cut6_9_z_us r 2 0 h14)
    (cut4_2_6_9s r h5)
    (cut4_6_z_us r 6 2 h17)
    (cut4_0_6_us r 4 h10)
    (cut4_9_6_us r 0 h7)
    (cut0_2_z_9s r 4 h13)
    (cut0_6_z_us r 4 2 h18)
    (cut0_4_z_6s r 4 h11)
    (cut0_9_z_us r 4 0 h16)
    (cut9_2_z_up r 0 9 h22)
    (cut9_6_z_up r 0 2 h24)
    (cut9_4_z_up r 0 6 h23)
    (cut9_0_z_up r 0 4 h21)

theorem seed26926 (r : Model) : Yes (asgn r) (seeds 26926) :=
  moveClause r 26926 (sparseMask 0x930103029902af03bd05b105c70719075b078107df07f3083d0a370a970b253119311d316b316f3251325332bd36533655) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7254 r) rfl
  let h6 := neg h (eq7253 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 2 6 4 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_7_us r 2 h11)
    (cut2_4_7_6s r h6)
    (cut2_1_7_us r 4 h8)
    (cut2_7_z_us r 7 1 h15)
    (cut6_2_z_7s r 2 h10)
    (cut6_4_z_us r 2 6 h21)
    (cut6_1_z_us r 2 4 h24)
    (cut6_7_z_us r 2 1 h14)
    (cut4_2_6_7s r h5)
    (cut4_6_z_us r 6 2 h18)
    (cut4_1_6_us r 4 h12)
    (cut4_7_6_us r 1 h7)
    (cut1_2_z_7s r 4 h9)
    (cut1_6_z_us r 4 2 h19)
    (cut1_4_z_6s r 4 h13)
    (cut1_7_z_us r 4 1 h16)
    (cut7_2_z_us r 1 7 h22)
    (cut7_6_z_us r 1 2 h17)
    (cut7_4_z_us r 1 6 h20)
    (cut7_1_z_us r 1 4 h23)

theorem seed26927 (r : Model) : Yes (asgn r) (seeds 26927) :=
  moveClause r 26927 (sparseMask 0x970103029902c303d105b105db0719075b0791088f08a108e30a410a970b253119311d31a931ad3267326932bf36653667) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7263 r) rfl
  let h6 := neg h (eq7262 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 2 6 4 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_8_us r 2 h11)
    (cut2_4_8_6s r h6)
    (cut2_1_8_us r 4 h8)
    (cut2_8_z_us r 8 1 h15)
    (cut6_2_z_8s r 2 h10)
    (cut6_4_z_us r 2 6 h21)
    (cut6_1_z_us r 2 4 h24)
    (cut6_8_z_us r 2 1 h14)
    (cut4_2_6_8s r h5)
    (cut4_6_z_us r 6 2 h18)
    (cut4_1_6_us r 4 h12)
    (cut4_8_6_us r 1 h7)
    (cut1_2_z_8s r 4 h9)
    (cut1_6_z_us r 4 2 h19)
    (cut1_4_z_6s r 4 h13)
    (cut1_8_z_us r 4 1 h16)
    (cut8_2_z_us r 1 8 h22)
    (cut8_6_z_us r 1 2 h17)
    (cut8_4_z_us r 1 6 h20)
    (cut8_1_z_us r 1 4 h23)

theorem seed26928 (r : Model) : Yes (asgn r) (seeds 26928) :=
  moveClause r 26928 (sparseMask 0x97010303d104af04d905b105db0745075b079108a108b308e30a970b0b0b413191319531a931ad3241324332bf36653667) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7263 r) rfl
  let h6 := neg h (eq7262 r) rfl
  let h7 := neg h (eq6795 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6646 r) rfl
  let h13 := neg h (eq6644 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 6 4 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_8_us r 2 h11)
    (cut2_4_8_6s r h6)
    (cut2_3_8_us r 4 h13)
    (cut2_8_z_us r 8 3 h16)
    (cut6_2_z_8s r 2 h10)
    (cut6_4_z_us r 2 6 h21)
    (cut6_3_z_us r 2 4 h23)
    (cut6_8_z_us r 2 3 h14)
    (cut4_2_6_8s r h5)
    (cut4_6_z_us r 6 2 h18)
    (cut4_3_6_us r 4 h8)
    (cut4_8_6_us r 3 h7)
    (cut3_2_z_8s r 4 h12)
    (cut3_6_z_us r 4 2 h19)
    (cut3_4_z_6s r 4 h9)
    (cut3_8_z_us r 4 3 h15)
    (cut8_2_z_us r 3 8 h24)
    (cut8_6_z_us r 3 2 h17)
    (cut8_4_z_us r 3 6 h20)
    (cut8_3_z_us r 3 4 h22)

theorem seed26929 (r : Model) : Yes (asgn r) (seeds 26929) :=
  moveClause r 26929 (sparseMask 0x97010303d105b105c705db075b07810791083d084b086d08ef0a970b63317731a931ad31b131b532bd33df3665366736d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7317 r) rfl
  let h6 := neg h (eq7263 r) rfl
  let h7 := neg h (eq7262 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6794 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6631 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq943 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 6 4 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_8_us r 2 h13)
    (cut2_4_8_6s r h7)
    (cut2_7_8_us r 4 h11)
    (cut2_8_z_7s r 8 h14)
    (cut6_2_z_8s r 2 h12)
    (cut6_4_z_us r 2 6 h23)
    (cut6_7_z_us r 2 4 h17)
    (cut6_8_z_7s r 2 h8)
    (cut4_2_6_8s r h6)
    (cut4_6_z_us r 6 2 h20)
    (cut4_7_6_us r 4 h9)
    (cut4_8_6_7s r h5)
    (cut7_2_z_8s r 4 h10)
    (cut7_6_z_us r 4 2 h19)
    (cut7_4_z_us r 4 6 h22)
    (cut7_8_z_us r 4 7 h15)
    (cut8_2_z_us r 7 8 h24)
    (cut8_6_z_us r 7 2 h18)
    (cut8_4_z_us r 7 6 h21)
    (cut8_7_z_us r 7 4 h16)

theorem seed26930 (r : Model) : Yes (asgn r) (seeds 26930) :=
  moveClause r 26930 (sparseMask 0x9b010303d003e205b105db05ec075b0791079e08e308f60909096e0a970b6b31bd31e131e531f132bf33f13677367936df) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7323 r) rfl
  let h6 := neg h (eq7272 r) rfl
  let h7 := neg h (eq7271 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6795 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6666 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 6 4 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_9_us r 2 h12)
    (cut2_4_9_6s r h7)
    (cut2_8_9_us r 4 h10)
    (cut2_9_z_8s r 9 h13)
    (cut6_2_z_9s r 2 h11)
    (cut6_4_z_us r 2 6 h18)
    (cut6_8_z_us r 2 4 h14)
    (cut6_9_z_8s r 2 h8)
    (cut4_2_6_9s r h6)
    (cut4_6_z_us r 6 2 h16)
    (cut4_8_6_us r 4 h9)
    (cut4_9_6_8s r h5)
    (cut8_2_z_9p r 4 h19)
    (cut8_6_z_us r 4 2 h15)
    (cut8_4_z_us r 4 6 h17)
    (cut8_9_z_up r 4 8 h24)
    (cut9_2_z_up r 8 9 h20)
    (cut9_6_z_up r 8 2 h22)
    (cut9_4_z_up r 8 6 h21)
    (cut9_8_z_up r 8 4 h23)

theorem seed26931 (r : Model) : Yes (asgn r) (seeds 26931) :=
  moveClause r 26931 (sparseMask 0x31103ce050f05b105db075b079108e3097d09d00a970b6b31c532153219322532bf33f53689368b36e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7324 r) rfl
  let h6 := neg h (eq7281 r) rfl
  let h7 := neg h (eq7280 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6795 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6670 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 6 4 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h12)
    (cut2_4_10_6s r h7)
    (cut2_8_10_us r 4 h10)
    (cut2_10_z_8s r 10 h13)
    (cut6_2_z_10s r 2 h11)
    (cut6_4_z_us r 2 6 h18)
    (cut6_8_z_us r 2 4 h14)
    (cut6_10_z_8s r 2 h8)
    (cut4_2_6_10s r h6)
    (cut4_6_z_us r 6 2 h16)
    (cut4_8_6_us r 4 h9)
    (cut4_10_6_8s r h5)
    (cut8_2_z_10p r 4 h19)
    (cut8_6_z_us r 4 2 h15)
    (cut8_4_z_us r 4 6 h17)
    (cut8_10_z_up r 4 8 h20)
    (cut10_2_z_up r 8 10)
    (cut10_6_z_up r 8 2)
    (cut10_4_z_up r 8 6)
    (cut10_8_z_up r 8 4)

theorem seed26932 (r : Model) : Yes (asgn r) (seeds 26932) :=
  moveClause r 26932 (sparseMask 0x2f303a703e2050f05b105ec061b06d0075b079e095709610a970b7130e5310331d931dd32c1337733793547354936e336e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7326 r) rfl
  let h6 := neg h (eq7325 r) rfl
  let h7 := neg h (eq7120 r) rfl
  let h8 := neg h (eq7119 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 6 4 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_5_us r 2 h15)
    (cut2_4_5_6s r h8)
    (cut2_9_5_us r 4 h14)
    (cut2_5_z_9s r 5 h13)
    (cut6_2_z_us r 2 5 h20)
    (cut6_4_z_us r 2 6 h19)
    (cut6_9_z_us r 2 4 h16)
    (cut6_5_z_9s r 2 h9)
    (cut4_2_6_5s r h7)
    (cut4_6_z_us r 6 2 h18)
    (cut4_9_6_us r 4 h11)
    (cut4_5_6_9s r h6)
    (cut9_2_z_up r 4 5 h21)
    (cut9_6_z_up r 4 2 h24)
    (cut9_4_z_up r 4 6 h22)
    (cut9_5_z_up r 4 9 h23)
    (cut5_2_9_us r 5 h12)
    (cut5_6_9_us r 2 h10)
    (cut5_4_9_6s r h5)
    (cut5_9_z_us r 9 4 h17)

theorem seed26933 (r : Model) : Yes (asgn r) (seeds 26933) :=
  moveClause r 26933 (sparseMask 0x93010303e205b105ec075b079e07c10856096109690a970b71316b316f318131e931ed32c132ed33f933fb3653365536e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7327 r) rfl
  let h6 := neg h (eq7254 r) rfl
  let h7 := neg h (eq7253 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq6636 r) rfl
  let h15 := neg h (eq6627 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 6 4 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_7_us r 2 h16)
    (cut2_4_7_6s r h7)
    (cut2_9_7_us r 4 h14)
    (cut2_7_z_9s r 7 h13)
    (cut6_2_z_7s r 2 h15)
    (cut6_4_z_us r 2 6 h20)
    (cut6_9_z_us r 2 4 h18)
    (cut6_7_z_9s r 2 h9)
    (cut4_2_6_7s r h6)
    (cut4_6_z_us r 6 2 h19)
    (cut4_9_6_us r 4 h11)
    (cut4_7_6_9s r h5)
    (cut9_2_z_up r 4 7 h21)
    (cut9_6_z_up r 4 2 h23)
    (cut9_4_z_up r 4 6 h22)
    (cut9_7_z_up r 4 9 h24)
    (cut7_2_9_us r 7 h12)
    (cut7_6_9_us r 2 h8)
    (cut7_4_9_us r 6 h10)
    (cut7_9_z_us r 9 4 h17)

theorem seed26934 (r : Model) : Yes (asgn r) (seeds 26934) :=
  moveClause r 26934 (sparseMask 0x30503d003e2050f05b105da05ec075b0790079e087308f60961096e0a970b7131a931ad31bd31f132c133ff3665366736e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq7263 r) rfl
  let h7 := neg h (eq7262 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6796 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 6 4 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_8_us r 2 h13)
    (cut2_4_8_6s r h7)
    (cut2_9_8_us r 4 h11)
    (cut2_8_z_9s r 8 h10)
    (cut6_2_z_8s r 2 h12)
    (cut6_4_z_us r 2 6 h16)
    (cut6_9_z_us r 2 4 h14)
    (cut6_8_z_9s r 2 h8)
    (cut4_2_6_8s r h6)
    (cut4_6_z_us r 6 2 h15)
    (cut4_9_6_us r 4 h9)
    (cut4_8_6_9s r h5)
    (cut9_2_z_up r 4 8 h18)
    (cut9_6_z_up r 4 2 h22)
    (cut9_4_z_up r 4 6 h20)
    (cut9_8_z_up r 4 9 h23)
    (cut8_2_9_up r 8 h17)
    (cut8_6_9_up r 2 h21)
    (cut8_4_9_up r 6 h19)
    (cut8_9_z_up r 9 4 h24)

theorem seed26935 (r : Model) : Yes (asgn r) (seeds 26935) :=
  moveClause r 26935 (sparseMask 0x97010303d003e205b105da05ec075b0790079e087308f60961096e0a970b7131a931ad31bd31f132c133ff3665366736e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq7263 r) rfl
  let h7 := neg h (eq7262 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6796 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 6 4 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_8_us r 2 h13)
    (cut2_4_8_6s r h7)
    (cut2_9_8_us r 4 h11)
    (cut2_8_z_9s r 8 h10)
    (cut6_2_z_8s r 2 h12)
    (cut6_4_z_us r 2 6 h16)
    (cut6_9_z_us r 2 4 h14)
    (cut6_8_z_9s r 2 h8)
    (cut4_2_6_8s r h6)
    (cut4_6_z_us r 6 2 h15)
    (cut4_9_6_us r 4 h9)
    (cut4_8_6_9s r h5)
    (cut9_2_z_up r 4 8 h18)
    (cut9_6_z_up r 4 2 h22)
    (cut9_4_z_up r 4 6 h20)
    (cut9_8_z_up r 4 9 h23)
    (cut8_2_9_up r 8 h17)
    (cut8_6_9_up r 2 h21)
    (cut8_4_9_up r 6 h19)
    (cut8_9_z_up r 9 4 h24)

theorem seed26936 (r : Model) : Yes (asgn r) (seeds 26936) :=
  moveClause r 26936 (sparseMask 0x311050f05b105ec075b079e096109810a970b7131f932153219322932c134033689368b36eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7329 r) rfl
  let h6 := neg h (eq7281 r) rfl
  let h7 := neg h (eq7280 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6796 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6696 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 6 4 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h12)
    (cut2_4_10_6s r h7)
    (cut2_9_10_us r 4 h10)
    (cut2_10_z_9s r 10 h13)
    (cut6_2_z_10s r 2 h11)
    (cut6_4_z_us r 2 6 h16)
    (cut6_9_z_us r 2 4 h14)
    (cut6_10_z_9s r 2 h8)
    (cut4_2_6_10s r h6)
    (cut4_6_z_us r 6 2 h15)
    (cut4_9_6_us r 4 h9)
    (cut4_10_6_9s r h5)
    (cut9_2_z_10p r 4)
    (cut9_6_z_up r 4 2 h18)
    (cut9_4_z_up r 4 6 h17)
    (cut9_10_z_up r 4 9)
    (cut10_2_z_up r 9 10)
    (cut10_6_z_up r 9 2)
    (cut10_4_z_up r 9 6)
    (cut10_9_z_up r 9 4)

theorem seed26937 (r : Model) : Yes (asgn r) (seeds 26937) :=
  moveClause r 26937 (sparseMask 0x3a7041f050f05b1072f075b099d09a909c70a970ad10b75311b311f31fd320132a332a532c336c136c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7309 r) rfl
  let h6 := neg h (eq7308 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 6 4 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_z_us r 3 2 h18)
    (cut2_4_z_6s r 3 h13)
    (cut2_10_z_us r 3 4 h16)
    (cut2_3_z_10s r 3 h11)
    (cut6_2_z_us r 2 3 h20)
    (cut6_4_z_us r 2 6 h19)
    (cut6_10_z_us r 2 4 h14)
    (cut6_3_z_10s r 2 h8)
    (cut4_2_6_us r 3 h12)
    (cut4_6_z_us r 6 2 h17)
    (cut4_10_6_us r 4 h7)
    (cut4_3_6_10s r h5)
    (cut10_2_z_up r 4 3)
    (cut10_6_z_up r 4 2)
    (cut10_4_z_up r 4 6)
    (cut10_3_z_up r 4 10)
    (cut3_2_10_us r 3 h10)
    (cut3_6_10_us r 2 h9)
    (cut3_4_10_6s r h6)
    (cut3_10_z_us r 10 4 h15)

theorem seed26938 (r : Model) : Yes (asgn r) (seeds 26938) :=
  moveClause r 26938 (sparseMask 0x97010303ce05b105d8075b078e087909c709d00a970b7531a931ad31c5322532c3340d3665366736f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7333 r) rfl
  let h6 := neg h (eq7263 r) rfl
  let h7 := neg h (eq7262 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6718 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 6 4 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_8_us r 2 h13)
    (cut2_4_8_6s r h7)
    (cut2_10_8_us r 4 h11)
    (cut2_8_z_10s r 8 h10)
    (cut6_2_z_8s r 2 h12)
    (cut6_4_z_us r 2 6 h16)
    (cut6_10_z_us r 2 4 h14)
    (cut6_8_z_10s r 2 h8)
    (cut4_2_6_8s r h6)
    (cut4_6_z_us r 6 2 h15)
    (cut4_10_6_us r 4 h9)
    (cut4_8_6_10s r h5)
    (cut10_2_z_up r 4 8)
    (cut10_6_z_up r 4 2)
    (cut10_4_z_up r 4 6)
    (cut10_8_z_up r 4 10)
    (cut8_2_10_up r 8 h17)
    (cut8_6_10_up r 2 h19)
    (cut8_4_10_up r 6 h18)
    (cut8_10_z_up r 10 4 h20)

theorem seed26939 (r : Model) : Yes (asgn r) (seeds 26939) :=
  moveClause r 26939 (sparseMask 0x9b010305b1075b090f09c70a970b7531e131e531f9322932c334113677367936f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq131 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq7272 r) rfl
  let h7 := neg h (eq7271 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq730 r) rfl
  fiveTestAlt r.q 2 6 4 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_9_us r 2 h13)
    (cut2_4_9_6s r h7)
    (cut2_10_9_us r 4 h11)
    (cut2_9_z_10s r 9 h10)
    (cut6_2_z_9s r 2 h12)
    (cut6_4_z_us r 2 6 h16)
    (cut6_10_z_us r 2 4 h14)
    (cut6_9_z_10s r 2 h8)
    (cut4_2_6_9s r h6)
    (cut4_6_z_us r 6 2 h15)
    (cut4_10_6_us r 4 h9)
    (cut4_9_6_10s r h5)
    (cut10_2_z_up r 4 9)
    (cut10_6_z_up r 4 2)
    (cut10_4_z_up r 4 6)
    (cut10_9_z_up r 4 10)
    (cut9_2_10_up r 9)
    (cut9_6_10_up r 2)
    (cut9_4_10_up r 6)
    (cut9_10_z_up r 10 4)

theorem seed26940 (r : Model) : Yes (asgn r) (seeds 26940) :=
  moveClause r 26940 (sparseMask 0x3300930131016d018f03bd069b06af076f078107f3083d0a970c0b30df30e130e730eb316b316f33073309334136573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1543 r) rfl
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
  fiveTestAlt r.q 2 6 5 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_7_us r 2 h11)
    (cut2_5_7_6s r h6)
    (cut2_0_7_5s r h8)
    (cut2_7_z_us r 7 0 h17)
    (cut6_2_z_7s r 2 h10)
    (cut6_5_z_us r 2 6 h21)
    (cut6_0_z_us r 2 5 h24)
    (cut6_7_z_us r 2 0 h16)
    (cut5_2_6_7s r h5)
    (cut5_6_z_us r 6 2 h19)
    (cut5_0_6_us r 5 h13)
    (cut5_7_6_us r 0 h7)
    (cut0_2_5_7s r h9)
    (cut0_6_5_us r 2 h14)
    (cut0_5_z_6s r 5 h15)
    (cut0_7_5_us r 0 h12)
    (cut7_2_z_us r 0 7 h22)
    (cut7_6_z_us r 0 2 h18)
    (cut7_5_z_us r 0 6 h20)
    (cut7_0_z_us r 0 5 h23)

theorem seed26941 (r : Model) : Yes (asgn r) (seeds 26941) :=
  moveClause r 26941 (sparseMask 0x33009b0131016d01c003e2069b06d0076f079e092f09610a970c8d30df30e130e730ff31e131e5330f33113349367b367d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq27 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7274 r) rfl
  let h6 := neg h (eq7273 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6836 r) rfl
  let h9 := neg h (eq6835 r) rfl
  let h10 := neg h (eq6686 r) rfl
  let h11 := neg h (eq6684 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6559 r) rfl
  let h14 := neg h (eq6556 r) rfl
  let h15 := neg h (eq6555 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 2 6 5 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_9_us r 2 h11)
    (cut2_5_9_6s r h6)
    (cut2_0_9_5s r h8)
    (cut2_9_z_us r 9 0 h17)
    (cut6_2_z_9s r 2 h10)
    (cut6_5_z_us r 2 6 h19)
    (cut6_0_z_us r 2 5 h20)
    (cut6_9_z_us r 2 0 h16)
    (cut5_2_6_9s r h5)
    (cut5_6_z_us r 6 2 h18)
    (cut5_0_6_us r 5 h13)
    (cut5_9_6_us r 0 h7)
    (cut0_2_5_9s r h9)
    (cut0_6_5_us r 2 h14)
    (cut0_5_z_6s r 5 h15)
    (cut0_9_5_us r 0 h12)
    (cut9_2_z_up r 0 9 h22)
    (cut9_6_z_up r 0 2 h24)
    (cut9_5_z_up r 0 6 h23)
    (cut9_0_z_up r 0 5 h21)

theorem seed26942 (r : Model) : Yes (asgn r) (seeds 26942) :=
  moveClause r 26942 (sparseMask 0x93013101df029902af03bd069b06af076f078107f3083d0a370a9730e330ed31213125316b316f334134f334f536573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq7078 r) rfl
  let h8 := neg h (eq7077 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 2 6 5 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_7_us r 2 h11)
    (cut2_5_7_6s r h6)
    (cut2_1_7_5s r h7)
    (cut2_7_z_us r 7 1 h17)
    (cut6_2_z_7s r 2 h10)
    (cut6_5_z_us r 2 6 h21)
    (cut6_1_z_us r 2 5 h24)
    (cut6_7_z_us r 2 1 h16)
    (cut5_2_6_7s r h5)
    (cut5_6_z_us r 6 2 h19)
    (cut5_1_6_us r 5 h12)
    (cut5_7_6_us r 1 h9)
    (cut1_2_5_7s r h8)
    (cut1_6_5_us r 2 h15)
    (cut1_5_z_6s r 5 h13)
    (cut1_7_5_us r 1 h14)
    (cut7_2_z_us r 1 7 h22)
    (cut7_6_z_us r 1 2 h18)
    (cut7_5_z_us r 1 6 h20)
    (cut7_1_z_us r 1 5 h23)

theorem seed26943 (r : Model) : Yes (asgn r) (seeds 26943) :=
  moveClause r 26943 (sparseMask 0x9f013101df0299069b076f099d09c70a4d0a9730e3310b3121312532153219334d352f3531368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq241 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq7108 r) rfl
  let h8 := neg h (eq7107 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 2 6 5 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h11)
    (cut2_5_10_6s r h6)
    (cut2_1_10_5s r h7)
    (cut2_10_z_us r 10 1 h17)
    (cut6_2_z_10s r 2 h10)
    (cut6_5_z_us r 2 6 h19)
    (cut6_1_z_us r 2 5 h20)
    (cut6_10_z_us r 2 1 h16)
    (cut5_2_6_10s r h5)
    (cut5_6_z_us r 6 2 h18)
    (cut5_1_6_us r 5 h12)
    (cut5_10_6_us r 1 h9)
    (cut1_2_5_10s r h8)
    (cut1_6_5_us r 2 h15)
    (cut1_5_z_6s r 5 h13)
    (cut1_10_5_us r 1 h14)
    (cut10_2_z_up r 1 10)
    (cut10_6_z_up r 1 2)
    (cut10_5_z_up r 1 6)
    (cut10_1_z_up r 1 5)

theorem seed26944 (r : Model) : Yes (asgn r) (seeds 26944) :=
  moveClause r 26944 (sparseMask 0x9f0131040104af069b076f099d09c70a970b15321532193233323b32453247334d35833585368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq7150 r) rfl
  let h8 := neg h (eq7149 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6725 r) rfl
  let h14 := neg h (eq6712 r) rfl
  let h15 := neg h (eq6710 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 2 6 5 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h15)
    (cut2_5_10_6s r h6)
    (cut2_3_10_5s r h8)
    (cut2_10_z_us r 10 3 h17)
    (cut6_2_z_10s r 2 h14)
    (cut6_5_z_us r 2 6 h19)
    (cut6_3_z_us r 2 5 h20)
    (cut6_10_z_us r 2 3 h16)
    (cut5_2_6_10s r h5)
    (cut5_6_z_us r 6 2 h18)
    (cut5_3_6_us r 5 h10)
    (cut5_10_6_us r 3 h9)
    (cut3_2_5_10s r h7)
    (cut3_6_5_us r 2 h13)
    (cut3_5_z_6s r 5 h11)
    (cut3_10_5_us r 3 h12)
    (cut10_2_z_up r 3 10)
    (cut10_6_z_up r 3 2)
    (cut10_5_z_up r 3 6)
    (cut10_3_z_up r 3 5)

theorem seed26945 (r : Model) : Yes (asgn r) (seeds 26945) :=
  moveClause r 26945 (sparseMask 0x2ff03bd050905b105c70609069b06af076f078107f3083d0a970b63316b316f32af32b132b932bb33413557355936573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq7128 r) rfl
  let h8 := neg h (eq7127 r) rfl
  let h9 := neg h (eq6860 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6787 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq730 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 6 5 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_7_us r 2 h15)
    (cut2_5_7_6s r h6)
    (cut2_4_7_5s r h8)
    (cut2_7_z_us r 7 4 h17)
    (cut6_2_z_7s r 2 h14)
    (cut6_5_z_us r 2 6 h21)
    (cut6_4_z_us r 2 5 h23)
    (cut6_7_z_us r 2 4 h16)
    (cut5_2_6_7s r h5)
    (cut5_6_z_us r 6 2 h19)
    (cut5_4_6_us r 5 h10)
    (cut5_7_6_us r 4 h9)
    (cut4_2_5_7s r h7)
    (cut4_6_5_us r 2 h13)
    (cut4_5_z_6s r 5 h11)
    (cut4_7_5_us r 4 h12)
    (cut7_2_z_us r 4 7 h24)
    (cut7_6_z_us r 4 2 h18)
    (cut7_5_z_us r 4 6 h20)
    (cut7_4_z_us r 4 5 h22)

theorem seed26946 (r : Model) : Yes (asgn r) (seeds 26946) :=
  moveClause r 26946 (sparseMask 0x3a703bd051505c70609069b06af072f076f078107b1083d0a970b3330ef31233127315b315f32b132c932cb334136cf36d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7316 r) rfl
  let h6 := neg h (eq7315 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6788 r) rfl
  let h11 := neg h (eq6619 r) rfl
  let h12 := neg h (eq6617 r) rfl
  let h13 := neg h (eq6591 r) rfl
  let h14 := neg h (eq6589 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTest r.q 2 6 5 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_z_us r 4 2 h19)
    (cut2_5_z_6s r 4 h14)
    (cut2_7_z_5s r 4 h15)
    (cut2_4_z_7s r 4 h12)
    (cut6_2_z_us r 2 4 h24)
    (cut6_5_z_us r 2 6 h21)
    (cut6_7_z_us r 2 5 h16)
    (cut6_4_z_7s r 2 h8)
    (cut5_2_6_us r 4 h13)
    (cut5_6_z_us r 6 2 h18)
    (cut5_7_6_us r 5 h7)
    (cut5_4_6_7s r h5)
    (cut7_2_z_us r 5 4 h23)
    (cut7_6_z_us r 5 2 h17)
    (cut7_5_z_us r 5 6 h20)
    (cut7_4_z_us r 5 7 h22)
    (cut4_2_7_us r 4 h11)
    (cut4_6_7_us r 2 h9)
    (cut4_5_7_6s r h6)
    (cut4_7_z_5s r 7 h10)

theorem seed26947 (r : Model) : Yes (asgn r) (seeds 26947) :=
  moveClause r 26947 (sparseMask 0x97013103d1069b06af06c1076f0781079107b1083d084b086d08ef0a97317731a931ad31b5334133df356d3669366b36f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7335 r) rfl
  let h6 := neg h (eq7265 r) rfl
  let h7 := neg h (eq7264 r) rfl
  let h8 := neg h (eq7138 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6860 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6631 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq953 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq847 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 6 5 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_8_us r 2 h13)
    (cut2_5_8_6s r h7)
    (cut2_7_8_5s r h8)
    (cut2_8_z_7s r 8 h14)
    (cut6_2_z_8s r 2 h12)
    (cut6_5_z_us r 2 6 h23)
    (cut6_7_z_us r 2 5 h17)
    (cut6_8_z_7s r 2 h9)
    (cut5_2_6_8s r h6)
    (cut5_6_z_us r 6 2 h20)
    (cut5_7_6_us r 5 h10)
    (cut5_8_6_7s r h5)
    (cut7_2_z_8s r 5 h11)
    (cut7_6_z_us r 5 2 h19)
    (cut7_5_z_us r 5 6 h22)
    (cut7_8_z_us r 5 7 h15)
    (cut8_2_z_us r 7 8 h24)
    (cut8_6_z_us r 7 2 h18)
    (cut8_5_z_us r 7 6 h21)
    (cut8_7_z_us r 7 5 h16)

theorem seed26948 (r : Model) : Yes (asgn r) (seeds 26948) :=
  moveClause r 26948 (sparseMask 0x30b03e20609069b06af06d0076f0781079e07b1083d0856090509690a97318131e131e531ed334133e3357d367b367d36f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7336 r) rfl
  let h6 := neg h (eq7274 r) rfl
  let h7 := neg h (eq7273 r) rfl
  let h8 := neg h (eq7146 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6860 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6636 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq847 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 6 5 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_9_us r 2 h13)
    (cut2_5_9_6s r h7)
    (cut2_7_9_5s r h8)
    (cut2_9_z_7s r 9 h14)
    (cut6_2_z_9s r 2 h12)
    (cut6_5_z_us r 2 6 h20)
    (cut6_7_z_us r 2 5 h16)
    (cut6_9_z_7s r 2 h9)
    (cut5_2_6_9s r h6)
    (cut5_6_z_us r 6 2 h18)
    (cut5_7_6_us r 5 h10)
    (cut5_9_6_7s r h5)
    (cut7_2_z_9s r 5 h11)
    (cut7_6_z_us r 5 2 h17)
    (cut7_5_z_us r 5 6 h19)
    (cut7_9_z_us r 5 7 h15)
    (cut9_2_z_up r 7 9 h21)
    (cut9_6_z_up r 7 2 h23)
    (cut9_5_z_up r 7 6 h22)
    (cut9_7_z_up r 7 5 h24)

theorem seed26949 (r : Model) : Yes (asgn r) (seeds 26949) :=
  moveClause r 26949 (sparseMask 0x3110609069b06af076f078107b1083d097909cd0a97318b321532193221334133e7358d368d368f36fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7337 r) rfl
  let h6 := neg h (eq7283 r) rfl
  let h7 := neg h (eq7282 r) rfl
  let h8 := neg h (eq7154 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6860 r) rfl
  let h11 := neg h (eq6716 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6641 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq847 r) rfl
  fiveTest r.q 2 6 5 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h13)
    (cut2_5_10_6s r h7)
    (cut2_7_10_5s r h8)
    (cut2_10_z_7s r 10 h14)
    (cut6_2_z_10s r 2 h12)
    (cut6_5_z_us r 2 6 h20)
    (cut6_7_z_us r 2 5 h16)
    (cut6_10_z_7s r 2 h9)
    (cut5_2_6_10s r h6)
    (cut5_6_z_us r 6 2 h18)
    (cut5_7_6_us r 5 h10)
    (cut5_10_6_7s r h5)
    (cut7_2_z_10s r 5 h11)
    (cut7_6_z_us r 5 2 h17)
    (cut7_5_z_us r 5 6 h19)
    (cut7_10_z_us r 5 7 h15)
    (cut10_2_z_up r 7 10)
    (cut10_6_z_up r 7 2)
    (cut10_5_z_up r 7 6)
    (cut10_7_z_up r 7 5)

theorem seed26950 (r : Model) : Yes (asgn r) (seeds 26950) :=
  moveClause r 26950 (sparseMask 0x31103ce0609069b06c1076f0791086508e3097d09d00a9731c532153219334533f5358f368d368f3701) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7340 r) rfl
  let h6 := neg h (eq7283 r) rfl
  let h7 := neg h (eq7282 r) rfl
  let h8 := neg h (eq7155 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6862 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6670 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq847 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 6 5 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h12)
    (cut2_5_10_6s r h7)
    (cut2_8_10_5s r h8)
    (cut2_10_z_8s r 10 h13)
    (cut6_2_z_10s r 2 h11)
    (cut6_5_z_us r 2 6 h18)
    (cut6_8_z_us r 2 5 h14)
    (cut6_10_z_8s r 2 h9)
    (cut5_2_6_10s r h6)
    (cut5_6_z_us r 6 2 h16)
    (cut5_8_6_us r 5 h10)
    (cut5_10_6_8s r h5)
    (cut8_2_z_10p r 5 h19)
    (cut8_6_z_us r 5 2 h15)
    (cut8_5_z_us r 5 6 h17)
    (cut8_10_z_up r 5 8 h20)
    (cut10_2_z_up r 8 10)
    (cut10_6_z_up r 8 2)
    (cut10_5_z_up r 8 6)
    (cut10_8_z_up r 8 5)

theorem seed26951 (r : Model) : Yes (asgn r) (seeds 26951) :=
  moveClause r 26951 (sparseMask 0x30503d003e20609069b06c006d0076f0790079e087308f608fd0961096e0a9731a931ad31f1334933ff356f3669366b3705) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7342 r) rfl
  let h6 := neg h (eq7265 r) rfl
  let h7 := neg h (eq7264 r) rfl
  let h8 := neg h (eq7139 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6864 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 6 5 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_8_us r 2 h13)
    (cut2_5_8_6s r h7)
    (cut2_9_8_5s r h8)
    (cut2_8_z_9s r 8 h11)
    (cut6_2_z_8s r 2 h12)
    (cut6_5_z_us r 2 6 h16)
    (cut6_9_z_us r 2 5 h14)
    (cut6_8_z_9s r 2 h9)
    (cut5_2_6_8s r h6)
    (cut5_6_z_us r 6 2 h15)
    (cut5_9_6_us r 5 h10)
    (cut5_8_6_9s r h5)
    (cut9_2_z_up r 5 8 h18)
    (cut9_6_z_up r 5 2 h22)
    (cut9_5_z_up r 5 6 h20)
    (cut9_8_z_up r 5 9 h23)
    (cut8_2_9_up r 8 h17)
    (cut8_6_9_up r 2 h21)
    (cut8_5_9_up r 6 h19)
    (cut8_9_z_up r 9 5 h24)

theorem seed26952 (r : Model) : Yes (asgn r) (seeds 26952) :=
  moveClause r 26952 (sparseMask 0x3110609069b06d0076f079e08fd096109810a9731f932153219334934033591368d368f3707) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7343 r) rfl
  let h6 := neg h (eq7283 r) rfl
  let h7 := neg h (eq7282 r) rfl
  let h8 := neg h (eq7156 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6864 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6696 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 6 5 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h12)
    (cut2_5_10_6s r h7)
    (cut2_9_10_5s r h8)
    (cut2_10_z_9s r 10 h13)
    (cut6_2_z_10s r 2 h11)
    (cut6_5_z_us r 2 6 h16)
    (cut6_9_z_us r 2 5 h14)
    (cut6_10_z_9s r 2 h9)
    (cut5_2_6_10s r h6)
    (cut5_6_z_us r 6 2 h15)
    (cut5_9_6_us r 5 h10)
    (cut5_10_6_9s r h5)
    (cut9_2_z_10p r 5)
    (cut9_6_z_up r 5 2 h18)
    (cut9_5_z_up r 5 6 h17)
    (cut9_10_z_up r 5 9)
    (cut10_2_z_up r 9 10)
    (cut10_6_z_up r 9 2)
    (cut10_5_z_up r 9 6)
    (cut10_9_z_up r 9 5)

theorem seed26953 (r : Model) : Yes (asgn r) (seeds 26953) :=
  moveClause r 26953 (sparseMask 0x3a705270609069b072f076f097109c70a970b33310d312331273205320932b732f732f9334d36ed36ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7331 r) rfl
  let h6 := neg h (eq7330 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq6591 r) rfl
  let h14 := neg h (eq6589 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 6 5 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_z_us r 4 2 h18)
    (cut2_5_z_6s r 4 h14)
    (cut2_10_z_5s r 4 h15)
    (cut2_4_z_10s r 4 h12)
    (cut6_2_z_us r 2 4 h20)
    (cut6_5_z_us r 2 6 h19)
    (cut6_10_z_us r 2 5 h16)
    (cut6_4_z_10s r 2 h8)
    (cut5_2_6_us r 4 h13)
    (cut5_6_z_us r 6 2 h17)
    (cut5_10_6_us r 5 h7)
    (cut5_4_6_10s r h5)
    (cut10_2_z_up r 5 4)
    (cut10_6_z_up r 5 2)
    (cut10_5_z_up r 5 6)
    (cut10_4_z_up r 5 10)
    (cut4_2_10_us r 4 h11)
    (cut4_6_10_us r 2 h9)
    (cut4_5_10_6s r h6)
    (cut4_10_z_5s r 10 h10)

theorem seed26954 (r : Model) : Yes (asgn r) (seeds 26954) :=
  moveClause r 26954 (sparseMask 0x30503ce0609069b06be076f078e0879097109c709d00a9731a931ad3225334d340d35713669366b370b) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7345 r) rfl
  let h6 := neg h (eq7265 r) rfl
  let h7 := neg h (eq7264 r) rfl
  let h8 := neg h (eq7140 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6718 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 6 5 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_8_us r 2 h13)
    (cut2_5_8_6s r h7)
    (cut2_10_8_5s r h8)
    (cut2_8_z_10s r 8 h11)
    (cut6_2_z_8s r 2 h12)
    (cut6_5_z_us r 2 6 h16)
    (cut6_10_z_us r 2 5 h14)
    (cut6_8_z_10s r 2 h9)
    (cut5_2_6_8s r h6)
    (cut5_6_z_us r 6 2 h15)
    (cut5_10_6_us r 5 h10)
    (cut5_8_6_10s r h5)
    (cut10_2_z_up r 5 8)
    (cut10_6_z_up r 5 2)
    (cut10_5_z_up r 5 6)
    (cut10_8_z_up r 5 10)
    (cut8_2_10_up r 8 h17)
    (cut8_6_10_up r 2 h19)
    (cut8_5_10_up r 6 h18)
    (cut8_10_z_up r 10 5 h20)

theorem seed26955 (r : Model) : Yes (asgn r) (seeds 26955) :=
  moveClause r 26955 (sparseMask 0x97013103ce069b06be076f078e0879097109c709d00a9731a931ad3225334d340d35713669366b370b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq154 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7345 r) rfl
  let h6 := neg h (eq7265 r) rfl
  let h7 := neg h (eq7264 r) rfl
  let h8 := neg h (eq7140 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6718 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 6 5 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_8_us r 2 h13)
    (cut2_5_8_6s r h7)
    (cut2_10_8_5s r h8)
    (cut2_8_z_10s r 8 h11)
    (cut6_2_z_8s r 2 h12)
    (cut6_5_z_us r 2 6 h16)
    (cut6_10_z_us r 2 5 h14)
    (cut6_8_z_10s r 2 h9)
    (cut5_2_6_8s r h6)
    (cut5_6_z_us r 6 2 h15)
    (cut5_10_6_us r 5 h10)
    (cut5_8_6_10s r h5)
    (cut10_2_z_up r 5 8)
    (cut10_6_z_up r 5 2)
    (cut10_5_z_up r 5 6)
    (cut10_8_z_up r 5 10)
    (cut8_2_10_up r 8 h17)
    (cut8_6_10_up r 2 h19)
    (cut8_5_10_up r 6 h18)
    (cut8_10_z_up r 10 5 h20)

theorem seed26956 (r : Model) : Yes (asgn r) (seeds 26956) :=
  moveClause r 26956 (sparseMask 0x30b0609069b076f090f097109c70a9731e131e53229334d34113581367b367d370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7274 r) rfl
  let h7 := neg h (eq7273 r) rfl
  let h8 := neg h (eq7148 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  fiveTest r.q 2 6 5 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_9_us r 2 h13)
    (cut2_5_9_6s r h7)
    (cut2_10_9_5s r h8)
    (cut2_9_z_10s r 9 h11)
    (cut6_2_z_9s r 2 h12)
    (cut6_5_z_us r 2 6 h16)
    (cut6_10_z_us r 2 5 h14)
    (cut6_9_z_10s r 2 h9)
    (cut5_2_6_9s r h6)
    (cut5_6_z_us r 6 2 h15)
    (cut5_10_6_us r 5 h10)
    (cut5_9_6_10s r h5)
    (cut10_2_z_up r 5 9)
    (cut10_6_z_up r 5 2)
    (cut10_5_z_up r 5 6)
    (cut10_9_z_up r 5 10)
    (cut9_2_10_up r 9)
    (cut9_6_10_up r 2)
    (cut9_5_10_up r 6)
    (cut9_10_z_up r 10 5)

theorem seed26957 (r : Model) : Yes (asgn r) (seeds 26957) :=
  moveClause r 26957 (sparseMask 0x30503d1051505c705db0781079107b5083d084b08a108e308ef0a970b6b31a931ad31b532bd32c932cb32cd366d375b375d) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7386 r) rfl
  let h6 := neg h (eq7385 r) rfl
  let h7 := neg h (eq7266 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6800 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6658 r) rfl
  let h14 := neg h (eq6656 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1106 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTest r.q 2 6 7 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_8_us r 2 h14)
    (cut2_7_8_6s r h7)
    (cut2_4_8_7s r h6)
    (cut2_8_z_us r 8 4 h17)
    (cut6_2_z_8s r 2 h13)
    (cut6_7_z_us r 2 6 h19)
    (cut6_4_z_7s r 2 h9)
    (cut6_8_z_us r 2 4 h16)
    (cut7_2_z_8s r 6 h12)
    (cut7_6_z_us r 6 2 h21)
    (cut7_4_z_us r 6 7 h23)
    (cut7_8_z_us r 6 4 h15)
    (cut4_2_7_8s r h5)
    (cut4_6_7_us r 2 h10)
    (cut4_7_z_6s r 7 h11)
    (cut4_8_7_us r 4 h8)
    (cut8_2_z_us r 4 8 h24)
    (cut8_6_z_us r 4 2 h20)
    (cut8_7_z_us r 4 6 h18)
    (cut8_4_z_us r 4 7 h22)

theorem seed26958 (r : Model) : Yes (asgn r) (seeds 26958) :=
  moveClause r 26958 (sparseMask 0x311051505c7078107b5083d099d09c709cd0a970b7532153219322132bd32c932cb32d1369137833785) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7406 r) rfl
  let h6 := neg h (eq7405 r) rfl
  let h7 := neg h (eq7284 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6800 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6710 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 2 6 7 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h14)
    (cut2_7_10_6s r h7)
    (cut2_4_10_7s r h6)
    (cut2_10_z_us r 10 4 h17)
    (cut6_2_z_10s r 2 h13)
    (cut6_7_z_us r 2 6 h18)
    (cut6_4_z_7s r 2 h9)
    (cut6_10_z_us r 2 4 h16)
    (cut7_2_z_10s r 6 h12)
    (cut7_6_z_us r 6 2 h19)
    (cut7_4_z_us r 6 7 h20)
    (cut7_10_z_us r 6 4 h15)
    (cut4_2_7_10s r h5)
    (cut4_6_7_us r 2 h10)
    (cut4_7_z_6s r 7 h11)
    (cut4_10_7_us r 4 h8)
    (cut10_2_z_up r 4 10)
    (cut10_6_z_up r 4 2)
    (cut10_7_z_up r 4 6)
    (cut10_4_z_up r 4 7)

theorem seed26959 (r : Model) : Yes (asgn r) (seeds 26959) :=
  moveClause r 26959 (sparseMask 0x30b03e2060f06af06d00781079e07b5083d085608fd096109690a97310331e131e531ed334133513353335b367f37733775) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7398 r) rfl
  let h6 := neg h (eq7397 r) rfl
  let h7 := neg h (eq7275 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6860 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6686 r) rfl
  let h14 := neg h (eq6684 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 6 7 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_9_us r 2 h14)
    (cut2_7_9_6s r h7)
    (cut2_5_9_7s r h6)
    (cut2_9_z_5s r 9 h15)
    (cut6_2_z_9s r 2 h13)
    (cut6_7_z_us r 2 6 h18)
    (cut6_5_z_7s r 2 h9)
    (cut6_9_z_us r 2 5 h17)
    (cut7_2_z_9s r 6 h12)
    (cut7_6_z_us r 6 2 h19)
    (cut7_5_z_us r 6 7 h20)
    (cut7_9_z_us r 6 5 h16)
    (cut5_2_7_9s r h5)
    (cut5_6_7_us r 2 h10)
    (cut5_7_z_6s r 7 h11)
    (cut5_9_7_us r 5 h8)
    (cut9_2_z_up r 5 9 h21)
    (cut9_6_z_up r 5 2 h23)
    (cut9_7_z_up r 5 6 h24)
    (cut9_5_z_up r 5 7 h22)

theorem seed26960 (r : Model) : Yes (asgn r) (seeds 26960) :=
  moveClause r 26960 (sparseMask 0x311060f06af078107b5083d097109c709cd0a97310d321532193221334133513353335f369137873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7408 r) rfl
  let h6 := neg h (eq7407 r) rfl
  let h7 := neg h (eq7284 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6860 r) rfl
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6710 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTest r.q 2 6 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h14)
    (cut2_7_10_6s r h7)
    (cut2_5_10_7s r h6)
    (cut2_10_z_5s r 10 h15)
    (cut6_2_z_10s r 2 h13)
    (cut6_7_z_us r 2 6 h18)
    (cut6_5_z_7s r 2 h9)
    (cut6_10_z_us r 2 5 h17)
    (cut7_2_z_10s r 6 h12)
    (cut7_6_z_us r 6 2 h19)
    (cut7_5_z_us r 6 7 h20)
    (cut7_10_z_us r 6 5 h16)
    (cut5_2_7_10s r h5)
    (cut5_6_7_us r 2 h10)
    (cut5_7_z_6s r 7 h11)
    (cut5_10_7_us r 5 h8)
    (cut10_2_z_up r 5 10)
    (cut10_6_z_up r 5 2)
    (cut10_7_z_up r 5 6)
    (cut10_5_z_up r 5 7)

theorem seed26961 (r : Model) : Yes (asgn r) (seeds 26961) :=
  moveClause r 26961 (sparseMask 0x31103ce0781079107b5083d084b086d08ef097d09cc09d00a9731c532153219322133df33f53691378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq7284 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 6 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h11)
    (cut2_7_10_6s r h6)
    (cut2_8_10_7s r h5)
    (cut2_10_z_8s r 10 h12)
    (cut6_2_z_10s r 2 h10)
    (cut6_7_z_us r 2 6 h15)
    (cut6_8_z_7s r 2 h8)
    (cut6_10_z_8s r 2 h7)
    (cut7_2_z_10s r 6 h9)
    (cut7_6_z_us r 6 2 h17)
    (cut7_8_z_us r 6 7 h13)
    (cut7_10_z_8p r 6 h19)
    (cut8_2_z_10p r 7 h18)
    (cut8_6_z_us r 7 2 h16)
    (cut8_7_z_us r 7 6 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut10_2_z_up r 8 10)
    (cut10_6_z_up r 8 2)
    (cut10_7_z_up r 8 6)
    (cut10_8_z_up r 8 7)

theorem seed26962 (r : Model) : Yes (asgn r) (seeds 26962) :=
  moveClause r 26962 (sparseMask 0x3a703bd03e2052105ec072f0781079e07b5083d0856090509690a970b33312f318131d131d532cf32e732e932ed33e336e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7327 r) rfl
  let h6 := neg h (eq6941 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6803 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 6 7 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_z_us r 4 2 h18)
    (cut2_7_z_6s r 4 h14)
    (cut2_9_z_7s r 4 h13)
    (cut2_4_z_9s r 4 h12)
    (cut6_2_z_us r 2 4 h20)
    (cut6_7_z_us r 2 6 h16)
    (cut6_9_z_7s r 2 h6)
    (cut6_4_z_9s r 2 h8)
    (cut7_2_z_us r 6 4 h19)
    (cut7_6_z_us r 6 2 h17)
    (cut7_9_z_us r 6 7 h15)
    (cut7_4_z_9s r 6 h7)
    (cut9_2_z_up r 7 4 h21)
    (cut9_6_z_up r 7 2 h23)
    (cut9_7_z_up r 7 6 h24)
    (cut9_4_z_up r 7 9 h22)
    (cut4_2_9_us r 4 h11)
    (cut4_6_9_us r 2 h9)
    (cut4_7_9_6s r h5)
    (cut4_9_z_7s r 9 h10)

theorem seed26963 (r : Model) : Yes (asgn r) (seeds 26963) :=
  moveClause r 26963 (sparseMask 0x3110781079e07b5083d085609050969098109ca0a9731f932153219322133e3340336913791) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7284 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 6 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h11)
    (cut2_7_10_6s r h6)
    (cut2_9_10_7s r h5)
    (cut2_10_z_9s r 10 h12)
    (cut6_2_z_10s r 2 h10)
    (cut6_7_z_us r 2 6 h14)
    (cut6_9_z_7s r 2 h8)
    (cut6_10_z_9s r 2 h7)
    (cut7_2_z_10s r 6 h9)
    (cut7_6_z_us r 6 2 h15)
    (cut7_9_z_us r 6 7 h13)
    (cut7_10_z_9p r 6 h18)
    (cut9_2_z_10p r 7)
    (cut9_6_z_up r 7 2 h16)
    (cut9_7_z_up r 7 6 h17)
    (cut9_10_z_up r 7 9)
    (cut10_2_z_up r 9 10)
    (cut10_6_z_up r 9 2)
    (cut10_7_z_up r 9 6)
    (cut10_9_z_up r 9 7)

theorem seed26964 (r : Model) : Yes (asgn r) (seeds 26964) :=
  moveClause r 26964 (sparseMask 0x3a703bd0527072f078107b5083d097909cd0a970b33312f318b3205320932d132f732f932fd33e736f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 6 7 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_z_us r 4 2 h18)
    (cut2_7_z_6s r 4 h14)
    (cut2_10_z_7s r 4 h13)
    (cut2_4_z_10s r 4 h12)
    (cut6_2_z_us r 2 4 h20)
    (cut6_7_z_us r 2 6 h16)
    (cut6_10_z_7s r 2 h6)
    (cut6_4_z_10s r 2 h8)
    (cut7_2_z_us r 6 4 h19)
    (cut7_6_z_us r 6 2 h17)
    (cut7_10_z_us r 6 7 h15)
    (cut7_4_z_10s r 6 h7)
    (cut10_2_z_up r 7 4)
    (cut10_6_z_up r 7 2)
    (cut10_7_z_up r 7 6)
    (cut10_4_z_up r 7 10)
    (cut4_2_10_us r 4 h11)
    (cut4_6_10_us r 2 h9)
    (cut4_7_10_6s r h5)
    (cut4_10_z_7s r 10 h10)

theorem seed26965 (r : Model) : Yes (asgn r) (seeds 26965) :=
  moveClause r 26965 (sparseMask 0x30b078107b5083d090f0966097909cd0a9731e131e531ed322933e73411367f377d) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7402 r) rfl
  let h6 := neg h (eq7275 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 2 6 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_9_us r 2 h12)
    (cut2_7_9_6s r h6)
    (cut2_10_9_7s r h5)
    (cut2_9_z_10s r 9 h9)
    (cut6_2_z_9s r 2 h11)
    (cut6_7_z_us r 2 6 h14)
    (cut6_10_z_7s r 2 h8)
    (cut6_9_z_10s r 2 h7)
    (cut7_2_z_9s r 6 h10)
    (cut7_6_z_us r 6 2 h15)
    (cut7_10_z_us r 6 7 h13)
    (cut7_9_z_10p r 6 h16)
    (cut10_2_z_up r 7 9)
    (cut10_6_z_up r 7 2)
    (cut10_7_z_up r 7 6)
    (cut10_9_z_up r 7 10)
    (cut9_2_10_up r 9)
    (cut9_6_10_up r 2)
    (cut9_7_10_up r 6)
    (cut9_10_z_up r 10 7)

theorem seed26966 (r : Model) : Yes (asgn r) (seeds 26966) :=
  moveClause r 26966 (sparseMask 0x31103ce051b05db0791086908e3099d09c709d00a970b753215321932bf32d732d932e1369338473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7504 r) rfl
  let h6 := neg h (eq7503 r) rfl
  let h7 := neg h (eq7285 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 6 8 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h13)
    (cut2_8_10_6s r h7)
    (cut2_4_10_8s r h6)
    (cut2_10_z_us r 10 4 h15)
    (cut6_2_z_10s r 2 h12)
    (cut6_8_z_us r 2 6 h16)
    (cut6_4_z_8s r 2 h9)
    (cut6_10_z_us r 2 4 h14)
    (cut8_2_z_10p r 6 h19)
    (cut8_6_z_us r 6 2 h17)
    (cut8_4_z_us r 6 8 h18)
    (cut8_10_z_up r 6 4 h20)
    (cut4_2_8_10s r h5)
    (cut4_6_8_us r 2 h10)
    (cut4_8_z_6s r 8 h11)
    (cut4_10_8_us r 4 h8)
    (cut10_2_z_up r 4 10)
    (cut10_6_z_up r 4 2)
    (cut10_8_z_up r 4 6)
    (cut10_4_z_up r 4 8)

theorem seed26967 (r : Model) : Yes (asgn r) (seeds 26967) :=
  moveClause r 26967 (sparseMask 0x31103ce061506c10791086908e3097109c709d00a97310d3215321933453363336533733693384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq7285 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 6 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h13)
    (cut2_8_10_6s r h7)
    (cut2_5_10_8s r h6)
    (cut2_10_z_5s r 10 h14)
    (cut6_2_z_10s r 2 h12)
    (cut6_8_z_us r 2 6 h16)
    (cut6_5_z_8s r 2 h9)
    (cut6_10_z_us r 2 5 h15)
    (cut8_2_z_10p r 6 h19)
    (cut8_6_z_us r 6 2 h17)
    (cut8_5_z_us r 6 8 h18)
    (cut8_10_z_up r 6 5 h20)
    (cut5_2_8_10s r h5)
    (cut5_6_8_us r 2 h10)
    (cut5_8_z_6s r 8 h11)
    (cut5_10_8_us r 5 h8)
    (cut10_2_z_up r 5 10)
    (cut10_6_z_up r 5 2)
    (cut10_8_z_up r 5 6)
    (cut10_5_z_up r 5 8)

theorem seed26968 (r : Model) : Yes (asgn r) (seeds 26968) :=
  moveClause r 26968 (sparseMask 0x3a703d1051505db072f079107bb084b086908e308ef0a970b333139315b315f31b131b532c932cb32db32dd33eb33ed36d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1357 r) rfl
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
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6660 r) rfl
  let h14 := neg h (eq6619 r) rfl
  let h15 := neg h (eq6617 r) rfl
  let h16 := neg h (eq6600 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq921 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTest r.q 2 6 8 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_z_us r 4 2 h21)
    (cut2_8_z_6s r 4 h16)
    (cut2_7_z_8s r 4 h13)
    (cut2_4_z_7s r 4 h15)
    (cut6_2_z_us r 2 4 h24)
    (cut6_8_z_us r 2 6 h18)
    (cut6_7_z_8s r 2 h7)
    (cut6_4_z_7s r 2 h10)
    (cut8_2_z_us r 6 4 h23)
    (cut8_6_z_us r 6 2 h20)
    (cut8_7_z_us r 6 8 h19)
    (cut8_4_z_us r 6 7 h22)
    (cut7_2_8_us r 4 h12)
    (cut7_6_8_us r 2 h6)
    (cut7_8_z_us r 8 6 h17)
    (cut7_4_8_us r 7 h8)
    (cut4_2_7_us r 4 h14)
    (cut4_6_7_us r 2 h11)
    (cut4_8_7_6s r h5)
    (cut4_7_z_8s r 7 h9)

theorem seed26969 (r : Model) : Yes (asgn r) (seeds 26969) :=
  moveClause r 26969 (sparseMask 0x2f303a703d1060f06c1079107bb084b086908e308ef0a9730e53163316731b5335133533369336b33eb33ed354d356d36f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7335 r) rfl
  let h6 := neg h (eq7138 r) rfl
  let h7 := neg h (eq7122 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6662 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq6558 r) rfl
  let h18 := neg h (eq1145 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1063 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTest r.q 2 6 8 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_5_us r 2 h17)
    (cut2_8_5_6s r h7)
    (cut2_7_5_8s r h6)
    (cut2_5_z_7s r 5 h16)
    (cut6_2_z_us r 2 5 h24)
    (cut6_8_z_us r 2 6 h19)
    (cut6_7_z_8s r 2 h9)
    (cut6_5_z_7s r 2 h12)
    (cut8_2_z_us r 6 5 h23)
    (cut8_6_z_us r 6 2 h21)
    (cut8_7_z_us r 6 8 h20)
    (cut8_5_z_us r 6 7 h22)
    (cut7_2_8_us r 5 h14)
    (cut7_6_8_us r 2 h8)
    (cut7_8_z_us r 8 6 h18)
    (cut7_5_8_us r 7 h10)
    (cut5_2_7_us r 5 h15)
    (cut5_6_7_us r 2 h13)
    (cut5_8_7_6s r h5)
    (cut5_7_z_8s r 7 h11)

theorem seed26970 (r : Model) : Yes (asgn r) (seeds 26970) :=
  moveClause r 26970 (sparseMask 0x3a703d103e2052105da05ec072f0791079e086908e308f60909096e0a970b33313931bd31d131d532df32e732e933f136e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq6948 r) rfl
  let h7 := neg h (eq6816 r) rfl
  let h8 := neg h (eq6815 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 6 8 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_z_us r 4 2 h16)
    (cut2_8_z_6s r 4 h13)
    (cut2_9_z_8s r 4 h12)
    (cut2_4_z_9s r 4 h11)
    (cut6_2_z_us r 2 4 h18)
    (cut6_8_z_us r 2 6 h14)
    (cut6_9_z_8s r 2 h6)
    (cut6_4_z_9s r 2 h7)
    (cut8_2_z_us r 6 4 h17)
    (cut8_6_z_us r 6 2 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut8_4_z_9p r 6 h20)
    (cut9_2_z_up r 8 4 h19)
    (cut9_6_z_up r 8 2 h22)
    (cut9_8_z_up r 8 6 h23)
    (cut9_4_z_up r 8 9 h21)
    (cut4_2_9_us r 4 h10)
    (cut4_6_9_us r 2 h8)
    (cut4_8_9_6s r h5)
    (cut4_9_z_8s r 9 h9)

theorem seed26971 (r : Model) : Yes (asgn r) (seeds 26971) :=
  moveClause r 26971 (sparseMask 0x31103ce0791079e086908e308f60909096e09810a9731f93215321933f1340336933855) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7285 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6710 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq1139 r) rfl
  let h13 := neg h (eq970 r) rfl
  let h14 := pos h (eq488 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 2 6 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h10)
    (cut2_8_10_6s r h6)
    (cut2_9_10_8s r h5)
    (cut2_10_z_9s r 10 h11)
    (cut6_2_z_10s r 2 h9)
    (cut6_8_z_us r 2 6 h12)
    (cut6_9_z_8s r 2 h8)
    (cut6_10_z_9s r 2 h7)
    (cut8_2_z_10p r 6 h14)
    (cut8_6_z_us r 6 2 h13)
    (cut8_9_z_up r 6 8 h17)
    (cut8_10_z_9p r 6)
    (cut9_2_z_10p r 8)
    (cut9_6_z_up r 8 2 h15)
    (cut9_8_z_up r 8 6 h16)
    (cut9_10_z_up r 8 9)
    (cut10_2_z_up r 9 10)
    (cut10_6_z_up r 9 2)
    (cut10_8_z_up r 9 6)
    (cut10_9_z_up r 9 8)

theorem seed26972 (r : Model) : Yes (asgn r) (seeds 26972) :=
  moveClause r 26972 (sparseMask 0x3a703d1041f04d6072f0791086908e3097d09d00a970ad1313931c531fd3201327d32a332a533f536cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7313 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6782 r) rfl
  let h8 := neg h (eq6781 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 6 8 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_z_us r 3 2 h16)
    (cut2_8_z_6s r 3 h13)
    (cut2_10_z_8s r 3 h12)
    (cut2_3_z_10s r 3 h11)
    (cut6_2_z_us r 2 3 h18)
    (cut6_8_z_us r 2 6 h14)
    (cut6_10_z_8s r 2 h6)
    (cut6_3_z_10s r 2 h7)
    (cut8_2_z_us r 6 3 h17)
    (cut8_6_z_us r 6 2 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut8_3_z_10p r 6 h19)
    (cut10_2_z_up r 8 3)
    (cut10_6_z_up r 8 2)
    (cut10_8_z_up r 8 6)
    (cut10_3_z_up r 8 10)
    (cut3_2_10_us r 3 h10)
    (cut3_6_10_us r 2 h8)
    (cut3_8_10_6s r h5)
    (cut3_10_z_8s r 10 h9)

theorem seed26973 (r : Model) : Yes (asgn r) (seeds 26973) :=
  moveClause r 26973 (sparseMask 0x3a703d1052705d8072f0791086908e3097d09d00a970b33313931c53205320932e132f732f933f536f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7333 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6824 r) rfl
  let h8 := neg h (eq6823 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq469 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 6 8 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_z_us r 4 2 h16)
    (cut2_8_z_6s r 4 h13)
    (cut2_10_z_8s r 4 h12)
    (cut2_4_z_10s r 4 h11)
    (cut6_2_z_us r 2 4 h18)
    (cut6_8_z_us r 2 6 h14)
    (cut6_10_z_8s r 2 h6)
    (cut6_4_z_10s r 2 h7)
    (cut8_2_z_us r 6 4 h17)
    (cut8_6_z_us r 6 2 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut8_4_z_10p r 6 h19)
    (cut10_2_z_up r 8 4)
    (cut10_6_z_up r 8 2)
    (cut10_8_z_up r 8 6)
    (cut10_4_z_up r 8 10)
    (cut4_2_10_us r 4 h10)
    (cut4_6_10_us r 2 h8)
    (cut4_8_10_6s r h5)
    (cut4_10_z_8s r 10 h9)

theorem seed26974 (r : Model) : Yes (asgn r) (seeds 26974) :=
  moveClause r 26974 (sparseMask 0x2ff03d1079107c70848086908e308ec097d09cc09d00a97316b316f321d322133f534073409365b3769) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7392 r) rfl
  let h6 := neg h (eq7257 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 6 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_7_us r 2 h13)
    (cut2_8_7_6s r h6)
    (cut2_10_7_8s r h5)
    (cut2_7_z_10s r 7 h11)
    (cut6_2_z_7s r 2 h12)
    (cut6_8_z_us r 2 6 h14)
    (cut6_10_z_8s r 2 h9)
    (cut6_7_z_10s r 2 h8)
    (cut8_2_z_us r 6 7 h16)
    (cut8_6_z_us r 6 2 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut8_7_z_10p r 6 h17)
    (cut10_2_z_up r 8 7)
    (cut10_6_z_up r 8 2)
    (cut10_8_z_up r 8 6)
    (cut10_7_z_up r 8 10)
    (cut7_2_10_us r 7 h10)
    (cut7_6_10_us r 2 h7)
    (cut7_8_10_up r 6 h18)
    (cut7_10_z_8p r 10 h19)

theorem seed26975 (r : Model) : Yes (asgn r) (seeds 26975) :=
  moveClause r 26975 (sparseMask 0x2f3038f03a703e2041904ea0655069b06d0076f079e090109610a970aed30e5324d32873289328b328d3349354f35733575) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7142 r) rfl
  let h6 := neg h (eq7141 r) rfl
  let h7 := neg h (eq7123 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 6 9 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_5_us r 2 h14)
    (cut2_9_5_6s r h7)
    (cut2_3_5_9s r h6)
    (cut2_5_z_us r 5 3 h18)
    (cut6_2_z_us r 2 5 h19)
    (cut6_9_z_us r 2 6 h15)
    (cut6_3_z_9s r 2 h9)
    (cut6_5_z_us r 2 3 h17)
    (cut9_2_z_up r 6 5 h21)
    (cut9_6_z_up r 6 2 h24)
    (cut9_3_z_up r 6 9 h22)
    (cut9_5_z_up r 6 3 h23)
    (cut3_2_9_5s r h5)
    (cut3_6_9_us r 2 h10)
    (cut3_9_z_6s r 9 h13)
    (cut3_5_9_us r 3 h12)
    (cut5_2_z_us r 3 5 h20)
    (cut5_6_z_us r 3 2 h16)
    (cut5_9_z_6s r 3 h8)
    (cut5_3_z_9s r 3 h11)

theorem seed26976 (r : Model) : Yes (asgn r) (seeds 26976) :=
  moveClause r 26976 (sparseMask 0x2ff03bd03e2041904ea0781079e07f3083d08560901096109690a970b03316b316f324d328b328d328f3291365d376b376d) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7394 r) rfl
  let h6 := neg h (eq7393 r) rfl
  let h7 := neg h (eq7258 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6738 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 6 9 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_7_us r 2 h14)
    (cut2_9_7_6s r h7)
    (cut2_3_7_9s r h6)
    (cut2_7_z_us r 7 3 h18)
    (cut6_2_z_7s r 2 h13)
    (cut6_9_z_us r 2 6 h16)
    (cut6_3_z_9s r 2 h10)
    (cut6_7_z_us r 2 3 h17)
    (cut9_2_z_up r 6 7 h21)
    (cut9_6_z_up r 6 2 h23)
    (cut9_3_z_up r 6 9 h22)
    (cut9_7_z_up r 6 3 h24)
    (cut3_2_9_7s r h5)
    (cut3_6_9_us r 2 h11)
    (cut3_9_z_6s r 9 h12)
    (cut3_7_9_us r 3 h9)
    (cut7_2_z_us r 3 7 h20)
    (cut7_6_z_us r 3 2 h19)
    (cut7_9_z_us r 3 6 h15)
    (cut7_3_z_9s r 3 h8)

theorem seed26977 (r : Model) : Yes (asgn r) (seeds 26977) :=
  moveClause r 26977 (sparseMask 0x311041904ea079e09010961099d09c70a970b1532153219324d328b328d3295369538b738b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7560 r) rfl
  let h6 := neg h (eq7559 r) rfl
  let h7 := neg h (eq7286 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 6 9 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h13)
    (cut2_9_10_6s r h7)
    (cut2_3_10_9s r h6)
    (cut2_10_z_us r 10 3 h15)
    (cut6_2_z_10s r 2 h12)
    (cut6_9_z_us r 2 6 h16)
    (cut6_3_z_9s r 2 h9)
    (cut6_10_z_us r 2 3 h14)
    (cut9_2_z_10p r 6)
    (cut9_6_z_up r 6 2 h18)
    (cut9_3_z_up r 6 9 h17)
    (cut9_10_z_up r 6 3)
    (cut3_2_9_10s r h5)
    (cut3_6_9_us r 2 h10)
    (cut3_9_z_6s r 9 h11)
    (cut3_10_9_us r 3 h8)
    (cut10_2_z_up r 3 10)
    (cut10_6_z_up r 3 2)
    (cut10_9_z_up r 3 6)
    (cut10_3_z_up r 3 9)

theorem seed26978 (r : Model) : Yes (asgn r) (seeds 26978) :=
  moveClause r 26978 (sparseMask 0x30503d103e2052105da05ec0791079e08a108e308f609010961096e0a970b6b31a931ad32c132e732e932ef366f38333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7494 r) rfl
  let h6 := neg h (eq7493 r) rfl
  let h7 := neg h (eq7267 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 6 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_8_us r 2 h13)
    (cut2_9_8_6s r h7)
    (cut2_4_8_9s r h6)
    (cut2_8_z_us r 8 4 h16)
    (cut6_2_z_8s r 2 h12)
    (cut6_9_z_us r 2 6 h14)
    (cut6_4_z_9s r 2 h9)
    (cut6_8_z_us r 2 4 h15)
    (cut9_2_z_up r 6 8 h19)
    (cut9_6_z_up r 6 2 h22)
    (cut9_4_z_up r 6 9 h21)
    (cut9_8_z_up r 6 4 h23)
    (cut4_2_9_8s r h5)
    (cut4_6_9_us r 2 h10)
    (cut4_9_z_6s r 9 h11)
    (cut4_8_9_us r 4 h8)
    (cut8_2_z_us r 4 8 h18)
    (cut8_6_z_us r 4 2 h17)
    (cut8_9_z_up r 4 6 h24)
    (cut8_4_z_9p r 4 h20)

theorem seed26979 (r : Model) : Yes (asgn r) (seeds 26979) :=
  moveClause r 26979 (sparseMask 0x311052105ec079e09010961099d09c70a970b753215321932c132e732e932f1369538bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq7286 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 6 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h13)
    (cut2_9_10_6s r h7)
    (cut2_4_10_9s r h6)
    (cut2_10_z_us r 10 4 h15)
    (cut6_2_z_10s r 2 h12)
    (cut6_9_z_us r 2 6 h16)
    (cut6_4_z_9s r 2 h9)
    (cut6_10_z_us r 2 4 h14)
    (cut9_2_z_10p r 6)
    (cut9_6_z_up r 6 2 h18)
    (cut9_4_z_up r 6 9 h17)
    (cut9_10_z_up r 6 4)
    (cut4_2_9_10s r h5)
    (cut4_6_9_us r 2 h10)
    (cut4_9_z_6s r 9 h11)
    (cut4_10_9_us r 4 h8)
    (cut10_2_z_up r 4 10)
    (cut10_6_z_up r 4 2)
    (cut10_9_z_up r 4 6)
    (cut10_4_z_up r 4 9)

theorem seed26980 (r : Model) : Yes (asgn r) (seeds 26980) :=
  moveClause r 26980 (sparseMask 0x311061b06d0079e09010961097109c70a97310d321532193349337733793387369538bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq7286 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 6 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h13)
    (cut2_9_10_6s r h7)
    (cut2_5_10_9s r h6)
    (cut2_10_z_5s r 10 h14)
    (cut6_2_z_10s r 2 h12)
    (cut6_9_z_us r 2 6 h16)
    (cut6_5_z_9s r 2 h9)
    (cut6_10_z_us r 2 5 h15)
    (cut9_2_z_10p r 6)
    (cut9_6_z_up r 6 2 h18)
    (cut9_5_z_up r 6 9 h17)
    (cut9_10_z_up r 6 5)
    (cut5_2_9_10s r h5)
    (cut5_6_9_us r 2 h10)
    (cut5_9_z_6s r 9 h11)
    (cut5_10_9_us r 5 h8)
    (cut10_2_z_up r 5 10)
    (cut10_6_z_up r 5 2)
    (cut10_9_z_up r 5 6)
    (cut10_5_z_up r 5 9)

theorem seed26981 (r : Model) : Yes (asgn r) (seeds 26981) :=
  moveClause r 26981 (sparseMask 0x3a703e2051505ec072f079e07c108560901096109690a970b333143315b315f31e931ed32c932cb32eb32ed33f933fb36d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1357 r) rfl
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
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq6619 r) rfl
  let h15 := neg h (eq6617 r) rfl
  let h16 := neg h (eq6605 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 6 9 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_z_us r 4 2 h19)
    (cut2_9_z_6s r 4 h16)
    (cut2_7_z_9s r 4 h13)
    (cut2_4_z_7s r 4 h15)
    (cut6_2_z_us r 2 4 h20)
    (cut6_9_z_us r 2 6 h18)
    (cut6_7_z_9s r 2 h7)
    (cut6_4_z_7s r 2 h10)
    (cut9_2_z_up r 6 4 h21)
    (cut9_6_z_up r 6 2 h23)
    (cut9_7_z_up r 6 9 h24)
    (cut9_4_z_up r 6 7 h22)
    (cut7_2_9_us r 4 h12)
    (cut7_6_9_us r 2 h6)
    (cut7_9_z_us r 9 6 h17)
    (cut7_4_9_us r 7 h8)
    (cut4_2_7_us r 4 h14)
    (cut4_6_7_us r 2 h11)
    (cut4_9_7_6s r h5)
    (cut4_7_z_9s r 7 h9)

theorem seed26982 (r : Model) : Yes (asgn r) (seeds 26982) :=
  moveClause r 26982 (sparseMask 0x2f303a703e2060f06d0079e07c108560901096109690a9730e53163316731ed33513353337d337f33f933fb354f357d36f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7336 r) rfl
  let h6 := neg h (eq7146 r) rfl
  let h7 := neg h (eq7123 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6690 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq6558 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 6 9 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_5_us r 2 h17)
    (cut2_9_5_6s r h7)
    (cut2_7_5_9s r h6)
    (cut2_5_z_7s r 5 h16)
    (cut6_2_z_us r 2 5 h20)
    (cut6_9_z_us r 2 6 h19)
    (cut6_7_z_9s r 2 h9)
    (cut6_5_z_7s r 2 h12)
    (cut9_2_z_up r 6 5 h21)
    (cut9_6_z_up r 6 2 h23)
    (cut9_7_z_up r 6 9 h24)
    (cut9_5_z_up r 6 7 h22)
    (cut7_2_9_us r 5 h14)
    (cut7_6_9_us r 2 h8)
    (cut7_9_z_us r 9 6 h18)
    (cut7_5_9_us r 7 h10)
    (cut5_2_7_us r 5 h15)
    (cut5_6_7_us r 2 h13)
    (cut5_9_7_6s r h5)
    (cut5_7_z_9s r 7 h11)

theorem seed26983 (r : Model) : Yes (asgn r) (seeds 26983) :=
  moveClause r 26983 (sparseMask 0x31103b8079e07c10856090109610969097909ca0a97318b3215321933e733f933fb369538c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7286 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 6 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_10_us r 2 h11)
    (cut2_9_10_6s r h6)
    (cut2_7_10_9s r h5)
    (cut2_10_z_7s r 10 h12)
    (cut6_2_z_10s r 2 h10)
    (cut6_9_z_us r 2 6 h14)
    (cut6_7_z_9s r 2 h8)
    (cut6_10_z_7s r 2 h9)
    (cut9_2_z_10p r 6)
    (cut9_6_z_up r 6 2 h16)
    (cut9_7_z_up r 6 9 h17)
    (cut9_10_z_up r 6 7)
    (cut7_2_9_10p r h15)
    (cut7_6_9_us r 2 h7)
    (cut7_9_z_us r 9 6 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_2_z_up r 7 10)
    (cut10_6_z_up r 7 2)
    (cut10_9_z_up r 7 6)
    (cut10_7_z_up r 7 9)

theorem seed26984 (r : Model) : Yes (asgn r) (seeds 26984) :=
  moveClause r 26984 (sparseMask 0x2f303a703d003e2061506c006d00790079e087308f609010961096e0a9730e531a131a533633365338333ff354f357f36ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7339 r) rfl
  let h6 := neg h (eq7147 r) rfl
  let h7 := neg h (eq7123 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 6 9 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_5_us r 2 h14)
    (cut2_9_5_6s r h7)
    (cut2_8_5_9s r h6)
    (cut2_5_z_8s r 5 h13)
    (cut6_2_z_us r 2 5 h16)
    (cut6_9_z_us r 2 6 h15)
    (cut6_8_z_9s r 2 h8)
    (cut6_5_z_8s r 2 h10)
    (cut9_2_z_up r 6 5 h18)
    (cut9_6_z_up r 6 2 h22)
    (cut9_8_z_up r 6 9 h23)
    (cut9_5_z_up r 6 8 h20)
    (cut8_2_9_up r 5 h17)
    (cut8_6_9_up r 2 h21)
    (cut8_9_z_up r 9 6 h24)
    (cut8_5_9_up r 8 h19)
    (cut5_2_8_us r 5 h12)
    (cut5_6_8_us r 2 h11)
    (cut5_9_8_6s r h5)
    (cut5_8_z_9s r 8 h9)

theorem seed26985 (r : Model) : Yes (asgn r) (seeds 26985) :=
  moveClause r 26985 (sparseMask 0x3a703e2041f072f079e0901096109810a970ad1314331f931fd3201329532a332a5340336cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6782 r) rfl
  let h8 := neg h (eq6781 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 6 9 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_z_us r 3 2 h15)
    (cut2_9_z_6s r 3 h13)
    (cut2_10_z_9s r 3 h12)
    (cut2_3_z_10s r 3 h11)
    (cut6_2_z_us r 2 3 h16)
    (cut6_9_z_us r 2 6 h14)
    (cut6_10_z_9s r 2 h6)
    (cut6_3_z_10s r 2 h7)
    (cut9_2_z_up r 6 3 h17)
    (cut9_6_z_up r 6 2 h18)
    (cut9_10_z_up r 6 9)
    (cut9_3_z_10p r 6)
    (cut10_2_z_up r 9 3)
    (cut10_6_z_up r 9 2)
    (cut10_9_z_up r 9 6)
    (cut10_3_z_up r 9 10)
    (cut3_2_10_us r 3 h10)
    (cut3_6_10_us r 2 h8)
    (cut3_9_10_6s r h5)
    (cut3_10_z_9s r 10 h9)

theorem seed26986 (r : Model) : Yes (asgn r) (seeds 26986) :=
  moveClause r 26986 (sparseMask 0x3a703e20527072f079e0901096109810a970b33314331f93205320932f132f732f9340336f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6824 r) rfl
  let h8 := neg h (eq6823 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 6 9 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_z_us r 4 2 h15)
    (cut2_9_z_6s r 4 h13)
    (cut2_10_z_9s r 4 h12)
    (cut2_4_z_10s r 4 h11)
    (cut6_2_z_us r 2 4 h16)
    (cut6_9_z_us r 2 6 h14)
    (cut6_10_z_9s r 2 h6)
    (cut6_4_z_10s r 2 h7)
    (cut9_2_z_up r 6 4 h17)
    (cut9_6_z_up r 6 2 h18)
    (cut9_10_z_up r 6 9)
    (cut9_4_z_10p r 6)
    (cut10_2_z_up r 9 4)
    (cut10_6_z_up r 9 2)
    (cut10_9_z_up r 9 6)
    (cut10_4_z_up r 9 10)
    (cut4_2_10_us r 4 h10)
    (cut4_6_10_us r 2 h8)
    (cut4_9_10_6s r h5)
    (cut4_10_z_9s r 10 h9)

theorem seed26987 (r : Model) : Yes (asgn r) (seeds 26987) :=
  moveClause r 26987 (sparseMask 0x2f303a703e20621079e0901096109810a9730e5320d32113387338b338d3403354f3581370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7148 r) rfl
  let h7 := neg h (eq7123 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6895 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 6 9 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_5_us r 2 h14)
    (cut2_9_5_6s r h7)
    (cut2_10_5_9s r h6)
    (cut2_5_z_10s r 5 h13)
    (cut6_2_z_us r 2 5 h16)
    (cut6_9_z_us r 2 6 h15)
    (cut6_10_z_9s r 2 h8)
    (cut6_5_z_10s r 2 h9)
    (cut9_2_z_up r 6 5 h17)
    (cut9_6_z_up r 6 2 h18)
    (cut9_10_z_up r 6 9)
    (cut9_5_z_10p r 6)
    (cut10_2_z_up r 9 5)
    (cut10_6_z_up r 9 2)
    (cut10_9_z_up r 9 6)
    (cut10_5_z_up r 9 10)
    (cut5_2_10_us r 5 h12)
    (cut5_6_10_us r 2 h10)
    (cut5_9_10_6s r h5)
    (cut5_10_z_9s r 10 h11)

theorem seed26988 (r : Model) : Yes (asgn r) (seeds 26988) :=
  moveClause r 26988 (sparseMask 0x2ff03bd041f078107f3083d097509c709cd0a970b03316b316f324f32a332a532a732a9365f377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq7259 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 6 10 3 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_7_us r 2 h14)
    (cut2_10_7_6s r h7)
    (cut2_3_7_10s r h6)
    (cut2_7_z_us r 7 3 h18)
    (cut6_2_z_7s r 2 h13)
    (cut6_10_z_us r 2 6 h16)
    (cut6_3_z_10s r 2 h10)
    (cut6_7_z_us r 2 3 h17)
    (cut10_2_z_up r 6 7)
    (cut10_6_z_up r 6 2)
    (cut10_3_z_up r 6 10)
    (cut10_7_z_up r 6 3)
    (cut3_2_10_7s r h5)
    (cut3_6_10_us r 2 h11)
    (cut3_10_z_6s r 10 h12)
    (cut3_7_10_us r 3 h9)
    (cut7_2_z_us r 3 7 h20)
    (cut7_6_z_us r 3 2 h19)
    (cut7_10_z_us r 3 6 h15)
    (cut7_3_z_10s r 3 h8)

theorem seed26989 (r : Model) : Yes (asgn r) (seeds 26989) :=
  moveClause r 26989 (sparseMask 0x30503d1041f04d6079108a108e3097509c709d00a970b0b31a931ad324f32a332a532ab367138433845) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7502 r) rfl
  let h6 := neg h (eq7501 r) rfl
  let h7 := neg h (eq7268 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 6 10 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_8_us r 2 h13)
    (cut2_10_8_6s r h7)
    (cut2_3_8_10s r h6)
    (cut2_8_z_us r 8 3 h16)
    (cut6_2_z_8s r 2 h12)
    (cut6_10_z_us r 2 6 h14)
    (cut6_3_z_10s r 2 h9)
    (cut6_8_z_us r 2 3 h15)
    (cut10_2_z_up r 6 8)
    (cut10_6_z_up r 6 2)
    (cut10_3_z_up r 6 10)
    (cut10_8_z_up r 6 3)
    (cut3_2_10_8s r h5)
    (cut3_6_10_us r 2 h10)
    (cut3_10_z_6s r 10 h11)
    (cut3_8_10_us r 3 h8)
    (cut8_2_z_us r 3 8 h18)
    (cut8_6_z_us r 3 2 h17)
    (cut8_10_z_up r 3 6 h20)
    (cut8_3_z_10p r 3 h19)

theorem seed26990 (r : Model) : Yes (asgn r) (seeds 26990) :=
  moveClause r 26990 (sparseMask 0x30503d1052705d8079108a108e3097509c709d00a970b6b31a931ad32c332f732f932ff367138473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7504 r) rfl
  let h6 := neg h (eq7503 r) rfl
  let h7 := neg h (eq7268 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 6 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_8_us r 2 h13)
    (cut2_10_8_6s r h7)
    (cut2_4_8_10s r h6)
    (cut2_8_z_us r 8 4 h16)
    (cut6_2_z_8s r 2 h12)
    (cut6_10_z_us r 2 6 h14)
    (cut6_4_z_10s r 2 h9)
    (cut6_8_z_us r 2 4 h15)
    (cut10_2_z_up r 6 8)
    (cut10_6_z_up r 6 2)
    (cut10_4_z_up r 6 10)
    (cut10_8_z_up r 6 4)
    (cut4_2_10_8s r h5)
    (cut4_6_10_us r 2 h10)
    (cut4_10_z_6s r 10 h11)
    (cut4_8_10_us r 4 h8)
    (cut8_2_z_us r 4 8 h18)
    (cut8_6_z_us r 4 2 h17)
    (cut8_10_z_up r 4 6 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed26991 (r : Model) : Yes (asgn r) (seeds 26991) :=
  moveClause r 26991 (sparseMask 0x30b03e20527079e092f0961097509c70a970b7131e131e532c332f732f93301368338bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq7277 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 6 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_9_us r 2 h13)
    (cut2_10_9_6s r h7)
    (cut2_4_9_10s r h6)
    (cut2_9_z_us r 9 4 h16)
    (cut6_2_z_9s r 2 h12)
    (cut6_10_z_us r 2 6 h14)
    (cut6_4_z_10s r 2 h9)
    (cut6_9_z_us r 2 4 h15)
    (cut10_2_z_up r 6 9)
    (cut10_6_z_up r 6 2)
    (cut10_4_z_up r 6 10)
    (cut10_9_z_up r 6 4)
    (cut4_2_10_9s r h5)
    (cut4_6_10_us r 2 h10)
    (cut4_10_z_6s r 10 h11)
    (cut4_9_10_us r 4 h8)
    (cut9_2_z_up r 4 9 h17)
    (cut9_6_z_up r 4 2 h18)
    (cut9_10_z_up r 4 6)
    (cut9_4_z_10p r 4)

theorem seed26992 (r : Model) : Yes (asgn r) (seeds 26992) :=
  moveClause r 26992 (sparseMask 0x30b03e20621079e08fd0961097509c70a97310331e131e5334d338b338d339b368338bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq7277 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 6 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_9_us r 2 h13)
    (cut2_10_9_6s r h7)
    (cut2_5_9_10s r h6)
    (cut2_9_z_5s r 9 h14)
    (cut6_2_z_9s r 2 h12)
    (cut6_10_z_us r 2 6 h15)
    (cut6_5_z_10s r 2 h9)
    (cut6_9_z_us r 2 5 h16)
    (cut10_2_z_up r 6 9)
    (cut10_6_z_up r 6 2)
    (cut10_5_z_up r 6 10)
    (cut10_9_z_up r 6 5)
    (cut5_2_10_9s r h5)
    (cut5_6_10_us r 2 h10)
    (cut5_10_z_6s r 10 h11)
    (cut5_9_10_us r 5 h8)
    (cut9_2_z_up r 5 9 h17)
    (cut9_6_z_up r 5 2 h18)
    (cut9_10_z_up r 5 6)
    (cut9_5_z_10p r 5)

theorem seed26993 (r : Model) : Yes (asgn r) (seeds 26993) :=
  moveClause r 26993 (sparseMask 0x3a70515072f07c7097509c709cd0a970b33314d315b315f321d322132c932cb32fb32fd3407340936d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1357 r) rfl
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
  let h12 := neg h (eq6716 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq6619 r) rfl
  let h15 := neg h (eq6617 r) rfl
  let h16 := neg h (eq6610 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 6 10 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_z_us r 4 2 h19)
    (cut2_10_z_6s r 4 h16)
    (cut2_7_z_10s r 4 h13)
    (cut2_4_z_7s r 4 h15)
    (cut6_2_z_us r 2 4 h20)
    (cut6_10_z_us r 2 6 h18)
    (cut6_7_z_10s r 2 h7)
    (cut6_4_z_7s r 2 h10)
    (cut10_2_z_up r 6 4)
    (cut10_6_z_up r 6 2)
    (cut10_7_z_up r 6 10)
    (cut10_4_z_up r 6 7)
    (cut7_2_10_us r 4 h12)
    (cut7_6_10_us r 2 h6)
    (cut7_10_z_us r 10 6 h17)
    (cut7_4_10_us r 7 h8)
    (cut4_2_7_us r 4 h14)
    (cut4_6_7_us r 2 h11)
    (cut4_10_7_6s r h5)
    (cut4_7_z_10s r 7 h9)

theorem seed26994 (r : Model) : Yes (asgn r) (seeds 26994) :=
  moveClause r 26994 (sparseMask 0x2f303a7060f07c7097509c709cd0a9730e53163316732213351335333913393340734093551358d36fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7337 r) rfl
  let h6 := neg h (eq7154 r) rfl
  let h7 := neg h (eq7124 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6716 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq6558 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 6 10 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_5_us r 2 h17)
    (cut2_10_5_6s r h7)
    (cut2_7_5_10s r h6)
    (cut2_5_z_7s r 5 h16)
    (cut6_2_z_us r 2 5 h20)
    (cut6_10_z_us r 2 6 h19)
    (cut6_7_z_10s r 2 h9)
    (cut6_5_z_7s r 2 h12)
    (cut10_2_z_up r 6 5)
    (cut10_6_z_up r 6 2)
    (cut10_7_z_up r 6 10)
    (cut10_5_z_up r 6 7)
    (cut7_2_10_us r 5 h14)
    (cut7_6_10_us r 2 h8)
    (cut7_10_z_us r 10 6 h18)
    (cut7_5_10_us r 7 h10)
    (cut5_2_7_us r 5 h15)
    (cut5_6_7_us r 2 h13)
    (cut5_10_7_6s r h5)
    (cut5_7_z_10s r 7 h11)

theorem seed26995 (r : Model) : Yes (asgn r) (seeds 26995) :=
  moveClause r 26995 (sparseMask 0x30b03b803e2079e07c709050966097509c709cd0a97318131e131e533e334073409368338c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7277 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6686 r) rfl
  let h11 := neg h (eq6684 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 2 6 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_6_9_us r 2 h11)
    (cut2_10_9_6s r h6)
    (cut2_7_9_10s r h5)
    (cut2_9_z_7s r 9 h12)
    (cut6_2_z_9s r 2 h10)
    (cut6_10_z_us r 2 6 h14)
    (cut6_7_z_10s r 2 h8)
    (cut6_9_z_7s r 2 h9)
    (cut10_2_z_up r 6 9)
    (cut10_6_z_up r 6 2)
    (cut10_7_z_up r 6 10)
    (cut10_9_z_up r 6 7)
    (cut7_2_10_9p r h15)
    (cut7_6_10_us r 2 h7)
    (cut7_10_z_us r 10 6 h13)
    (cut7_9_10_up r 7 h18)
    (cut9_2_z_up r 7 9 h16)
    (cut9_6_z_up r 7 2 h17)
    (cut9_10_z_up r 7 6)
    (cut9_7_z_10p r 7)

theorem seed26996 (r : Model) : Yes (asgn r) (seeds 26996) :=
  moveClause r 26996 (sparseMask 0x2f303a703ce061506be078e0879097509c709d00a9730e531a131a5336333653397340d3551358f3701) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7340 r) rfl
  let h6 := neg h (eq7155 r) rfl
  let h7 := neg h (eq7124 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 6 10 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_5_us r 2 h14)
    (cut2_10_5_6s r h7)
    (cut2_8_5_10s r h6)
    (cut2_5_z_8s r 5 h13)
    (cut6_2_z_us r 2 5 h16)
    (cut6_10_z_us r 2 6 h15)
    (cut6_8_z_10s r 2 h8)
    (cut6_5_z_8s r 2 h10)
    (cut10_2_z_up r 6 5)
    (cut10_6_z_up r 6 2)
    (cut10_8_z_up r 6 10)
    (cut10_5_z_up r 6 8)
    (cut8_2_10_up r 5 h17)
    (cut8_6_10_up r 2 h19)
    (cut8_10_z_up r 10 6 h20)
    (cut8_5_10_up r 8 h18)
    (cut5_2_8_us r 5 h12)
    (cut5_6_8_us r 2 h11)
    (cut5_10_8_6s r h5)
    (cut5_8_z_10s r 8 h9)

theorem seed26997 (r : Model) : Yes (asgn r) (seeds 26997) :=
  moveClause r 26997 (sparseMask 0x2ff03ce078e07bb0848087908ec097509c709cc09d00a97316b316f31b131b533eb33ed340d365f378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq7259 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 6 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_7_us r 2 h13)
    (cut2_10_7_6s r h6)
    (cut2_8_7_10s r h5)
    (cut2_7_z_8s r 7 h11)
    (cut6_2_z_7s r 2 h12)
    (cut6_10_z_us r 2 6 h14)
    (cut6_8_z_10s r 2 h7)
    (cut6_7_z_8s r 2 h9)
    (cut10_2_z_up r 6 7)
    (cut10_6_z_up r 6 2)
    (cut10_8_z_up r 6 10)
    (cut10_7_z_up r 6 8)
    (cut8_2_10_up r 7 h15)
    (cut8_6_10_up r 2 h16)
    (cut8_10_z_up r 10 6 h20)
    (cut8_7_10_up r 8 h17)
    (cut7_2_8_us r 7 h10)
    (cut7_6_8_us r 2 h8)
    (cut7_10_8_up r 6 h19)
    (cut7_8_z_10p r 8 h18)

theorem seed26998 (r : Model) : Yes (asgn r) (seeds 26998) :=
  moveClause r 26998 (sparseMask 0x2f303a7061b090f097509c70a9730e531d931dd33773379339b3411355135913707) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7343 r) rfl
  let h6 := neg h (eq7156 r) rfl
  let h7 := neg h (eq7124 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq469 r) rfl
  fiveTest r.q 2 6 10 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_6_5_us r 2 h14)
    (cut2_10_5_6s r h7)
    (cut2_9_5_10s r h6)
    (cut2_5_z_9s r 5 h13)
    (cut6_2_z_us r 2 5 h16)
    (cut6_10_z_us r 2 6 h15)
    (cut6_9_z_10s r 2 h8)
    (cut6_5_z_9s r 2 h10)
    (cut10_2_z_up r 6 5)
    (cut10_6_z_up r 6 2)
    (cut10_9_z_up r 6 10)
    (cut10_5_z_up r 6 9)
    (cut9_2_10_up r 5)
    (cut9_6_10_up r 2)
    (cut9_10_z_up r 10 6)
    (cut9_5_10_up r 9)
    (cut5_2_9_us r 5 h12)
    (cut5_6_9_us r 2 h11)
    (cut5_10_9_6s r h5)
    (cut5_9_z_10s r 9 h9)

theorem seed26999 (r : Model) : Yes (asgn r) (seeds 26999) :=
  moveClause r 26999 (sparseMask 0x13008f018f03a703bd04af04c5072f0745078107cb0807083d0aa10ac10af9308b3091311331173129312f3131339d339f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq11 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6907 r) rfl
  let h6 := neg h (eq6906 r) rfl
  let h7 := neg h (eq6596 r) rfl
  let h8 := neg h (eq6595 r) rfl
  let h9 := neg h (eq6592 r) rfl
  let h10 := neg h (eq6583 r) rfl
  let h11 := neg h (eq6581 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 2 7 0 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_6_us r 2 h8)
    (cut2_0_6_7s r h5)
    (cut2_3_6_us r 0 h11)
    (cut2_6_z_us r 6 3 h19)
    (cut7_2_z_us r 2 6 h22)
    (cut7_0_z_us r 2 7 h24)
    (cut7_3_z_us r 2 0 h20)
    (cut7_6_z_us r 2 3 h17)
    (cut0_2_7_6s r h6)
    (cut0_7_z_us r 7 2 h16)
    (cut0_3_7_us r 0 h13)
    (cut0_6_7_us r 3 h9)
    (cut3_2_z_6s r 0 h10)
    (cut3_7_z_us r 0 2 h15)
    (cut3_0_z_7s r 0 h12)
    (cut3_6_z_us r 0 3 h18)
    (cut6_2_z_us r 3 6 h23)
    (cut6_7_z_us r 3 2 h14)
    (cut6_0_z_7s r 3 h7)
    (cut6_3_z_us r 3 0 h21)

theorem seed27000 (r : Model) : Yes (asgn r) (seeds 27000) :=
  moveClause r 27000 (sparseMask 0x41008b0145018f02af038f03bd0625065506af07cb07df082d0a4f0aa10b81307130773087308d30ef3161316534f334f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7078 r) rfl
  let h6 := neg h (eq7077 r) rfl
  let h7 := neg h (eq6622 r) rfl
  let h8 := neg h (eq6620 r) rfl
  let h9 := neg h (eq6563 r) rfl
  let h10 := neg h (eq6514 r) rfl
  let h11 := neg h (eq6511 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := neg h (eq457 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 2 7 1 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_5_us r 2 h9)
    (cut2_1_5_7s r h5)
    (cut2_0_5_us r 1 h12)
    (cut2_5_z_us r 5 0 h18)
    (cut7_2_z_us r 2 5 h20)
    (cut7_1_z_us r 2 7 h22)
    (cut7_0_z_us r 2 1 h23)
    (cut7_5_z_us r 2 0 h17)
    (cut1_2_7_5s r h6)
    (cut1_7_z_us r 7 2 h15)
    (cut1_0_7_us r 1 h10)
    (cut1_5_7_us r 0 h8)
    (cut0_2_z_5s r 1 h13)
    (cut0_7_z_us r 1 2 h16)
    (cut0_1_z_7s r 1 h11)
    (cut0_5_z_us r 1 0 h19)
    (cut5_2_z_us r 0 5 h21)
    (cut5_7_z_us r 0 2 h14)
    (cut5_1_z_7s r 0 h7)
    (cut5_0_z_us r 0 1 h24)

theorem seed27001 (r : Model) : Yes (asgn r) (seeds 27001) :=
  moveClause r 27001 (sparseMask 0x41008f016d018f02af03a703bd0703072f078107cb07df083d0a4f0aa10bc7307d30833087308d312f3169316d35f735f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7208 r) rfl
  let h6 := neg h (eq7207 r) rfl
  let h7 := neg h (eq6626 r) rfl
  let h8 := neg h (eq6624 r) rfl
  let h9 := neg h (eq6595 r) rfl
  let h10 := neg h (eq6514 r) rfl
  let h11 := neg h (eq6511 r) rfl
  let h12 := neg h (eq6509 r) rfl
  let h13 := neg h (eq6506 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 2 7 1 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_6_us r 2 h9)
    (cut2_1_6_7s r h5)
    (cut2_0_6_us r 1 h12)
    (cut2_6_z_us r 6 0 h18)
    (cut7_2_z_us r 2 6 h20)
    (cut7_1_z_us r 2 7 h22)
    (cut7_0_z_us r 2 1 h23)
    (cut7_6_z_us r 2 0 h17)
    (cut1_2_7_6s r h6)
    (cut1_7_z_us r 7 2 h15)
    (cut1_0_7_us r 1 h10)
    (cut1_6_7_us r 0 h8)
    (cut0_2_z_6s r 1 h13)
    (cut0_7_z_us r 1 2 h16)
    (cut0_1_z_7s r 1 h11)
    (cut0_6_z_us r 1 0 h19)
    (cut6_2_z_us r 0 6 h21)
    (cut6_7_z_us r 0 2 h14)
    (cut6_1_z_7s r 0 h7)
    (cut6_0_z_us r 0 1 h24)

theorem seed27002 (r : Model) : Yes (asgn r) (seeds 27002) :=
  moveClause r 27002 (sparseMask 0x41008b02af038f03bd049704c50655066d06af07df0807082d09f90aa10aed30d130d530ef315131553161316534f334f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7078 r) rfl
  let h6 := neg h (eq7077 r) rfl
  let h7 := neg h (eq6622 r) rfl
  let h8 := neg h (eq6620 r) rfl
  let h9 := neg h (eq6614 r) rfl
  let h10 := neg h (eq6612 r) rfl
  let h11 := neg h (eq6563 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq457 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 2 7 1 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_5_us r 2 h11)
    (cut2_1_5_7s r h5)
    (cut2_3_5_us r 1 h13)
    (cut2_5_z_us r 5 3 h19)
    (cut7_2_z_us r 2 5 h22)
    (cut7_1_z_us r 2 7 h24)
    (cut7_3_z_us r 2 1 h20)
    (cut7_5_z_us r 2 3 h17)
    (cut1_2_7_5s r h6)
    (cut1_7_z_us r 7 2 h16)
    (cut1_3_7_us r 1 h10)
    (cut1_5_7_us r 3 h8)
    (cut3_2_z_5s r 1 h12)
    (cut3_7_z_us r 1 2 h15)
    (cut3_1_z_7s r 1 h9)
    (cut3_5_z_us r 1 3 h18)
    (cut5_2_z_us r 3 5 h23)
    (cut5_7_z_us r 3 2 h14)
    (cut5_1_z_7s r 3 h7)
    (cut5_3_z_us r 3 1 h21)

theorem seed27003 (r : Model) : Yes (asgn r) (seeds 27003) :=
  moveClause r 27003 (sparseMask 0x41008f02af03a703bd04af04c5072f0745078107df0807083d09f90aa10af931133117312f315131553169316d35f735f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7208 r) rfl
  let h6 := neg h (eq7207 r) rfl
  let h7 := neg h (eq6626 r) rfl
  let h8 := neg h (eq6624 r) rfl
  let h9 := neg h (eq6614 r) rfl
  let h10 := neg h (eq6612 r) rfl
  let h11 := neg h (eq6595 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 2 7 1 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_6_us r 2 h11)
    (cut2_1_6_7s r h5)
    (cut2_3_6_us r 1 h13)
    (cut2_6_z_us r 6 3 h19)
    (cut7_2_z_us r 2 6 h22)
    (cut7_1_z_us r 2 7 h24)
    (cut7_3_z_us r 2 1 h20)
    (cut7_6_z_us r 2 3 h17)
    (cut1_2_7_6s r h6)
    (cut1_7_z_us r 7 2 h16)
    (cut1_3_7_us r 1 h10)
    (cut1_6_7_us r 3 h8)
    (cut3_2_z_6s r 1 h12)
    (cut3_7_z_us r 1 2 h15)
    (cut3_1_z_7s r 1 h9)
    (cut3_6_z_us r 1 3 h18)
    (cut6_2_z_us r 3 6 h23)
    (cut6_7_z_us r 3 2 h14)
    (cut6_1_z_7s r 3 h7)
    (cut6_3_z_us r 3 1 h21)

theorem seed27004 (r : Model) : Yes (asgn r) (seeds 27004) :=
  moveClause r 27004 (sparseMask 0x41008f02af02d403bd03e206f9079e07df0856096109690a490aa1312f3143317f31e131e533f933fb35f735f937373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq7208 r) rfl
  let h8 := neg h (eq7207 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 7 1 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_6_us r 2 h15)
    (cut2_1_6_7s r h7)
    (cut2_9_6_us r 1 h14)
    (cut2_6_z_9s r 6 h12)
    (cut7_2_z_us r 2 6 h19)
    (cut7_1_z_us r 2 7 h20)
    (cut7_9_z_us r 2 1 h16)
    (cut7_6_z_9s r 2 h9)
    (cut1_2_7_6s r h8)
    (cut1_7_z_us r 7 2 h18)
    (cut1_9_7_us r 1 h13)
    (cut1_6_7_9s r h6)
    (cut9_2_z_up r 1 6 h22)
    (cut9_7_z_up r 1 2 h24)
    (cut9_1_z_up r 1 7 h21)
    (cut9_6_z_up r 1 9 h23)
    (cut6_2_9_us r 6 h11)
    (cut6_7_9_us r 2 h10)
    (cut6_1_9_7s r h5)
    (cut6_9_z_us r 9 1 h17)

theorem seed27005 (r : Model) : Yes (asgn r) (seeds 27005) :=
  moveClause r 27005 (sparseMask 0x41008f02af03bd06ff07df09c709cd0a4d0aa1312f314d3189321532193407340935f735f9374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7208 r) rfl
  let h8 := neg h (eq7207 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 2 7 1 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_6_us r 2 h15)
    (cut2_1_6_7s r h7)
    (cut2_10_6_us r 1 h14)
    (cut2_6_z_10s r 6 h12)
    (cut7_2_z_us r 2 6 h19)
    (cut7_1_z_us r 2 7 h20)
    (cut7_10_z_us r 2 1 h16)
    (cut7_6_z_10s r 2 h9)
    (cut1_2_7_6s r h8)
    (cut1_7_z_us r 7 2 h18)
    (cut1_10_7_us r 1 h13)
    (cut1_6_7_10s r h6)
    (cut10_2_z_up r 1 6)
    (cut10_7_z_up r 1 2)
    (cut10_1_z_up r 1 7)
    (cut10_6_z_up r 1 10)
    (cut6_2_10_us r 6 h11)
    (cut6_7_10_us r 2 h10)
    (cut6_1_10_7s r h5)
    (cut6_10_z_us r 10 1 h17)

theorem seed27006 (r : Model) : Yes (asgn r) (seeds 27006) :=
  moveClause r 27006 (sparseMask 0x41009b02af07df090f096609cd0a4d0aa1318931e931ed31f93229372737293755) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7382 r) rfl
  let h6 := neg h (eq7360 r) rfl
  let h7 := neg h (eq7359 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 2 7 1 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_9_us r 2 h11)
    (cut2_1_9_7s r h6)
    (cut2_10_9_us r 1 h9)
    (cut2_9_z_10s r 9 h8)
    (cut7_2_z_9s r 2 h10)
    (cut7_1_z_us r 2 7 h15)
    (cut7_10_z_us r 2 1 h13)
    (cut7_9_z_10p r 2 h16)
    (cut1_2_7_9s r h7)
    (cut1_7_z_us r 7 2 h14)
    (cut1_10_7_us r 1 h12)
    (cut1_9_7_10s r h5)
    (cut10_2_z_up r 1 9)
    (cut10_7_z_up r 1 2)
    (cut10_1_z_up r 1 7)
    (cut10_9_z_up r 1 10)
    (cut9_2_10_up r 9)
    (cut9_7_10_up r 2)
    (cut9_1_10_up r 7)
    (cut9_10_z_up r 10 1)

theorem seed27007 (r : Model) : Yes (asgn r) (seeds 27007) :=
  moveClause r 27007 (sparseMask 0x8b00cd0145018f038f03bd04c50625065506af07cb0807082d09e90aa10b8130713077308b309130ef3259325b35533555) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1474 r) rfl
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
  fiveTestAlt r.q 2 7 3 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_5_us r 2 h9)
    (cut2_3_5_7s r h6)
    (cut2_0_5_us r 3 h12)
    (cut2_5_z_us r 5 0 h18)
    (cut7_2_z_us r 2 5 h21)
    (cut7_3_z_us r 2 7 h20)
    (cut7_0_z_us r 2 3 h23)
    (cut7_5_z_us r 2 0 h17)
    (cut3_2_7_5s r h5)
    (cut3_7_z_us r 7 2 h15)
    (cut3_0_7_us r 3 h10)
    (cut3_5_7_us r 0 h8)
    (cut0_2_z_5s r 3 h13)
    (cut0_7_z_us r 3 2 h16)
    (cut0_3_z_7s r 3 h11)
    (cut0_5_z_us r 3 0 h19)
    (cut5_2_z_us r 0 5 h22)
    (cut5_7_z_us r 0 2 h14)
    (cut5_3_z_7s r 0 h7)
    (cut5_0_z_us r 0 3 h24)

theorem seed27008 (r : Model) : Yes (asgn r) (seeds 27008) :=
  moveClause r 27008 (sparseMask 0x9700cd018f01ab03d104c504d907cb0807084b087d08a108ef09e90aa10c4d308b30913095309b31b131b5326137573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7384 r) rfl
  let h6 := neg h (eq7383 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6521 r) rfl
  let h11 := neg h (eq6518 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 2 7 3 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h9)
    (cut2_3_8_7s r h6)
    (cut2_0_8_us r 3 h10)
    (cut2_8_z_us r 8 0 h15)
    (cut7_2_z_8s r 2 h8)
    (cut7_3_z_us r 2 7 h21)
    (cut7_0_z_us r 2 3 h24)
    (cut7_8_z_us r 2 0 h14)
    (cut3_2_7_8s r h5)
    (cut3_7_z_us r 7 2 h18)
    (cut3_0_7_us r 3 h12)
    (cut3_8_7_us r 0 h7)
    (cut0_2_z_8s r 3 h11)
    (cut0_7_z_us r 3 2 h19)
    (cut0_3_z_7s r 3 h13)
    (cut0_8_z_us r 3 0 h16)
    (cut8_2_z_us r 0 8 h22)
    (cut8_7_z_us r 0 2 h17)
    (cut8_3_z_us r 0 7 h20)
    (cut8_0_z_us r 0 3 h23)

theorem seed27009 (r : Model) : Yes (asgn r) (seeds 27009) :=
  moveClause r 27009 (sparseMask 0x9b00cd018f01c003e204c504ea07cb080708560913092f096909e90aa10c8d308b309130a130a731e931ed3263376b376d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7394 r) rfl
  let h6 := neg h (eq7393 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6527 r) rfl
  let h11 := neg h (eq6524 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 7 3 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_9_us r 2 h9)
    (cut2_3_9_7s r h6)
    (cut2_0_9_us r 3 h10)
    (cut2_9_z_us r 9 0 h15)
    (cut7_2_z_9s r 2 h8)
    (cut7_3_z_us r 2 7 h19)
    (cut7_0_z_us r 2 3 h20)
    (cut7_9_z_us r 2 0 h14)
    (cut3_2_7_9s r h5)
    (cut3_7_z_us r 7 2 h17)
    (cut3_0_7_us r 3 h12)
    (cut3_9_7_us r 0 h7)
    (cut0_2_z_9s r 3 h11)
    (cut0_7_z_us r 3 2 h18)
    (cut0_3_z_7s r 3 h13)
    (cut0_9_z_us r 3 0 h16)
    (cut9_2_z_up r 0 9 h22)
    (cut9_7_z_up r 0 2 h24)
    (cut9_3_z_up r 0 7 h23)
    (cut9_0_z_up r 0 3 h21)

theorem seed27010 (r : Model) : Yes (asgn r) (seeds 27010) :=
  moveClause r 27010 (sparseMask 0x9700cd02af02c303d104c504d907df0807084b088f08a108ef0a410aa10ac33151315531b131b532613267326937573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7384 r) rfl
  let h6 := neg h (eq7383 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 2 7 3 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h11)
    (cut2_3_8_7s r h6)
    (cut2_1_8_us r 3 h7)
    (cut2_8_z_us r 8 1 h15)
    (cut7_2_z_8s r 2 h10)
    (cut7_3_z_us r 2 7 h21)
    (cut7_1_z_us r 2 3 h24)
    (cut7_8_z_us r 2 1 h14)
    (cut3_2_7_8s r h5)
    (cut3_7_z_us r 7 2 h18)
    (cut3_1_7_us r 3 h12)
    (cut3_8_7_us r 1 h9)
    (cut1_2_z_8s r 3 h8)
    (cut1_7_z_us r 3 2 h19)
    (cut1_3_z_7s r 3 h13)
    (cut1_8_z_us r 3 1 h16)
    (cut8_2_z_us r 1 8 h22)
    (cut8_7_z_us r 1 2 h17)
    (cut8_3_z_us r 1 7 h20)
    (cut8_1_z_us r 1 3 h23)

theorem seed27011 (r : Model) : Yes (asgn r) (seeds 27011) :=
  moveClause r 27011 (sparseMask 0x9f00cd02af04c507df08070991099d09cd0a4d0aa10ac331513155321d3221326532973299377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 2 7 3 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h11)
    (cut2_3_10_7s r h6)
    (cut2_1_10_us r 3 h7)
    (cut2_10_z_us r 10 1 h15)
    (cut7_2_z_10s r 2 h10)
    (cut7_3_z_us r 2 7 h19)
    (cut7_1_z_us r 2 3 h20)
    (cut7_10_z_us r 2 1 h14)
    (cut3_2_7_10s r h5)
    (cut3_7_z_us r 7 2 h17)
    (cut3_1_7_us r 3 h12)
    (cut3_10_7_us r 1 h9)
    (cut1_2_z_10s r 3 h8)
    (cut1_7_z_us r 3 2 h18)
    (cut1_3_z_7s r 3 h13)
    (cut1_10_z_us r 3 1 h16)
    (cut10_2_z_up r 1 10)
    (cut10_7_z_up r 1 2)
    (cut10_3_z_up r 1 7)
    (cut10_1_z_up r 1 3)

theorem seed27012 (r : Model) : Yes (asgn r) (seeds 27012) :=
  moveClause r 27012 (sparseMask 0x9700cd03d104c504d905c705db0807081b084b08a108c508ef0aa10adf0b6b3199319d31b131b532553257326137573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7384 r) rfl
  let h6 := neg h (eq7383 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6650 r) rfl
  let h13 := neg h (eq6648 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 7 3 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h11)
    (cut2_3_8_7s r h6)
    (cut2_4_8_us r 3 h13)
    (cut2_8_z_us r 8 4 h16)
    (cut7_2_z_8s r 2 h10)
    (cut7_3_z_us r 2 7 h23)
    (cut7_4_z_us r 2 3 h21)
    (cut7_8_z_us r 2 4 h14)
    (cut3_2_7_8s r h5)
    (cut3_7_z_us r 7 2 h19)
    (cut3_4_7_us r 3 h9)
    (cut3_8_7_us r 4 h7)
    (cut4_2_z_8s r 3 h12)
    (cut4_7_z_us r 3 2 h18)
    (cut4_3_z_7s r 3 h8)
    (cut4_8_z_us r 3 4 h15)
    (cut8_2_z_us r 4 8 h24)
    (cut8_7_z_us r 4 2 h17)
    (cut8_3_z_us r 4 7 h22)
    (cut8_4_z_us r 4 3 h20)

theorem seed27013 (r : Model) : Yes (asgn r) (seeds 27013) :=
  moveClause r 27013 (sparseMask 0x9b00cd03e204c504ea05c705ec0807081b0856092f094b09690aa10adf0b7131d131d531e931ed325532573263376b376d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7394 r) rfl
  let h6 := neg h (eq7393 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6678 r) rfl
  let h13 := neg h (eq6676 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 7 3 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_9_us r 2 h11)
    (cut2_3_9_7s r h6)
    (cut2_4_9_us r 3 h13)
    (cut2_9_z_us r 9 4 h16)
    (cut7_2_z_9s r 2 h10)
    (cut7_3_z_us r 2 7 h20)
    (cut7_4_z_us r 2 3 h19)
    (cut7_9_z_us r 2 4 h14)
    (cut3_2_7_9s r h5)
    (cut3_7_z_us r 7 2 h18)
    (cut3_4_7_us r 3 h9)
    (cut3_9_7_us r 4 h7)
    (cut4_2_z_9s r 3 h12)
    (cut4_7_z_us r 3 2 h17)
    (cut4_3_z_7s r 3 h8)
    (cut4_9_z_us r 3 4 h15)
    (cut9_2_z_up r 4 9 h21)
    (cut9_7_z_up r 4 2 h24)
    (cut9_3_z_up r 4 7 h22)
    (cut9_4_z_up r 4 3 h23)

theorem seed27014 (r : Model) : Yes (asgn r) (seeds 27014) :=
  moveClause r 27014 (sparseMask 0x9f00cd04c505c70807081b099d09b509cd0aa10adf0b7532053209321d3221325532573265377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6704 r) rfl
  let h13 := neg h (eq6702 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 2 7 3 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h11)
    (cut2_3_10_7s r h6)
    (cut2_4_10_us r 3 h13)
    (cut2_10_z_us r 10 4 h16)
    (cut7_2_z_10s r 2 h10)
    (cut7_3_z_us r 2 7 h20)
    (cut7_4_z_us r 2 3 h19)
    (cut7_10_z_us r 2 4 h14)
    (cut3_2_7_10s r h5)
    (cut3_7_z_us r 7 2 h18)
    (cut3_4_7_us r 3 h9)
    (cut3_10_7_us r 4 h7)
    (cut4_2_z_10s r 3 h12)
    (cut4_7_z_us r 3 2 h17)
    (cut4_3_z_7s r 3 h8)
    (cut4_10_z_us r 3 4 h15)
    (cut10_2_z_up r 4 10)
    (cut10_7_z_up r 4 2)
    (cut10_3_z_up r 4 7)
    (cut10_4_z_up r 4 3)

theorem seed27015 (r : Model) : Yes (asgn r) (seeds 27015) :=
  moveClause r 27015 (sparseMask 0x38f03bd040d04c50509059905c70655068506af07f30807082d0aa10aed0b3330d930dd315331573259325b32b1359f35a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq7164 r) rfl
  let h6 := neg h (eq7163 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6615 r) rfl
  let h11 := neg h (eq6613 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq457 r) rfl
  fiveTest r.q 2 7 3 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 4 2 h16)
    (cut2_3_z_7s r 4 h11)
    (cut2_5_z_us r 4 3 h19)
    (cut2_4_z_5s r 4 h13)
    (cut7_2_z_us r 2 4 h23)
    (cut7_3_z_us r 2 7 h22)
    (cut7_5_z_us r 2 3 h17)
    (cut7_4_z_us r 2 5 h20)
    (cut3_2_7_us r 4 h10)
    (cut3_7_z_us r 7 2 h15)
    (cut3_5_7_us r 3 h9)
    (cut3_4_7_5s r h6)
    (cut5_2_z_us r 3 4 h24)
    (cut5_7_z_us r 3 2 h14)
    (cut5_3_z_7s r 3 h8)
    (cut5_4_z_us r 3 5 h21)
    (cut4_2_5_us r 4 h12)
    (cut4_7_5_us r 2 h7)
    (cut4_3_5_7s r h5)
    (cut4_5_z_us r 5 3 h18)

theorem seed27016 (r : Model) : Yes (asgn r) (seeds 27016) :=
  moveClause r 27016 (sparseMask 0x9700cd03d104c504d906af06c10807082d084b086508d508ef0aa10aed30f931a131a531b131b53259325b35a537573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7384 r) rfl
  let h6 := neg h (eq7383 r) rfl
  let h7 := neg h (eq7166 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 7 3 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h11)
    (cut2_3_8_7s r h6)
    (cut2_5_8_us r 3 h13)
    (cut2_8_z_5s r 8 h14)
    (cut7_2_z_8s r 2 h10)
    (cut7_3_z_us r 2 7 h23)
    (cut7_5_z_us r 2 3 h21)
    (cut7_8_z_us r 2 5 h15)
    (cut3_2_7_8s r h5)
    (cut3_7_z_us r 7 2 h19)
    (cut3_5_7_us r 3 h9)
    (cut3_8_7_5s r h7)
    (cut5_2_z_8s r 3 h12)
    (cut5_7_z_us r 3 2 h18)
    (cut5_3_z_7s r 3 h8)
    (cut5_8_z_us r 3 5 h16)
    (cut8_2_z_us r 5 8 h24)
    (cut8_7_z_us r 5 2 h17)
    (cut8_3_z_us r 5 7 h22)
    (cut8_5_z_us r 5 3 h20)

theorem seed27017 (r : Model) : Yes (asgn r) (seeds 27017) :=
  moveClause r 27017 (sparseMask 0x30b03e2040d04c504ea06af06d00807082d085608fd095709690aa10aed310331d931dd31e931ed3259325b35a7376b376d) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7394 r) rfl
  let h6 := neg h (eq7393 r) rfl
  let h7 := neg h (eq7167 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 3 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_9_us r 2 h11)
    (cut2_3_9_7s r h6)
    (cut2_5_9_us r 3 h13)
    (cut2_9_z_5s r 9 h14)
    (cut7_2_z_9s r 2 h10)
    (cut7_3_z_us r 2 7 h20)
    (cut7_5_z_us r 2 3 h19)
    (cut7_9_z_us r 2 5 h15)
    (cut3_2_7_9s r h5)
    (cut3_7_z_us r 7 2 h18)
    (cut3_5_7_us r 3 h9)
    (cut3_9_7_5s r h7)
    (cut5_2_z_9s r 3 h12)
    (cut5_7_z_us r 3 2 h17)
    (cut5_3_z_7s r 3 h8)
    (cut5_9_z_us r 3 5 h16)
    (cut9_2_z_up r 5 9 h21)
    (cut9_7_z_up r 5 2 h24)
    (cut9_3_z_up r 5 7 h22)
    (cut9_5_z_up r 5 3 h23)

theorem seed27018 (r : Model) : Yes (asgn r) (seeds 27018) :=
  moveClause r 27018 (sparseMask 0x311040d04c506af0807082d097109bf09cd0aa10aed310d320d3211321d32213259325b35a9377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq7168 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 2 7 3 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h11)
    (cut2_3_10_7s r h6)
    (cut2_5_10_us r 3 h13)
    (cut2_10_z_5s r 10 h14)
    (cut7_2_z_10s r 2 h10)
    (cut7_3_z_us r 2 7 h20)
    (cut7_5_z_us r 2 3 h19)
    (cut7_10_z_us r 2 5 h15)
    (cut3_2_7_10s r h5)
    (cut3_7_z_us r 7 2 h18)
    (cut3_5_7_us r 3 h9)
    (cut3_10_7_5s r h7)
    (cut5_2_z_10s r 3 h12)
    (cut5_7_z_us r 3 2 h17)
    (cut5_3_z_7s r 3 h8)
    (cut5_10_z_us r 3 5 h16)
    (cut10_2_z_up r 5 10)
    (cut10_7_z_up r 5 2)
    (cut10_3_z_up r 5 7)
    (cut10_5_z_up r 5 3)

theorem seed27019 (r : Model) : Yes (asgn r) (seeds 27019) :=
  moveClause r 27019 (sparseMask 0x9f00cd04c506af0807082d097109bf09cd0aa10aed310d320d3211321d32213259325b35a9377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq7168 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 2 7 3 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h11)
    (cut2_3_10_7s r h6)
    (cut2_5_10_us r 3 h13)
    (cut2_10_z_5s r 10 h14)
    (cut7_2_z_10s r 2 h10)
    (cut7_3_z_us r 2 7 h20)
    (cut7_5_z_us r 2 3 h19)
    (cut7_10_z_us r 2 5 h15)
    (cut3_2_7_10s r h5)
    (cut3_7_z_us r 7 2 h18)
    (cut3_5_7_us r 3 h9)
    (cut3_10_7_5s r h7)
    (cut5_2_z_10s r 3 h12)
    (cut5_7_z_us r 3 2 h17)
    (cut5_3_z_7s r 3 h8)
    (cut5_10_z_us r 3 5 h16)
    (cut10_2_z_up r 5 10)
    (cut10_7_z_up r 5 2)
    (cut10_3_z_up r 5 7)
    (cut10_5_z_up r 5 3)

theorem seed27020 (r : Model) : Yes (asgn r) (seeds 27020) :=
  moveClause r 27020 (sparseMask 0x30503d1040d04c504d9078107910807083d084b086908e308ef0aa10af9313931a931ad31b131b5325d325f369f37573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7384 r) rfl
  let h6 := neg h (eq7383 r) rfl
  let h7 := neg h (eq7291 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTest r.q 2 7 3 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h11)
    (cut2_3_8_7s r h6)
    (cut2_6_8_us r 3 h13)
    (cut2_8_z_6s r 8 h14)
    (cut7_2_z_8s r 2 h10)
    (cut7_3_z_us r 2 7 h23)
    (cut7_6_z_us r 2 3 h21)
    (cut7_8_z_us r 2 6 h15)
    (cut3_2_7_8s r h5)
    (cut3_7_z_us r 7 2 h19)
    (cut3_6_7_us r 3 h9)
    (cut3_8_7_6s r h7)
    (cut6_2_z_8s r 3 h12)
    (cut6_7_z_us r 3 2 h18)
    (cut6_3_z_7s r 3 h8)
    (cut6_8_z_us r 3 6 h16)
    (cut8_2_z_us r 6 8 h24)
    (cut8_7_z_us r 6 2 h17)
    (cut8_3_z_us r 6 7 h22)
    (cut8_6_z_us r 6 3 h20)

theorem seed27021 (r : Model) : Yes (asgn r) (seeds 27021) :=
  moveClause r 27021 (sparseMask 0x9700cd03d104c504d9078107910807083d084b086908e308ef0aa10af9313931a931ad31b131b5325d325f369f37573759) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7384 r) rfl
  let h6 := neg h (eq7383 r) rfl
  let h7 := neg h (eq7291 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 7 3 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h11)
    (cut2_3_8_7s r h6)
    (cut2_6_8_us r 3 h13)
    (cut2_8_z_6s r 8 h14)
    (cut7_2_z_8s r 2 h10)
    (cut7_3_z_us r 2 7 h23)
    (cut7_6_z_us r 2 3 h21)
    (cut7_8_z_us r 2 6 h15)
    (cut3_2_7_8s r h5)
    (cut3_7_z_us r 7 2 h19)
    (cut3_6_7_us r 3 h9)
    (cut3_8_7_6s r h7)
    (cut6_2_z_8s r 3 h12)
    (cut6_7_z_us r 3 2 h18)
    (cut6_3_z_7s r 3 h8)
    (cut6_8_z_us r 3 6 h16)
    (cut8_2_z_us r 6 8 h24)
    (cut8_7_z_us r 6 2 h17)
    (cut8_3_z_us r 6 7 h22)
    (cut8_6_z_us r 6 3 h20)

theorem seed27022 (r : Model) : Yes (asgn r) (seeds 27022) :=
  moveClause r 27022 (sparseMask 0x30b03e2040d04c504ea0781079e0807083d08560901096109690aa10af9314331e131e531e931ed325d325f36a1376b376d) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7394 r) rfl
  let h6 := neg h (eq7393 r) rfl
  let h7 := neg h (eq7292 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 3 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_9_us r 2 h11)
    (cut2_3_9_7s r h6)
    (cut2_6_9_us r 3 h13)
    (cut2_9_z_6s r 9 h14)
    (cut7_2_z_9s r 2 h10)
    (cut7_3_z_us r 2 7 h20)
    (cut7_6_z_us r 2 3 h19)
    (cut7_9_z_us r 2 6 h15)
    (cut3_2_7_9s r h5)
    (cut3_7_z_us r 7 2 h18)
    (cut3_6_7_us r 3 h9)
    (cut3_9_7_6s r h7)
    (cut6_2_z_9s r 3 h12)
    (cut6_7_z_us r 3 2 h17)
    (cut6_3_z_7s r 3 h8)
    (cut6_9_z_us r 3 6 h16)
    (cut9_2_z_up r 6 9 h21)
    (cut9_7_z_up r 6 2 h24)
    (cut9_3_z_up r 6 7 h22)
    (cut9_6_z_up r 6 3 h23)

theorem seed27023 (r : Model) : Yes (asgn r) (seeds 27023) :=
  moveClause r 27023 (sparseMask 0x9b00cd03e204c504ea0781079e0807083d08560901096109690aa10af9314331e131e531e931ed325d325f36a1376b376d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7394 r) rfl
  let h6 := neg h (eq7393 r) rfl
  let h7 := neg h (eq7292 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 2 7 3 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_9_us r 2 h11)
    (cut2_3_9_7s r h6)
    (cut2_6_9_us r 3 h13)
    (cut2_9_z_6s r 9 h14)
    (cut7_2_z_9s r 2 h10)
    (cut7_3_z_us r 2 7 h20)
    (cut7_6_z_us r 2 3 h19)
    (cut7_9_z_us r 2 6 h15)
    (cut3_2_7_9s r h5)
    (cut3_7_z_us r 7 2 h18)
    (cut3_6_7_us r 3 h9)
    (cut3_9_7_6s r h7)
    (cut6_2_z_9s r 3 h12)
    (cut6_7_z_us r 3 2 h17)
    (cut6_3_z_7s r 3 h8)
    (cut6_9_z_us r 3 6 h16)
    (cut9_2_z_up r 6 9 h21)
    (cut9_7_z_up r 6 2 h24)
    (cut9_3_z_up r 6 7 h22)
    (cut9_6_z_up r 6 3 h23)

theorem seed27024 (r : Model) : Yes (asgn r) (seeds 27024) :=
  moveClause r 27024 (sparseMask 0x311040d04c507810807083d097509c709cd0aa10af9314d32153219321d3221325d325f36a3377f3781) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7404 r) rfl
  let h6 := neg h (eq7403 r) rfl
  let h7 := neg h (eq7293 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 2 7 3 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h11)
    (cut2_3_10_7s r h6)
    (cut2_6_10_us r 3 h13)
    (cut2_10_z_6s r 10 h14)
    (cut7_2_z_10s r 2 h10)
    (cut7_3_z_us r 2 7 h20)
    (cut7_6_z_us r 2 3 h19)
    (cut7_10_z_us r 2 6 h15)
    (cut3_2_7_10s r h5)
    (cut3_7_z_us r 7 2 h18)
    (cut3_6_7_us r 3 h9)
    (cut3_10_7_6s r h7)
    (cut6_2_z_10s r 3 h12)
    (cut6_7_z_us r 3 2 h17)
    (cut6_3_z_7s r 3 h8)
    (cut6_10_z_us r 3 6 h16)
    (cut10_2_z_up r 6 10)
    (cut10_7_z_up r 6 2)
    (cut10_3_z_up r 6 7)
    (cut10_6_z_up r 6 3)

theorem seed27025 (r : Model) : Yes (asgn r) (seeds 27025) :=
  moveClause r 27025 (sparseMask 0x3bd03d1040d04c504d9051b05db07f30807084b08a108c508ef0aa10b0b0b33315331573199319d326132db32dd37933795) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq655 r) rfl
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
  fiveTest r.q 2 7 3 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 4 2 h19)
    (cut2_3_z_7s r 4 h13)
    (cut2_8_z_us r 4 3 h16)
    (cut2_4_z_8s r 4 h11)
    (cut7_2_z_us r 2 4 h24)
    (cut7_3_z_us r 2 7 h22)
    (cut7_8_z_us r 2 3 h14)
    (cut7_4_z_8s r 2 h7)
    (cut3_2_7_us r 4 h12)
    (cut3_7_z_us r 7 2 h18)
    (cut3_8_7_us r 3 h9)
    (cut3_4_7_8s r h6)
    (cut8_2_z_us r 3 4 h23)
    (cut8_7_z_us r 3 2 h17)
    (cut8_3_z_us r 3 7 h21)
    (cut8_4_z_us r 3 8 h20)
    (cut4_2_8_us r 4 h10)
    (cut4_7_8_us r 2 h8)
    (cut4_3_8_7s r h5)
    (cut4_8_z_us r 8 3 h15)

theorem seed27026 (r : Model) : Yes (asgn r) (seeds 27026) :=
  moveClause r 27026 (sparseMask 0x3bd03e2040d04c504ea052105ec07f308070856092f094b09690aa10b110b333153315731d131d5326332eb32ed37a337a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7422 r) rfl
  let h6 := neg h (eq7421 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 3 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 4 2 h18)
    (cut2_3_z_7s r 4 h13)
    (cut2_9_z_us r 4 3 h16)
    (cut2_4_z_9s r 4 h11)
    (cut7_2_z_us r 2 4 h20)
    (cut7_3_z_us r 2 7 h19)
    (cut7_9_z_us r 2 3 h14)
    (cut7_4_z_9s r 2 h7)
    (cut3_2_7_us r 4 h12)
    (cut3_7_z_us r 7 2 h17)
    (cut3_9_7_us r 3 h9)
    (cut3_4_7_9s r h6)
    (cut9_2_z_up r 3 4 h21)
    (cut9_7_z_up r 3 2 h24)
    (cut9_3_z_up r 3 7 h22)
    (cut9_4_z_up r 3 9 h23)
    (cut4_2_9_us r 4 h10)
    (cut4_7_9_us r 2 h8)
    (cut4_3_9_7s r h5)
    (cut4_9_z_us r 9 3 h15)

theorem seed27027 (r : Model) : Yes (asgn r) (seeds 27027) :=
  moveClause r 27027 (sparseMask 0x9700cd03d003e204c504d804ea0807084a0856087308ee08f60969096e0aa10b1131b131b531bd31f132633757375937af) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq7384 r) rfl
  let h7 := neg h (eq7383 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 2 7 3 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_8_us r 2 h12)
    (cut2_3_8_7s r h7)
    (cut2_9_8_us r 3 h10)
    (cut2_8_z_9s r 8 h9)
    (cut7_2_z_8s r 2 h11)
    (cut7_3_z_us r 2 7 h15)
    (cut7_9_z_us r 2 3 h13)
    (cut7_8_z_9p r 2 h22)
    (cut3_2_7_8s r h6)
    (cut3_7_z_us r 7 2 h14)
    (cut3_9_7_us r 3 h8)
    (cut3_8_7_9s r h5)
    (cut9_2_z_up r 3 8 h17)
    (cut9_7_z_up r 3 2 h21)
    (cut9_3_z_up r 3 7 h19)
    (cut9_8_z_up r 3 9 h23)
    (cut8_2_9_up r 8 h16)
    (cut8_7_9_up r 2 h20)
    (cut8_3_9_up r 7 h18)
    (cut8_9_z_up r 9 3 h24)

theorem seed27028 (r : Model) : Yes (asgn r) (seeds 27028) :=
  moveClause r 27028 (sparseMask 0x3bd040d04c5052707f30807099d09b509cd0aa10b150b333153315732053209326532fb32fd37b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq661 r) rfl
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
  fiveTest r.q 2 7 3 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 4 2 h18)
    (cut2_3_z_7s r 4 h13)
    (cut2_10_z_us r 4 3 h16)
    (cut2_4_z_10s r 4 h11)
    (cut7_2_z_us r 2 4 h20)
    (cut7_3_z_us r 2 7 h19)
    (cut7_10_z_us r 2 3 h14)
    (cut7_4_z_10s r 2 h7)
    (cut3_2_7_us r 4 h12)
    (cut3_7_z_us r 7 2 h17)
    (cut3_10_7_us r 3 h9)
    (cut3_4_7_10s r h6)
    (cut10_2_z_up r 3 4)
    (cut10_7_z_up r 3 2)
    (cut10_3_z_up r 3 7)
    (cut10_4_z_up r 3 10)
    (cut4_2_10_us r 4 h10)
    (cut4_7_10_us r 2 h8)
    (cut4_3_10_7s r h5)
    (cut4_10_z_us r 10 3 h15)

theorem seed27029 (r : Model) : Yes (asgn r) (seeds 27029) :=
  moveClause r 27029 (sparseMask 0x9700cd03ce04c504d608070848087908ec09cd09d00aa10b1531b131b531c5322532653757375937bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7384 r) rfl
  let h7 := neg h (eq7383 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq488 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 2 7 3 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_8_us r 2 h12)
    (cut2_3_8_7s r h7)
    (cut2_10_8_us r 3 h10)
    (cut2_8_z_10s r 8 h9)
    (cut7_2_z_8s r 2 h11)
    (cut7_3_z_us r 2 7 h15)
    (cut7_10_z_us r 2 3 h13)
    (cut7_8_z_10p r 2 h19)
    (cut3_2_7_8s r h6)
    (cut3_7_z_us r 7 2 h14)
    (cut3_10_7_us r 3 h8)
    (cut3_8_7_10s r h5)
    (cut10_2_z_up r 3 8)
    (cut10_7_z_up r 3 2)
    (cut10_3_z_up r 3 7)
    (cut10_8_z_up r 3 10)
    (cut8_2_10_up r 8 h16)
    (cut8_7_10_up r 2 h18)
    (cut8_3_10_up r 7 h17)
    (cut8_10_z_up r 10 3 h20)

theorem seed27030 (r : Model) : Yes (asgn r) (seeds 27030) :=
  moveClause r 27030 (sparseMask 0x9b00cd04c50807090f096609cd0aa10b1531e931ed31f932293265376b376d37c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7394 r) rfl
  let h7 := neg h (eq7393 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6688 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 2 7 3 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_9_us r 2 h12)
    (cut2_3_9_7s r h7)
    (cut2_10_9_us r 3 h10)
    (cut2_9_z_10s r 9 h9)
    (cut7_2_z_9s r 2 h11)
    (cut7_3_z_us r 2 7 h15)
    (cut7_10_z_us r 2 3 h13)
    (cut7_9_z_10p r 2 h16)
    (cut3_2_7_9s r h6)
    (cut3_7_z_us r 7 2 h14)
    (cut3_10_7_us r 3 h8)
    (cut3_9_7_10s r h5)
    (cut10_2_z_up r 3 9)
    (cut10_7_z_up r 3 2)
    (cut10_3_z_up r 3 7)
    (cut10_9_z_up r 3 10)
    (cut9_2_10_up r 9)
    (cut9_7_10_up r 2)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)

theorem seed27031 (r : Model) : Yes (asgn r) (seeds 27031) :=
  moveClause r 27031 (sparseMask 0x8b01070145018f038f03bd05c70625065506af07cb081b082d09fd0aa10b813071307730bf30c130ef32c532c735573559) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7128 r) rfl
  let h6 := neg h (eq7127 r) rfl
  let h7 := neg h (eq6799 r) rfl
  let h8 := neg h (eq6798 r) rfl
  let h9 := neg h (eq6563 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6503 r) rfl
  let h13 := neg h (eq6500 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq999 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAlt r.q 2 7 4 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_5_us r 2 h9)
    (cut2_4_5_7s r h6)
    (cut2_0_5_us r 4 h12)
    (cut2_5_z_us r 5 0 h18)
    (cut7_2_z_us r 2 5 h21)
    (cut7_4_z_us r 2 7 h20)
    (cut7_0_z_us r 2 4 h23)
    (cut7_5_z_us r 2 0 h17)
    (cut4_2_7_5s r h5)
    (cut4_7_z_us r 7 2 h15)
    (cut4_0_7_us r 4 h10)
    (cut4_5_7_us r 0 h8)
    (cut0_2_z_5s r 4 h13)
    (cut0_7_z_us r 4 2 h16)
    (cut0_4_z_7s r 4 h11)
    (cut0_5_z_us r 4 0 h19)
    (cut5_2_z_us r 0 5 h22)
    (cut5_7_z_us r 0 2 h14)
    (cut5_4_z_7s r 0 h7)
    (cut5_0_z_us r 0 4 h24)

theorem seed27032 (r : Model) : Yes (asgn r) (seeds 27032) :=
  moveClause r 27032 (sparseMask 0x970107018f01ab03d105c705db07cb081b084b087d08a108ef09fd0aa10c4d3095309b30bf30c131b131b532cd375b375d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7386 r) rfl
  let h6 := neg h (eq7385 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 2 7 4 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h9)
    (cut2_4_8_7s r h6)
    (cut2_0_8_us r 4 h12)
    (cut2_8_z_us r 8 0 h15)
    (cut7_2_z_8s r 2 h8)
    (cut7_4_z_us r 2 7 h21)
    (cut7_0_z_us r 2 4 h24)
    (cut7_8_z_us r 2 0 h14)
    (cut4_2_7_8s r h5)
    (cut4_7_z_us r 7 2 h18)
    (cut4_0_7_us r 4 h10)
    (cut4_8_7_us r 0 h7)
    (cut0_2_z_8s r 4 h13)
    (cut0_7_z_us r 4 2 h19)
    (cut0_4_z_7s r 4 h11)
    (cut0_8_z_us r 4 0 h16)
    (cut8_2_z_us r 0 8 h22)
    (cut8_7_z_us r 0 2 h17)
    (cut8_4_z_us r 0 7 h20)
    (cut8_0_z_us r 0 4 h23)

theorem seed27033 (r : Model) : Yes (asgn r) (seeds 27033) :=
  moveClause r 27033 (sparseMask 0x97010703d105c705db07810791081b083d084b086908e308ef0aa10b59313931a931ad31b131b532c932cb36d3375b375d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7386 r) rfl
  let h6 := neg h (eq7385 r) rfl
  let h7 := neg h (eq7317 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 2 7 4 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_8_us r 2 h11)
    (cut2_4_8_7s r h6)
    (cut2_6_8_us r 4 h13)
    (cut2_8_z_6s r 8 h14)
    (cut7_2_z_8s r 2 h10)
    (cut7_4_z_us r 2 7 h23)
    (cut7_6_z_us r 2 4 h21)
    (cut7_8_z_us r 2 6 h15)
    (cut4_2_7_8s r h5)
    (cut4_7_z_us r 7 2 h19)
    (cut4_6_7_us r 4 h9)
    (cut4_8_7_6s r h7)
    (cut6_2_z_8s r 4 h12)
    (cut6_7_z_us r 4 2 h18)
    (cut6_4_z_7s r 4 h8)
    (cut6_8_z_us r 4 6 h16)
    (cut8_2_z_us r 6 8 h24)
    (cut8_7_z_us r 6 2 h17)
    (cut8_4_z_us r 6 7 h22)
    (cut8_6_z_us r 6 4 h20)

theorem seed27034 (r : Model) : Yes (asgn r) (seeds 27034) :=
  moveClause r 27034 (sparseMask 0x3bd03d1041304d9051505c705db07f3081b084b08a108b308ef0aa10ad10b6b315b315f319131953277327932cd37933795) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7414 r) rfl
  let h6 := neg h (eq7413 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6646 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 7 4 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 3 2 h19)
    (cut2_4_z_7s r 3 h13)
    (cut2_8_z_us r 3 4 h16)
    (cut2_3_z_8s r 3 h11)
    (cut7_2_z_us r 2 3 h24)
    (cut7_4_z_us r 2 7 h21)
    (cut7_8_z_us r 2 4 h14)
    (cut7_3_z_8s r 2 h8)
    (cut4_2_7_us r 3 h12)
    (cut4_7_z_us r 7 2 h18)
    (cut4_8_7_us r 4 h7)
    (cut4_3_7_8s r h5)
    (cut8_2_z_us r 4 3 h23)
    (cut8_7_z_us r 4 2 h17)
    (cut8_4_z_us r 4 7 h20)
    (cut8_3_z_us r 4 8 h22)
    (cut3_2_8_us r 3 h10)
    (cut3_7_8_us r 2 h9)
    (cut3_4_8_7s r h6)
    (cut3_8_z_us r 8 4 h15)

theorem seed27035 (r : Model) : Yes (asgn r) (seeds 27035) :=
  moveClause r 27035 (sparseMask 0x31103ce051505c705db081b084b08ef097d09cc09d00aa10b6b31c5321d3221322532cd3783378537cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7442 r) rfl
  let h6 := neg h (eq7406 r) rfl
  let h7 := neg h (eq7405 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6718 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 7 4 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h11)
    (cut2_4_10_7s r h7)
    (cut2_8_10_us r 4 h9)
    (cut2_10_z_8s r 10 h12)
    (cut7_2_z_10s r 2 h10)
    (cut7_4_z_us r 2 7 h17)
    (cut7_8_z_us r 2 4 h13)
    (cut7_10_z_8p r 2 h19)
    (cut4_2_7_10s r h6)
    (cut4_7_z_us r 7 2 h15)
    (cut4_8_7_us r 4 h8)
    (cut4_10_7_8s r h5)
    (cut8_2_z_10p r 4 h18)
    (cut8_7_z_us r 4 2 h14)
    (cut8_4_z_us r 4 7 h16)
    (cut8_10_z_up r 4 8 h20)
    (cut10_2_z_up r 8 10)
    (cut10_7_z_up r 8 2)
    (cut10_4_z_up r 8 7)
    (cut10_8_z_up r 8 4)

theorem seed27036 (r : Model) : Yes (asgn r) (seeds 27036) :=
  moveClause r 27036 (sparseMask 0x3bd03e2041904ea051505c705ec07f3081b0856092f093d09690aa10ad10b71315b315f31c931cd328f329132cf37a337a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1386 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7422 r) rfl
  let h6 := neg h (eq7421 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6674 r) rfl
  let h11 := neg h (eq6672 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 4 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_z_us r 3 2 h18)
    (cut2_4_z_7s r 3 h13)
    (cut2_9_z_us r 3 4 h16)
    (cut2_3_z_9s r 3 h11)
    (cut7_2_z_us r 2 3 h20)
    (cut7_4_z_us r 2 7 h19)
    (cut7_9_z_us r 2 4 h14)
    (cut7_3_z_9s r 2 h8)
    (cut4_2_7_us r 3 h12)
    (cut4_7_z_us r 7 2 h17)
    (cut4_9_7_us r 4 h7)
    (cut4_3_7_9s r h5)
    (cut9_2_z_up r 4 3 h21)
    (cut9_7_z_up r 4 2 h24)
    (cut9_4_z_up r 4 7 h23)
    (cut9_3_z_up r 4 9 h22)
    (cut3_2_9_us r 3 h10)
    (cut3_7_9_us r 2 h9)
    (cut3_4_9_7s r h6)
    (cut3_9_z_us r 9 4 h15)

theorem seed27037 (r : Model) : Yes (asgn r) (seeds 27037) :=
  moveClause r 27037 (sparseMask 0x2f903bd03e2051505c705ec06f9079e081b0856096109690aa10b71312f314331e131e532cf33f933fb3653365537d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq7254 r) rfl
  let h8 := neg h (eq7253 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 7 4 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_6_us r 2 h15)
    (cut2_4_6_7s r h8)
    (cut2_9_6_us r 4 h14)
    (cut2_6_z_9s r 6 h13)
    (cut7_2_z_us r 2 6 h20)
    (cut7_4_z_us r 2 7 h19)
    (cut7_9_z_us r 2 4 h16)
    (cut7_6_z_9s r 2 h9)
    (cut4_2_7_6s r h7)
    (cut4_7_z_us r 7 2 h18)
    (cut4_9_7_us r 4 h11)
    (cut4_6_7_9s r h6)
    (cut9_2_z_up r 4 6 h21)
    (cut9_7_z_up r 4 2 h24)
    (cut9_4_z_up r 4 7 h22)
    (cut9_6_z_up r 4 9 h23)
    (cut6_2_9_us r 6 h12)
    (cut6_7_9_us r 2 h10)
    (cut6_4_9_7s r h5)
    (cut6_9_z_us r 9 4 h17)

theorem seed27038 (r : Model) : Yes (asgn r) (seeds 27038) :=
  moveClause r 27038 (sparseMask 0x30503d003e2051505c705da05ec081b084a0856087308ee08f60969096e0aa10b7131b131b531bd31f132cf375b375d37d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7447 r) rfl
  let h6 := neg h (eq7386 r) rfl
  let h7 := neg h (eq7385 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 7 4 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_7_8_us r 2 h12)
    (cut2_4_8_7s r h7)
    (cut2_9_8_us r 4 h10)
    (cut2_8_z_9s r 8 h9)
    (cut7_2_z_8s r 2 h11)
    (cut7_4_z_us r 2 7 h15)
    (cut7_9_z_us r 2 4 h13)
    (cut7_8_z_9p r 2 h22)
    (cut4_2_7_8s r h6)
    (cut4_7_z_us r 7 2 h14)
    (cut4_9_7_us r 4 h8)
    (cut4_8_7_9s r h5)
    (cut9_2_z_up r 4 8 h17)
    (cut9_7_z_up r 4 2 h21)
    (cut9_4_z_up r 4 7 h19)
    (cut9_8_z_up r 4 9 h23)
    (cut8_2_9_up r 8 h16)
    (cut8_7_9_up r 2 h20)
    (cut8_4_9_up r 7 h18)
    (cut8_9_z_up r 9 4 h24)

theorem seed27039 (r : Model) : Yes (asgn r) (seeds 27039) :=
  moveClause r 27039 (sparseMask 0x311051505c705ec081b08560969098109ca0aa10b7131f9321d3221322932cf3783378537d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7448 r) rfl
  let h6 := neg h (eq7406 r) rfl
  let h7 := neg h (eq7405 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 2 7 4 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_7_10_us r 2 h11)
    (cut2_4_10_7s r h7)
    (cut2_9_10_us r 4 h9)
    (cut2_10_z_9s r 10 h12)
    (cut7_2_z_10s r 2 h10)
    (cut7_4_z_us r 2 7 h15)
    (cut7_9_z_us r 2 4 h13)
    (cut7_10_z_9p r 2 h18)
    (cut4_2_7_10s r h6)
    (cut4_7_z_us r 7 2 h14)
    (cut4_9_7_us r 4 h8)
    (cut4_10_7_9s r h5)
    (cut9_2_z_10p r 4)
    (cut9_7_z_up r 4 2 h17)
    (cut9_4_z_up r 4 7 h16)
    (cut9_10_z_up r 4 9)
    (cut10_2_z_up r 9 10)
    (cut10_7_z_up r 9 2)
    (cut10_4_z_up r 9 7)
    (cut10_9_z_up r 9 4)

end ElevenFiveSAT
