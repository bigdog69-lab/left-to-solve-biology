import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed26560 (r : Model) : Yes (asgn r) (seeds 26560) :=
  moveClause r 26560 (sparseMask 0x2af051505c706ff07b5099109c709cd0a4d0b25312d3159315d3213321732bd32d13407340937df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6804 r) rfl
  let h10 := neg h (eq6794 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6618 r) rfl
  let h14 := neg h (eq6616 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 10 6 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h18)
    (cut1_6_z_10s r 4 h12)
    (cut1_7_z_6s r 4 h15)
    (cut1_4_z_7s r 4 h14)
    (cut10_1_z_up r 1 4)
    (cut10_6_z_up r 1 10)
    (cut10_7_z_up r 1 6)
    (cut10_4_z_up r 1 7)
    (cut6_1_10_us r 4 h11)
    (cut6_10_z_us r 10 1 h17)
    (cut6_7_10_us r 6 h8)
    (cut6_4_10_7s r h5)
    (cut7_1_z_us r 6 4 h20)
    (cut7_10_z_us r 6 1 h16)
    (cut7_6_z_10s r 6 h7)
    (cut7_4_z_us r 6 7 h19)
    (cut4_1_7_us r 4 h13)
    (cut4_10_7_us r 1 h9)
    (cut4_6_7_10s r h6)
    (cut4_7_z_6s r 7 h10)

theorem seed26561 (r : Model) : Yes (asgn r) (seeds 26561) :=
  moveClause r 26561 (sparseMask 0x1df02af060f06af06ff07b509c709cd0a4d310b3161316532173341335f3407340934eb353b37f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7113 r) rfl
  let h8 := neg h (eq7073 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6875 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6711 r) rfl
  let h14 := neg h (eq6622 r) rfl
  let h15 := neg h (eq6620 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 10 6 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_5_us r 1 h16)
    (cut1_6_5_10s r h7)
    (cut1_7_5_6s r h8)
    (cut1_5_z_7s r 5 h15)
    (cut10_1_z_up r 1 5)
    (cut10_6_z_up r 1 10)
    (cut10_7_z_up r 1 6)
    (cut10_5_z_up r 1 7)
    (cut6_1_10_us r 5 h13)
    (cut6_10_z_us r 10 1 h18)
    (cut6_7_10_us r 6 h10)
    (cut6_5_10_7s r h5)
    (cut7_1_z_us r 6 5 h20)
    (cut7_10_z_us r 6 1 h17)
    (cut7_6_z_10s r 6 h9)
    (cut7_5_z_us r 6 7 h19)
    (cut5_1_7_us r 5 h14)
    (cut5_10_7_us r 1 h11)
    (cut5_6_7_10s r h6)
    (cut5_7_z_6s r 7 h12)

theorem seed26562 (r : Model) : Yes (asgn r) (seeds 26562) :=
  moveClause r 26562 (sparseMask 0x1f102c306ff078e07b5084b086d08e008ef09c709cd09d00a4d317531b331c334073409361d38273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7226 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 6 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h10)
    (cut1_6_8_10s r h6)
    (cut1_7_8_6s r h7)
    (cut1_8_z_7s r 8 h12)
    (cut10_1_z_up r 1 8)
    (cut10_6_z_up r 1 10)
    (cut10_7_z_up r 1 6)
    (cut10_8_z_up r 1 7)
    (cut6_1_10_8s r h5)
    (cut6_10_z_us r 10 1 h14)
    (cut6_7_10_us r 6 h9)
    (cut6_8_10_7p r h19)
    (cut7_1_z_8s r 6 h11)
    (cut7_10_z_us r 6 1 h13)
    (cut7_6_z_10s r 6 h8)
    (cut7_8_z_us r 6 7 h15)
    (cut8_1_z_us r 7 8 h17)
    (cut8_10_z_up r 7 1 h20)
    (cut8_6_z_10p r 7 h18)
    (cut8_7_z_us r 7 6 h16)

theorem seed26563 (r : Model) : Yes (asgn r) (seeds 26563) :=
  moveClause r 26563 (sparseMask 0x2c3041304d906ff078e0869099109c709d00a4d0ac33137318f319332133217324b327d340d386f3871) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7524 r) rfl
  let h6 := neg h (eq7523 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 6 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h16)
    (cut1_6_z_10s r 3 h11)
    (cut1_8_z_6s r 3 h14)
    (cut1_3_z_8s r 3 h13)
    (cut10_1_z_up r 1 3)
    (cut10_6_z_up r 1 10)
    (cut10_8_z_up r 1 6)
    (cut10_3_z_up r 1 8)
    (cut6_1_10_us r 3 h10)
    (cut6_10_z_us r 10 1 h15)
    (cut6_8_10_us r 6 h7)
    (cut6_3_10_8s r h5)
    (cut8_1_z_us r 6 3 h18)
    (cut8_10_z_up r 6 1 h20)
    (cut8_6_z_10p r 6 h19)
    (cut8_3_z_us r 6 8 h17)
    (cut3_1_8_us r 3 h12)
    (cut3_10_8_us r 1 h8)
    (cut3_6_8_10s r h6)
    (cut3_8_z_6s r 8 h9)

theorem seed26564 (r : Model) : Yes (asgn r) (seeds 26564) :=
  moveClause r 26564 (sparseMask 0x1eb02c306ff077e078e07bb083a084b086908ef09c709cc09d00a4d318931af31b3340d3607374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7215 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq355 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_7_us r 1 h11)
    (cut1_6_7_10s r h6)
    (cut1_8_7_6s r h7)
    (cut1_7_z_8s r 7 h10)
    (cut10_1_z_up r 1 7)
    (cut10_6_z_up r 1 10)
    (cut10_8_z_up r 1 6)
    (cut10_7_z_up r 1 8)
    (cut6_1_10_7s r h5)
    (cut6_10_z_us r 10 1 h12)
    (cut6_8_10_us r 6 h8)
    (cut6_7_10_8p r h18)
    (cut8_1_z_us r 6 7 h15)
    (cut8_10_z_up r 6 1 h20)
    (cut8_6_z_10p r 6 h17)
    (cut8_7_z_us r 6 8 h14)
    (cut7_1_8_us r 7 h9)
    (cut7_10_8_up r 1 h19)
    (cut7_6_8_10p r h16)
    (cut7_8_z_us r 8 6 h13)

theorem seed26565 (r : Model) : Yes (asgn r) (seeds 26565) :=
  moveClause r 26565 (sparseMask 0x2d4041904ea06ff0901099109c70a4d0ac3314131c731cb32133217324d3295341138d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 10 6 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h16)
    (cut1_6_z_10s r 3 h11)
    (cut1_9_z_6s r 3 h14)
    (cut1_3_z_9s r 3 h13)
    (cut10_1_z_up r 1 3)
    (cut10_6_z_up r 1 10)
    (cut10_9_z_up r 1 6)
    (cut10_3_z_up r 1 9)
    (cut6_1_10_us r 3 h10)
    (cut6_10_z_us r 10 1 h15)
    (cut6_9_10_us r 6 h7)
    (cut6_3_10_9s r h5)
    (cut9_1_z_up r 6 3 h17)
    (cut9_10_z_up r 6 1)
    (cut9_6_z_10p r 6)
    (cut9_3_z_up r 6 9 h18)
    (cut3_1_9_us r 3 h12)
    (cut3_10_9_us r 1 h8)
    (cut3_6_9_10s r h6)
    (cut3_9_z_6s r 9 h9)

theorem seed26566 (r : Model) : Yes (asgn r) (seeds 26566) :=
  moveClause r 26566 (sparseMask 0x2d4052105ec06ff0901099109c70a4d0b25314131cf31d33213321732c132f1341138df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6796 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6677 r) rfl
  let h13 := neg h (eq6675 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 10 6 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h16)
    (cut1_6_z_10s r 4 h11)
    (cut1_9_z_6s r 4 h14)
    (cut1_4_z_9s r 4 h13)
    (cut10_1_z_up r 1 4)
    (cut10_6_z_up r 1 10)
    (cut10_9_z_up r 1 6)
    (cut10_4_z_up r 1 9)
    (cut6_1_10_us r 4 h10)
    (cut6_10_z_us r 10 1 h15)
    (cut6_9_10_us r 6 h7)
    (cut6_4_10_9s r h5)
    (cut9_1_z_up r 6 4 h17)
    (cut9_10_z_up r 6 1)
    (cut9_6_z_10p r 6)
    (cut9_4_z_up r 6 9 h18)
    (cut4_1_9_us r 4 h12)
    (cut4_10_9_us r 1 h8)
    (cut4_6_9_10s r h6)
    (cut4_9_z_6s r 9 h9)

theorem seed26567 (r : Model) : Yes (asgn r) (seeds 26567) :=
  moveClause r 26567 (sparseMask 0x1df02d4061b06d006ff090109c70a4d310b31d731db321733493387341134ef353b38e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7113 r) rfl
  let h8 := neg h (eq7075 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6681 r) rfl
  let h14 := neg h (eq6679 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 10 6 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_5_us r 1 h15)
    (cut1_6_5_10s r h7)
    (cut1_9_5_6s r h8)
    (cut1_5_z_9s r 5 h14)
    (cut10_1_z_up r 1 5)
    (cut10_6_z_up r 1 10)
    (cut10_9_z_up r 1 6)
    (cut10_5_z_up r 1 9)
    (cut6_1_10_us r 5 h12)
    (cut6_10_z_us r 10 1 h16)
    (cut6_9_10_us r 6 h9)
    (cut6_5_10_9s r h5)
    (cut9_1_z_up r 6 5 h17)
    (cut9_10_z_up r 6 1)
    (cut9_6_z_10p r 6)
    (cut9_5_z_up r 6 9 h18)
    (cut5_1_9_us r 5 h13)
    (cut5_10_9_us r 1 h10)
    (cut5_6_9_10s r h6)
    (cut5_9_z_6s r 9 h11)

theorem seed26568 (r : Model) : Yes (asgn r) (seeds 26568) :=
  moveClause r 26568 (sparseMask 0x1eb02d406ff077c07c1083808560901096909c709ca0a4d318931e731eb34113609374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7216 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6640 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 10 6 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_7_us r 1 h11)
    (cut1_6_7_10s r h6)
    (cut1_9_7_6s r h7)
    (cut1_7_z_9s r 7 h10)
    (cut10_1_z_up r 1 7)
    (cut10_6_z_up r 1 10)
    (cut10_9_z_up r 1 6)
    (cut10_7_z_up r 1 9)
    (cut6_1_10_7s r h5)
    (cut6_10_z_us r 10 1 h12)
    (cut6_9_10_us r 6 h8)
    (cut6_7_10_9p r h16)
    (cut9_1_z_up r 6 7 h14)
    (cut9_10_z_up r 6 1)
    (cut9_6_z_10p r 6)
    (cut9_7_z_up r 6 9 h17)
    (cut7_1_9_us r 7 h9)
    (cut7_10_9_up r 1 h18)
    (cut7_6_9_10p r h15)
    (cut7_9_z_us r 9 6 h13)

theorem seed26569 (r : Model) : Yes (asgn r) (seeds 26569) :=
  moveClause r 26569 (sparseMask 0x1f102c202d406ff087308de08f60901096e09c70a4d31c331ef3411361f38273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7227 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq1253 r) rfl
  let h12 := pos h (eq354 r) rfl
  let h13 := pos h (eq363 r) rfl
  let h14 := pos h (eq1136 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 1 10 6 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_8_us r 1 h10)
    (cut1_6_8_10s r h6)
    (cut1_9_8_6s r h7)
    (cut1_8_z_9s r 8 h9)
    (cut10_1_z_up r 1 8)
    (cut10_6_z_up r 1 10)
    (cut10_9_z_up r 1 6)
    (cut10_8_z_up r 1 9)
    (cut6_1_10_8s r h5)
    (cut6_10_z_us r 10 1 h11)
    (cut6_9_10_us r 6 h8)
    (cut6_8_10_9p r h14)
    (cut9_1_z_up r 6 8 h13)
    (cut9_10_z_up r 6 1)
    (cut9_6_z_10p r 6)
    (cut9_8_z_up r 6 9 h15)
    (cut8_1_9_up r 8 h12)
    (cut8_10_9_up r 1)
    (cut8_6_9_10p r )
    (cut8_9_z_up r 9 6 h16)

theorem seed26570 (r : Model) : Yes (asgn r) (seeds 26570) :=
  moveClause r 26570 (sparseMask 0x26702ff054707c7099109b509cd0a4d0a7d0b25315b315f318b321b321d321f32213251325332fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6619 r) rfl
  let h15 := neg h (eq6617 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 1 10 7 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_z_us r 4 1 h18)
    (cut1_7_z_10s r 4 h12)
    (cut1_2_z_7s r 4 h8)
    (cut1_4_z_us r 4 2 h19)
    (cut10_1_z_up r 1 4)
    (cut10_7_z_up r 1 10)
    (cut10_2_z_up r 1 7)
    (cut10_4_z_up r 1 2)
    (cut7_1_10_us r 4 h10)
    (cut7_10_z_us r 10 1 h16)
    (cut7_2_10_us r 7 h9)
    (cut7_4_10_us r 2 h5)
    (cut2_1_7_us r 4 h7)
    (cut2_10_7_us r 1 h13)
    (cut2_7_z_10s r 7 h11)
    (cut2_4_7_us r 2 h15)
    (cut4_1_z_us r 2 4 h20)
    (cut4_10_z_us r 2 1 h17)
    (cut4_7_z_10s r 2 h6)
    (cut4_2_z_7s r 2 h14)

theorem seed26571 (r : Model) : Yes (asgn r) (seeds 26571) :=
  moveClause r 26571 (sparseMask 0x1df028102ff063d07c709bf09cd0a4d0a8b310b31633167318b321d321f32213391339334f334f5353d) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7114 r) rfl
  let h6 := neg h (eq7078 r) rfl
  let h7 := neg h (eq7077 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6714 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6623 r) rfl
  let h15 := neg h (eq6621 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 10 7 2 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_5_us r 1 h16)
    (cut1_7_5_10s r h5)
    (cut1_2_5_7s r h7)
    (cut1_5_z_us r 5 2 h19)
    (cut10_1_z_up r 1 5)
    (cut10_7_z_up r 1 10)
    (cut10_2_z_up r 1 7)
    (cut10_5_z_up r 1 2)
    (cut7_1_10_us r 5 h11)
    (cut7_10_z_us r 10 1 h17)
    (cut7_2_10_us r 7 h10)
    (cut7_5_10_us r 2 h8)
    (cut2_1_7_5s r h6)
    (cut2_10_7_us r 1 h13)
    (cut2_7_z_10s r 7 h12)
    (cut2_5_7_us r 2 h15)
    (cut5_1_z_us r 2 5 h20)
    (cut5_10_z_us r 2 1 h18)
    (cut5_7_z_10s r 2 h9)
    (cut5_2_z_7s r 2 h14)

theorem seed26572 (r : Model) : Yes (asgn r) (seeds 26572) :=
  moveClause r 26572 (sparseMask 0x1e5029902ff071907c709c709cd0a4d0a97314b316b316f318b321d321f32213407340935f735f93649) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7248 r) rfl
  let h6 := neg h (eq7208 r) rfl
  let h7 := neg h (eq7207 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6714 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6609 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 10 7 2 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_6_us r 1 h16)
    (cut1_7_6_10s r h5)
    (cut1_2_6_7s r h7)
    (cut1_6_z_us r 6 2 h19)
    (cut10_1_z_up r 1 6)
    (cut10_7_z_up r 1 10)
    (cut10_2_z_up r 1 7)
    (cut10_6_z_up r 1 2)
    (cut7_1_10_us r 6 h11)
    (cut7_10_z_us r 10 1 h17)
    (cut7_2_10_us r 7 h10)
    (cut7_6_10_us r 2 h8)
    (cut2_1_7_6s r h6)
    (cut2_10_7_us r 1 h13)
    (cut2_7_z_10s r 7 h12)
    (cut2_6_7_us r 2 h15)
    (cut6_1_z_us r 2 6 h20)
    (cut6_10_z_us r 2 1 h18)
    (cut6_7_z_10s r 2 h9)
    (cut6_2_z_7s r 2 h14)

theorem seed26573 (r : Model) : Yes (asgn r) (seeds 26573) :=
  moveClause r 26573 (sparseMask 0x55018b02aa02d402ff03e20921096609cd0a4d0aaf3181318b31f7321d32213727372938b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7360 r) rfl
  let h7 := neg h (eq7359 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 1 10 7 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h10)
    (cut1_7_9_10s r h5)
    (cut1_2_9_7s r h7)
    (cut1_9_z_us r 9 2 h14)
    (cut10_1_z_up r 1 9)
    (cut10_7_z_up r 1 10)
    (cut10_2_z_up r 1 7)
    (cut10_9_z_up r 1 2)
    (cut7_1_10_9p r h15)
    (cut7_10_z_us r 10 1 h13)
    (cut7_2_10_us r 7 h8)
    (cut7_9_10_up r 2 h18)
    (cut2_1_7_9s r h6)
    (cut2_10_7_us r 1 h11)
    (cut2_7_z_10s r 7 h9)
    (cut2_9_7_us r 2 h12)
    (cut9_1_z_up r 2 9 h16)
    (cut9_10_z_up r 2 1)
    (cut9_7_z_10p r 2)
    (cut9_2_z_up r 2 7 h17)

theorem seed26574 (r : Model) : Yes (asgn r) (seeds 26574) :=
  moveClause r 26574 (sparseMask 0x267040d054707c7099109b509cd0a4d0adf0b2531513155321b321f32553257326532a732a932fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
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
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq677 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 1 10 7 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_z_us r 4 1 h18)
    (cut1_7_z_10s r 4 h13)
    (cut1_3_z_7s r 4 h15)
    (cut1_4_z_us r 4 3 h19)
    (cut10_1_z_up r 1 4)
    (cut10_7_z_up r 1 10)
    (cut10_3_z_up r 1 7)
    (cut10_4_z_up r 1 3)
    (cut7_1_10_us r 4 h12)
    (cut7_10_z_us r 10 1 h16)
    (cut7_3_10_us r 7 h7)
    (cut7_4_10_us r 3 h5)
    (cut3_1_7_us r 4 h14)
    (cut3_10_7_us r 1 h9)
    (cut3_7_z_10s r 7 h8)
    (cut3_4_7_us r 3 h11)
    (cut4_1_z_us r 3 4 h20)
    (cut4_10_z_us r 3 1 h17)
    (cut4_7_z_10s r 3 h6)
    (cut4_3_z_7s r 3 h10)

theorem seed26575 (r : Model) : Yes (asgn r) (seeds 26575) :=
  moveClause r 26575 (sparseMask 0x4b018b02ac02c3040d04d90848088f08ec09cd09d00a4d0b0b31c33261326532a732a937133715382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7350 r) rfl
  let h7 := neg h (eq7349 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 7 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h12)
    (cut1_7_8_10s r h5)
    (cut1_3_8_7s r h7)
    (cut1_8_z_us r 8 3 h14)
    (cut10_1_z_up r 1 8)
    (cut10_7_z_up r 1 10)
    (cut10_3_z_up r 1 7)
    (cut10_8_z_up r 1 3)
    (cut7_1_10_8p r h17)
    (cut7_10_z_us r 10 1 h13)
    (cut7_3_10_us r 7 h8)
    (cut7_8_10_up r 3 h19)
    (cut3_1_7_8s r h6)
    (cut3_10_7_us r 1 h10)
    (cut3_7_z_10s r 7 h9)
    (cut3_8_7_us r 3 h11)
    (cut8_1_z_us r 3 8 h16)
    (cut8_10_z_up r 3 1 h20)
    (cut8_7_z_10p r 3 h18)
    (cut8_3_z_us r 3 7 h15)

theorem seed26576 (r : Model) : Yes (asgn r) (seeds 26576) :=
  moveClause r 26576 (sparseMask 0x55018b02aa02d4040d04ea0921096609cd0a4d0b1131f73263326532a732a9372b372d38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7362 r) rfl
  let h7 := neg h (eq7361 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 1 10 7 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h12)
    (cut1_7_9_10s r h5)
    (cut1_3_9_7s r h7)
    (cut1_9_z_us r 9 3 h14)
    (cut10_1_z_up r 1 9)
    (cut10_7_z_up r 1 10)
    (cut10_3_z_up r 1 7)
    (cut10_9_z_up r 1 3)
    (cut7_1_10_9p r h15)
    (cut7_10_z_us r 10 1 h13)
    (cut7_3_10_us r 7 h8)
    (cut7_9_10_up r 3 h18)
    (cut3_1_7_9s r h6)
    (cut3_10_7_us r 1 h10)
    (cut3_7_z_10s r 7 h9)
    (cut3_9_7_us r 3 h11)
    (cut9_1_z_up r 3 9 h16)
    (cut9_10_z_up r 3 1)
    (cut9_7_z_10p r 3)
    (cut9_3_z_up r 3 7 h17)

theorem seed26577 (r : Model) : Yes (asgn r) (seeds 26577) :=
  moveClause r 26577 (sparseMask 0x245043f051507c7099109a909cd0a4d0ac30b413159315d321b321f3255325732a732a932d132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6743 r) rfl
  let h11 := neg h (eq6742 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6618 r) rfl
  let h15 := neg h (eq6616 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1238 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq545 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 10 7 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h18)
    (cut1_7_z_10s r 3 h13)
    (cut1_4_z_7s r 3 h15)
    (cut1_3_z_us r 3 4 h19)
    (cut10_1_z_up r 1 3)
    (cut10_7_z_up r 1 10)
    (cut10_4_z_up r 1 7)
    (cut10_3_z_up r 1 4)
    (cut7_1_10_us r 3 h12)
    (cut7_10_z_us r 10 1 h16)
    (cut7_4_10_us r 7 h5)
    (cut7_3_10_us r 4 h8)
    (cut4_1_7_us r 3 h14)
    (cut4_10_7_us r 1 h7)
    (cut4_7_z_10s r 7 h6)
    (cut4_3_7_us r 4 h10)
    (cut3_1_z_us r 4 3 h20)
    (cut3_10_z_us r 4 1 h17)
    (cut3_7_z_10s r 4 h9)
    (cut3_4_z_7s r 4 h11)

theorem seed26578 (r : Model) : Yes (asgn r) (seeds 26578) :=
  moveClause r 26578 (sparseMask 0x1f102ac02c3051505db07c70848088f08ec09cd09d00a4d0b6b31c332cd32d132fb32fd37173719382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7352 r) rfl
  let h7 := neg h (eq7351 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 7 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h12)
    (cut1_7_8_10s r h5)
    (cut1_4_8_7s r h7)
    (cut1_8_z_us r 8 4 h14)
    (cut10_1_z_up r 1 8)
    (cut10_7_z_up r 1 10)
    (cut10_4_z_up r 1 7)
    (cut10_8_z_up r 1 4)
    (cut7_1_10_8p r h17)
    (cut7_10_z_us r 10 1 h13)
    (cut7_4_10_us r 7 h8)
    (cut7_8_10_up r 4 h19)
    (cut4_1_7_8s r h6)
    (cut4_10_7_us r 1 h10)
    (cut4_7_z_10s r 7 h9)
    (cut4_8_7_us r 4 h11)
    (cut8_1_z_us r 4 8 h16)
    (cut8_10_z_up r 4 1 h20)
    (cut8_7_z_10p r 4 h18)
    (cut8_4_z_us r 4 7 h15)

theorem seed26579 (r : Model) : Yes (asgn r) (seeds 26579) :=
  moveClause r 26579 (sparseMask 0x4b018b02ac02c3051505db0848088f08ec09cd09d00a4d0b6b31c332cd32d132fb32fd37173719382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7352 r) rfl
  let h7 := neg h (eq7351 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 7 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h12)
    (cut1_7_8_10s r h5)
    (cut1_4_8_7s r h7)
    (cut1_8_z_us r 8 4 h14)
    (cut10_1_z_up r 1 8)
    (cut10_7_z_up r 1 10)
    (cut10_4_z_up r 1 7)
    (cut10_8_z_up r 1 4)
    (cut7_1_10_8p r h17)
    (cut7_10_z_us r 10 1 h13)
    (cut7_4_10_us r 7 h8)
    (cut7_8_10_up r 4 h19)
    (cut4_1_7_8s r h6)
    (cut4_10_7_us r 1 h10)
    (cut4_7_z_10s r 7 h9)
    (cut4_8_7_us r 4 h11)
    (cut8_1_z_us r 4 8 h16)
    (cut8_10_z_up r 4 1 h20)
    (cut8_7_z_10p r 4 h18)
    (cut8_4_z_us r 4 7 h15)

theorem seed26580 (r : Model) : Yes (asgn r) (seeds 26580) :=
  moveClause r 26580 (sparseMask 0x1f702aa02d4051505ec07c70921096609cd0a4d0b7131f732cf32d132fb32fd372f373138b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7364 r) rfl
  let h7 := neg h (eq7363 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 1 10 7 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h12)
    (cut1_7_9_10s r h5)
    (cut1_4_9_7s r h7)
    (cut1_9_z_us r 9 4 h14)
    (cut10_1_z_up r 1 9)
    (cut10_7_z_up r 1 10)
    (cut10_4_z_up r 1 7)
    (cut10_9_z_up r 1 4)
    (cut7_1_10_9p r h15)
    (cut7_10_z_us r 10 1 h13)
    (cut7_4_10_us r 7 h8)
    (cut7_9_10_up r 4 h18)
    (cut4_1_7_9s r h6)
    (cut4_10_7_us r 1 h10)
    (cut4_7_z_10s r 7 h9)
    (cut4_9_7_us r 4 h11)
    (cut9_1_z_up r 4 9 h16)
    (cut9_10_z_up r 4 1)
    (cut9_7_z_10p r 4)
    (cut9_4_z_up r 4 7 h17)

theorem seed26581 (r : Model) : Yes (asgn r) (seeds 26581) :=
  moveClause r 26581 (sparseMask 0x55018b02aa02d4051505ec0921096609cd0a4d0b7131f732cf32d132fb32fd372f373138b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7364 r) rfl
  let h7 := neg h (eq7363 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 1 10 7 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h12)
    (cut1_7_9_10s r h5)
    (cut1_4_9_7s r h7)
    (cut1_9_z_us r 9 4 h14)
    (cut10_1_z_up r 1 9)
    (cut10_7_z_up r 1 10)
    (cut10_4_z_up r 1 7)
    (cut10_9_z_up r 1 4)
    (cut7_1_10_9p r h15)
    (cut7_10_z_us r 10 1 h13)
    (cut7_4_10_us r 7 h8)
    (cut7_9_10_up r 4 h18)
    (cut4_1_7_9s r h6)
    (cut4_10_7_us r 1 h10)
    (cut4_7_z_10s r 7 h9)
    (cut4_9_7_us r 4 h11)
    (cut9_1_z_up r 4 9 h16)
    (cut9_10_z_up r 4 1)
    (cut9_7_z_10p r 4)
    (cut9_4_z_up r 4 7 h17)

theorem seed26582 (r : Model) : Yes (asgn r) (seeds 26582) :=
  moveClause r 26582 (sparseMask 0x1e50299060f06e707c709c709cd0a4d30e3314b321f33513353335f3391339334073409360336053649) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7248 r) rfl
  let h6 := neg h (eq7214 r) rfl
  let h7 := neg h (eq7213 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq6869 r) rfl
  let h14 := neg h (eq6868 r) rfl
  let h15 := neg h (eq6715 r) rfl
  let h16 := neg h (eq6609 r) rfl
  let h17 := neg h (eq6557 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 10 7 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_6_us r 1 h16)
    (cut1_7_6_10s r h5)
    (cut1_5_6_7s r h7)
    (cut1_6_z_5s r 6 h17)
    (cut10_1_z_up r 1 6)
    (cut10_7_z_up r 1 10)
    (cut10_5_z_up r 1 7)
    (cut10_6_z_up r 1 5)
    (cut7_1_10_us r 6 h15)
    (cut7_10_z_us r 10 1 h18)
    (cut7_5_10_us r 7 h10)
    (cut7_6_10_us r 5 h8)
    (cut5_1_7_6s r h6)
    (cut5_10_7_us r 1 h12)
    (cut5_7_z_10s r 7 h11)
    (cut5_6_7_us r 5 h14)
    (cut6_1_z_us r 5 6 h20)
    (cut6_10_z_us r 5 1 h19)
    (cut6_7_z_10s r 5 h9)
    (cut6_5_z_7s r 5 h13)

theorem seed26583 (r : Model) : Yes (asgn r) (seeds 26583) :=
  moveClause r 26583 (sparseMask 0x37018b0299060f06e709c709cd0a4d30e3314b321f33513353335f3391339334073409360336053649) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7248 r) rfl
  let h6 := neg h (eq7214 r) rfl
  let h7 := neg h (eq7213 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq6869 r) rfl
  let h14 := neg h (eq6868 r) rfl
  let h15 := neg h (eq6715 r) rfl
  let h16 := neg h (eq6609 r) rfl
  let h17 := neg h (eq6557 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 1 10 7 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_6_us r 1 h16)
    (cut1_7_6_10s r h5)
    (cut1_5_6_7s r h7)
    (cut1_6_z_5s r 6 h17)
    (cut10_1_z_up r 1 6)
    (cut10_7_z_up r 1 10)
    (cut10_5_z_up r 1 7)
    (cut10_6_z_up r 1 5)
    (cut7_1_10_us r 6 h15)
    (cut7_10_z_us r 10 1 h18)
    (cut7_5_10_us r 7 h10)
    (cut7_6_10_us r 5 h8)
    (cut5_1_7_6s r h6)
    (cut5_10_7_us r 1 h12)
    (cut5_7_z_10s r 7 h11)
    (cut5_6_7_us r 5 h14)
    (cut6_1_z_us r 5 6 h20)
    (cut6_10_z_us r 5 1 h19)
    (cut6_7_z_10s r 5 h9)
    (cut6_5_z_7s r 5 h13)

theorem seed26584 (r : Model) : Yes (asgn r) (seeds 26584) :=
  moveClause r 26584 (sparseMask 0x2f906ed07c7099109cd0a4d0a5f314d3169316b316d316f321b321f3221323d323f33e7340734093691) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7284 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6716 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq6624 r) rfl
  let h18 := neg h (eq6610 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1226 r) rfl
  fiveTest r.q 1 10 7 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h20)
    (cut1_7_z_10s r 2 h13)
    (cut1_6_z_7s r 2 h17)
    (cut1_2_z_6s r 2 h10)
    (cut10_1_z_up r 1 2)
    (cut10_7_z_up r 1 10)
    (cut10_6_z_up r 1 7)
    (cut10_2_z_up r 1 6)
    (cut7_1_10_us r 2 h12)
    (cut7_10_z_us r 10 1 h19)
    (cut7_6_10_us r 7 h6)
    (cut7_2_10_us r 6 h11)
    (cut6_1_7_us r 2 h15)
    (cut6_10_7_us r 1 h8)
    (cut6_7_z_10s r 7 h7)
    (cut6_2_7_us r 6 h14)
    (cut2_1_6_us r 2 h9)
    (cut2_10_6_us r 1 h18)
    (cut2_7_6_10s r h5)
    (cut2_6_z_7s r 6 h16)

theorem seed26585 (r : Model) : Yes (asgn r) (seeds 26585) :=
  moveClause r 26585 (sparseMask 0x50f06ed07c7099109cd0a4d0b253119311d3169316d321b321f32c332c932cb32fd33e73407340936f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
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
  let h13 := neg h (eq6715 r) rfl
  let h14 := neg h (eq6713 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq6586 r) rfl
  let h18 := neg h (eq6584 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1226 r) rfl
  fiveTest r.q 1 10 7 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h20)
    (cut1_7_z_10s r 4 h14)
    (cut1_6_z_7s r 4 h16)
    (cut1_4_z_6s r 4 h18)
    (cut10_1_z_up r 1 4)
    (cut10_7_z_up r 1 10)
    (cut10_6_z_up r 1 7)
    (cut10_4_z_up r 1 6)
    (cut7_1_10_us r 4 h13)
    (cut7_10_z_us r 10 1 h19)
    (cut7_6_10_us r 7 h6)
    (cut7_4_10_us r 6 h9)
    (cut6_1_7_us r 4 h15)
    (cut6_10_7_us r 1 h8)
    (cut6_7_z_10s r 7 h7)
    (cut6_4_7_us r 6 h10)
    (cut4_1_6_us r 4 h17)
    (cut4_10_6_us r 1 h12)
    (cut4_7_6_10s r h5)
    (cut4_6_z_7s r 6 h11)

theorem seed26586 (r : Model) : Yes (asgn r) (seeds 26586) :=
  moveClause r 26586 (sparseMask 0x1df060906ed07c709cd0a4d310b31213125316d321f334d33513353339333e73407340934ff353d3709) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7344 r) rfl
  let h6 := neg h (eq7114 r) rfl
  let h7 := neg h (eq7083 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6901 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6866 r) rfl
  let h15 := neg h (eq6715 r) rfl
  let h16 := neg h (eq6626 r) rfl
  let h17 := neg h (eq6590 r) rfl
  let h18 := neg h (eq6588 r) rfl
  let h19 := neg h (eq6577 r) rfl
  let h20 := neg h (eq1256 r) rfl
  fiveTest r.q 1 10 7 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_5_us r 1 h19)
    (cut1_7_5_10s r h6)
    (cut1_6_5_7s r h7)
    (cut1_5_z_6s r 5 h18)
    (cut10_1_z_up r 1 5)
    (cut10_7_z_up r 1 10)
    (cut10_6_z_up r 1 7)
    (cut10_5_z_up r 1 6)
    (cut7_1_10_us r 5 h15)
    (cut7_10_z_us r 10 1 h20)
    (cut7_6_10_us r 7 h8)
    (cut7_5_10_us r 6 h11)
    (cut6_1_7_us r 5 h16)
    (cut6_10_7_us r 1 h10)
    (cut6_7_z_10s r 7 h9)
    (cut6_5_7_us r 6 h12)
    (cut5_1_6_us r 5 h17)
    (cut5_10_6_us r 1 h14)
    (cut5_7_6_10s r h5)
    (cut5_6_z_7s r 6 h13)

theorem seed26587 (r : Model) : Yes (asgn r) (seeds 26587) :=
  moveClause r 26587 (sparseMask 0x1f102ac02c306ed079107c70848086908ec09cd09d00a4d313731c333df33e734073409371f3721382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7356 r) rfl
  let h7 := neg h (eq7355 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6599 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h12)
    (cut1_7_8_10s r h5)
    (cut1_6_8_7s r h7)
    (cut1_8_z_6s r 8 h13)
    (cut10_1_z_up r 1 8)
    (cut10_7_z_up r 1 10)
    (cut10_6_z_up r 1 7)
    (cut10_8_z_up r 1 6)
    (cut7_1_10_8p r h17)
    (cut7_10_z_us r 10 1 h14)
    (cut7_6_10_us r 7 h8)
    (cut7_8_10_up r 6 h19)
    (cut6_1_7_8s r h6)
    (cut6_10_7_us r 1 h10)
    (cut6_7_z_10s r 7 h9)
    (cut6_8_7_us r 6 h11)
    (cut8_1_z_us r 6 8 h16)
    (cut8_10_z_up r 6 1 h20)
    (cut8_7_z_10p r 6 h18)
    (cut8_6_z_us r 6 7 h15)

theorem seed26588 (r : Model) : Yes (asgn r) (seeds 26588) :=
  moveClause r 26588 (sparseMask 0x55018b02aa02d406ed079e0901096609cd0a4d314131f733e333e7340734093737373938b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7368 r) rfl
  let h7 := neg h (eq7367 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 1 10 7 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h12)
    (cut1_7_9_10s r h5)
    (cut1_6_9_7s r h7)
    (cut1_9_z_6s r 9 h13)
    (cut10_1_z_up r 1 9)
    (cut10_7_z_up r 1 10)
    (cut10_6_z_up r 1 7)
    (cut10_9_z_up r 1 6)
    (cut7_1_10_9p r h15)
    (cut7_10_z_us r 10 1 h14)
    (cut7_6_10_us r 7 h8)
    (cut7_9_10_up r 6 h18)
    (cut6_1_7_9s r h6)
    (cut6_10_7_us r 1 h10)
    (cut6_7_z_10s r 7 h9)
    (cut6_9_7_us r 6 h11)
    (cut9_1_z_up r 6 9 h16)
    (cut9_10_z_up r 6 1)
    (cut9_7_z_10p r 6)
    (cut9_6_z_up r 6 7 h17)

theorem seed26589 (r : Model) : Yes (asgn r) (seeds 26589) :=
  moveClause r 26589 (sparseMask 0x1df02c3061506ac06c107c70848086d08ec09cd09d00a4d310b319f31a3321f335733733501353d389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq7114 r) rfl
  let h7 := neg h (eq7084 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq855 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 7 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_5_us r 1 h13)
    (cut1_7_5_10s r h6)
    (cut1_8_5_7s r h7)
    (cut1_5_z_8s r 5 h12)
    (cut10_1_z_up r 1 5)
    (cut10_7_z_up r 1 10)
    (cut10_8_z_up r 1 7)
    (cut10_5_z_up r 1 8)
    (cut7_1_10_us r 5 h10)
    (cut7_10_z_us r 10 1 h14)
    (cut7_8_10_up r 7 h19)
    (cut7_5_10_8p r h17)
    (cut8_1_z_us r 7 5 h16)
    (cut8_10_z_up r 7 1 h20)
    (cut8_7_z_10p r 7 h18)
    (cut8_5_z_us r 7 8 h15)
    (cut5_1_8_us r 5 h11)
    (cut5_10_8_us r 1 h8)
    (cut5_7_8_10s r h5)
    (cut5_8_z_7s r 8 h9)

theorem seed26590 (r : Model) : Yes (asgn r) (seeds 26590) :=
  moveClause r 26590 (sparseMask 0x55018b02aa02c202d40848086d08ec08f60909096e09cd09d00a4d31bb31f7373b38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7369 r) rfl
  let h7 := neg h (eq6695 r) rfl
  let h8 := neg h (eq6665 r) rfl
  let h9 := neg h (eq1256 r) rfl
  let h10 := pos h (eq342 r) rfl
  let h11 := pos h (eq354 r) rfl
  let h12 := pos h (eq363 r) rfl
  let h13 := pos h (eq1061 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 7 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h7)
    (cut1_7_9_10s r h5)
    (cut1_8_9_7s r h6)
    (cut1_9_z_8s r 9 h8)
    (cut10_1_z_up r 1 9)
    (cut10_7_z_up r 1 10)
    (cut10_8_z_up r 1 7)
    (cut10_9_z_up r 1 8)
    (cut7_1_10_9p r h10)
    (cut7_10_z_us r 10 1 h9)
    (cut7_8_10_up r 7 h14)
    (cut7_9_10_8p r )
    (cut8_1_z_9p r 7 h11)
    (cut8_10_z_up r 7 1 h17)
    (cut8_7_z_10p r 7 h13)
    (cut8_9_z_up r 7 8 h16)
    (cut9_1_z_up r 8 9 h12)
    (cut9_10_z_up r 8 1)
    (cut9_7_z_10p r 8)
    (cut9_8_z_up r 8 7 h15)

theorem seed26591 (r : Model) : Yes (asgn r) (seeds 26591) :=
  moveClause r 26591 (sparseMask 0x2d4052105c205ec07c709050966099109cd0a4d0b25317f31cf31d3321b321f32cf32f138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 1 10 7 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h14)
    (cut1_7_z_10s r 4 h9)
    (cut1_9_z_7s r 4 h12)
    (cut1_4_z_9s r 4 h11)
    (cut10_1_z_up r 1 4)
    (cut10_7_z_up r 1 10)
    (cut10_9_z_up r 1 7)
    (cut10_4_z_up r 1 9)
    (cut7_1_10_us r 4 h8)
    (cut7_10_z_us r 10 1 h13)
    (cut7_9_10_up r 7 h18)
    (cut7_4_10_9p r h16)
    (cut9_1_z_up r 7 4 h15)
    (cut9_10_z_up r 7 1)
    (cut9_7_z_10p r 7)
    (cut9_4_z_up r 7 9 h17)
    (cut4_1_9_us r 4 h10)
    (cut4_10_9_us r 1 h6)
    (cut4_7_9_10s r h5)
    (cut4_9_z_7s r 9 h7)

theorem seed26592 (r : Model) : Yes (asgn r) (seeds 26592) :=
  moveClause r 26592 (sparseMask 0x1df02d4061b06aa06d007c70905096609cd0a4d310b31d731db321f335b33873503353d38eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7114 r) rfl
  let h7 := neg h (eq7085 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 1 10 7 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_5_us r 1 h13)
    (cut1_7_5_10s r h6)
    (cut1_9_5_7s r h7)
    (cut1_5_z_9s r 5 h12)
    (cut10_1_z_up r 1 5)
    (cut10_7_z_up r 1 10)
    (cut10_9_z_up r 1 7)
    (cut10_5_z_up r 1 9)
    (cut7_1_10_us r 5 h10)
    (cut7_10_z_us r 10 1 h14)
    (cut7_9_10_up r 7 h18)
    (cut7_5_10_9p r h16)
    (cut9_1_z_up r 7 5 h15)
    (cut9_10_z_up r 7 1)
    (cut9_7_z_10p r 7)
    (cut9_5_z_up r 7 9 h17)
    (cut5_1_9_us r 5 h11)
    (cut5_10_9_us r 1 h8)
    (cut5_7_9_10s r h5)
    (cut5_9_z_7s r 9 h9)

theorem seed26593 (r : Model) : Yes (asgn r) (seeds 26593) :=
  moveClause r 26593 (sparseMask 0x1e502d406f9077c079e07c708380905096609cd0a4d314b31df31e3321f33e3340336093649) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7248 r) rfl
  let h6 := neg h (eq7216 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6609 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1053 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 1 10 7 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_6_us r 1 h12)
    (cut1_7_6_10s r h5)
    (cut1_9_6_7s r h6)
    (cut1_6_z_9s r 6 h11)
    (cut10_1_z_up r 1 6)
    (cut10_7_z_up r 1 10)
    (cut10_9_z_up r 1 7)
    (cut10_6_z_up r 1 9)
    (cut7_1_10_us r 6 h9)
    (cut7_10_z_us r 10 1 h13)
    (cut7_9_10_up r 7 h18)
    (cut7_6_10_9p r h15)
    (cut9_1_z_up r 7 6 h14)
    (cut9_10_z_up r 7 1)
    (cut9_7_z_10p r 7)
    (cut9_6_z_up r 7 9 h16)
    (cut6_1_9_us r 6 h10)
    (cut6_10_9_us r 1 h7)
    (cut6_7_9_10p r h17)
    (cut6_9_z_7s r 9 h8)

theorem seed26594 (r : Model) : Yes (asgn r) (seeds 26594) :=
  moveClause r 26594 (sparseMask 0x1f102ac02c202d407c7087308f609050966096e09cd0a4d31c331ef3723382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7357 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6669 r) rfl
  let h9 := neg h (eq1256 r) rfl
  let h10 := pos h (eq343 r) rfl
  let h11 := pos h (eq354 r) rfl
  let h12 := pos h (eq363 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1204 r) rfl
  let h15 := pos h (eq1208 r) rfl
  fiveTest r.q 1 10 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_8_us r 1 h8)
    (cut1_7_8_10s r h5)
    (cut1_9_8_7s r h6)
    (cut1_8_z_9s r 8 h7)
    (cut10_1_z_up r 1 8)
    (cut10_7_z_up r 1 10)
    (cut10_9_z_up r 1 7)
    (cut10_8_z_up r 1 9)
    (cut7_1_10_8p r h10)
    (cut7_10_z_us r 10 1 h9)
    (cut7_9_10_up r 7 h14)
    (cut7_8_10_9p r )
    (cut9_1_z_up r 7 8 h12)
    (cut9_10_z_up r 7 1)
    (cut9_7_z_10p r 7)
    (cut9_8_z_up r 7 9 h13)
    (cut8_1_9_up r 8 h11)
    (cut8_10_9_up r 1)
    (cut8_7_9_10p r )
    (cut8_9_z_up r 9 7 h15)

theorem seed26595 (r : Model) : Yes (asgn r) (seeds 26595) :=
  moveClause r 26595 (sparseMask 0x22302c0033103ce041304d608790991099d09d00a4d0a5f0ad1318f31913193319532233225327d32ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6785 r) rfl
  let h6 := neg h (eq6762 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6646 r) rfl
  let h10 := neg h (eq6645 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq275 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h14)
    (cut1_8_z_10s r 2 h8)
    (cut1_3_z_8s r 2 h12)
    (cut1_2_z_us r 2 3 h15)
    (cut10_1_z_up r 1 2)
    (cut10_8_z_up r 1 10)
    (cut10_3_z_up r 1 8)
    (cut10_2_z_up r 1 3)
    (cut8_1_10_up r 2 h17)
    (cut8_10_z_up r 10 1 h20)
    (cut8_3_10_up r 8 h19)
    (cut8_2_10_up r 3 h18)
    (cut3_1_8_us r 2 h10)
    (cut3_10_8_us r 1 h6)
    (cut3_8_z_10s r 8 h5)
    (cut3_2_8_us r 3 h9)
    (cut2_1_z_us r 3 2 h16)
    (cut2_10_z_us r 3 1 h13)
    (cut2_8_z_10s r 3 h7)
    (cut2_3_z_8s r 3 h11)

theorem seed26596 (r : Model) : Yes (asgn r) (seeds 26596) :=
  moveClause r 26596 (sparseMask 0x26702c0041304d6054705d80879099109b509d00a4d0adf0b25318f31933223326b326d327d32ab32ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq309 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_z_us r 4 1 h14)
    (cut1_8_z_10s r 4 h10)
    (cut1_3_z_8s r 4 h12)
    (cut1_4_z_us r 4 3 h15)
    (cut10_1_z_up r 1 4)
    (cut10_8_z_up r 1 10)
    (cut10_3_z_up r 1 8)
    (cut10_4_z_up r 1 3)
    (cut8_1_10_up r 4 h17)
    (cut8_10_z_up r 10 1 h20)
    (cut8_3_10_up r 8 h18)
    (cut8_4_10_up r 3 h19)
    (cut3_1_8_us r 4 h11)
    (cut3_10_8_us r 1 h7)
    (cut3_8_z_10s r 8 h6)
    (cut3_4_8_us r 3 h9)
    (cut4_1_z_us r 3 4 h16)
    (cut4_10_z_us r 3 1 h13)
    (cut4_8_z_10s r 3 h5)
    (cut4_3_z_8s r 3 h8)

theorem seed26597 (r : Model) : Yes (asgn r) (seeds 26597) :=
  moveClause r 26597 (sparseMask 0x5501a702d4041304d604ea092109d00a4d0b1131f7327b327d32ab3803380538b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7470 r) rfl
  let h7 := neg h (eq7469 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq1170 r) rfl
  let h13 := pos h (eq363 r) rfl
  let h14 := pos h (eq620 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 8 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h11)
    (cut1_8_9_10s r h5)
    (cut1_3_9_8s r h7)
    (cut1_9_z_us r 9 3 h12)
    (cut10_1_z_up r 1 9)
    (cut10_8_z_up r 1 10)
    (cut10_3_z_up r 1 8)
    (cut10_9_z_up r 1 3)
    (cut8_1_10_9p r )
    (cut8_10_z_up r 10 1 h16)
    (cut8_3_10_up r 8 h14)
    (cut8_9_10_up r 3)
    (cut3_1_8_9s r h6)
    (cut3_10_8_us r 1 h9)
    (cut3_8_z_10s r 8 h8)
    (cut3_9_8_us r 3 h10)
    (cut9_1_z_up r 3 9 h13)
    (cut9_10_z_up r 3 1)
    (cut9_8_z_10p r 3)
    (cut9_3_z_up r 3 8 h15)

theorem seed26598 (r : Model) : Yes (asgn r) (seeds 26598) :=
  moveClause r 26598 (sparseMask 0x24502c0043f04d6051b05d80879099109a909d00a4d0ac30b413197319b3223326b326d32ab32e132ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h14)
    (cut1_8_z_10s r 3 h10)
    (cut1_4_z_8s r 3 h12)
    (cut1_3_z_us r 3 4 h15)
    (cut10_1_z_up r 1 3)
    (cut10_8_z_up r 1 10)
    (cut10_4_z_up r 1 8)
    (cut10_3_z_up r 1 4)
    (cut8_1_10_up r 3 h17)
    (cut8_10_z_up r 10 1 h20)
    (cut8_4_10_up r 8 h19)
    (cut8_3_10_up r 4 h18)
    (cut4_1_8_us r 3 h11)
    (cut4_10_8_us r 1 h6)
    (cut4_8_z_10s r 8 h5)
    (cut4_3_8_us r 4 h8)
    (cut3_1_z_us r 4 3 h16)
    (cut3_10_z_us r 4 1 h13)
    (cut3_8_z_10s r 4 h7)
    (cut3_4_z_8s r 4 h9)

theorem seed26599 (r : Model) : Yes (asgn r) (seeds 26599) :=
  moveClause r 26599 (sparseMask 0x1eb02af02c0051b05d807df0848087908ec09cd09d00a4d0b63318932db32dd32e132ff371737193753) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7381 r) rfl
  let h6 := neg h (eq7352 r) rfl
  let h7 := neg h (eq7351 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_7_us r 1 h12)
    (cut1_8_7_10s r h5)
    (cut1_4_7_8s r h7)
    (cut1_7_z_us r 7 4 h14)
    (cut10_1_z_up r 1 7)
    (cut10_8_z_up r 1 10)
    (cut10_4_z_up r 1 8)
    (cut10_7_z_up r 1 4)
    (cut8_1_10_up r 7 h16)
    (cut8_10_z_up r 10 1 h20)
    (cut8_4_10_up r 8 h17)
    (cut8_7_10_up r 4 h18)
    (cut4_1_8_7s r h6)
    (cut4_10_8_us r 1 h9)
    (cut4_8_z_10s r 8 h8)
    (cut4_7_8_us r 4 h11)
    (cut7_1_z_us r 4 7 h15)
    (cut7_10_z_us r 4 1 h13)
    (cut7_8_z_10p r 4 h19)
    (cut7_4_z_8s r 4 h10)

theorem seed26600 (r : Model) : Yes (asgn r) (seeds 26600) :=
  moveClause r 26600 (sparseMask 0x1f702d4051b05d805ec0879092109d00a4d0b7131f732df32e132ff3807380938b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7472 r) rfl
  let h7 := neg h (eq7471 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq1170 r) rfl
  let h13 := pos h (eq363 r) rfl
  let h14 := pos h (eq749 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h11)
    (cut1_8_9_10s r h5)
    (cut1_4_9_8s r h7)
    (cut1_9_z_us r 9 4 h12)
    (cut10_1_z_up r 1 9)
    (cut10_8_z_up r 1 10)
    (cut10_4_z_up r 1 8)
    (cut10_9_z_up r 1 4)
    (cut8_1_10_9p r )
    (cut8_10_z_up r 10 1 h16)
    (cut8_4_10_up r 8 h14)
    (cut8_9_10_up r 4)
    (cut4_1_8_9s r h6)
    (cut4_10_8_us r 1 h9)
    (cut4_8_z_10s r 8 h8)
    (cut4_9_8_us r 4 h10)
    (cut9_1_z_up r 4 9 h13)
    (cut9_10_z_up r 4 1)
    (cut9_8_z_10p r 4)
    (cut9_4_z_up r 4 8 h15)

theorem seed26601 (r : Model) : Yes (asgn r) (seeds 26601) :=
  moveClause r 26601 (sparseMask 0x5501a702d4051b05d805ec092109d00a4d0b7131f732df32e132ff3807380938b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7472 r) rfl
  let h7 := neg h (eq7471 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq1170 r) rfl
  let h13 := pos h (eq363 r) rfl
  let h14 := pos h (eq749 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 8 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h11)
    (cut1_8_9_10s r h5)
    (cut1_4_9_8s r h7)
    (cut1_9_z_us r 9 4 h12)
    (cut10_1_z_up r 1 9)
    (cut10_8_z_up r 1 10)
    (cut10_4_z_up r 1 8)
    (cut10_9_z_up r 1 4)
    (cut8_1_10_9p r )
    (cut8_10_z_up r 10 1 h16)
    (cut8_4_10_up r 8 h14)
    (cut8_9_10_up r 4)
    (cut4_1_8_9s r h6)
    (cut4_10_8_us r 1 h9)
    (cut4_8_z_10s r 8 h8)
    (cut4_9_8_us r 4 h10)
    (cut9_1_z_up r 4 9 h13)
    (cut9_10_z_up r 4 1)
    (cut9_8_z_10p r 4)
    (cut9_4_z_up r 4 8 h15)

theorem seed26602 (r : Model) : Yes (asgn r) (seeds 26602) :=
  moveClause r 26602 (sparseMask 0x2c0040104d6061506be0879099109d00a4d0ac330cf30d3319f31a33223323b326f32713373339735cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7185 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h16)
    (cut1_8_z_10s r 3 h11)
    (cut1_5_z_8s r 3 h13)
    (cut1_3_z_5s r 3 h15)
    (cut10_1_z_up r 1 3)
    (cut10_8_z_up r 1 10)
    (cut10_5_z_up r 1 8)
    (cut10_3_z_up r 1 5)
    (cut8_1_10_up r 3 h17)
    (cut8_10_z_up r 10 1 h20)
    (cut8_5_10_up r 8 h19)
    (cut8_3_10_up r 5 h18)
    (cut5_1_8_us r 3 h12)
    (cut5_10_8_us r 1 h7)
    (cut5_8_z_10s r 8 h6)
    (cut5_3_8_us r 5 h8)
    (cut3_1_5_us r 3 h14)
    (cut3_10_5_us r 1 h10)
    (cut3_8_5_10s r h5)
    (cut3_5_z_8s r 5 h9)

theorem seed26603 (r : Model) : Yes (asgn r) (seeds 26603) :=
  moveClause r 26603 (sparseMask 0x1e5029902c0061506be06e7078e087909c709d00a4d30e3314b3363336533733397340d3619361b364b) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7249 r) rfl
  let h6 := neg h (eq7225 r) rfl
  let h7 := neg h (eq7224 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq334 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_6_us r 1 h13)
    (cut1_8_6_10s r h5)
    (cut1_5_6_8s r h7)
    (cut1_6_z_5s r 6 h14)
    (cut10_1_z_up r 1 6)
    (cut10_8_z_up r 1 10)
    (cut10_5_z_up r 1 8)
    (cut10_6_z_up r 1 5)
    (cut8_1_10_up r 6 h17)
    (cut8_10_z_up r 10 1 h20)
    (cut8_5_10_up r 8 h18)
    (cut8_6_10_up r 5 h19)
    (cut5_1_8_6s r h6)
    (cut5_10_8_us r 1 h10)
    (cut5_8_z_10s r 8 h9)
    (cut5_6_8_us r 5 h12)
    (cut6_1_z_us r 5 6 h16)
    (cut6_10_z_us r 5 1 h15)
    (cut6_8_z_10s r 5 h8)
    (cut6_5_z_8s r 5 h11)

theorem seed26604 (r : Model) : Yes (asgn r) (seeds 26604) :=
  moveClause r 26604 (sparseMask 0x1eb02af02c0061506be07b10848087908ec09cd09d00a4d30ed31893369336b33733397371b371d3753) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7381 r) rfl
  let h6 := neg h (eq7354 r) rfl
  let h7 := neg h (eq7353 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq6562 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_7_us r 1 h12)
    (cut1_8_7_10s r h5)
    (cut1_5_7_8s r h7)
    (cut1_7_z_5s r 7 h13)
    (cut10_1_z_up r 1 7)
    (cut10_8_z_up r 1 10)
    (cut10_5_z_up r 1 8)
    (cut10_7_z_up r 1 5)
    (cut8_1_10_up r 7 h16)
    (cut8_10_z_up r 10 1 h20)
    (cut8_5_10_up r 8 h17)
    (cut8_7_10_up r 5 h18)
    (cut5_1_8_7s r h6)
    (cut5_10_8_us r 1 h9)
    (cut5_8_z_10s r 8 h8)
    (cut5_7_8_us r 5 h11)
    (cut7_1_z_us r 5 7 h15)
    (cut7_10_z_us r 5 1 h14)
    (cut7_8_z_10p r 5 h19)
    (cut7_5_z_8s r 5 h10)

theorem seed26605 (r : Model) : Yes (asgn r) (seeds 26605) :=
  moveClause r 26605 (sparseMask 0x2c002f903ce06f3078e0879099109d00a4d0a5f314d31a731a931ab31ad3223323d323f33f5340d3693) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7285 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6655 r) rfl
  let h15 := neg h (eq6610 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h16)
    (cut1_8_z_10s r 2 h10)
    (cut1_6_z_8s r 2 h14)
    (cut1_2_z_6s r 2 h9)
    (cut10_1_z_up r 1 2)
    (cut10_8_z_up r 1 10)
    (cut10_6_z_up r 1 8)
    (cut10_2_z_up r 1 6)
    (cut8_1_10_up r 2 h17)
    (cut8_10_z_up r 10 1 h20)
    (cut8_6_10_up r 8 h19)
    (cut8_2_10_up r 6 h18)
    (cut6_1_8_us r 2 h12)
    (cut6_10_8_us r 1 h7)
    (cut6_8_z_10s r 8 h6)
    (cut6_2_8_us r 6 h11)
    (cut2_1_6_us r 2 h8)
    (cut2_10_6_us r 1 h15)
    (cut2_8_6_10s r h5)
    (cut2_6_z_8s r 6 h13)

theorem seed26606 (r : Model) : Yes (asgn r) (seeds 26606) :=
  moveClause r 26606 (sparseMask 0x2c0050f05d806f3078e0879099109d00a4d0b253119311d31a731ab322332c332d732d933f5340d36f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq7333 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6586 r) rfl
  let h15 := neg h (eq6584 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h16)
    (cut1_8_z_10s r 4 h11)
    (cut1_6_z_8s r 4 h13)
    (cut1_4_z_6s r 4 h15)
    (cut10_1_z_up r 1 4)
    (cut10_8_z_up r 1 10)
    (cut10_6_z_up r 1 8)
    (cut10_4_z_up r 1 6)
    (cut8_1_10_up r 4 h17)
    (cut8_10_z_up r 10 1 h20)
    (cut8_6_10_up r 8 h19)
    (cut8_4_10_up r 6 h18)
    (cut6_1_8_us r 4 h12)
    (cut6_10_8_us r 1 h7)
    (cut6_8_z_10s r 8 h6)
    (cut6_4_8_us r 6 h8)
    (cut4_1_6_us r 4 h14)
    (cut4_10_6_us r 1 h10)
    (cut4_8_6_10s r h5)
    (cut4_6_z_8s r 6 h9)

theorem seed26607 (r : Model) : Yes (asgn r) (seeds 26607) :=
  moveClause r 26607 (sparseMask 0x2c0051505d807bb0848087908ec099109cc09d00a4d0b253159315d31af31b3322332d132db32dd37e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq749 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h14)
    (cut1_8_z_10s r 4 h9)
    (cut1_7_z_8s r 4 h11)
    (cut1_4_z_7s r 4 h13)
    (cut10_1_z_up r 1 4)
    (cut10_8_z_up r 1 10)
    (cut10_7_z_up r 1 8)
    (cut10_4_z_up r 1 7)
    (cut8_1_10_up r 4 h15)
    (cut8_10_z_up r 10 1 h20)
    (cut8_7_10_up r 8 h17)
    (cut8_4_10_up r 7 h16)
    (cut7_1_8_us r 4 h10)
    (cut7_10_8_up r 1 h19)
    (cut7_8_z_10p r 8 h18)
    (cut7_4_8_us r 7 h6)
    (cut4_1_7_us r 4 h12)
    (cut4_10_7_us r 1 h8)
    (cut4_8_7_10s r h5)
    (cut4_7_z_8s r 7 h7)

theorem seed26608 (r : Model) : Yes (asgn r) (seeds 26608) :=
  moveClause r 26608 (sparseMask 0x5501a702ae02d407bb0848085608ec0905096809cc09d00a4d317f31f7381338b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7477 r) rfl
  let h7 := neg h (eq6695 r) rfl
  let h8 := neg h (eq6635 r) rfl
  let h9 := pos h (eq344 r) rfl
  let h10 := pos h (eq363 r) rfl
  let h11 := pos h (eq1061 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1255 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 8 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_9_us r 1 h7)
    (cut1_8_9_10s r h5)
    (cut1_7_9_8s r h6)
    (cut1_9_z_7s r 9 h8)
    (cut10_1_z_up r 1 9)
    (cut10_8_z_up r 1 10)
    (cut10_7_z_up r 1 8)
    (cut10_9_z_up r 1 7)
    (cut8_1_10_9p r )
    (cut8_10_z_up r 10 1 h16)
    (cut8_7_10_up r 8 h11)
    (cut8_9_10_up r 7)
    (cut7_1_8_9p r h9)
    (cut7_10_8_up r 1 h15)
    (cut7_8_z_10p r 8 h13)
    (cut7_9_8_up r 7 h14)
    (cut9_1_z_up r 7 9 h10)
    (cut9_10_z_up r 7 1)
    (cut9_8_z_10p r 7)
    (cut9_7_z_up r 7 8 h12)

theorem seed26609 (r : Model) : Yes (asgn r) (seeds 26609) :=
  moveClause r 26609 (sparseMask 0x2c002d4030b03e208790909099109d00a4d0a5f31bb31bd31f93223327f328138c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1226 r) rfl
  let h13 := pos h (eq353 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h12)
    (cut1_8_z_10s r 2 h8)
    (cut1_9_z_8s r 2 h11)
    (cut1_2_z_9s r 2 h7)
    (cut10_1_z_up r 1 2)
    (cut10_8_z_up r 1 10)
    (cut10_9_z_up r 1 8)
    (cut10_2_z_up r 1 9)
    (cut8_1_10_up r 2 h13)
    (cut8_10_z_up r 10 1 h16)
    (cut8_9_10_up r 8)
    (cut8_2_10_9p r )
    (cut9_1_z_up r 8 2 h14)
    (cut9_10_z_up r 8 1)
    (cut9_8_z_10p r 8)
    (cut9_2_z_up r 8 9 h15)
    (cut2_1_9_us r 2 h6)
    (cut2_10_9_us r 1 h9)
    (cut2_8_9_10s r h5)
    (cut2_9_z_8s r 9 h10)

theorem seed26610 (r : Model) : Yes (asgn r) (seeds 26610) :=
  moveClause r 26610 (sparseMask 0x2c002d4041904ea08790909099109d00a4d0ac331bb31c731cb3223327b329538d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq6774 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1226 r) rfl
  let h13 := pos h (eq353 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h12)
    (cut1_8_z_10s r 3 h8)
    (cut1_9_z_8s r 3 h11)
    (cut1_3_z_9s r 3 h10)
    (cut10_1_z_up r 1 3)
    (cut10_8_z_up r 1 10)
    (cut10_9_z_up r 1 8)
    (cut10_3_z_up r 1 9)
    (cut8_1_10_up r 3 h13)
    (cut8_10_z_up r 10 1 h16)
    (cut8_9_10_up r 8)
    (cut8_3_10_9p r )
    (cut9_1_z_up r 8 3 h14)
    (cut9_10_z_up r 8 1)
    (cut9_8_z_10p r 8)
    (cut9_3_z_up r 8 9 h15)
    (cut3_1_9_us r 3 h9)
    (cut3_10_9_us r 1 h6)
    (cut3_8_9_10s r h5)
    (cut3_9_z_8s r 9 h7)

theorem seed26611 (r : Model) : Yes (asgn r) (seeds 26611) :=
  moveClause r 26611 (sparseMask 0x1e502c002d406f9079e087908de090909d00a4d314b31df31e333f13403361f364b) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7249 r) rfl
  let h6 := neg h (eq7227 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6685 r) rfl
  let h10 := neg h (eq6683 r) rfl
  let h11 := neg h (eq6609 r) rfl
  let h12 := pos h (eq353 r) rfl
  let h13 := pos h (eq363 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1136 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_6_us r 1 h11)
    (cut1_8_6_10s r h5)
    (cut1_9_6_8s r h6)
    (cut1_6_z_9s r 6 h10)
    (cut10_1_z_up r 1 6)
    (cut10_8_z_up r 1 10)
    (cut10_9_z_up r 1 8)
    (cut10_6_z_up r 1 9)
    (cut8_1_10_up r 6 h12)
    (cut8_10_z_up r 10 1 h16)
    (cut8_9_10_up r 8)
    (cut8_6_10_9p r )
    (cut9_1_z_up r 8 6 h13)
    (cut9_10_z_up r 8 1)
    (cut9_8_z_10p r 8)
    (cut9_6_z_up r 8 9 h14)
    (cut6_1_9_us r 6 h9)
    (cut6_10_9_us r 1 h7)
    (cut6_8_9_10p r h15)
    (cut6_9_z_8s r 9 h8)

theorem seed26612 (r : Model) : Yes (asgn r) (seeds 26612) :=
  moveClause r 26612 (sparseMask 0x1eb02c002d407c1085608790909096809ca09d00a4d318931e731eb37233753) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7381 r) rfl
  let h6 := neg h (eq7357 r) rfl
  let h7 := neg h (eq6689 r) rfl
  let h8 := neg h (eq6687 r) rfl
  let h9 := neg h (eq6640 r) rfl
  let h10 := pos h (eq353 r) rfl
  let h11 := pos h (eq363 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1205 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 1 10 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_7_us r 1 h9)
    (cut1_8_7_10s r h5)
    (cut1_9_7_8s r h6)
    (cut1_7_z_9s r 7 h8)
    (cut10_1_z_up r 1 7)
    (cut10_8_z_up r 1 10)
    (cut10_9_z_up r 1 8)
    (cut10_7_z_up r 1 9)
    (cut8_1_10_up r 7 h10)
    (cut8_10_z_up r 10 1 h15)
    (cut8_9_10_up r 8)
    (cut8_7_10_9p r )
    (cut9_1_z_up r 8 7 h11)
    (cut9_10_z_up r 8 1)
    (cut9_8_z_10p r 8)
    (cut9_7_z_up r 8 9 h12)
    (cut7_1_9_us r 7 h7)
    (cut7_10_9_up r 1 h14)
    (cut7_8_9_10p r )
    (cut7_9_z_8p r 9 h13)

theorem seed26613 (r : Model) : Yes (asgn r) (seeds 26613) :=
  moveClause r 26613 (sparseMask 0x245030b043f090f099109a90a4d0a6d0ac331c931cd31f932273229327f328132ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1336 r) rfl
  let h5 := neg h (eq6786 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  fiveTest r.q 1 10 9 2 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_z_us r 3 1 h14)
    (cut1_9_z_10s r 3 h9)
    (cut1_2_z_9s r 3 h7)
    (cut1_3_z_us r 3 2 h15)
    (cut10_1_z_up r 1 3)
    (cut10_9_z_up r 1 10)
    (cut10_2_z_up r 1 9)
    (cut10_3_z_up r 1 2)
    (cut9_1_10_up r 3)
    (cut9_10_z_up r 10 1)
    (cut9_2_10_up r 9)
    (cut9_3_10_up r 2)
    (cut2_1_9_us r 3 h6)
    (cut2_10_9_us r 1 h10)
    (cut2_9_z_10s r 9 h8)
    (cut2_3_9_us r 2 h12)
    (cut3_1_z_us r 2 3 h16)
    (cut3_10_z_us r 2 1 h13)
    (cut3_9_z_10s r 2 h5)
    (cut3_2_z_9s r 2 h11)

theorem seed26614 (r : Model) : Yes (asgn r) (seeds 26614) :=
  moveClause r 26614 (sparseMask 0x267030b0547090f099109b50a4d0a7d0b2531d131d531f932273229327f32813301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq309 r) rfl
  fiveTest r.q 1 10 9 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_z_us r 4 1 h14)
    (cut1_9_z_10s r 4 h9)
    (cut1_2_z_9s r 4 h7)
    (cut1_4_z_us r 4 2 h15)
    (cut10_1_z_up r 1 4)
    (cut10_9_z_up r 1 10)
    (cut10_2_z_up r 1 9)
    (cut10_4_z_up r 1 2)
    (cut9_1_10_up r 4)
    (cut9_10_z_up r 10 1)
    (cut9_2_10_up r 9)
    (cut9_4_10_up r 2)
    (cut2_1_9_us r 4 h6)
    (cut2_10_9_us r 1 h10)
    (cut2_9_z_10s r 9 h8)
    (cut2_4_9_us r 2 h12)
    (cut4_1_z_us r 2 4 h16)
    (cut4_10_z_us r 2 1 h13)
    (cut4_9_z_10s r 2 h5)
    (cut4_2_z_9s r 2 h11)

theorem seed26615 (r : Model) : Yes (asgn r) (seeds 26615) :=
  moveClause r 26615 (sparseMask 0x3701bd0299030b071909c70a4d0a97314b31e131e531f93229341136233625364d) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7250 r) rfl
  let h6 := neg h (eq7230 r) rfl
  let h7 := neg h (eq7229 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  fiveTestAlt r.q 1 10 9 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_6_us r 1 h13)
    (cut1_9_6_10s r h5)
    (cut1_2_6_9s r h7)
    (cut1_6_z_us r 6 2 h15)
    (cut10_1_z_up r 1 6)
    (cut10_9_z_up r 1 10)
    (cut10_2_z_up r 1 9)
    (cut10_6_z_up r 1 2)
    (cut9_1_10_up r 6)
    (cut9_10_z_up r 10 1)
    (cut9_2_10_up r 9)
    (cut9_6_10_up r 2)
    (cut2_1_9_6s r h6)
    (cut2_10_9_us r 1 h10)
    (cut2_9_z_10s r 9 h9)
    (cut2_6_9_us r 2 h12)
    (cut6_1_z_us r 2 6 h16)
    (cut6_10_z_us r 2 1 h14)
    (cut6_9_z_10s r 2 h8)
    (cut6_2_z_9s r 2 h11)

theorem seed26616 (r : Model) : Yes (asgn r) (seeds 26616) :=
  moveClause r 26616 (sparseMask 0x4b01bd02c3030b03d0088f09d00a4d0aa931c331f131f9322937ff3801382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1366 r) rfl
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
  fiveTestAlt r.q 1 10 9 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h11)
    (cut1_9_8_10s r h5)
    (cut1_2_8_9s r h7)
    (cut1_8_z_us r 8 2 h12)
    (cut10_1_z_up r 1 8)
    (cut10_9_z_up r 1 10)
    (cut10_2_z_up r 1 9)
    (cut10_8_z_up r 1 2)
    (cut9_1_10_up r 8)
    (cut9_10_z_up r 10 1)
    (cut9_2_10_up r 9)
    (cut9_8_10_up r 2)
    (cut2_1_9_8s r h6)
    (cut2_10_9_us r 1 h9)
    (cut2_9_z_10s r 9 h8)
    (cut2_8_9_us r 2 h10)
    (cut8_1_z_us r 2 8 h13)
    (cut8_10_z_up r 2 1 h15)
    (cut8_9_z_10p r 2)
    (cut8_2_z_9p r 2 h14)

theorem seed26617 (r : Model) : Yes (asgn r) (seeds 26617) :=
  moveClause r 26617 (sparseMask 0x22303310419090f0991099d0a4d0a5f0ad131c731c931cb31cd32273229329532ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1386 r) rfl
  let h5 := neg h (eq6786 r) rfl
  let h6 := neg h (eq6774 r) rfl
  let h7 := neg h (eq6720 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6674 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6672 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq410 r) rfl
  let h16 := neg h (eq275 r) rfl
  fiveTest r.q 1 10 9 3 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h14)
    (cut1_9_z_10s r 2 h8)
    (cut1_3_z_9s r 2 h12)
    (cut1_2_z_us r 2 3 h15)
    (cut10_1_z_up r 1 2)
    (cut10_9_z_up r 1 10)
    (cut10_3_z_up r 1 9)
    (cut10_2_z_up r 1 3)
    (cut9_1_10_up r 2)
    (cut9_10_z_up r 10 1)
    (cut9_3_10_up r 9)
    (cut9_2_10_up r 3)
    (cut3_1_9_us r 2 h10)
    (cut3_10_9_us r 1 h6)
    (cut3_9_z_10s r 9 h5)
    (cut3_2_9_us r 3 h9)
    (cut2_1_z_us r 3 2 h16)
    (cut2_10_z_us r 3 1 h13)
    (cut2_9_z_10s r 3 h7)
    (cut2_3_z_9s r 3 h11)

theorem seed26618 (r : Model) : Yes (asgn r) (seeds 26618) :=
  moveClause r 26618 (sparseMask 0x26704190547090f099109b50a4d0adf0b2531c731cb322732833285329532ad3301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq677 r) rfl
  let h16 := neg h (eq309 r) rfl
  fiveTest r.q 1 10 9 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_z_us r 4 1 h14)
    (cut1_9_z_10s r 4 h10)
    (cut1_3_z_9s r 4 h12)
    (cut1_4_z_us r 4 3 h15)
    (cut10_1_z_up r 1 4)
    (cut10_9_z_up r 1 10)
    (cut10_3_z_up r 1 9)
    (cut10_4_z_up r 1 3)
    (cut9_1_10_up r 4)
    (cut9_10_z_up r 10 1)
    (cut9_3_10_up r 9)
    (cut9_4_10_up r 3)
    (cut3_1_9_us r 4 h11)
    (cut3_10_9_us r 1 h7)
    (cut3_9_z_10s r 9 h6)
    (cut3_4_9_us r 3 h9)
    (cut4_1_z_us r 3 4 h16)
    (cut4_10_z_us r 3 1 h13)
    (cut4_9_z_10s r 3 h5)
    (cut4_3_z_9s r 3 h8)

theorem seed26619 (r : Model) : Yes (asgn r) (seeds 26619) :=
  moveClause r 26619 (sparseMask 0x2d01bd02810419063d09bf0a4d0aed310b32873289329532ad339b351f35213541) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7116 r) rfl
  let h6 := neg h (eq7100 r) rfl
  let h7 := neg h (eq7099 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq800 r) rfl
  let h16 := neg h (eq322 r) rfl
  fiveTestAlt r.q 1 10 9 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_5_us r 1 h13)
    (cut1_9_5_10s r h5)
    (cut1_3_5_9s r h7)
    (cut1_5_z_us r 5 3 h15)
    (cut10_1_z_up r 1 5)
    (cut10_9_z_up r 1 10)
    (cut10_3_z_up r 1 9)
    (cut10_5_z_up r 1 3)
    (cut9_1_10_up r 5)
    (cut9_10_z_up r 10 1)
    (cut9_3_10_up r 9)
    (cut9_5_10_up r 3)
    (cut3_1_9_5s r h6)
    (cut3_10_9_us r 1 h10)
    (cut3_9_z_10s r 9 h9)
    (cut3_5_9_us r 3 h12)
    (cut5_1_z_us r 3 5 h16)
    (cut5_10_z_us r 3 1 h14)
    (cut5_9_z_10s r 3 h8)
    (cut5_3_z_9s r 3 h11)

theorem seed26620 (r : Model) : Yes (asgn r) (seeds 26620) :=
  moveClause r 26620 (sparseMask 0x3701bd02990419071909c70a4d0af9314b328b328d329532ad341136273629364d) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7250 r) rfl
  let h6 := neg h (eq7232 r) rfl
  let h7 := neg h (eq7231 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6770 r) rfl
  let h12 := neg h (eq6769 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq910 r) rfl
  let h16 := neg h (eq334 r) rfl
  fiveTestAlt r.q 1 10 9 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_6_us r 1 h13)
    (cut1_9_6_10s r h5)
    (cut1_3_6_9s r h7)
    (cut1_6_z_us r 6 3 h15)
    (cut10_1_z_up r 1 6)
    (cut10_9_z_up r 1 10)
    (cut10_3_z_up r 1 9)
    (cut10_6_z_up r 1 3)
    (cut9_1_10_up r 6)
    (cut9_10_z_up r 10 1)
    (cut9_3_10_up r 9)
    (cut9_6_10_up r 3)
    (cut3_1_9_6s r h6)
    (cut3_10_9_us r 1 h10)
    (cut3_9_z_10s r 9 h9)
    (cut3_6_9_us r 3 h12)
    (cut6_1_z_us r 3 6 h16)
    (cut6_10_z_us r 3 1 h14)
    (cut6_9_z_10s r 3 h8)
    (cut6_3_z_9s r 3 h11)

theorem seed26621 (r : Model) : Yes (asgn r) (seeds 26621) :=
  moveClause r 26621 (sparseMask 0x4101bd02af041907df096609cd0a4d0b033189328f3291329532ad372b372d3755) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7382 r) rfl
  let h6 := neg h (eq7362 r) rfl
  let h7 := neg h (eq7361 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 1 10 9 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_7_us r 1 h12)
    (cut1_9_7_10s r h5)
    (cut1_3_7_9s r h7)
    (cut1_7_z_us r 7 3 h14)
    (cut10_1_z_up r 1 7)
    (cut10_9_z_up r 1 10)
    (cut10_3_z_up r 1 9)
    (cut10_7_z_up r 1 3)
    (cut9_1_10_up r 7)
    (cut9_10_z_up r 10 1)
    (cut9_3_10_up r 9)
    (cut9_7_10_up r 3)
    (cut3_1_9_7s r h6)
    (cut3_10_9_us r 1 h9)
    (cut3_9_z_10s r 9 h8)
    (cut3_7_9_us r 3 h11)
    (cut7_1_z_us r 3 7 h15)
    (cut7_10_z_us r 3 1 h13)
    (cut7_9_z_10p r 3 h16)
    (cut7_3_z_9s r 3 h10)

theorem seed26622 (r : Model) : Yes (asgn r) (seeds 26622) :=
  moveClause r 26622 (sparseMask 0x4b01bd02c3041904d8088f09d00a4d0b0b31c33293329532ad38033805382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq7470 r) rfl
  let h7 := neg h (eq7469 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1097 r) rfl
  let h13 := neg h (eq355 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 9 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h11)
    (cut1_9_8_10s r h5)
    (cut1_3_8_9s r h7)
    (cut1_8_z_us r 8 3 h12)
    (cut10_1_z_up r 1 8)
    (cut10_9_z_up r 1 10)
    (cut10_3_z_up r 1 9)
    (cut10_8_z_up r 1 3)
    (cut9_1_10_up r 8)
    (cut9_10_z_up r 10 1)
    (cut9_3_10_up r 9)
    (cut9_8_10_up r 3)
    (cut3_1_9_8s r h6)
    (cut3_10_9_us r 1 h9)
    (cut3_9_z_10s r 9 h8)
    (cut3_8_9_us r 3 h10)
    (cut8_1_z_us r 3 8 h13)
    (cut8_10_z_up r 3 1 h15)
    (cut8_9_z_10p r 3)
    (cut8_3_z_9p r 3 h14)

theorem seed26623 (r : Model) : Yes (asgn r) (seeds 26623) :=
  moveClause r 26623 (sparseMask 0x245043f0521090f099109a90a4d0ac30b4131cf31d332273283328532ad32f13301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6828 r) rfl
  let h6 := neg h (eq6820 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq545 r) rfl
  let h16 := neg h (eq292 r) rfl
  fiveTest r.q 1 10 9 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h14)
    (cut1_9_z_10s r 3 h10)
    (cut1_4_z_9s r 3 h12)
    (cut1_3_z_us r 3 4 h15)
    (cut10_1_z_up r 1 3)
    (cut10_9_z_up r 1 10)
    (cut10_4_z_up r 1 9)
    (cut10_3_z_up r 1 4)
    (cut9_1_10_up r 3)
    (cut9_10_z_up r 10 1)
    (cut9_4_10_up r 9)
    (cut9_3_10_up r 4)
    (cut4_1_9_us r 3 h11)
    (cut4_10_9_us r 1 h6)
    (cut4_9_z_10s r 9 h5)
    (cut4_3_9_us r 4 h8)
    (cut3_1_z_us r 4 3 h16)
    (cut3_10_z_us r 4 1 h13)
    (cut3_9_z_10s r 4 h7)
    (cut3_4_z_9s r 4 h9)

theorem seed26624 (r : Model) : Yes (asgn r) (seeds 26624) :=
  moveClause r 26624 (sparseMask 0x1eb02af052107df090f096609cd0a4d0b63318932eb32ed32f13301372f37313755) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7382 r) rfl
  let h6 := neg h (eq7364 r) rfl
  let h7 := neg h (eq7363 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6817 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 1 10 9 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_7_us r 1 h12)
    (cut1_9_7_10s r h5)
    (cut1_4_7_9s r h7)
    (cut1_7_z_us r 7 4 h14)
    (cut10_1_z_up r 1 7)
    (cut10_9_z_up r 1 10)
    (cut10_4_z_up r 1 9)
    (cut10_7_z_up r 1 4)
    (cut9_1_10_up r 7)
    (cut9_10_z_up r 10 1)
    (cut9_4_10_up r 9)
    (cut9_7_10_up r 4)
    (cut4_1_9_7s r h6)
    (cut4_10_9_us r 1 h9)
    (cut4_9_z_10s r 9 h8)
    (cut4_7_9_us r 4 h11)
    (cut7_1_z_us r 4 7 h15)
    (cut7_10_z_us r 4 1 h13)
    (cut7_9_z_10p r 4 h16)
    (cut7_4_z_9s r 4 h10)

theorem seed26625 (r : Model) : Yes (asgn r) (seeds 26625) :=
  moveClause r 26625 (sparseMask 0x4101bd02af052107df096609cd0a4d0b63318932eb32ed32f13301372f37313755) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7382 r) rfl
  let h6 := neg h (eq7364 r) rfl
  let h7 := neg h (eq7363 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6817 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 1 10 9 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_7_us r 1 h12)
    (cut1_9_7_10s r h5)
    (cut1_4_7_9s r h7)
    (cut1_7_z_us r 7 4 h14)
    (cut10_1_z_up r 1 7)
    (cut10_9_z_up r 1 10)
    (cut10_4_z_up r 1 9)
    (cut10_7_z_up r 1 4)
    (cut9_1_10_up r 7)
    (cut9_10_z_up r 10 1)
    (cut9_4_10_up r 9)
    (cut9_7_10_up r 4)
    (cut4_1_9_7s r h6)
    (cut4_10_9_us r 1 h9)
    (cut4_9_z_10s r 9 h8)
    (cut4_7_9_us r 4 h11)
    (cut7_1_z_us r 4 7 h15)
    (cut7_10_z_us r 4 1 h13)
    (cut7_9_z_10p r 4 h16)
    (cut7_4_z_9s r 4 h10)

theorem seed26626 (r : Model) : Yes (asgn r) (seeds 26626) :=
  moveClause r 26626 (sparseMask 0x4b01bd02c3052105da088f09d00a4d0b6b31c332ef32f1330138073809382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq7472 r) rfl
  let h7 := neg h (eq7471 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6819 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1097 r) rfl
  let h13 := neg h (eq355 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 9 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h11)
    (cut1_9_8_10s r h5)
    (cut1_4_8_9s r h7)
    (cut1_8_z_us r 8 4 h12)
    (cut10_1_z_up r 1 8)
    (cut10_9_z_up r 1 10)
    (cut10_4_z_up r 1 9)
    (cut10_8_z_up r 1 4)
    (cut9_1_10_up r 8)
    (cut9_10_z_up r 10 1)
    (cut9_4_10_up r 9)
    (cut9_8_10_up r 4)
    (cut4_1_9_8s r h6)
    (cut4_10_9_us r 1 h9)
    (cut4_9_z_10s r 9 h8)
    (cut4_8_9_us r 4 h10)
    (cut8_1_z_us r 4 8 h13)
    (cut8_10_z_up r 4 1 h15)
    (cut8_9_z_10p r 4)
    (cut8_4_z_9p r 4 h14)

theorem seed26627 (r : Model) : Yes (asgn r) (seeds 26627) :=
  moveClause r 26627 (sparseMask 0x2f3061b090f09910a4d0a5f310d31d731d931db31dd3227322b322d3387339b3591) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7156 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6722 r) rfl
  let h9 := neg h (eq6721 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6679 r) rfl
  let h15 := neg h (eq6578 r) rfl
  let h16 := neg h (eq1226 r) rfl
  fiveTest r.q 1 10 9 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h16)
    (cut1_9_z_10s r 2 h10)
    (cut1_5_z_9s r 2 h14)
    (cut1_2_z_5s r 2 h9)
    (cut10_1_z_up r 1 2)
    (cut10_9_z_up r 1 10)
    (cut10_5_z_up r 1 9)
    (cut10_2_z_up r 1 5)
    (cut9_1_10_up r 2)
    (cut9_10_z_up r 10 1)
    (cut9_5_10_up r 9)
    (cut9_2_10_up r 5)
    (cut5_1_9_us r 2 h12)
    (cut5_10_9_us r 1 h7)
    (cut5_9_z_10s r 9 h6)
    (cut5_2_9_us r 5 h11)
    (cut2_1_5_us r 2 h8)
    (cut2_10_5_us r 1 h15)
    (cut2_9_5_10s r h5)
    (cut2_5_z_9s r 5 h13)

theorem seed26628 (r : Model) : Yes (asgn r) (seeds 26628) :=
  moveClause r 26628 (sparseMask 0x401061b090f09910a4d0ac330cf30d331d731db3227323b328732893387339b35cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7186 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1226 r) rfl
  fiveTest r.q 1 10 9 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h16)
    (cut1_9_z_10s r 3 h11)
    (cut1_5_z_9s r 3 h13)
    (cut1_3_z_5s r 3 h15)
    (cut10_1_z_up r 1 3)
    (cut10_9_z_up r 1 10)
    (cut10_5_z_up r 1 9)
    (cut10_3_z_up r 1 5)
    (cut9_1_10_up r 3)
    (cut9_10_z_up r 10 1)
    (cut9_5_10_up r 9)
    (cut9_3_10_up r 5)
    (cut5_1_9_us r 3 h12)
    (cut5_10_9_us r 1 h7)
    (cut5_9_z_10s r 9 h6)
    (cut5_3_9_us r 5 h8)
    (cut3_1_5_us r 3 h14)
    (cut3_10_5_us r 1 h10)
    (cut3_9_5_10s r h5)
    (cut3_5_z_9s r 5 h9)

theorem seed26629 (r : Model) : Yes (asgn r) (seeds 26629) :=
  moveClause r 26629 (sparseMask 0x2f906f9090f09910a4d0a5f314d31df31e131e331e53227323d323f340334113695) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6683 r) rfl
  let h15 := neg h (eq6610 r) rfl
  let h16 := neg h (eq1226 r) rfl
  fiveTest r.q 1 10 9 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h16)
    (cut1_9_z_10s r 2 h10)
    (cut1_6_z_9s r 2 h14)
    (cut1_2_z_6s r 2 h9)
    (cut10_1_z_up r 1 2)
    (cut10_9_z_up r 1 10)
    (cut10_6_z_up r 1 9)
    (cut10_2_z_up r 1 6)
    (cut9_1_10_up r 2)
    (cut9_10_z_up r 10 1)
    (cut9_6_10_up r 9)
    (cut9_2_10_up r 6)
    (cut6_1_9_us r 2 h12)
    (cut6_10_9_us r 1 h7)
    (cut6_9_z_10s r 9 h6)
    (cut6_2_9_us r 6 h11)
    (cut2_1_6_us r 2 h8)
    (cut2_10_6_us r 1 h15)
    (cut2_9_6_10s r h5)
    (cut2_6_z_9s r 6 h13)

theorem seed26630 (r : Model) : Yes (asgn r) (seeds 26630) :=
  moveClause r 26630 (sparseMask 0x4101bd02af06f907b5096609cd0a4d312d318933f933fb34033411373737393755) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7382 r) rfl
  let h6 := neg h (eq7368 r) rfl
  let h7 := neg h (eq7367 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6953 r) rfl
  let h11 := neg h (eq6952 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq6594 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 1 10 9 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_7_us r 1 h12)
    (cut1_9_7_10s r h5)
    (cut1_6_7_9s r h7)
    (cut1_7_z_6s r 7 h13)
    (cut10_1_z_up r 1 7)
    (cut10_9_z_up r 1 10)
    (cut10_6_z_up r 1 9)
    (cut10_7_z_up r 1 6)
    (cut9_1_10_up r 7)
    (cut9_10_z_up r 10 1)
    (cut9_6_10_up r 9)
    (cut9_7_10_up r 6)
    (cut6_1_9_7s r h6)
    (cut6_10_9_us r 1 h9)
    (cut6_9_z_10s r 9 h8)
    (cut6_7_9_us r 6 h11)
    (cut7_1_z_us r 6 7 h15)
    (cut7_10_z_us r 6 1 h14)
    (cut7_9_z_10p r 6 h16)
    (cut7_6_z_9s r 6 h10)

theorem seed26631 (r : Model) : Yes (asgn r) (seeds 26631) :=
  moveClause r 26631 (sparseMask 0x4b01bd02c306f90790086909d00a4d313731c333ff34033411380f3811382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq7476 r) rfl
  let h7 := neg h (eq7475 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6955 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6599 r) rfl
  let h13 := neg h (eq355 r) rfl
  let h14 := pos h (eq969 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 10 9 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_10_8_us r 1 h11)
    (cut1_9_8_10s r h5)
    (cut1_6_8_9s r h7)
    (cut1_8_z_6s r 8 h12)
    (cut10_1_z_up r 1 8)
    (cut10_9_z_up r 1 10)
    (cut10_6_z_up r 1 9)
    (cut10_8_z_up r 1 6)
    (cut9_1_10_up r 8)
    (cut9_10_z_up r 10 1)
    (cut9_6_10_up r 9)
    (cut9_8_10_up r 6)
    (cut6_1_9_8s r h6)
    (cut6_10_9_us r 1 h9)
    (cut6_9_z_10s r 9 h8)
    (cut6_8_9_us r 6 h10)
    (cut8_1_z_us r 6 8 h13)
    (cut8_10_z_up r 6 1 h15)
    (cut8_9_z_10p r 6)
    (cut8_6_z_9p r 6 h14)

theorem seed26632 (r : Model) : Yes (asgn r) (seeds 26632) :=
  moveClause r 26632 (sparseMask 0x2ff07c1090f0966099109ca0a4d0a5f318b31e731e931eb31ed3227325132533791) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq6741 r) rfl
  let h7 := neg h (eq6740 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 1 10 9 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 2 1 h14)
    (cut1_9_z_10s r 2 h8)
    (cut1_7_z_9s r 2 h12)
    (cut1_2_z_7s r 2 h7)
    (cut10_1_z_up r 1 2)
    (cut10_9_z_up r 1 10)
    (cut10_7_z_up r 1 9)
    (cut10_2_z_up r 1 7)
    (cut9_1_10_up r 2)
    (cut9_10_z_up r 10 1)
    (cut9_7_10_up r 9)
    (cut9_2_10_up r 7)
    (cut7_1_9_us r 2 h10)
    (cut7_10_9_up r 1 h16)
    (cut7_9_z_10p r 9 h15)
    (cut7_2_9_us r 7 h9)
    (cut2_1_7_us r 2 h6)
    (cut2_10_7_us r 1 h13)
    (cut2_9_7_10s r h5)
    (cut2_7_z_9s r 7 h11)

theorem seed26633 (r : Model) : Yes (asgn r) (seeds 26633) :=
  moveClause r 26633 (sparseMask 0x40d07c1090f0966099109ca0a4d0ac33151315531e731eb32273265328f329137c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 1 10 9 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 3 1 h14)
    (cut1_9_z_10s r 3 h9)
    (cut1_7_z_9s r 3 h11)
    (cut1_3_z_7s r 3 h13)
    (cut10_1_z_up r 1 3)
    (cut10_9_z_up r 1 10)
    (cut10_7_z_up r 1 9)
    (cut10_3_z_up r 1 7)
    (cut9_1_10_up r 3)
    (cut9_10_z_up r 10 1)
    (cut9_7_10_up r 9)
    (cut9_3_10_up r 7)
    (cut7_1_9_us r 3 h10)
    (cut7_10_9_up r 1 h16)
    (cut7_9_z_10p r 9 h15)
    (cut7_3_9_us r 7 h6)
    (cut3_1_7_us r 3 h12)
    (cut3_10_7_us r 1 h8)
    (cut3_9_7_10s r h5)
    (cut3_7_z_9s r 7 h7)

theorem seed26634 (r : Model) : Yes (asgn r) (seeds 26634) :=
  moveClause r 26634 (sparseMask 0x51507c1090f0966099109ca0a4d0b253159315d31e731eb322732d132eb32ed37e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7454 r) rfl
  let h6 := neg h (eq6818 r) rfl
  let h7 := neg h (eq6817 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 1 10 9 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h14)
    (cut1_9_z_10s r 4 h9)
    (cut1_7_z_9s r 4 h11)
    (cut1_4_z_7s r 4 h13)
    (cut10_1_z_up r 1 4)
    (cut10_9_z_up r 1 10)
    (cut10_7_z_up r 1 9)
    (cut10_4_z_up r 1 7)
    (cut9_1_10_up r 4)
    (cut9_10_z_up r 10 1)
    (cut9_7_10_up r 9)
    (cut9_4_10_up r 7)
    (cut7_1_9_us r 4 h10)
    (cut7_10_9_up r 1 h16)
    (cut7_9_z_10p r 9 h15)
    (cut7_4_9_us r 7 h6)
    (cut4_1_7_us r 4 h12)
    (cut4_10_7_us r 1 h8)
    (cut4_9_7_10s r h5)
    (cut4_7_z_9s r 7 h7)

theorem seed26635 (r : Model) : Yes (asgn r) (seeds 26635) :=
  moveClause r 26635 (sparseMask 0x1e506ed07c1090f095e096609ca0a4d314b3169316d31eb33e733f933fb3633364d) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7250 r) rfl
  let h6 := neg h (eq7237 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6626 r) rfl
  let h12 := neg h (eq6624 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := pos h (eq1200 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 1 10 9 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_6_us r 1 h13)
    (cut1_9_6_10s r h5)
    (cut1_7_6_9s r h6)
    (cut1_6_z_7s r 6 h12)
    (cut10_1_z_up r 1 6)
    (cut10_9_z_up r 1 10)
    (cut10_7_z_up r 1 9)
    (cut10_6_z_up r 1 7)
    (cut9_1_10_up r 6)
    (cut9_10_z_up r 10 1)
    (cut9_7_10_up r 9)
    (cut9_6_10_up r 7)
    (cut7_1_9_us r 6 h10)
    (cut7_10_9_up r 1 h16)
    (cut7_9_z_10p r 9 h15)
    (cut7_6_9_us r 7 h7)
    (cut6_1_7_us r 6 h11)
    (cut6_10_7_us r 1 h9)
    (cut6_9_7_10p r h14)
    (cut6_7_z_9s r 7 h8)

theorem seed26636 (r : Model) : Yes (asgn r) (seeds 26636) :=
  moveClause r 26636 (sparseMask 0x2c2051b05da0873090f09910a4d0b253197319b31ef322732e132ef388d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7538 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6647 r) rfl
  let h12 := neg h (eq1226 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq750 r) rfl
  fiveTest r.q 1 10 9 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_10_z_us r 4 1 h12)
    (cut1_9_z_10s r 4 h8)
    (cut1_8_z_9s r 4 h9)
    (cut1_4_z_8s r 4 h11)
    (cut10_1_z_up r 1 4)
    (cut10_9_z_up r 1 10)
    (cut10_8_z_up r 1 9)
    (cut10_4_z_up r 1 8)
    (cut9_1_10_up r 4)
    (cut9_10_z_up r 10 1)
    (cut9_8_10_up r 9)
    (cut9_4_10_up r 8)
    (cut8_1_9_up r 4 h13)
    (cut8_10_9_up r 1)
    (cut8_9_z_10p r 9)
    (cut8_4_9_up r 8 h14)
    (cut4_1_8_us r 4 h10)
    (cut4_10_8_us r 1 h7)
    (cut4_9_8_10s r h5)
    (cut4_8_z_9s r 8 h6)

theorem seed26637 (r : Model) : Yes (asgn r) (seeds 26637) :=
  moveClause r 26637 (sparseMask 0x311047d04c5057f05c70807081b097909cd0a6d0adf0b63318b31fd320132053209321d3221326532d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq6804 r) rfl
  let h6 := neg h (eq6750 r) rfl
  let h7 := neg h (eq6716 r) rfl
  let h8 := neg h (eq6714 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq705 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq576 r) rfl
  fiveTest r.q 2 3 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h12)
    (cut2_4_10_us r 3 h10)
    (cut2_7_10_us r 4 h8)
    (cut2_10_z_7s r 10 h13)
    (cut3_2_z_10s r 2 h11)
    (cut3_4_z_us r 2 3 h18)
    (cut3_7_z_us r 2 4 h16)
    (cut3_10_z_7s r 2 h6)
    (cut4_2_z_10s r 3 h9)
    (cut4_3_z_us r 3 2 h20)
    (cut4_7_z_us r 3 4 h15)
    (cut4_10_z_7s r 3 h5)
    (cut7_2_z_10s r 4 h7)
    (cut7_3_z_us r 4 2 h19)
    (cut7_4_z_us r 4 3 h17)
    (cut7_10_z_us r 4 7 h14)
    (cut10_2_z_up r 7 10)
    (cut10_3_z_up r 7 2)
    (cut10_4_z_up r 7 3)
    (cut10_7_z_up r 7 4)

theorem seed26638 (r : Model) : Yes (asgn r) (seeds 26638) :=
  moveClause r 26638 (sparseMask 0x2f303e2047d04ea057f05ec061b06d0093d094b09570a6d0adf0b7130d130d530d930dd310331d931dd3287328932e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6768 r) rfl
  let h8 := neg h (eq6767 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6573 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq6550 r) rfl
  let h15 := neg h (eq6548 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 2 3 4 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_5_us r 2 h15)
    (cut2_4_5_us r 3 h13)
    (cut2_9_5_us r 4 h11)
    (cut2_5_z_9s r 5 h10)
    (cut3_2_z_5s r 2 h14)
    (cut3_4_z_us r 2 3 h19)
    (cut3_9_z_us r 2 4 h18)
    (cut3_5_z_9s r 2 h8)
    (cut4_2_z_5s r 3 h12)
    (cut4_3_z_us r 3 2 h20)
    (cut4_9_z_us r 3 4 h17)
    (cut4_5_z_9s r 3 h6)
    (cut9_2_z_up r 4 5 h21)
    (cut9_3_z_up r 4 2 h22)
    (cut9_4_z_up r 4 3 h23)
    (cut9_5_z_up r 4 9 h24)
    (cut5_2_9_us r 5 h9)
    (cut5_3_9_us r 2 h7)
    (cut5_4_9_us r 3 h5)
    (cut5_9_z_us r 9 4 h16)

theorem seed26639 (r : Model) : Yes (asgn r) (seeds 26639) :=
  moveClause r 26639 (sparseMask 0x2ff03bd049704c50509059905c7066d068506af07f30807082d0a6d0aed0b633153315731633167322f323132b135573559) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7128 r) rfl
  let h6 := neg h (eq7127 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6623 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 3 5 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_7_us r 2 h13)
    (cut2_5_7_us r 3 h11)
    (cut2_4_7_5s r h6)
    (cut2_7_z_us r 7 4 h16)
    (cut3_2_z_7s r 2 h12)
    (cut3_5_z_us r 2 3 h19)
    (cut3_4_z_5s r 2 h9)
    (cut3_7_z_us r 2 4 h15)
    (cut5_2_z_7s r 3 h10)
    (cut5_3_z_us r 3 2 h23)
    (cut5_4_z_us r 3 5 h21)
    (cut5_7_z_us r 3 4 h14)
    (cut4_2_5_7s r h5)
    (cut4_3_5_us r 2 h8)
    (cut4_5_z_us r 5 3 h18)
    (cut4_7_5_us r 4 h7)
    (cut7_2_z_us r 4 7 h24)
    (cut7_3_z_us r 4 2 h22)
    (cut7_5_z_us r 4 3 h17)
    (cut7_4_z_us r 4 5 h20)

theorem seed26640 (r : Model) : Yes (asgn r) (seeds 26640) :=
  moveClause r 26640 (sparseMask 0x311049705090599066d0685099d09a909bf0a6d0aed0b7531fd3201320d3211322f323132b735873589) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7152 r) rfl
  let h6 := neg h (eq7151 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6700 r) rfl
  let h13 := neg h (eq6698 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTest r.q 2 3 5 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h13)
    (cut2_5_10_us r 3 h11)
    (cut2_4_10_5s r h6)
    (cut2_10_z_us r 10 4 h16)
    (cut3_2_z_10s r 2 h12)
    (cut3_5_z_us r 2 3 h18)
    (cut3_4_z_5s r 2 h9)
    (cut3_10_z_us r 2 4 h15)
    (cut5_2_z_10s r 3 h10)
    (cut5_3_z_us r 3 2 h20)
    (cut5_4_z_us r 3 5 h19)
    (cut5_10_z_us r 3 4 h14)
    (cut4_2_5_10s r h5)
    (cut4_3_5_us r 2 h8)
    (cut4_5_z_us r 5 3 h17)
    (cut4_10_5_us r 4 h7)
    (cut10_2_z_up r 4 10)
    (cut10_3_z_up r 4 2)
    (cut10_5_z_up r 4 3)
    (cut10_4_z_up r 4 5)

theorem seed26641 (r : Model) : Yes (asgn r) (seeds 26641) :=
  moveClause r 26641 (sparseMask 0x30b03e2049704af04ea066d069b06d006e7076f079e090109610a6d0aed314331c931cd31d931dd31e53233324d3349357b) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7145 r) rfl
  let h6 := neg h (eq6864 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6725 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6674 r) rfl
  let h13 := neg h (eq6672 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 3 5 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_9_us r 2 h13)
    (cut2_5_9_us r 3 h11)
    (cut2_6_9_5s r h5)
    (cut2_9_z_6s r 9 h14)
    (cut3_2_z_9s r 2 h12)
    (cut3_5_z_us r 2 3 h18)
    (cut3_6_z_5s r 2 h8)
    (cut3_9_z_6s r 2 h7)
    (cut5_2_z_9s r 3 h10)
    (cut5_3_z_us r 3 2 h20)
    (cut5_6_z_us r 3 5 h16)
    (cut5_9_z_6s r 3 h6)
    (cut6_2_z_9s r 5 h9)
    (cut6_3_z_us r 5 2 h19)
    (cut6_5_z_us r 5 3 h17)
    (cut6_9_z_us r 5 6 h15)
    (cut9_2_z_up r 6 9 h21)
    (cut9_3_z_up r 6 2 h22)
    (cut9_5_z_up r 6 3 h23)
    (cut9_6_z_up r 6 5 h24)

theorem seed26642 (r : Model) : Yes (asgn r) (seeds 26642) :=
  moveClause r 26642 (sparseMask 0x311049704af066d069b06e7076f097509c70a6d0aed314d31fd3201320d321132193233324f334d358b) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7153 r) rfl
  let h6 := neg h (eq6866 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6725 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6700 r) rfl
  let h13 := neg h (eq6698 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTest r.q 2 3 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h13)
    (cut2_5_10_us r 3 h11)
    (cut2_6_10_5s r h5)
    (cut2_10_z_6s r 10 h14)
    (cut3_2_z_10s r 2 h12)
    (cut3_5_z_us r 2 3 h18)
    (cut3_6_z_5s r 2 h8)
    (cut3_10_z_6s r 2 h7)
    (cut5_2_z_10s r 3 h10)
    (cut5_3_z_us r 3 2 h20)
    (cut5_6_z_us r 3 5 h16)
    (cut5_10_z_6s r 3 h6)
    (cut6_2_z_10s r 5 h9)
    (cut6_3_z_us r 5 2 h19)
    (cut6_5_z_us r 5 3 h17)
    (cut6_10_z_us r 5 6 h15)
    (cut10_2_z_up r 6 10)
    (cut10_3_z_up r 6 2)
    (cut10_5_z_up r 6 3)
    (cut10_6_z_up r 6 5)

theorem seed26643 (r : Model) : Yes (asgn r) (seeds 26643) :=
  moveClause r 26643 (sparseMask 0x2f903bd049704c5066d06af06ed078107b1082d083d0a6d0aed3113311731233127316b316f3235325d325f33513353354b) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7121 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6627 r) rfl
  let h12 := neg h (eq6625 r) rfl
  let h13 := neg h (eq6591 r) rfl
  let h14 := neg h (eq6589 r) rfl
  let h15 := neg h (eq6583 r) rfl
  let h16 := neg h (eq6581 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 3 5 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_6_us r 2 h16)
    (cut2_5_6_us r 3 h14)
    (cut2_7_6_5s r h5)
    (cut2_6_z_7s r 6 h12)
    (cut3_2_z_6s r 2 h15)
    (cut3_5_z_us r 2 3 h21)
    (cut3_7_z_5s r 2 h10)
    (cut3_6_z_7s r 2 h9)
    (cut5_2_z_6s r 3 h13)
    (cut5_3_z_us r 3 2 h23)
    (cut5_7_z_us r 3 5 h18)
    (cut5_6_z_7s r 3 h7)
    (cut7_2_z_us r 5 6 h24)
    (cut7_3_z_us r 5 2 h22)
    (cut7_5_z_us r 5 3 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut6_2_7_us r 6 h11)
    (cut6_3_7_us r 2 h8)
    (cut6_5_7_us r 3 h6)
    (cut6_7_z_us r 7 5 h17)

theorem seed26644 (r : Model) : Yes (asgn r) (seeds 26644) :=
  moveClause r 26644 (sparseMask 0x30b03e2049704c504ea066d06af06d007b1082d0856090509690a6d0aed318131c931cd31d931dd31ed32353263335b357d) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7146 r) rfl
  let h6 := neg h (eq6873 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6726 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6674 r) rfl
  let h13 := neg h (eq6672 r) rfl
  let h14 := neg h (eq6636 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 3 5 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_9_us r 2 h13)
    (cut2_5_9_us r 3 h11)
    (cut2_7_9_5s r h5)
    (cut2_9_z_7s r 9 h14)
    (cut3_2_z_9s r 2 h12)
    (cut3_5_z_us r 2 3 h18)
    (cut3_7_z_5s r 2 h8)
    (cut3_9_z_7s r 2 h7)
    (cut5_2_z_9s r 3 h10)
    (cut5_3_z_us r 3 2 h20)
    (cut5_7_z_us r 3 5 h16)
    (cut5_9_z_7s r 3 h6)
    (cut7_2_z_9s r 5 h9)
    (cut7_3_z_us r 5 2 h19)
    (cut7_5_z_us r 5 3 h17)
    (cut7_9_z_us r 5 7 h15)
    (cut9_2_z_up r 7 9 h21)
    (cut9_3_z_up r 7 2 h22)
    (cut9_5_z_up r 7 3 h23)
    (cut9_7_z_up r 7 5 h24)

theorem seed26645 (r : Model) : Yes (asgn r) (seeds 26645) :=
  moveClause r 26645 (sparseMask 0x311049704c5066d06af07b1082d097909cd0a6d0aed318b31fd3201320d3211322132353265335f358d) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7154 r) rfl
  let h6 := neg h (eq6875 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6726 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6700 r) rfl
  let h13 := neg h (eq6698 r) rfl
  let h14 := neg h (eq6641 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTest r.q 2 3 5 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h13)
    (cut2_5_10_us r 3 h11)
    (cut2_7_10_5s r h5)
    (cut2_10_z_7s r 10 h14)
    (cut3_2_z_10s r 2 h12)
    (cut3_5_z_us r 2 3 h18)
    (cut3_7_z_5s r 2 h8)
    (cut3_10_z_7s r 2 h7)
    (cut5_2_z_10s r 3 h10)
    (cut5_3_z_us r 3 2 h20)
    (cut5_7_z_us r 3 5 h16)
    (cut5_10_z_7s r 3 h6)
    (cut7_2_z_10s r 5 h9)
    (cut7_3_z_us r 5 2 h19)
    (cut7_5_z_us r 5 3 h17)
    (cut7_10_z_us r 5 7 h15)
    (cut10_2_z_up r 7 10)
    (cut10_3_z_up r 7 2)
    (cut10_5_z_up r 7 3)
    (cut10_7_z_up r 7 5)

theorem seed26646 (r : Model) : Yes (asgn r) (seeds 26646) :=
  moveClause r 26646 (sparseMask 0x2f903d1049704d9066d06c106f30791086508d508e30a6d0aed311331173123312731a931ad32373273327533633365354d) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7122 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6591 r) rfl
  let h14 := neg h (eq6589 r) rfl
  let h15 := neg h (eq6583 r) rfl
  let h16 := neg h (eq6581 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTest r.q 2 3 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_6_us r 2 h16)
    (cut2_5_6_us r 3 h14)
    (cut2_8_6_5s r h5)
    (cut2_6_z_8s r 6 h12)
    (cut3_2_z_6s r 2 h15)
    (cut3_5_z_us r 2 3 h21)
    (cut3_8_z_5s r 2 h10)
    (cut3_6_z_8s r 2 h9)
    (cut5_2_z_6s r 3 h13)
    (cut5_3_z_us r 3 2 h23)
    (cut5_8_z_us r 3 5 h18)
    (cut5_6_z_8s r 3 h7)
    (cut8_2_z_us r 5 6 h24)
    (cut8_3_z_us r 5 2 h22)
    (cut8_5_z_us r 5 3 h20)
    (cut8_6_z_us r 5 8 h19)
    (cut6_2_8_us r 6 h11)
    (cut6_3_8_us r 2 h8)
    (cut6_5_8_us r 3 h6)
    (cut6_8_z_us r 8 5 h17)

theorem seed26647 (r : Model) : Yes (asgn r) (seeds 26647) :=
  moveClause r 26647 (sparseMask 0x30b03d003e2049704d904ea066d06c106d0086508d508f60909096e0a6d0aed31bd31c931cd31d931dd3237327b336f357f) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7147 r) rfl
  let h6 := neg h (eq6883 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6727 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq6666 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 3 5 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_9_us r 2 h12)
    (cut2_5_9_us r 3 h10)
    (cut2_8_9_5s r h5)
    (cut2_9_z_8s r 9 h13)
    (cut3_2_z_9s r 2 h11)
    (cut3_5_z_us r 2 3 h16)
    (cut3_8_z_5s r 2 h8)
    (cut3_9_z_8s r 2 h7)
    (cut5_2_z_9s r 3 h9)
    (cut5_3_z_us r 3 2 h18)
    (cut5_8_z_us r 3 5 h14)
    (cut5_9_z_8s r 3 h6)
    (cut8_2_z_9p r 5 h19)
    (cut8_3_z_us r 5 2 h17)
    (cut8_5_z_us r 5 3 h15)
    (cut8_9_z_up r 5 8 h24)
    (cut9_2_z_up r 8 9 h20)
    (cut9_3_z_up r 8 2 h21)
    (cut9_5_z_up r 8 3 h22)
    (cut9_8_z_up r 8 5 h23)

theorem seed26648 (r : Model) : Yes (asgn r) (seeds 26648) :=
  moveClause r 26648 (sparseMask 0x353038f03e2045b049704ea052105ec0655066d06d008fd09570a6d0aed0b33310331d131d532393283328532b532e332e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6814 r) rfl
  let h6 := neg h (eq6813 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 2 3 5 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_z_us r 4 2 h18)
    (cut2_5_z_us r 4 3 h16)
    (cut2_9_z_5s r 4 h13)
    (cut2_4_z_9s r 4 h12)
    (cut3_2_z_us r 2 4 h20)
    (cut3_5_z_us r 2 3 h15)
    (cut3_9_z_5s r 2 h10)
    (cut3_4_z_9s r 2 h9)
    (cut5_2_z_us r 3 4 h19)
    (cut5_3_z_us r 3 2 h17)
    (cut5_9_z_us r 3 5 h14)
    (cut5_4_z_9s r 3 h5)
    (cut9_2_z_up r 5 4 h21)
    (cut9_3_z_up r 5 2 h22)
    (cut9_5_z_up r 5 3 h24)
    (cut9_4_z_up r 5 9 h23)
    (cut4_2_9_us r 4 h11)
    (cut4_3_9_us r 2 h8)
    (cut4_5_9_us r 3 h6)
    (cut4_9_z_5s r 9 h7)

theorem seed26649 (r : Model) : Yes (asgn r) (seeds 26649) :=
  moveClause r 26649 (sparseMask 0x2f903e2049704ea066d06d006f9079e08fd095709610a6d0aed311331173123312731e131e53239328b328d33773379354f) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7123 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6591 r) rfl
  let h14 := neg h (eq6589 r) rfl
  let h15 := neg h (eq6583 r) rfl
  let h16 := neg h (eq6581 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 3 5 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_6_us r 2 h16)
    (cut2_5_6_us r 3 h14)
    (cut2_9_6_5s r h5)
    (cut2_6_z_9s r 6 h12)
    (cut3_2_z_6s r 2 h15)
    (cut3_5_z_us r 2 3 h19)
    (cut3_9_z_5s r 2 h10)
    (cut3_6_z_9s r 2 h9)
    (cut5_2_z_6s r 3 h13)
    (cut5_3_z_us r 3 2 h20)
    (cut5_9_z_us r 3 5 h18)
    (cut5_6_z_9s r 3 h7)
    (cut9_2_z_up r 5 6 h21)
    (cut9_3_z_up r 5 2 h22)
    (cut9_5_z_up r 5 3 h23)
    (cut9_6_z_up r 5 9 h24)
    (cut6_2_9_us r 6 h11)
    (cut6_3_9_us r 2 h8)
    (cut6_5_9_us r 3 h6)
    (cut6_9_z_us r 9 5 h17)

theorem seed26650 (r : Model) : Yes (asgn r) (seeds 26650) :=
  moveClause r 26650 (sparseMask 0x311049704ea066d06d008fd095709810a6d0aed31f931fd3201320d32113239329533873591) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7156 r) rfl
  let h6 := neg h (eq6895 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6728 r) rfl
  let h9 := neg h (eq6708 r) rfl
  let h10 := neg h (eq6706 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq6696 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 3 5 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h12)
    (cut2_5_10_us r 3 h10)
    (cut2_9_10_5s r h5)
    (cut2_10_z_9s r 10 h13)
    (cut3_2_z_10s r 2 h11)
    (cut3_5_z_us r 2 3 h15)
    (cut3_9_z_5s r 2 h8)
    (cut3_10_z_9s r 2 h7)
    (cut5_2_z_10s r 3 h9)
    (cut5_3_z_us r 3 2 h16)
    (cut5_9_z_us r 3 5 h14)
    (cut5_10_z_9s r 3 h6)
    (cut9_2_z_10p r 5)
    (cut9_3_z_up r 5 2 h17)
    (cut9_5_z_up r 5 3 h18)
    (cut9_10_z_up r 5 9)
    (cut10_2_z_up r 9 10)
    (cut10_3_z_up r 9 2)
    (cut10_5_z_up r 9 3)
    (cut10_9_z_up r 9 5)

theorem seed26651 (r : Model) : Yes (asgn r) (seeds 26651) :=
  moveClause r 26651 (sparseMask 0x353038f045b049705270655066d097109bf0a6d0aed0b33310d32053209323b329b329d32b732f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq661 r) rfl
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
  fiveTest r.q 2 3 5 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_z_us r 4 2 h18)
    (cut2_5_z_us r 4 3 h16)
    (cut2_10_z_5s r 4 h13)
    (cut2_4_z_10s r 4 h12)
    (cut3_2_z_us r 2 4 h20)
    (cut3_5_z_us r 2 3 h15)
    (cut3_10_z_5s r 2 h10)
    (cut3_4_z_10s r 2 h9)
    (cut5_2_z_us r 3 4 h19)
    (cut5_3_z_us r 3 2 h17)
    (cut5_10_z_us r 3 5 h14)
    (cut5_4_z_10s r 3 h5)
    (cut10_2_z_up r 5 4)
    (cut10_3_z_up r 5 2)
    (cut10_5_z_up r 5 3)
    (cut10_4_z_up r 5 10)
    (cut4_2_10_us r 4 h11)
    (cut4_3_10_us r 2 h8)
    (cut4_5_10_us r 3 h6)
    (cut4_10_z_5s r 10 h7)

theorem seed26652 (r : Model) : Yes (asgn r) (seeds 26652) :=
  moveClause r 26652 (sparseMask 0x2f90497066d06ff097109bf09c70a6d0aed311331173123312732153219323b32a332a5338b338d3551) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7124 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6591 r) rfl
  let h14 := neg h (eq6589 r) rfl
  let h15 := neg h (eq6583 r) rfl
  let h16 := neg h (eq6581 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTest r.q 2 3 5 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_6_us r 2 h16)
    (cut2_5_6_us r 3 h14)
    (cut2_10_6_5s r h5)
    (cut2_6_z_10s r 6 h12)
    (cut3_2_z_6s r 2 h15)
    (cut3_5_z_us r 2 3 h19)
    (cut3_10_z_5s r 2 h10)
    (cut3_6_z_10s r 2 h9)
    (cut5_2_z_6s r 3 h13)
    (cut5_3_z_us r 3 2 h20)
    (cut5_10_z_us r 3 5 h18)
    (cut5_6_z_10s r 3 h7)
    (cut10_2_z_up r 5 6)
    (cut10_3_z_up r 5 2)
    (cut10_5_z_up r 5 3)
    (cut10_6_z_up r 5 10)
    (cut6_2_10_us r 6 h11)
    (cut6_3_10_us r 2 h8)
    (cut6_5_10_us r 3 h6)
    (cut6_10_z_us r 10 5 h17)

theorem seed26653 (r : Model) : Yes (asgn r) (seeds 26653) :=
  moveClause r 26653 (sparseMask 0x30b0497066d090f097109bf0a6d0aed31c931cd31d931dd3229323b32ad339b3581) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7148 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6729 r) rfl
  let h9 := neg h (eq6720 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6674 r) rfl
  let h13 := neg h (eq6672 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  fiveTest r.q 2 3 5 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_9_us r 2 h13)
    (cut2_5_9_us r 3 h11)
    (cut2_10_9_5s r h5)
    (cut2_9_z_10s r 9 h9)
    (cut3_2_z_9s r 2 h12)
    (cut3_5_z_us r 2 3 h15)
    (cut3_10_z_5s r 2 h8)
    (cut3_9_z_10s r 2 h7)
    (cut5_2_z_9s r 3 h10)
    (cut5_3_z_us r 3 2 h16)
    (cut5_10_z_us r 3 5 h14)
    (cut5_9_z_10s r 3 h6)
    (cut10_2_z_up r 5 9)
    (cut10_3_z_up r 5 2)
    (cut10_5_z_up r 5 3)
    (cut10_9_z_up r 5 10)
    (cut9_2_10_up r 9)
    (cut9_3_10_up r 2)
    (cut9_5_10_up r 3)
    (cut9_10_z_up r 10 5)

theorem seed26654 (r : Model) : Yes (asgn r) (seeds 26654) :=
  moveClause r 26654 (sparseMask 0x2ff03bd04af04c5050f05b105c70745075b078107f30807083d0a6d0af90b6331533157316b316f3241324332bd36533655) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7254 r) rfl
  let h6 := neg h (eq7253 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 3 6 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_7_us r 2 h13)
    (cut2_6_7_us r 3 h11)
    (cut2_4_7_6s r h6)
    (cut2_7_z_us r 7 4 h16)
    (cut3_2_z_7s r 2 h12)
    (cut3_6_z_us r 2 3 h19)
    (cut3_4_z_6s r 2 h9)
    (cut3_7_z_us r 2 4 h15)
    (cut6_2_z_7s r 3 h10)
    (cut6_3_z_us r 3 2 h23)
    (cut6_4_z_us r 3 6 h21)
    (cut6_7_z_us r 3 4 h14)
    (cut4_2_6_7s r h5)
    (cut4_3_6_us r 2 h8)
    (cut4_6_z_us r 6 3 h18)
    (cut4_7_6_us r 4 h7)
    (cut7_2_z_us r 4 7 h24)
    (cut7_3_z_us r 4 2 h22)
    (cut7_6_z_us r 4 3 h17)
    (cut7_4_z_us r 4 6 h20)

theorem seed26655 (r : Model) : Yes (asgn r) (seeds 26655) :=
  moveClause r 26655 (sparseMask 0x31104af050f05b10745075b099d09a909c70a6d0af90b7531fd3201321532193241324332c33689368b) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7281 r) rfl
  let h6 := neg h (eq7280 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6700 r) rfl
  let h13 := neg h (eq6698 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTest r.q 2 3 6 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h13)
    (cut2_6_10_us r 3 h11)
    (cut2_4_10_6s r h6)
    (cut2_10_z_us r 10 4 h16)
    (cut3_2_z_10s r 2 h12)
    (cut3_6_z_us r 2 3 h18)
    (cut3_4_z_6s r 2 h9)
    (cut3_10_z_us r 2 4 h15)
    (cut6_2_z_10s r 3 h10)
    (cut6_3_z_us r 3 2 h20)
    (cut6_4_z_us r 3 6 h19)
    (cut6_10_z_us r 3 4 h14)
    (cut4_2_6_10s r h5)
    (cut4_3_6_us r 2 h8)
    (cut4_6_z_us r 6 3 h17)
    (cut4_10_6_us r 4 h7)
    (cut10_2_z_up r 4 10)
    (cut10_3_z_up r 4 2)
    (cut10_6_z_up r 4 3)
    (cut10_4_z_up r 4 6)

theorem seed26656 (r : Model) : Yes (asgn r) (seeds 26656) :=
  moveClause r 26656 (sparseMask 0x2f303a703bd04af04c5060f06af0745078107b5083d0a6d0af930d130d530e53163316732493259325b334133513353354b) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7121 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6745 r) rfl
  let h10 := neg h (eq6744 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq6550 r) rfl
  let h16 := neg h (eq6548 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTest r.q 2 3 6 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_5_us r 2 h16)
    (cut2_6_5_us r 3 h14)
    (cut2_7_5_6s r h5)
    (cut2_5_z_7s r 5 h13)
    (cut3_2_z_5s r 2 h15)
    (cut3_6_z_us r 2 3 h19)
    (cut3_7_z_6s r 2 h11)
    (cut3_5_z_7s r 2 h10)
    (cut6_2_z_us r 3 5 h24)
    (cut6_3_z_us r 3 2 h22)
    (cut6_7_z_us r 3 6 h17)
    (cut6_5_z_7s r 3 h6)
    (cut7_2_z_us r 6 5 h23)
    (cut7_3_z_us r 6 2 h21)
    (cut7_6_z_us r 6 3 h18)
    (cut7_5_z_us r 6 7 h20)
    (cut5_2_7_us r 5 h12)
    (cut5_3_7_us r 2 h9)
    (cut5_6_7_us r 3 h7)
    (cut5_7_z_6s r 7 h8)

theorem seed26657 (r : Model) : Yes (asgn r) (seeds 26657) :=
  moveClause r 26657 (sparseMask 0x30b03e204af04c504ea07450781079e07b5083d0856090509690a6d0af9318131c931cd31e131e531ed3249326333e3367f) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7275 r) rfl
  let h6 := neg h (eq6941 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6736 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6686 r) rfl
  let h11 := neg h (eq6684 r) rfl
  let h12 := neg h (eq6674 r) rfl
  let h13 := neg h (eq6672 r) rfl
  let h14 := neg h (eq6636 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 3 6 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_9_us r 2 h13)
    (cut2_6_9_us r 3 h11)
    (cut2_7_9_6s r h5)
    (cut2_9_z_7s r 9 h14)
    (cut3_2_z_9s r 2 h12)
    (cut3_6_z_us r 2 3 h18)
    (cut3_7_z_6s r 2 h8)
    (cut3_9_z_7s r 2 h7)
    (cut6_2_z_9s r 3 h10)
    (cut6_3_z_us r 3 2 h20)
    (cut6_7_z_us r 3 6 h16)
    (cut6_9_z_7s r 3 h6)
    (cut7_2_z_9s r 6 h9)
    (cut7_3_z_us r 6 2 h19)
    (cut7_6_z_us r 6 3 h17)
    (cut7_9_z_us r 6 7 h15)
    (cut9_2_z_up r 7 9 h21)
    (cut9_3_z_up r 7 2 h22)
    (cut9_6_z_up r 7 3 h23)
    (cut9_7_z_up r 7 6 h24)

theorem seed26658 (r : Model) : Yes (asgn r) (seeds 26658) :=
  moveClause r 26658 (sparseMask 0x31104af04c50745078107b5083d097909cd0a6d0af9318b31fd32013215321932213249326533e73691) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7284 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6736 r) rfl
  let h9 := neg h (eq6716 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6700 r) rfl
  let h13 := neg h (eq6698 r) rfl
  let h14 := neg h (eq6641 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTest r.q 2 3 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h13)
    (cut2_6_10_us r 3 h11)
    (cut2_7_10_6s r h5)
    (cut2_10_z_7s r 10 h14)
    (cut3_2_z_10s r 2 h12)
    (cut3_6_z_us r 2 3 h18)
    (cut3_7_z_6s r 2 h8)
    (cut3_10_z_7s r 2 h7)
    (cut6_2_z_10s r 3 h10)
    (cut6_3_z_us r 3 2 h20)
    (cut6_7_z_us r 3 6 h16)
    (cut6_10_z_7s r 3 h6)
    (cut7_2_z_10s r 6 h9)
    (cut7_3_z_us r 6 2 h19)
    (cut7_6_z_us r 6 3 h17)
    (cut7_10_z_us r 6 7 h15)
    (cut10_2_z_up r 7 10)
    (cut10_3_z_up r 7 2)
    (cut10_6_z_up r 7 3)
    (cut10_7_z_up r 7 6)

theorem seed26659 (r : Model) : Yes (asgn r) (seeds 26659) :=
  moveClause r 26659 (sparseMask 0x2f303a703e204af04ea061b06d00745079e090109610a6d0af930d130d530e531d931dd324d32873289334933773379354f) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7123 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq6550 r) rfl
  let h16 := neg h (eq6548 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 3 6 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_5_us r 2 h16)
    (cut2_6_5_us r 3 h14)
    (cut2_9_5_6s r h5)
    (cut2_5_z_9s r 5 h13)
    (cut3_2_z_5s r 2 h15)
    (cut3_6_z_us r 2 3 h18)
    (cut3_9_z_6s r 2 h11)
    (cut3_5_z_9s r 2 h10)
    (cut6_2_z_us r 3 5 h20)
    (cut6_3_z_us r 3 2 h19)
    (cut6_9_z_us r 3 6 h17)
    (cut6_5_z_9s r 3 h6)
    (cut9_2_z_up r 6 5 h21)
    (cut9_3_z_up r 6 2 h22)
    (cut9_6_z_up r 6 3 h24)
    (cut9_5_z_up r 6 9 h23)
    (cut5_2_9_us r 5 h12)
    (cut5_3_9_us r 2 h9)
    (cut5_6_9_us r 3 h7)
    (cut5_9_z_6s r 9 h8)

theorem seed26660 (r : Model) : Yes (asgn r) (seeds 26660) :=
  moveClause r 26660 (sparseMask 0x31104af04ea0745079e0901096109810a6d0af931f931fd320132153219324d329534033695) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7286 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6738 r) rfl
  let h9 := neg h (eq6712 r) rfl
  let h10 := neg h (eq6710 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq6696 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 3 6 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h12)
    (cut2_6_10_us r 3 h10)
    (cut2_9_10_6s r h5)
    (cut2_10_z_9s r 10 h13)
    (cut3_2_z_10s r 2 h11)
    (cut3_6_z_us r 2 3 h15)
    (cut3_9_z_6s r 2 h8)
    (cut3_10_z_9s r 2 h7)
    (cut6_2_z_10s r 3 h9)
    (cut6_3_z_us r 3 2 h16)
    (cut6_9_z_us r 3 6 h14)
    (cut6_10_z_9s r 3 h6)
    (cut9_2_z_10p r 6)
    (cut9_3_z_up r 6 2 h17)
    (cut9_6_z_up r 6 3 h18)
    (cut9_10_z_up r 6 9)
    (cut10_2_z_up r 9 10)
    (cut10_3_z_up r 9 2)
    (cut10_6_z_up r 9 3)
    (cut10_9_z_up r 9 6)

theorem seed26661 (r : Model) : Yes (asgn r) (seeds 26661) :=
  moveClause r 26661 (sparseMask 0x35303a7045b04af0527072f0745097509c70a6d0af90b33314d32053209324f329b329d32c332f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 2 3 6 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_z_us r 4 2 h18)
    (cut2_6_z_us r 4 3 h16)
    (cut2_10_z_6s r 4 h13)
    (cut2_4_z_10s r 4 h12)
    (cut3_2_z_us r 2 4 h20)
    (cut3_6_z_us r 2 3 h15)
    (cut3_10_z_6s r 2 h10)
    (cut3_4_z_10s r 2 h9)
    (cut6_2_z_us r 3 4 h19)
    (cut6_3_z_us r 3 2 h17)
    (cut6_10_z_us r 3 6 h14)
    (cut6_4_z_10s r 3 h5)
    (cut10_2_z_up r 6 4)
    (cut10_3_z_up r 6 2)
    (cut10_6_z_up r 6 3)
    (cut10_4_z_up r 6 10)
    (cut4_2_10_us r 4 h11)
    (cut4_3_10_us r 2 h8)
    (cut4_6_10_us r 3 h6)
    (cut4_10_z_6s r 10 h7)

theorem seed26662 (r : Model) : Yes (asgn r) (seeds 26662) :=
  moveClause r 26662 (sparseMask 0x2f303a704af06210745097509c70a6d0af930d130d530e5320d3211324f329f32a1334d338b338d3551) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7124 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq6550 r) rfl
  let h16 := neg h (eq6548 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 3 6 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_5_us r 2 h16)
    (cut2_6_5_us r 3 h14)
    (cut2_10_5_6s r h5)
    (cut2_5_z_10s r 5 h13)
    (cut3_2_z_5s r 2 h15)
    (cut3_6_z_us r 2 3 h18)
    (cut3_10_z_6s r 2 h11)
    (cut3_5_z_10s r 2 h10)
    (cut6_2_z_us r 3 5 h20)
    (cut6_3_z_us r 3 2 h19)
    (cut6_10_z_us r 3 6 h17)
    (cut6_5_z_10s r 3 h6)
    (cut10_2_z_up r 6 5)
    (cut10_3_z_up r 6 2)
    (cut10_6_z_up r 6 3)
    (cut10_5_z_up r 6 10)
    (cut5_2_10_us r 5 h12)
    (cut5_3_10_us r 2 h9)
    (cut5_6_10_us r 3 h7)
    (cut5_10_z_6s r 10 h8)

theorem seed26663 (r : Model) : Yes (asgn r) (seeds 26663) :=
  moveClause r 26663 (sparseMask 0x2f903a703bd04af04c5051505c7072f074507810807081b083d0a6d0b030b5931133117312f3255325732c932cb36533655) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7254 r) rfl
  let h6 := neg h (eq7253 r) rfl
  let h7 := neg h (eq6801 r) rfl
  let h8 := neg h (eq6800 r) rfl
  let h9 := neg h (eq6743 r) rfl
  let h10 := neg h (eq6742 r) rfl
  let h11 := neg h (eq6595 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTest r.q 2 3 7 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_6_us r 2 h13)
    (cut2_7_6_us r 3 h11)
    (cut2_4_6_7s r h6)
    (cut2_6_z_us r 6 4 h19)
    (cut3_2_z_6s r 2 h12)
    (cut3_7_z_us r 2 3 h16)
    (cut3_4_z_7s r 2 h10)
    (cut3_6_z_us r 2 4 h18)
    (cut7_2_z_us r 3 6 h23)
    (cut7_3_z_us r 3 2 h21)
    (cut7_4_z_us r 3 7 h20)
    (cut7_6_z_us r 3 4 h17)
    (cut4_2_7_6s r h5)
    (cut4_3_7_us r 2 h9)
    (cut4_7_z_us r 7 3 h15)
    (cut4_6_7_us r 4 h8)
    (cut6_2_z_us r 4 6 h24)
    (cut6_3_z_us r 4 2 h22)
    (cut6_7_z_us r 4 3 h14)
    (cut6_4_z_7s r 4 h7)

theorem seed26664 (r : Model) : Yes (asgn r) (seeds 26664) :=
  moveClause r 26664 (sparseMask 0x30503d104c504d9051505c705db0807081b084b08a108b308ef0a6d0b030b6b3191319531b131b53255325732cd375b375d) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7386 r) rfl
  let h6 := neg h (eq7385 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6646 r) rfl
  let h13 := neg h (eq6644 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTest r.q 2 3 7 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_8_us r 2 h13)
    (cut2_7_8_us r 3 h11)
    (cut2_4_8_7s r h6)
    (cut2_8_z_us r 8 4 h16)
    (cut3_2_z_8s r 2 h12)
    (cut3_7_z_us r 2 3 h19)
    (cut3_4_z_7s r 2 h9)
    (cut3_8_z_us r 2 4 h15)
    (cut7_2_z_8s r 3 h10)
    (cut7_3_z_us r 3 2 h23)
    (cut7_4_z_us r 3 7 h21)
    (cut7_8_z_us r 3 4 h14)
    (cut4_2_7_8s r h5)
    (cut4_3_7_us r 2 h8)
    (cut4_7_z_us r 7 3 h18)
    (cut4_8_7_us r 4 h7)
    (cut8_2_z_us r 4 8 h24)
    (cut8_3_z_us r 4 2 h22)
    (cut8_7_z_us r 4 3 h17)
    (cut8_4_z_us r 4 7 h20)

theorem seed26665 (r : Model) : Yes (asgn r) (seeds 26665) :=
  moveClause r 26665 (sparseMask 0x31104c5051505c70807081b099d09a909cd0a6d0b030b7531fd3201321d32213255325732d137833785) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7406 r) rfl
  let h6 := neg h (eq7405 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6700 r) rfl
  let h13 := neg h (eq6698 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 2 3 7 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h13)
    (cut2_7_10_us r 3 h11)
    (cut2_4_10_7s r h6)
    (cut2_10_z_us r 10 4 h16)
    (cut3_2_z_10s r 2 h12)
    (cut3_7_z_us r 2 3 h18)
    (cut3_4_z_7s r 2 h9)
    (cut3_10_z_us r 2 4 h15)
    (cut7_2_z_10s r 3 h10)
    (cut7_3_z_us r 3 2 h20)
    (cut7_4_z_us r 3 7 h19)
    (cut7_10_z_us r 3 4 h14)
    (cut4_2_7_10s r h5)
    (cut4_3_7_us r 2 h8)
    (cut4_7_z_us r 7 3 h17)
    (cut4_10_7_us r 4 h7)
    (cut10_2_z_up r 4 10)
    (cut10_3_z_up r 4 2)
    (cut10_7_z_up r 4 3)
    (cut10_4_z_up r 4 7)

theorem seed26666 (r : Model) : Yes (asgn r) (seeds 26666) :=
  moveClause r 26666 (sparseMask 0x31104c506ed07810807083d097509cd0a6d0b03314d31fd3201321d3221324f325d325f33e7378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6716 r) rfl
  let h12 := neg h (eq6714 r) rfl
  let h13 := neg h (eq6700 r) rfl
  let h14 := neg h (eq6698 r) rfl
  let h15 := neg h (eq6610 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 2 3 7 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h14)
    (cut2_7_10_us r 3 h12)
    (cut2_6_10_7s r h6)
    (cut2_10_z_6s r 10 h15)
    (cut3_2_z_10s r 2 h13)
    (cut3_7_z_us r 2 3 h18)
    (cut3_6_z_7s r 2 h9)
    (cut3_10_z_6s r 2 h10)
    (cut7_2_z_10s r 3 h11)
    (cut7_3_z_us r 3 2 h20)
    (cut7_6_z_us r 3 7 h19)
    (cut7_10_z_us r 3 6 h16)
    (cut6_2_7_10s r h5)
    (cut6_3_7_us r 2 h8)
    (cut6_7_z_us r 7 3 h17)
    (cut6_10_7_us r 6 h7)
    (cut10_2_z_up r 6 10)
    (cut10_3_z_up r 6 2)
    (cut10_7_z_up r 6 3)
    (cut10_6_z_up r 6 7)

theorem seed26667 (r : Model) : Yes (asgn r) (seeds 26667) :=
  moveClause r 26667 (sparseMask 0x35303bd03e2045b04c504ea052105ec07f308070856090509690a6d0b030b33318131d131d532633283328532cf32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 3 7 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_z_us r 4 2 h18)
    (cut2_7_z_us r 4 3 h16)
    (cut2_9_z_7s r 4 h13)
    (cut2_4_z_9s r 4 h12)
    (cut3_2_z_us r 2 4 h20)
    (cut3_7_z_us r 2 3 h15)
    (cut3_9_z_7s r 2 h10)
    (cut3_4_z_9s r 2 h9)
    (cut7_2_z_us r 3 4 h19)
    (cut7_3_z_us r 3 2 h17)
    (cut7_9_z_us r 3 7 h14)
    (cut7_4_z_9s r 3 h5)
    (cut9_2_z_up r 7 4 h21)
    (cut9_3_z_up r 7 2 h22)
    (cut9_7_z_up r 7 3 h24)
    (cut9_4_z_up r 7 9 h23)
    (cut4_2_9_us r 4 h11)
    (cut4_3_9_us r 2 h8)
    (cut4_7_9_us r 3 h6)
    (cut4_9_z_7s r 9 h7)

theorem seed26668 (r : Model) : Yes (asgn r) (seeds 26668) :=
  moveClause r 26668 (sparseMask 0x35303bd045b04c5052707f30807097909cd0a6d0b030b33318b320532093265329b329d32d132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6704 r) rfl
  let h12 := neg h (eq6702 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 2 3 7 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_z_us r 4 2 h18)
    (cut2_7_z_us r 4 3 h16)
    (cut2_10_z_7s r 4 h13)
    (cut2_4_z_10s r 4 h12)
    (cut3_2_z_us r 2 4 h20)
    (cut3_7_z_us r 2 3 h15)
    (cut3_10_z_7s r 2 h10)
    (cut3_4_z_10s r 2 h9)
    (cut7_2_z_us r 3 4 h19)
    (cut7_3_z_us r 3 2 h17)
    (cut7_10_z_us r 3 7 h14)
    (cut7_4_z_10s r 3 h5)
    (cut10_2_z_up r 7 4)
    (cut10_3_z_up r 7 2)
    (cut10_7_z_up r 7 3)
    (cut10_4_z_up r 7 10)
    (cut4_2_10_us r 4 h11)
    (cut4_3_10_us r 2 h8)
    (cut4_7_10_us r 3 h6)
    (cut4_10_z_7s r 10 h7)

theorem seed26669 (r : Model) : Yes (asgn r) (seeds 26669) :=
  moveClause r 26669 (sparseMask 0x2f303bd04c506210807097909cd0a6d0b0330d130d530ef320d32113265329f32a1335f339133933561) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7132 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6708 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq6550 r) rfl
  let h16 := neg h (eq6548 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 3 7 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_5_us r 2 h16)
    (cut2_7_5_us r 3 h14)
    (cut2_10_5_7s r h5)
    (cut2_5_z_10s r 5 h13)
    (cut3_2_z_5s r 2 h15)
    (cut3_7_z_us r 2 3 h18)
    (cut3_10_z_7s r 2 h11)
    (cut3_5_z_10s r 2 h10)
    (cut7_2_z_us r 3 5 h20)
    (cut7_3_z_us r 3 2 h19)
    (cut7_10_z_us r 3 7 h17)
    (cut7_5_z_10s r 3 h6)
    (cut10_2_z_up r 7 5)
    (cut10_3_z_up r 7 2)
    (cut10_7_z_up r 7 3)
    (cut10_5_z_up r 7 10)
    (cut5_2_10_us r 5 h12)
    (cut5_3_10_us r 2 h9)
    (cut5_7_10_us r 3 h7)
    (cut5_10_z_7s r 10 h8)

theorem seed26670 (r : Model) : Yes (asgn r) (seeds 26670) :=
  moveClause r 26670 (sparseMask 0x30b04c50807090f0966097909cd0a6d0b0331c931cd31e931ed3229326532ad377d) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7402 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 2 3 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_9_us r 2 h12)
    (cut2_7_9_us r 3 h10)
    (cut2_10_9_7s r h5)
    (cut2_9_z_10s r 9 h8)
    (cut3_2_z_9s r 2 h11)
    (cut3_7_z_us r 2 3 h14)
    (cut3_10_z_7s r 2 h7)
    (cut3_9_z_10s r 2 h6)
    (cut7_2_z_9s r 3 h9)
    (cut7_3_z_us r 3 2 h15)
    (cut7_10_z_us r 3 7 h13)
    (cut7_9_z_10p r 3 h16)
    (cut10_2_z_up r 7 9)
    (cut10_3_z_up r 7 2)
    (cut10_7_z_up r 7 3)
    (cut10_9_z_up r 7 10)
    (cut9_2_10_up r 9)
    (cut9_3_10_up r 2)
    (cut9_7_10_up r 3)
    (cut9_10_z_up r 10 7)

theorem seed26671 (r : Model) : Yes (asgn r) (seeds 26671) :=
  moveClause r 26671 (sparseMask 0x2f903a703d104af04d9051b05db072f0745079108b308c508e30a6d0b0b0b59311331173139326b326d32d732d936653667) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7263 r) rfl
  let h6 := neg h (eq7262 r) rfl
  let h7 := neg h (eq6808 r) rfl
  let h8 := neg h (eq6807 r) rfl
  let h9 := neg h (eq6754 r) rfl
  let h10 := neg h (eq6753 r) rfl
  let h11 := neg h (eq6600 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTest r.q 2 3 8 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_6_us r 2 h13)
    (cut2_8_6_us r 3 h11)
    (cut2_4_6_8s r h6)
    (cut2_6_z_us r 6 4 h19)
    (cut3_2_z_6s r 2 h12)
    (cut3_8_z_us r 2 3 h16)
    (cut3_4_z_8s r 2 h10)
    (cut3_6_z_us r 2 4 h18)
    (cut8_2_z_us r 3 6 h23)
    (cut8_3_z_us r 3 2 h21)
    (cut8_4_z_us r 3 8 h20)
    (cut8_6_z_us r 3 4 h17)
    (cut4_2_8_6s r h5)
    (cut4_3_8_us r 2 h9)
    (cut4_8_z_us r 8 3 h15)
    (cut4_6_8_us r 4 h8)
    (cut6_2_z_us r 4 6 h24)
    (cut6_3_z_us r 4 2 h22)
    (cut6_8_z_us r 4 3 h14)
    (cut6_4_z_8s r 4 h7)

theorem seed26672 (r : Model) : Yes (asgn r) (seeds 26672) :=
  moveClause r 26672 (sparseMask 0x2ff03bd03d104c504d9051b05db07f30807084b08b308c508ef0a6d0b0b0b63315331573177326b326d32db32dd375b375d) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7386 r) rfl
  let h6 := neg h (eq7385 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6754 r) rfl
  let h10 := neg h (eq6753 r) rfl
  let h11 := neg h (eq6631 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 3 8 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_7_us r 2 h13)
    (cut2_8_7_us r 3 h11)
    (cut2_4_7_8s r h6)
    (cut2_7_z_us r 7 4 h19)
    (cut3_2_z_7s r 2 h12)
    (cut3_8_z_us r 2 3 h16)
    (cut3_4_z_8s r 2 h10)
    (cut3_7_z_us r 2 4 h18)
    (cut8_2_z_us r 3 7 h23)
    (cut8_3_z_us r 3 2 h21)
    (cut8_4_z_us r 3 8 h20)
    (cut8_7_z_us r 3 4 h17)
    (cut4_2_8_7s r h5)
    (cut4_3_8_us r 2 h9)
    (cut4_8_z_us r 8 3 h15)
    (cut4_7_8_us r 4 h8)
    (cut7_2_z_us r 4 7 h24)
    (cut7_3_z_us r 4 2 h22)
    (cut7_8_z_us r 4 3 h14)
    (cut7_4_z_8s r 4 h7)

theorem seed26673 (r : Model) : Yes (asgn r) (seeds 26673) :=
  moveClause r 26673 (sparseMask 0x30b03d003e204d904ea051b05db05ec08b308c508f6092f093d096e0a6d0b0b0b7131c931cd31f1326b326d32df38333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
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
  fiveTest r.q 2 3 8 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_9_us r 2 h12)
    (cut2_8_9_us r 3 h10)
    (cut2_4_9_8s r h6)
    (cut2_9_z_us r 9 4 h14)
    (cut3_2_z_9s r 2 h11)
    (cut3_8_z_us r 2 3 h16)
    (cut3_4_z_8s r 2 h9)
    (cut3_9_z_us r 2 4 h13)
    (cut8_2_z_9p r 3 h19)
    (cut8_3_z_us r 3 2 h18)
    (cut8_4_z_us r 3 8 h17)
    (cut8_9_z_up r 3 4 h24)
    (cut4_2_8_9s r h5)
    (cut4_3_8_us r 2 h8)
    (cut4_8_z_us r 8 3 h15)
    (cut4_9_8_us r 4 h7)
    (cut9_2_z_up r 4 9 h20)
    (cut9_3_z_up r 4 2 h21)
    (cut9_8_z_up r 4 3 h23)
    (cut9_4_z_up r 4 8 h22)

theorem seed26674 (r : Model) : Yes (asgn r) (seeds 26674) :=
  moveClause r 26674 (sparseMask 0x31103ce04d9051b05db08b308c5099d09a909d00a6d0b0b0b7531fd32013225326b326d32e138473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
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
  fiveTest r.q 2 3 8 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h12)
    (cut2_8_10_us r 3 h10)
    (cut2_4_10_8s r h6)
    (cut2_10_z_us r 10 4 h14)
    (cut3_2_z_10s r 2 h11)
    (cut3_8_z_us r 2 3 h16)
    (cut3_4_z_8s r 2 h9)
    (cut3_10_z_us r 2 4 h13)
    (cut8_2_z_10p r 3 h19)
    (cut8_3_z_us r 3 2 h18)
    (cut8_4_z_us r 3 8 h17)
    (cut8_10_z_up r 3 4 h20)
    (cut4_2_8_10s r h5)
    (cut4_3_8_us r 2 h8)
    (cut4_8_z_us r 8 3 h15)
    (cut4_10_8_us r 4 h7)
    (cut10_2_z_up r 4 10)
    (cut10_3_z_up r 4 2)
    (cut10_8_z_up r 4 3)
    (cut10_4_z_up r 4 8)

theorem seed26675 (r : Model) : Yes (asgn r) (seeds 26675) :=
  moveClause r 26675 (sparseMask 0x2ff03bd03d104c504d9061506c107b1084b08b308d508ef0a6d0b0b30ef3153315731773235326f32713369336b375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7388 r) rfl
  let h6 := neg h (eq7387 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6756 r) rfl
  let h10 := neg h (eq6755 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq6615 r) rfl
  let h14 := neg h (eq6613 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1115 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTest r.q 2 3 8 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_7_us r 2 h14)
    (cut2_8_7_us r 3 h12)
    (cut2_5_7_8s r h6)
    (cut2_7_z_5s r 7 h15)
    (cut3_2_z_7s r 2 h13)
    (cut3_8_z_us r 2 3 h18)
    (cut3_5_z_8s r 2 h10)
    (cut3_7_z_5s r 2 h11)
    (cut8_2_z_us r 3 7 h23)
    (cut8_3_z_us r 3 2 h21)
    (cut8_5_z_us r 3 8 h20)
    (cut8_7_z_us r 3 5 h19)
    (cut5_2_8_7s r h5)
    (cut5_3_8_us r 2 h9)
    (cut5_8_z_us r 8 3 h17)
    (cut5_7_8_us r 5 h8)
    (cut7_2_z_us r 5 7 h24)
    (cut7_3_z_us r 5 2 h22)
    (cut7_8_z_us r 5 3 h16)
    (cut7_5_z_8s r 5 h7)

theorem seed26676 (r : Model) : Yes (asgn r) (seeds 26676) :=
  moveClause r 26676 (sparseMask 0x30b03d003e204d904ea061506c106d008b308d508f608fd096e0a6d0b0b310331c931cd31f13239326f3271336f38373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq6674 r) rfl
  let h13 := neg h (eq6672 r) rfl
  let h14 := neg h (eq6573 r) rfl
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
  fiveTest r.q 2 3 8 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_9_us r 2 h13)
    (cut2_8_9_us r 3 h11)
    (cut2_5_9_8s r h6)
    (cut2_9_z_5s r 9 h14)
    (cut3_2_z_9s r 2 h12)
    (cut3_8_z_us r 2 3 h16)
    (cut3_5_z_8s r 2 h9)
    (cut3_9_z_5s r 2 h10)
    (cut8_2_z_9p r 3 h19)
    (cut8_3_z_us r 3 2 h18)
    (cut8_5_z_us r 3 8 h17)
    (cut8_9_z_up r 3 5 h24)
    (cut5_2_8_9s r h5)
    (cut5_3_8_us r 2 h8)
    (cut5_8_z_us r 8 3 h15)
    (cut5_9_8_us r 5 h7)
    (cut9_2_z_up r 5 9 h20)
    (cut9_3_z_up r 5 2 h21)
    (cut9_8_z_up r 5 3 h23)
    (cut9_5_z_up r 5 8 h22)

theorem seed26677 (r : Model) : Yes (asgn r) (seeds 26677) :=
  moveClause r 26677 (sparseMask 0x31103ce04d9061506c108b308d5097109d00a6d0b0b310d31fd32013225323b326f32713373384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6718 r) rfl
  let h12 := neg h (eq6700 r) rfl
  let h13 := neg h (eq6698 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 3 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h13)
    (cut2_8_10_us r 3 h11)
    (cut2_5_10_8s r h6)
    (cut2_10_z_5s r 10 h14)
    (cut3_2_z_10s r 2 h12)
    (cut3_8_z_us r 2 3 h16)
    (cut3_5_z_8s r 2 h9)
    (cut3_10_z_5s r 2 h10)
    (cut8_2_z_10p r 3 h19)
    (cut8_3_z_us r 3 2 h18)
    (cut8_5_z_us r 3 8 h17)
    (cut8_10_z_up r 3 5 h20)
    (cut5_2_8_10s r h5)
    (cut5_3_8_us r 2 h8)
    (cut5_8_z_us r 8 3 h15)
    (cut5_10_8_us r 5 h7)
    (cut10_2_z_up r 5 10)
    (cut10_3_z_up r 5 2)
    (cut10_8_z_up r 5 3)
    (cut10_5_z_up r 5 8)

theorem seed26678 (r : Model) : Yes (asgn r) (seeds 26678) :=
  moveClause r 26678 (sparseMask 0x2f303d104d9060906c106f3079108b308e30a6d0b0b30d130d530f93123312731ad3245324732733275334533633365356b) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7137 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6757 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6658 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6568 r) rfl
  let h17 := neg h (eq6550 r) rfl
  let h18 := neg h (eq6548 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTest r.q 2 3 8 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_5_us r 2 h18)
    (cut2_8_5_us r 3 h16)
    (cut2_6_5_8s r h5)
    (cut2_5_z_6s r 5 h15)
    (cut3_2_z_5s r 2 h17)
    (cut3_8_z_us r 2 3 h20)
    (cut3_6_z_8s r 2 h10)
    (cut3_5_z_6s r 2 h12)
    (cut8_2_z_us r 3 5 h24)
    (cut8_3_z_us r 3 2 h23)
    (cut8_6_z_us r 3 8 h21)
    (cut8_5_z_us r 3 6 h22)
    (cut6_2_8_us r 5 h13)
    (cut6_3_8_us r 2 h9)
    (cut6_8_z_us r 8 3 h19)
    (cut6_5_8_us r 6 h6)
    (cut5_2_6_us r 5 h14)
    (cut5_3_6_us r 2 h11)
    (cut5_8_6_us r 3 h8)
    (cut5_6_z_8s r 6 h7)

theorem seed26679 (r : Model) : Yes (asgn r) (seeds 26679) :=
  moveClause r 26679 (sparseMask 0x30b03d003e204d904ea06f30791079e08b308e308f60901096e0a6d0b0b314331c931cd31f1324d3273327533f1383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6692 r) rfl
  let h12 := neg h (eq6674 r) rfl
  let h13 := neg h (eq6672 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 3 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_9_us r 2 h13)
    (cut2_8_9_us r 3 h11)
    (cut2_6_9_8s r h6)
    (cut2_9_z_6s r 9 h14)
    (cut3_2_z_9s r 2 h12)
    (cut3_8_z_us r 2 3 h16)
    (cut3_6_z_8s r 2 h9)
    (cut3_9_z_6s r 2 h10)
    (cut8_2_z_9p r 3 h19)
    (cut8_3_z_us r 3 2 h18)
    (cut8_6_z_us r 3 8 h17)
    (cut8_9_z_up r 3 6 h24)
    (cut6_2_8_9s r h5)
    (cut6_3_8_us r 2 h8)
    (cut6_8_z_us r 8 3 h15)
    (cut6_9_8_us r 6 h7)
    (cut9_2_z_up r 6 9 h20)
    (cut9_3_z_up r 6 2 h21)
    (cut9_8_z_up r 6 3 h23)
    (cut9_6_z_up r 6 8 h22)

theorem seed26680 (r : Model) : Yes (asgn r) (seeds 26680) :=
  moveClause r 26680 (sparseMask 0x31103ce04d906f3079108b308e3097509d00a6d0b0b314d31fd32013225324f3273327533f5384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6718 r) rfl
  let h12 := neg h (eq6700 r) rfl
  let h13 := neg h (eq6698 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 3 8 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h13)
    (cut2_8_10_us r 3 h11)
    (cut2_6_10_8s r h6)
    (cut2_10_z_6s r 10 h14)
    (cut3_2_z_10s r 2 h12)
    (cut3_8_z_us r 2 3 h16)
    (cut3_6_z_8s r 2 h9)
    (cut3_10_z_6s r 2 h10)
    (cut8_2_z_10p r 3 h19)
    (cut8_3_z_us r 3 2 h18)
    (cut8_6_z_us r 3 8 h17)
    (cut8_10_z_up r 3 6 h20)
    (cut6_2_8_10s r h5)
    (cut6_3_8_us r 2 h8)
    (cut6_8_z_us r 8 3 h15)
    (cut6_10_8_us r 6 h7)
    (cut10_2_z_up r 6 10)
    (cut10_3_z_up r 6 2)
    (cut10_8_z_up r 6 3)
    (cut10_6_z_up r 6 8)

theorem seed26681 (r : Model) : Yes (asgn r) (seeds 26681) :=
  moveClause r 26681 (sparseMask 0x35303d103e2045b04d904ea052105da05ec08a108b308f60909096e0a6d0b0b0b3331bd31d131d5327b3283328532df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6766 r) rfl
  let h8 := neg h (eq6765 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq559 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq427 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 3 8 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_z_us r 4 2 h16)
    (cut2_8_z_us r 4 3 h14)
    (cut2_9_z_8s r 4 h12)
    (cut2_4_z_9s r 4 h11)
    (cut3_2_z_us r 2 4 h18)
    (cut3_8_z_us r 2 3 h13)
    (cut3_9_z_8s r 2 h9)
    (cut3_4_z_9s r 2 h8)
    (cut8_2_z_us r 3 4 h17)
    (cut8_3_z_us r 3 2 h15)
    (cut8_9_z_up r 3 8 h24)
    (cut8_4_z_9p r 3 h21)
    (cut9_2_z_up r 8 4 h19)
    (cut9_3_z_up r 8 2 h20)
    (cut9_8_z_up r 8 3 h23)
    (cut9_4_z_up r 8 9 h22)
    (cut4_2_9_us r 4 h10)
    (cut4_3_9_us r 2 h7)
    (cut4_8_9_us r 3 h5)
    (cut4_9_z_8s r 9 h6)

theorem seed26682 (r : Model) : Yes (asgn r) (seeds 26682) :=
  moveClause r 26682 (sparseMask 0x2f303d103e204d904ea061b06c006d008b308f60909096e0a6d0b0b30d130d530f931d931dd327b32873289336f3383356f) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7139 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq6550 r) rfl
  let h15 := neg h (eq6548 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 3 8 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_5_us r 2 h15)
    (cut2_8_5_us r 3 h13)
    (cut2_9_5_8s r h5)
    (cut2_5_z_9s r 5 h12)
    (cut3_2_z_5s r 2 h14)
    (cut3_8_z_us r 2 3 h16)
    (cut3_9_z_8s r 2 h10)
    (cut3_5_z_9s r 2 h9)
    (cut8_2_z_us r 3 5 h18)
    (cut8_3_z_us r 3 2 h17)
    (cut8_9_z_up r 3 8 h24)
    (cut8_5_z_9p r 3 h21)
    (cut9_2_z_up r 8 5 h19)
    (cut9_3_z_up r 8 2 h20)
    (cut9_8_z_up r 8 3 h23)
    (cut9_5_z_up r 8 9 h22)
    (cut5_2_9_us r 5 h11)
    (cut5_3_9_us r 2 h8)
    (cut5_8_9_us r 3 h6)
    (cut5_9_z_8s r 9 h7)

theorem seed26683 (r : Model) : Yes (asgn r) (seeds 26683) :=
  moveClause r 26683 (sparseMask 0x35303d1045b04d9052705d808a108b3097d09d00a6d0b0b0b3331c532053209327d329b329d32e132ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq559 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq427 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 3 8 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_z_us r 4 2 h16)
    (cut2_8_z_us r 4 3 h14)
    (cut2_10_z_8s r 4 h12)
    (cut2_4_z_10s r 4 h11)
    (cut3_2_z_us r 2 4 h18)
    (cut3_8_z_us r 2 3 h13)
    (cut3_10_z_8s r 2 h9)
    (cut3_4_z_10s r 2 h8)
    (cut8_2_z_us r 3 4 h17)
    (cut8_3_z_us r 3 2 h15)
    (cut8_10_z_up r 3 8 h20)
    (cut8_4_z_10p r 3 h19)
    (cut10_2_z_up r 8 4)
    (cut10_3_z_up r 8 2)
    (cut10_8_z_up r 8 3)
    (cut10_4_z_up r 8 10)
    (cut4_2_10_us r 4 h10)
    (cut4_3_10_us r 2 h7)
    (cut4_8_10_us r 3 h5)
    (cut4_10_z_8s r 10 h6)

theorem seed26684 (r : Model) : Yes (asgn r) (seeds 26684) :=
  moveClause r 26684 (sparseMask 0x2f303d104d9062106be08b3097d09d00a6d0b0b30d130d530f9320d3211327d329f32a1337333973571) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7140 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq6550 r) rfl
  let h15 := neg h (eq6548 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 3 8 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_5_us r 2 h15)
    (cut2_8_5_us r 3 h13)
    (cut2_10_5_8s r h5)
    (cut2_5_z_10s r 5 h12)
    (cut3_2_z_5s r 2 h14)
    (cut3_8_z_us r 2 3 h16)
    (cut3_10_z_8s r 2 h10)
    (cut3_5_z_10s r 2 h9)
    (cut8_2_z_us r 3 5 h18)
    (cut8_3_z_us r 3 2 h17)
    (cut8_10_z_up r 3 8 h20)
    (cut8_5_z_10p r 3 h19)
    (cut10_2_z_up r 8 5)
    (cut10_3_z_up r 8 2)
    (cut10_8_z_up r 8 3)
    (cut10_5_z_up r 8 10)
    (cut5_2_10_us r 5 h11)
    (cut5_3_10_us r 2 h8)
    (cut5_8_10_us r 3 h6)
    (cut5_10_z_8s r 10 h7)

theorem seed26685 (r : Model) : Yes (asgn r) (seeds 26685) :=
  moveClause r 26685 (sparseMask 0x30b03d004d908b3090f097d09d00a6d0b0b31c931cd31f13229327d32ad3841) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7500 r) rfl
  let h6 := neg h (eq6786 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6674 r) rfl
  let h11 := neg h (eq6672 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq489 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 2 3 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_9_us r 2 h11)
    (cut2_8_9_us r 3 h9)
    (cut2_10_9_8s r h5)
    (cut2_9_z_10s r 9 h8)
    (cut3_2_z_9s r 2 h10)
    (cut3_8_z_us r 2 3 h12)
    (cut3_10_z_8s r 2 h7)
    (cut3_9_z_10s r 2 h6)
    (cut8_2_z_9p r 3 h14)
    (cut8_3_z_us r 3 2 h13)
    (cut8_10_z_up r 3 8 h15)
    (cut8_9_z_10p r 3)
    (cut10_2_z_up r 8 9)
    (cut10_3_z_up r 8 2)
    (cut10_8_z_up r 8 3)
    (cut10_9_z_up r 8 10)
    (cut9_2_10_up r 9)
    (cut9_3_10_up r 2)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)

theorem seed26686 (r : Model) : Yes (asgn r) (seeds 26686) :=
  moveClause r 26686 (sparseMask 0x2f903a703e204af04ea052105ec072f0745079e093d094b09610a6d0b110b593113311731433283328532e732e936773679) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7272 r) rfl
  let h6 := neg h (eq7271 r) rfl
  let h7 := neg h (eq6816 r) rfl
  let h8 := neg h (eq6815 r) rfl
  let h9 := neg h (eq6766 r) rfl
  let h10 := neg h (eq6765 r) rfl
  let h11 := neg h (eq6605 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 3 9 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_6_us r 2 h13)
    (cut2_9_6_us r 3 h11)
    (cut2_4_6_9s r h6)
    (cut2_6_z_us r 6 4 h18)
    (cut3_2_z_6s r 2 h12)
    (cut3_9_z_us r 2 3 h16)
    (cut3_4_z_9s r 2 h10)
    (cut3_6_z_us r 2 4 h17)
    (cut9_2_z_up r 3 6 h21)
    (cut9_3_z_up r 3 2 h22)
    (cut9_4_z_up r 3 9 h23)
    (cut9_6_z_up r 3 4 h24)
    (cut4_2_9_6s r h5)
    (cut4_3_9_us r 2 h9)
    (cut4_9_z_us r 9 3 h15)
    (cut4_6_9_us r 4 h8)
    (cut6_2_z_us r 4 6 h20)
    (cut6_3_z_us r 4 2 h19)
    (cut6_9_z_us r 4 3 h14)
    (cut6_4_z_9s r 4 h7)

theorem seed26687 (r : Model) : Yes (asgn r) (seeds 26687) :=
  moveClause r 26687 (sparseMask 0x2ff03bd03e204c504ea052105ec07f308070856093d094b09690a6d0b110b633153315731813283328532eb32ed376f3771) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7396 r) rfl
  let h6 := neg h (eq7395 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6766 r) rfl
  let h10 := neg h (eq6765 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 3 9 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_7_us r 2 h13)
    (cut2_9_7_us r 3 h11)
    (cut2_4_7_9s r h6)
    (cut2_7_z_us r 7 4 h18)
    (cut3_2_z_7s r 2 h12)
    (cut3_9_z_us r 2 3 h16)
    (cut3_4_z_9s r 2 h10)
    (cut3_7_z_us r 2 4 h17)
    (cut9_2_z_up r 3 7 h21)
    (cut9_3_z_up r 3 2 h22)
    (cut9_4_z_up r 3 9 h23)
    (cut9_7_z_up r 3 4 h24)
    (cut4_2_9_7s r h5)
    (cut4_3_9_us r 2 h9)
    (cut4_9_z_us r 9 3 h15)
    (cut4_7_9_us r 4 h8)
    (cut7_2_z_us r 4 7 h20)
    (cut7_3_z_us r 4 2 h19)
    (cut7_9_z_us r 4 3 h14)
    (cut7_4_z_9s r 4 h7)

theorem seed26688 (r : Model) : Yes (asgn r) (seeds 26688) :=
  moveClause r 26688 (sparseMask 0x30503d103e204d904ea052105da05ec08a108b308f6093d094b096e0a6d0b110b6b3191319531bd3283328532ef38333835) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7494 r) rfl
  let h6 := neg h (eq7493 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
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
  fiveTest r.q 2 3 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_8_us r 2 h12)
    (cut2_9_8_us r 3 h10)
    (cut2_4_8_9s r h6)
    (cut2_8_z_us r 8 4 h16)
    (cut3_2_z_8s r 2 h11)
    (cut3_9_z_us r 2 3 h14)
    (cut3_4_z_9s r 2 h9)
    (cut3_8_z_us r 2 4 h15)
    (cut9_2_z_up r 3 8 h19)
    (cut9_3_z_up r 3 2 h20)
    (cut9_4_z_up r 3 9 h22)
    (cut9_8_z_up r 3 4 h23)
    (cut4_2_9_8s r h5)
    (cut4_3_9_us r 2 h8)
    (cut4_9_z_us r 9 3 h13)
    (cut4_8_9_us r 4 h7)
    (cut8_2_z_us r 4 8 h18)
    (cut8_3_z_us r 4 2 h17)
    (cut8_9_z_up r 4 3 h24)
    (cut8_4_z_9p r 4 h21)

theorem seed26689 (r : Model) : Yes (asgn r) (seeds 26689) :=
  moveClause r 26689 (sparseMask 0x31104ea052105ec093d094b099d09a90a6d0b110b7531fd320132293283328532f138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6720 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 2 3 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h12)
    (cut2_9_10_us r 3 h10)
    (cut2_4_10_9s r h6)
    (cut2_10_z_us r 10 4 h14)
    (cut3_2_z_10s r 2 h11)
    (cut3_9_z_us r 2 3 h16)
    (cut3_4_z_9s r 2 h9)
    (cut3_10_z_us r 2 4 h13)
    (cut9_2_z_10p r 3)
    (cut9_3_z_up r 3 2 h17)
    (cut9_4_z_up r 3 9 h18)
    (cut9_10_z_up r 3 4)
    (cut4_2_9_10s r h5)
    (cut4_3_9_us r 2 h8)
    (cut4_9_z_us r 9 3 h15)
    (cut4_10_9_us r 4 h7)
    (cut10_2_z_up r 4 10)
    (cut10_3_z_up r 4 2)
    (cut10_9_z_up r 4 3)
    (cut10_4_z_up r 4 9)

theorem seed26690 (r : Model) : Yes (asgn r) (seeds 26690) :=
  moveClause r 26690 (sparseMask 0x2ff03bd03e204c504ea061b06d007b10856093d095709690a6d0b1130ef315331573181323532873289337d337f37733775) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7398 r) rfl
  let h6 := neg h (eq7397 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6615 r) rfl
  let h14 := neg h (eq6613 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 3 9 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_7_us r 2 h14)
    (cut2_9_7_us r 3 h12)
    (cut2_5_7_9s r h6)
    (cut2_7_z_5s r 7 h15)
    (cut3_2_z_7s r 2 h13)
    (cut3_9_z_us r 2 3 h18)
    (cut3_5_z_9s r 2 h10)
    (cut3_7_z_5s r 2 h11)
    (cut9_2_z_up r 3 7 h21)
    (cut9_3_z_up r 3 2 h22)
    (cut9_5_z_up r 3 9 h23)
    (cut9_7_z_up r 3 5 h24)
    (cut5_2_9_7s r h5)
    (cut5_3_9_us r 2 h9)
    (cut5_9_z_us r 9 3 h17)
    (cut5_7_9_us r 5 h8)
    (cut7_2_z_us r 5 7 h20)
    (cut7_3_z_us r 5 2 h19)
    (cut7_9_z_us r 5 3 h16)
    (cut7_5_z_9s r 5 h7)

theorem seed26691 (r : Model) : Yes (asgn r) (seeds 26691) :=
  moveClause r 26691 (sparseMask 0x30503d103e204d904ea061b06c006d0086508f6093d0957096e0a6d0b1130f93191319531bd323732873289338338373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6646 r) rfl
  let h13 := neg h (eq6644 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 3 9 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_8_us r 2 h13)
    (cut2_9_8_us r 3 h11)
    (cut2_5_8_9s r h6)
    (cut2_8_z_5s r 8 h14)
    (cut3_2_z_8s r 2 h12)
    (cut3_9_z_us r 2 3 h16)
    (cut3_5_z_9s r 2 h9)
    (cut3_8_z_5s r 2 h10)
    (cut9_2_z_up r 3 8 h19)
    (cut9_3_z_up r 3 2 h20)
    (cut9_5_z_up r 3 9 h22)
    (cut9_8_z_up r 3 5 h23)
    (cut5_2_9_8s r h5)
    (cut5_3_9_us r 2 h8)
    (cut5_9_z_us r 9 3 h15)
    (cut5_8_9_us r 5 h7)
    (cut8_2_z_us r 5 8 h18)
    (cut8_3_z_us r 5 2 h17)
    (cut8_9_z_up r 5 3 h24)
    (cut8_5_z_9p r 5 h21)

theorem seed26692 (r : Model) : Yes (asgn r) (seeds 26692) :=
  moveClause r 26692 (sparseMask 0x31104ea061b06d0093d095709710a6d0b11310d31fd32013229323b32873289338738bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6700 r) rfl
  let h13 := neg h (eq6698 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 2 3 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h13)
    (cut2_9_10_us r 3 h11)
    (cut2_5_10_9s r h6)
    (cut2_10_z_5s r 10 h14)
    (cut3_2_z_10s r 2 h12)
    (cut3_9_z_us r 2 3 h16)
    (cut3_5_z_9s r 2 h9)
    (cut3_10_z_5s r 2 h10)
    (cut9_2_z_10p r 3)
    (cut9_3_z_up r 3 2 h17)
    (cut9_5_z_up r 3 9 h18)
    (cut9_10_z_up r 3 5)
    (cut5_2_9_10s r h5)
    (cut5_3_9_us r 2 h8)
    (cut5_9_z_us r 9 3 h15)
    (cut5_10_9_us r 5 h7)
    (cut10_2_z_up r 5 10)
    (cut10_3_z_up r 5 2)
    (cut10_9_z_up r 5 3)
    (cut10_5_z_up r 5 9)

theorem seed26693 (r : Model) : Yes (asgn r) (seeds 26693) :=
  moveClause r 26693 (sparseMask 0x2f303e204ea060906d006f9079e093d09610a6d0b1130d130d531033123312731e532453247328b328d334933773379357b) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7145 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6686 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6573 r) rfl
  let h17 := neg h (eq6550 r) rfl
  let h18 := neg h (eq6548 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 2 3 9 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_5_us r 2 h18)
    (cut2_9_5_us r 3 h16)
    (cut2_6_5_9s r h5)
    (cut2_5_z_6s r 5 h15)
    (cut3_2_z_5s r 2 h17)
    (cut3_9_z_us r 2 3 h20)
    (cut3_6_z_9s r 2 h10)
    (cut3_5_z_6s r 2 h12)
    (cut9_2_z_up r 3 5 h21)
    (cut9_3_z_up r 3 2 h22)
    (cut9_6_z_up r 3 9 h24)
    (cut9_5_z_up r 3 6 h23)
    (cut6_2_9_us r 5 h13)
    (cut6_3_9_us r 2 h9)
    (cut6_9_z_us r 9 3 h19)
    (cut6_5_9_us r 6 h6)
    (cut5_2_6_us r 5 h14)
    (cut5_3_6_us r 2 h11)
    (cut5_9_6_us r 3 h8)
    (cut5_6_z_9s r 6 h7)

theorem seed26694 (r : Model) : Yes (asgn r) (seeds 26694) :=
  moveClause r 26694 (sparseMask 0x30503d103e204d904ea06f90790079e086908f6093d0961096e0a6d0b1131393191319531bd324b328b328d33ff383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6646 r) rfl
  let h13 := neg h (eq6644 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 3 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_8_us r 2 h13)
    (cut2_9_8_us r 3 h11)
    (cut2_6_8_9s r h6)
    (cut2_8_z_6s r 8 h14)
    (cut3_2_z_8s r 2 h12)
    (cut3_9_z_us r 2 3 h16)
    (cut3_6_z_9s r 2 h9)
    (cut3_8_z_6s r 2 h10)
    (cut9_2_z_up r 3 8 h19)
    (cut9_3_z_up r 3 2 h20)
    (cut9_6_z_up r 3 9 h22)
    (cut9_8_z_up r 3 6 h23)
    (cut6_2_9_8s r h5)
    (cut6_3_9_us r 2 h8)
    (cut6_9_z_us r 9 3 h15)
    (cut6_8_9_us r 6 h7)
    (cut8_2_z_us r 6 8 h18)
    (cut8_3_z_us r 6 2 h17)
    (cut8_9_z_up r 6 3 h24)
    (cut8_6_z_9p r 6 h21)

theorem seed26695 (r : Model) : Yes (asgn r) (seeds 26695) :=
  moveClause r 26695 (sparseMask 0x31104ea06f9079e093d096109750a6d0b11314d31fd32013229324f328b328d340338c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6720 r) rfl
  let h12 := neg h (eq6700 r) rfl
  let h13 := neg h (eq6698 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 2 3 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h13)
    (cut2_9_10_us r 3 h11)
    (cut2_6_10_9s r h6)
    (cut2_10_z_6s r 10 h14)
    (cut3_2_z_10s r 2 h12)
    (cut3_9_z_us r 2 3 h16)
    (cut3_6_z_9s r 2 h9)
    (cut3_10_z_6s r 2 h10)
    (cut9_2_z_10p r 3)
    (cut9_3_z_up r 3 2 h17)
    (cut9_6_z_up r 3 9 h18)
    (cut9_10_z_up r 3 6)
    (cut6_2_9_10s r h5)
    (cut6_3_9_us r 2 h8)
    (cut6_9_z_us r 9 3 h15)
    (cut6_10_9_us r 6 h7)
    (cut10_2_z_up r 6 10)
    (cut10_3_z_up r 6 2)
    (cut10_9_z_up r 6 3)
    (cut10_6_z_up r 6 9)

theorem seed26696 (r : Model) : Yes (asgn r) (seeds 26696) :=
  moveClause r 26696 (sparseMask 0x31104d804ea087308f6093d096e097d0a6d0b1131c531fd32013229327d329338c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6720 r) rfl
  let h9 := neg h (eq6700 r) rfl
  let h10 := neg h (eq6698 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 2 3 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_10_us r 2 h10)
    (cut2_9_10_us r 3 h8)
    (cut2_8_10_9s r h5)
    (cut2_10_z_8s r 10 h11)
    (cut3_2_z_10s r 2 h9)
    (cut3_9_z_us r 2 3 h12)
    (cut3_8_z_9s r 2 h6)
    (cut3_10_z_8s r 2 h7)
    (cut9_2_z_10p r 3)
    (cut9_3_z_up r 3 2 h14)
    (cut9_8_z_up r 3 9 h15)
    (cut9_10_z_up r 3 8)
    (cut8_2_9_10p r )
    (cut8_3_9_up r 2 h13)
    (cut8_9_z_up r 9 3 h16)
    (cut8_10_9_up r 8)
    (cut10_2_z_up r 8 10)
    (cut10_3_z_up r 8 2)
    (cut10_9_z_up r 8 3)
    (cut10_8_z_up r 8 9)

theorem seed26697 (r : Model) : Yes (asgn r) (seeds 26697) :=
  moveClause r 26697 (sparseMask 0x2f303e204ea0621093d09810a6d0b1130d130d53103320d32113295329f32a13387339b3581) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7148 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6774 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq6550 r) rfl
  let h15 := neg h (eq6548 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 2 3 9 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_5_us r 2 h15)
    (cut2_9_5_us r 3 h13)
    (cut2_10_5_9s r h5)
    (cut2_5_z_10s r 5 h12)
    (cut3_2_z_5s r 2 h14)
    (cut3_9_z_us r 2 3 h16)
    (cut3_10_z_9s r 2 h10)
    (cut3_5_z_10s r 2 h9)
    (cut9_2_z_up r 3 5 h17)
    (cut9_3_z_up r 3 2 h18)
    (cut9_10_z_up r 3 9)
    (cut9_5_z_10p r 3)
    (cut10_2_z_up r 9 5)
    (cut10_3_z_up r 9 2)
    (cut10_9_z_up r 9 3)
    (cut10_5_z_up r 9 10)
    (cut5_2_10_us r 5 h11)
    (cut5_3_10_us r 2 h8)
    (cut5_9_10_us r 3 h6)
    (cut5_10_z_9s r 10 h7)

theorem seed26698 (r : Model) : Yes (asgn r) (seeds 26698) :=
  moveClause r 26698 (sparseMask 0x30503ce03e204d604ea0879093d09810a6d0b113191319531bd3225329532ab3841) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7500 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6666 r) rfl
  let h10 := neg h (eq6646 r) rfl
  let h11 := neg h (eq6644 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := pos h (eq488 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq630 r) rfl
  fiveTest r.q 2 3 9 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_8_us r 2 h11)
    (cut2_9_8_us r 3 h9)
    (cut2_10_8_9s r h5)
    (cut2_8_z_10s r 8 h8)
    (cut3_2_z_8s r 2 h10)
    (cut3_9_z_us r 2 3 h12)
    (cut3_10_z_9s r 2 h7)
    (cut3_8_z_10s r 2 h6)
    (cut9_2_z_up r 3 8 h14)
    (cut9_3_z_up r 3 2 h16)
    (cut9_10_z_up r 3 9)
    (cut9_8_z_10p r 3)
    (cut10_2_z_up r 9 8)
    (cut10_3_z_up r 9 2)
    (cut10_9_z_up r 9 3)
    (cut10_8_z_up r 9 10)
    (cut8_2_10_up r 8 h13)
    (cut8_3_10_up r 2 h15)
    (cut8_9_10_up r 3)
    (cut8_10_z_9p r 10)

theorem seed26699 (r : Model) : Yes (asgn r) (seeds 26699) :=
  moveClause r 26699 (sparseMask 0x2f903a704af0527072f074509a909b509c70a6d0b150b5931133117314d329b329d32f732f93689368b) (by decide +kernel) fun h =>
  let h0 := neg h (eq382 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7281 r) rfl
  let h6 := neg h (eq7280 r) rfl
  let h7 := neg h (eq6824 r) rfl
  let h8 := neg h (eq6823 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6610 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 2 3 10 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_6_us r 2 h13)
    (cut2_10_6_us r 3 h11)
    (cut2_4_6_10s r h6)
    (cut2_6_z_us r 6 4 h18)
    (cut3_2_z_6s r 2 h12)
    (cut3_10_z_us r 2 3 h16)
    (cut3_4_z_10s r 2 h10)
    (cut3_6_z_us r 2 4 h17)
    (cut10_2_z_up r 3 6)
    (cut10_3_z_up r 3 2)
    (cut10_4_z_up r 3 10)
    (cut10_6_z_up r 3 4)
    (cut4_2_10_6s r h5)
    (cut4_3_10_us r 2 h9)
    (cut4_10_z_us r 10 3 h15)
    (cut4_6_10_us r 4 h8)
    (cut6_2_z_us r 4 6 h20)
    (cut6_3_z_us r 4 2 h19)
    (cut6_10_z_us r 4 3 h14)
    (cut6_4_z_10s r 4 h7)

theorem seed26700 (r : Model) : Yes (asgn r) (seeds 26700) :=
  moveClause r 26700 (sparseMask 0x2ff03bd04c5052707f3080709a909b509cd0a6d0b150b6331533157318b329b329d32fb32fd37833785) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7406 r) rfl
  let h6 := neg h (eq7405 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6778 r) rfl
  let h10 := neg h (eq6777 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 2 3 10 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_7_us r 2 h13)
    (cut2_10_7_us r 3 h11)
    (cut2_4_7_10s r h6)
    (cut2_7_z_us r 7 4 h18)
    (cut3_2_z_7s r 2 h12)
    (cut3_10_z_us r 2 3 h16)
    (cut3_4_z_10s r 2 h10)
    (cut3_7_z_us r 2 4 h17)
    (cut10_2_z_up r 3 7)
    (cut10_3_z_up r 3 2)
    (cut10_4_z_up r 3 10)
    (cut10_7_z_up r 3 4)
    (cut4_2_10_7s r h5)
    (cut4_3_10_us r 2 h9)
    (cut4_10_z_us r 10 3 h15)
    (cut4_7_10_us r 4 h8)
    (cut7_2_z_us r 4 7 h20)
    (cut7_3_z_us r 4 2 h19)
    (cut7_10_z_us r 4 3 h14)
    (cut7_4_z_10s r 4 h7)

theorem seed26701 (r : Model) : Yes (asgn r) (seeds 26701) :=
  moveClause r 26701 (sparseMask 0x30503d104d9052705d808a108b309a909b509d00a6d0b150b6b3191319531c5329b329d32ff38473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7504 r) rfl
  let h6 := neg h (eq7503 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 3 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_8_us r 2 h12)
    (cut2_10_8_us r 3 h10)
    (cut2_4_8_10s r h6)
    (cut2_8_z_us r 8 4 h16)
    (cut3_2_z_8s r 2 h11)
    (cut3_10_z_us r 2 3 h14)
    (cut3_4_z_10s r 2 h9)
    (cut3_8_z_us r 2 4 h15)
    (cut10_2_z_up r 3 8)
    (cut10_3_z_up r 3 2)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut4_2_10_8s r h5)
    (cut4_3_10_us r 2 h8)
    (cut4_10_z_us r 10 3 h13)
    (cut4_8_10_us r 4 h7)
    (cut8_2_z_us r 4 8 h18)
    (cut8_3_z_us r 4 2 h17)
    (cut8_10_z_up r 4 3 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed26702 (r : Model) : Yes (asgn r) (seeds 26702) :=
  moveClause r 26702 (sparseMask 0x30b03e204ea0527092f093d09a909b50a6d0b150b7131c931cd31f9329b329d330138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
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
  fiveTest r.q 2 3 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_9_us r 2 h12)
    (cut2_10_9_us r 3 h10)
    (cut2_4_9_10s r h6)
    (cut2_9_z_us r 9 4 h16)
    (cut3_2_z_9s r 2 h11)
    (cut3_10_z_us r 2 3 h14)
    (cut3_4_z_10s r 2 h9)
    (cut3_9_z_us r 2 4 h15)
    (cut10_2_z_up r 3 9)
    (cut10_3_z_up r 3 2)
    (cut10_4_z_up r 3 10)
    (cut10_9_z_up r 3 4)
    (cut4_2_10_9s r h5)
    (cut4_3_10_us r 2 h8)
    (cut4_10_z_us r 10 3 h13)
    (cut4_9_10_us r 4 h7)
    (cut9_2_z_up r 4 9 h17)
    (cut9_3_z_up r 4 2 h18)
    (cut9_10_z_up r 4 3)
    (cut9_4_z_10p r 4)

theorem seed26703 (r : Model) : Yes (asgn r) (seeds 26703) :=
  moveClause r 26703 (sparseMask 0x30503d104d9062106be086509a909bf09d00a6d0b1530f93191319531c53237329f32a13397384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6646 r) rfl
  let h13 := neg h (eq6644 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 3 10 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_8_us r 2 h13)
    (cut2_10_8_us r 3 h11)
    (cut2_5_8_10s r h6)
    (cut2_8_z_5s r 8 h14)
    (cut3_2_z_8s r 2 h12)
    (cut3_10_z_us r 2 3 h16)
    (cut3_5_z_10s r 2 h9)
    (cut3_8_z_5s r 2 h10)
    (cut10_2_z_up r 3 8)
    (cut10_3_z_up r 3 2)
    (cut10_5_z_up r 3 10)
    (cut10_8_z_up r 3 5)
    (cut5_2_10_8s r h5)
    (cut5_3_10_us r 2 h8)
    (cut5_10_z_us r 10 3 h15)
    (cut5_8_10_us r 5 h7)
    (cut8_2_z_us r 5 8 h18)
    (cut8_3_z_us r 5 2 h17)
    (cut8_10_z_up r 5 3 h20)
    (cut8_5_z_10p r 5 h19)

theorem seed26704 (r : Model) : Yes (asgn r) (seeds 26704) :=
  moveClause r 26704 (sparseMask 0x30b03e204ea062108fd09a909bf0a6d0b15310331c931cd31f93239329f32a1339b38bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6674 r) rfl
  let h13 := neg h (eq6672 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 2 3 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_9_us r 2 h13)
    (cut2_10_9_us r 3 h11)
    (cut2_5_9_10s r h6)
    (cut2_9_z_5s r 9 h14)
    (cut3_2_z_9s r 2 h12)
    (cut3_10_z_us r 2 3 h16)
    (cut3_5_z_10s r 2 h9)
    (cut3_9_z_5s r 2 h10)
    (cut10_2_z_up r 3 9)
    (cut10_3_z_up r 3 2)
    (cut10_5_z_up r 3 10)
    (cut10_9_z_up r 3 5)
    (cut5_2_10_9s r h5)
    (cut5_3_10_us r 2 h8)
    (cut5_10_z_us r 10 3 h15)
    (cut5_9_10_us r 5 h7)
    (cut9_2_z_up r 5 9 h17)
    (cut9_3_z_up r 5 2 h18)
    (cut9_10_z_up r 5 3)
    (cut9_5_z_10p r 5)

theorem seed26705 (r : Model) : Yes (asgn r) (seeds 26705) :=
  moveClause r 26705 (sparseMask 0x2f3060906ff09a909c70a6d0b1530d130d5310d3123312732193245324732a332a5334d338b338d358b) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7153 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6578 r) rfl
  let h17 := neg h (eq6550 r) rfl
  let h18 := neg h (eq6548 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1238 r) rfl
  fiveTest r.q 2 3 10 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_5_us r 2 h18)
    (cut2_10_5_us r 3 h16)
    (cut2_6_5_10s r h5)
    (cut2_5_z_6s r 5 h15)
    (cut3_2_z_5s r 2 h17)
    (cut3_10_z_us r 2 3 h20)
    (cut3_6_z_10s r 2 h10)
    (cut3_5_z_6s r 2 h12)
    (cut10_2_z_up r 3 5)
    (cut10_3_z_up r 3 2)
    (cut10_6_z_up r 3 10)
    (cut10_5_z_up r 3 6)
    (cut6_2_10_us r 5 h13)
    (cut6_3_10_us r 2 h9)
    (cut6_10_z_us r 10 3 h19)
    (cut6_5_10_us r 6 h6)
    (cut5_2_6_us r 5 h14)
    (cut5_3_6_us r 2 h11)
    (cut5_10_6_us r 3 h8)
    (cut5_6_z_10s r 6 h7)

theorem seed26706 (r : Model) : Yes (asgn r) (seeds 26706) :=
  moveClause r 26706 (sparseMask 0x30503d104d906ff078e086909a909c709d00a6d0b1531393191319531c5324b32a332a5340d384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6646 r) rfl
  let h13 := neg h (eq6644 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 3 10 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_8_us r 2 h13)
    (cut2_10_8_us r 3 h11)
    (cut2_6_8_10s r h6)
    (cut2_8_z_6s r 8 h14)
    (cut3_2_z_8s r 2 h12)
    (cut3_10_z_us r 2 3 h16)
    (cut3_6_z_10s r 2 h9)
    (cut3_8_z_6s r 2 h10)
    (cut10_2_z_up r 3 8)
    (cut10_3_z_up r 3 2)
    (cut10_6_z_up r 3 10)
    (cut10_8_z_up r 3 6)
    (cut6_2_10_8s r h5)
    (cut6_3_10_us r 2 h8)
    (cut6_10_z_us r 10 3 h15)
    (cut6_8_10_us r 6 h7)
    (cut8_2_z_us r 6 8 h18)
    (cut8_3_z_us r 6 2 h17)
    (cut8_10_z_up r 6 3 h20)
    (cut8_6_z_10p r 6 h19)

theorem seed26707 (r : Model) : Yes (asgn r) (seeds 26707) :=
  moveClause r 26707 (sparseMask 0x30b03e204ea06ff090109a909c70a6d0b15314331c931cd31f9324d32a332a5341138c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6674 r) rfl
  let h13 := neg h (eq6672 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 2 3 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_9_us r 2 h13)
    (cut2_10_9_us r 3 h11)
    (cut2_6_9_10s r h6)
    (cut2_9_z_6s r 9 h14)
    (cut3_2_z_9s r 2 h12)
    (cut3_10_z_us r 2 3 h16)
    (cut3_6_z_10s r 2 h9)
    (cut3_9_z_6s r 2 h10)
    (cut10_2_z_up r 3 9)
    (cut10_3_z_up r 3 2)
    (cut10_6_z_up r 3 10)
    (cut10_9_z_up r 3 6)
    (cut6_2_10_9s r h5)
    (cut6_3_10_us r 2 h8)
    (cut6_10_z_us r 10 3 h15)
    (cut6_9_10_us r 6 h7)
    (cut9_2_z_up r 6 9 h17)
    (cut9_3_z_up r 6 2 h18)
    (cut9_10_z_up r 6 3)
    (cut9_6_z_10p r 6)

theorem seed26708 (r : Model) : Yes (asgn r) (seeds 26708) :=
  moveClause r 26708 (sparseMask 0x2f3060f07c709a909cd0a6d0b1530d130d5310d3163316732213259325b32a732a9335f33913393358d) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7154 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6745 r) rfl
  let h12 := neg h (eq6744 r) rfl
  let h13 := neg h (eq6716 r) rfl
  let h14 := neg h (eq6623 r) rfl
  let h15 := neg h (eq6621 r) rfl
  let h16 := neg h (eq6578 r) rfl
  let h17 := neg h (eq6550 r) rfl
  let h18 := neg h (eq6548 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1238 r) rfl
  fiveTest r.q 2 3 10 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_5_us r 2 h18)
    (cut2_10_5_us r 3 h16)
    (cut2_7_5_10s r h5)
    (cut2_5_z_7s r 5 h15)
    (cut3_2_z_5s r 2 h17)
    (cut3_10_z_us r 2 3 h20)
    (cut3_7_z_10s r 2 h10)
    (cut3_5_z_7s r 2 h12)
    (cut10_2_z_up r 3 5)
    (cut10_3_z_up r 3 2)
    (cut10_7_z_up r 3 10)
    (cut10_5_z_up r 3 7)
    (cut7_2_10_us r 5 h13)
    (cut7_3_10_us r 2 h9)
    (cut7_10_z_us r 10 3 h19)
    (cut7_5_10_us r 7 h6)
    (cut5_2_7_us r 5 h14)
    (cut5_3_7_us r 2 h11)
    (cut5_10_7_us r 3 h8)
    (cut5_7_z_10s r 7 h7)

theorem seed26709 (r : Model) : Yes (asgn r) (seeds 26709) :=
  moveClause r 26709 (sparseMask 0x30b03b803e204ea07c70905096609a909cd0a6d0b15318131c931cd31f9326332a732a938c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6696 r) rfl
  let h10 := neg h (eq6674 r) rfl
  let h11 := neg h (eq6672 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 2 3 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_9_us r 2 h11)
    (cut2_10_9_us r 3 h9)
    (cut2_7_9_10s r h5)
    (cut2_9_z_7s r 9 h12)
    (cut3_2_z_9s r 2 h10)
    (cut3_10_z_us r 2 3 h14)
    (cut3_7_z_10s r 2 h7)
    (cut3_9_z_7s r 2 h8)
    (cut10_2_z_up r 3 9)
    (cut10_3_z_up r 3 2)
    (cut10_7_z_up r 3 10)
    (cut10_9_z_up r 3 7)
    (cut7_2_10_9p r h15)
    (cut7_3_10_us r 2 h6)
    (cut7_10_z_us r 10 3 h13)
    (cut7_9_10_up r 7 h18)
    (cut9_2_z_up r 7 9 h16)
    (cut9_3_z_up r 7 2 h17)
    (cut9_10_z_up r 7 3)
    (cut9_7_z_10p r 7)

theorem seed26710 (r : Model) : Yes (asgn r) (seeds 26710) :=
  moveClause r 26710 (sparseMask 0x2f303ce04d6061506be087909a909d00a6d0b1530d130d5310d31a131a5326f327132ab33733397358f) (by decide +kernel) fun h =>
  let h0 := neg h (eq379 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7155 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6756 r) rfl
  let h10 := neg h (eq6755 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6652 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6550 r) rfl
  let h15 := neg h (eq6548 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 3 10 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_5_us r 2 h15)
    (cut2_10_5_us r 3 h13)
    (cut2_8_5_10s r h5)
    (cut2_5_z_8s r 5 h12)
    (cut3_2_z_5s r 2 h14)
    (cut3_10_z_us r 2 3 h16)
    (cut3_8_z_10s r 2 h8)
    (cut3_5_z_8s r 2 h10)
    (cut10_2_z_up r 3 5)
    (cut10_3_z_up r 3 2)
    (cut10_8_z_up r 3 10)
    (cut10_5_z_up r 3 8)
    (cut8_2_10_up r 5 h17)
    (cut8_3_10_up r 2 h18)
    (cut8_10_z_up r 10 3 h20)
    (cut8_5_10_up r 8 h19)
    (cut5_2_8_us r 5 h11)
    (cut5_3_8_us r 2 h9)
    (cut5_10_8_us r 3 h7)
    (cut5_8_z_10s r 8 h6)

theorem seed26711 (r : Model) : Yes (asgn r) (seeds 26711) :=
  moveClause r 26711 (sparseMask 0x30b03e204d604ea0879090909a909d00a6d0b1531bd31c931cd31f9327b32ab38c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7568 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6696 r) rfl
  let h9 := neg h (eq6674 r) rfl
  let h10 := neg h (eq6672 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := pos h (eq498 r) rfl
  let h14 := pos h (eq620 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 2 3 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_3_9_us r 2 h10)
    (cut2_10_9_us r 3 h8)
    (cut2_8_9_10s r h5)
    (cut2_9_z_8s r 9 h11)
    (cut3_2_z_9s r 2 h9)
    (cut3_10_z_us r 2 3 h12)
    (cut3_8_z_10s r 2 h6)
    (cut3_9_z_8s r 2 h7)
    (cut10_2_z_up r 3 9)
    (cut10_3_z_up r 3 2)
    (cut10_8_z_up r 3 10)
    (cut10_9_z_up r 3 8)
    (cut8_2_10_9p r )
    (cut8_3_10_up r 2 h14)
    (cut8_10_z_up r 10 3 h16)
    (cut8_9_10_up r 8)
    (cut9_2_z_up r 8 9 h13)
    (cut9_3_z_up r 8 2 h15)
    (cut9_10_z_up r 8 3)
    (cut9_8_z_10p r 8)

theorem seed26712 (r : Model) : Yes (asgn r) (seeds 26712) :=
  moveClause r 26712 (sparseMask 0x353045b0521090f099d09a90a6d0b150b3331d131d532293283328532ad32f13301) (by decide +kernel) fun h =>
  let h0 := neg h (eq1435 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq658 r) rfl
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
  fiveTest r.q 2 3 10 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_3_z_us r 4 2 h15)
    (cut2_10_z_us r 4 3 h14)
    (cut2_9_z_10s r 4 h10)
    (cut2_4_z_9s r 4 h12)
    (cut3_2_z_us r 2 4 h16)
    (cut3_10_z_us r 2 3 h13)
    (cut3_9_z_10s r 2 h7)
    (cut3_4_z_9s r 2 h9)
    (cut10_2_z_up r 3 4)
    (cut10_3_z_up r 3 2)
    (cut10_9_z_up r 3 10)
    (cut10_4_z_up r 3 9)
    (cut9_2_10_up r 4)
    (cut9_3_10_up r 2)
    (cut9_10_z_up r 10 3)
    (cut9_4_10_up r 9)
    (cut4_2_9_us r 4 h11)
    (cut4_3_9_us r 2 h8)
    (cut4_10_9_us r 3 h6)
    (cut4_9_z_10s r 9 h5)

theorem seed26713 (r : Model) : Yes (asgn r) (seeds 26713) :=
  moveClause r 26713 (sparseMask 0x30503d1047d049704d9057f059905db066d068506c1086508d50a7d0aed0b4130f9319131953199319d31a131a5323732b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6789 r) rfl
  let h6 := neg h (eq6727 r) rfl
  let h7 := neg h (eq6654 r) rfl
  let h8 := neg h (eq6652 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq836 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq705 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTest r.q 2 4 3 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_8_us r 2 h10)
    (cut2_3_8_us r 4 h12)
    (cut2_5_8_us r 3 h8)
    (cut2_8_z_5s r 8 h13)
    (cut4_2_z_8s r 2 h9)
    (cut4_3_z_us r 2 4 h23)
    (cut4_5_z_us r 2 3 h16)
    (cut4_8_z_5s r 2 h5)
    (cut3_2_z_8s r 4 h11)
    (cut3_4_z_us r 4 2 h20)
    (cut3_5_z_us r 4 3 h17)
    (cut3_8_z_5s r 4 h6)
    (cut5_2_z_8s r 3 h7)
    (cut5_4_z_us r 3 2 h19)
    (cut5_3_z_us r 3 4 h22)
    (cut5_8_z_us r 3 5 h14)
    (cut8_2_z_us r 5 8 h24)
    (cut8_4_z_us r 5 2 h18)
    (cut8_3_z_us r 5 4 h21)
    (cut8_5_z_us r 5 3 h15)

theorem seed26714 (r : Model) : Yes (asgn r) (seeds 26714) :=
  moveClause r 26714 (sparseMask 0x30b03e2047d049704ea057f059905ec066d068506d008fd09570a7d0aed0b41310331c931cd31d131d531d931dd323932b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6790 r) rfl
  let h6 := neg h (eq6728 r) rfl
  let h7 := neg h (eq6682 r) rfl
  let h8 := neg h (eq6680 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq705 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 2 4 3 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_9_us r 2 h10)
    (cut2_3_9_us r 4 h12)
    (cut2_5_9_us r 3 h8)
    (cut2_9_z_5s r 9 h13)
    (cut4_2_z_9s r 2 h9)
    (cut4_3_z_us r 2 4 h20)
    (cut4_5_z_us r 2 3 h15)
    (cut4_9_z_5s r 2 h5)
    (cut3_2_z_9s r 4 h11)
    (cut3_4_z_us r 4 2 h18)
    (cut3_5_z_us r 4 3 h16)
    (cut3_9_z_5s r 4 h6)
    (cut5_2_z_9s r 3 h7)
    (cut5_4_z_us r 3 2 h17)
    (cut5_3_z_us r 3 4 h19)
    (cut5_9_z_us r 3 5 h14)
    (cut9_2_z_up r 5 9 h21)
    (cut9_4_z_up r 5 2 h23)
    (cut9_3_z_up r 5 4 h22)
    (cut9_5_z_up r 5 3 h24)

theorem seed26715 (r : Model) : Yes (asgn r) (seeds 26715) :=
  moveClause r 26715 (sparseMask 0x311047d0497057f0599066d0685097109bf0a7d0aed0b41310d31fd320132053209320d3211323b32b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6791 r) rfl
  let h6 := neg h (eq6729 r) rfl
  let h7 := neg h (eq6708 r) rfl
  let h8 := neg h (eq6706 r) rfl
  let h9 := neg h (eq6704 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq705 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq576 r) rfl
  fiveTest r.q 2 4 3 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h10)
    (cut2_3_10_us r 4 h12)
    (cut2_5_10_us r 3 h8)
    (cut2_10_z_5s r 10 h13)
    (cut4_2_z_10s r 2 h9)
    (cut4_3_z_us r 2 4 h20)
    (cut4_5_z_us r 2 3 h15)
    (cut4_10_z_5s r 2 h5)
    (cut3_2_z_10s r 4 h11)
    (cut3_4_z_us r 4 2 h18)
    (cut3_5_z_us r 4 3 h16)
    (cut3_10_z_5s r 4 h6)
    (cut5_2_z_10s r 3 h7)
    (cut5_4_z_us r 3 2 h17)
    (cut5_3_z_us r 3 4 h19)
    (cut5_10_z_us r 3 5 h14)
    (cut10_2_z_up r 5 10)
    (cut10_4_z_up r 5 2)
    (cut10_3_z_up r 5 4)
    (cut10_5_z_up r 5 3)

theorem seed26716 (r : Model) : Yes (asgn r) (seeds 26716) :=
  moveClause r 26716 (sparseMask 0x30b03d003e2047d04d904ea057f05db05ec08b308c508f60909096e0a7d0b0b0b4131bd31c931cd31d131d531f1327b32df) (by decide +kernel) fun h =>
  let h0 := neg h (eq391 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6811 r) rfl
  let h6 := neg h (eq6761 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6678 r) rfl
  let h9 := neg h (eq6676 r) rfl
  let h10 := neg h (eq6674 r) rfl
  let h11 := neg h (eq6672 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq576 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 3 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_9_us r 2 h9)
    (cut2_3_9_us r 4 h11)
    (cut2_8_9_us r 3 h7)
    (cut2_9_z_8s r 9 h12)
    (cut4_2_z_9s r 2 h8)
    (cut4_3_z_us r 2 4 h18)
    (cut4_8_z_us r 2 3 h13)
    (cut4_9_z_8s r 2 h5)
    (cut3_2_z_9s r 4 h10)
    (cut3_4_z_us r 4 2 h16)
    (cut3_8_z_us r 4 3 h14)
    (cut3_9_z_8s r 4 h6)
    (cut8_2_z_9p r 3 h19)
    (cut8_4_z_us r 3 2 h15)
    (cut8_3_z_us r 3 4 h17)
    (cut8_9_z_up r 3 8 h24)
    (cut9_2_z_up r 8 9 h20)
    (cut9_4_z_up r 8 2 h22)
    (cut9_3_z_up r 8 4 h21)
    (cut9_8_z_up r 8 3 h23)

theorem seed26717 (r : Model) : Yes (asgn r) (seeds 26717) :=
  moveClause r 26717 (sparseMask 0x31103ce047d04d9057f05db08b308c5097d09d00a7d0b0b0b4131c531fd3201320532093225327d32e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq394 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6812 r) rfl
  let h6 := neg h (eq6762 r) rfl
  let h7 := neg h (eq6718 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6702 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq576 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 2 4 3 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut2_4_10_us r 2 h9)
    (cut2_3_10_us r 4 h11)
    (cut2_8_10_us r 3 h7)
    (cut2_10_z_8s r 10 h12)
    (cut4_2_z_10s r 2 h8)
    (cut4_3_z_us r 2 4 h18)
    (cut4_8_z_us r 2 3 h13)
    (cut4_10_z_8s r 2 h5)
    (cut3_2_z_10s r 4 h10)
    (cut3_4_z_us r 4 2 h16)
    (cut3_8_z_us r 4 3 h14)
    (cut3_10_z_8s r 4 h6)
    (cut8_2_z_10p r 3 h19)
    (cut8_4_z_us r 3 2 h15)
    (cut8_3_z_us r 3 4 h17)
    (cut8_10_z_up r 3 8 h20)
    (cut10_2_z_up r 8 10)
    (cut10_4_z_up r 8 2)
    (cut10_3_z_up r 8 4)
    (cut10_8_z_up r 8 3)

theorem seed26718 (r : Model) : Yes (asgn r) (seeds 26718) :=
  moveClause r 26718 (sparseMask 0x2ff03e2047d04ea057f05ec07c10856093d094b09690a7d0b110b4131533157315b315f318131e931ed328f329132eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq385 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq6615 r) rfl
  let h15 := neg h (eq6613 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 2 4 3 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_7_us r 2 h13)
    (cut2_3_7_us r 4 h15)
    (cut2_9_7_us r 3 h11)
    (cut2_7_z_9s r 7 h10)
    (cut4_2_z_7s r 2 h12)
    (cut4_3_z_us r 2 4 h20)
    (cut4_9_z_us r 2 3 h17)
    (cut4_7_z_9s r 2 h6)
    (cut3_2_z_7s r 4 h14)
    (cut3_4_z_us r 4 2 h19)
    (cut3_9_z_us r 4 3 h18)
    (cut3_7_z_9s r 4 h8)
    (cut9_2_z_up r 3 7 h21)
    (cut9_4_z_up r 3 2 h23)
    (cut9_3_z_up r 3 4 h22)
    (cut9_7_z_up r 3 9 h24)
    (cut7_2_9_us r 7 h9)
    (cut7_4_9_us r 2 h5)
    (cut7_3_9_us r 4 h7)
    (cut7_9_z_us r 9 3 h16)

theorem seed26719 (r : Model) : Yes (asgn r) (seeds 26719) :=
  moveClause r 26719 (sparseMask 0x30503d003e2047d04d804ea057f05da05ec087308f6093d094b096e0a7d0b110b41319131953199319d31bd31f1329332ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq388 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6692 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq576 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 2 4 3 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut2_4_8_us r 2 h10)
    (cut2_3_8_us r 4 h12)
    (cut2_9_8_us r 3 h8)
    (cut2_8_z_9s r 8 h7)
    (cut4_2_z_8s r 2 h9)
    (cut4_3_z_us r 2 4 h16)
    (cut4_9_z_us r 2 3 h13)
    (cut4_8_z_9s r 2 h5)
    (cut3_2_z_8s r 4 h11)
    (cut3_4_z_us r 4 2 h15)
    (cut3_9_z_us r 4 3 h14)
    (cut3_8_z_9s r 4 h6)
    (cut9_2_z_up r 3 8 h18)
    (cut9_4_z_up r 3 2 h22)
    (cut9_3_z_up r 3 4 h20)
    (cut9_8_z_up r 3 9 h23)
    (cut8_2_9_up r 8 h17)
    (cut8_4_9_up r 2 h21)
    (cut8_3_9_up r 4 h19)
    (cut8_9_z_up r 9 3 h24)

end ElevenFiveSAT
