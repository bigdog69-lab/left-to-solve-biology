import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed25440 (r : Model) : Yes (asgn r) (seeds 25440) :=
  moveClause r 25440 (sparseMask 0x1e5038f065506ff097109bf09c709e30a8b310d312131253213321532173219323d323f338b338d34f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7076 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6710 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6590 r) rfl
  let h15 := neg h (eq6588 r) rfl
  let h16 := neg h (eq6578 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 1 2 5 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_6_us r 1 h9)
    (cut1_5_6_us r 2 h15)
    (cut1_10_6_5s r h5)
    (cut1_6_z_10s r 6 h13)
    (cut2_1_z_6s r 1 h8)
    (cut2_5_z_us r 1 2 h19)
    (cut2_10_z_5s r 1 h16)
    (cut2_6_z_10s r 1 h12)
    (cut5_1_z_6s r 2 h14)
    (cut5_2_z_us r 2 1 h20)
    (cut5_10_z_us r 2 5 h18)
    (cut5_6_z_10s r 2 h7)
    (cut10_1_z_up r 5 6)
    (cut10_2_z_up r 5 1)
    (cut10_5_z_up r 5 2)
    (cut10_6_z_up r 5 10)
    (cut6_1_10_us r 6 h11)
    (cut6_2_10_us r 1 h10)
    (cut6_5_10_us r 2 h6)
    (cut6_10_z_us r 10 5 h17)

theorem seed25441 (r : Model) : Yes (asgn r) (seeds 25441) :=
  moveClause r 25441 (sparseMask 0x1eb038f065507c7097109bf09cd09e30a8b310d31613165321b321d321f322132513253339133933505) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7086 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6714 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6622 r) rfl
  let h15 := neg h (eq6620 r) rfl
  let h16 := neg h (eq6578 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 1 2 5 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_7_us r 1 h9)
    (cut1_5_7_us r 2 h15)
    (cut1_10_7_5s r h5)
    (cut1_7_z_10s r 7 h13)
    (cut2_1_z_7s r 1 h8)
    (cut2_5_z_us r 1 2 h19)
    (cut2_10_z_5s r 1 h16)
    (cut2_7_z_10s r 1 h12)
    (cut5_1_z_7s r 2 h14)
    (cut5_2_z_us r 2 1 h20)
    (cut5_10_z_us r 2 5 h18)
    (cut5_7_z_10s r 2 h7)
    (cut10_1_z_up r 5 7)
    (cut10_2_z_up r 5 1)
    (cut10_5_z_up r 5 2)
    (cut10_7_z_up r 5 10)
    (cut7_1_10_us r 7 h11)
    (cut7_2_10_us r 1 h10)
    (cut7_5_10_us r 2 h6)
    (cut7_10_z_us r 10 5 h17)

theorem seed25442 (r : Model) : Yes (asgn r) (seeds 25442) :=
  moveClause r 25442 (sparseMask 0x1df02810299038f03a7040704af063d0655069b072f0745076f09e30a970aed30e331133117322b322d3245324734e334e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7070 r) rfl
  let h6 := neg h (eq7069 r) rfl
  let h7 := neg h (eq6735 r) rfl
  let h8 := neg h (eq6734 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6583 r) rfl
  let h12 := neg h (eq6581 r) rfl
  let h13 := neg h (eq6557 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 2 6 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_5_us r 1 h10)
    (cut1_6_5_us r 2 h13)
    (cut1_3_5_6s r h6)
    (cut1_5_z_us r 5 3 h19)
    (cut2_1_z_5s r 1 h9)
    (cut2_6_z_us r 1 2 h16)
    (cut2_3_z_6s r 1 h12)
    (cut2_5_z_us r 1 3 h18)
    (cut6_1_z_us r 2 5 h23)
    (cut6_2_z_us r 2 1 h21)
    (cut6_3_z_us r 2 6 h20)
    (cut6_5_z_us r 2 3 h17)
    (cut3_1_6_5s r h5)
    (cut3_2_6_us r 1 h11)
    (cut3_6_z_us r 6 2 h15)
    (cut3_5_6_us r 3 h8)
    (cut5_1_z_us r 3 5 h24)
    (cut5_2_z_us r 3 1 h22)
    (cut5_6_z_us r 3 2 h14)
    (cut5_3_z_6s r 3 h7)

theorem seed25443 (r : Model) : Yes (asgn r) (seeds 25443) :=
  moveClause r 25443 (sparseMask 0x1eb02af03a703bd0609069b06af072f076f078107b1083d09e30a9730ed30ef312331273169316d32513253334136033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7214 r) rfl
  let h6 := neg h (eq7213 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6626 r) rfl
  let h11 := neg h (eq6624 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 2 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_7_us r 1 h9)
    (cut1_6_7_us r 2 h11)
    (cut1_5_7_6s r h6)
    (cut1_7_z_5s r 7 h15)
    (cut2_1_z_7s r 1 h8)
    (cut2_6_z_us r 1 2 h19)
    (cut2_5_z_6s r 1 h13)
    (cut2_7_z_5s r 1 h14)
    (cut6_1_z_7s r 2 h10)
    (cut6_2_z_us r 2 1 h23)
    (cut6_5_z_us r 2 6 h21)
    (cut6_7_z_us r 2 5 h16)
    (cut5_1_6_7s r h5)
    (cut5_2_6_us r 1 h12)
    (cut5_6_z_us r 6 2 h18)
    (cut5_7_6_us r 5 h7)
    (cut7_1_z_us r 5 7 h24)
    (cut7_2_z_us r 5 1 h22)
    (cut7_6_z_us r 5 2 h17)
    (cut7_5_z_us r 5 6 h20)

theorem seed25444 (r : Model) : Yes (asgn r) (seeds 25444) :=
  moveClause r 25444 (sparseMask 0x1f102c303a703d10609069b06c1072f076f0791086508e309e30a9730f730f93123312731a731ab3267326933453619361b) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7225 r) rfl
  let h6 := neg h (eq7224 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq6567 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 2 6 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_8_us r 1 h9)
    (cut1_6_8_us r 2 h11)
    (cut1_5_8_6s r h6)
    (cut1_8_z_5s r 8 h15)
    (cut2_1_z_8s r 1 h8)
    (cut2_6_z_us r 1 2 h19)
    (cut2_5_z_6s r 1 h13)
    (cut2_8_z_5s r 1 h14)
    (cut6_1_z_8s r 2 h10)
    (cut6_2_z_us r 2 1 h23)
    (cut6_5_z_us r 2 6 h21)
    (cut6_8_z_us r 2 5 h16)
    (cut5_1_6_8s r h5)
    (cut5_2_6_us r 1 h12)
    (cut5_6_z_us r 6 2 h18)
    (cut5_8_6_us r 5 h7)
    (cut8_1_z_us r 5 8 h24)
    (cut8_2_z_us r 5 1 h22)
    (cut8_6_z_us r 5 2 h17)
    (cut8_5_z_us r 5 6 h20)

theorem seed25445 (r : Model) : Yes (asgn r) (seeds 25445) :=
  moveClause r 25445 (sparseMask 0x223029902af033103a703bd040d04c50719072f078107b5083d09e30a970ac3312d312f31513153315531573249325d325f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq6747 r) rfl
  let h6 := neg h (eq6746 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6615 r) rfl
  let h9 := neg h (eq6614 r) rfl
  let h10 := neg h (eq6613 r) rfl
  let h11 := neg h (eq6612 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6594 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq910 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 6 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h21)
    (cut1_6_z_us r 3 2 h17)
    (cut1_7_z_6s r 3 h13)
    (cut1_3_z_7s r 3 h11)
    (cut2_1_z_us r 1 3 h24)
    (cut2_6_z_us r 1 2 h16)
    (cut2_7_z_6s r 1 h12)
    (cut2_3_z_7s r 1 h10)
    (cut6_1_z_us r 2 3 h23)
    (cut6_2_z_us r 2 1 h20)
    (cut6_7_z_us r 2 6 h14)
    (cut6_3_z_7s r 2 h5)
    (cut7_1_z_us r 6 3 h22)
    (cut7_2_z_us r 6 1 h19)
    (cut7_6_z_us r 6 2 h15)
    (cut7_3_z_us r 6 7 h18)
    (cut3_1_7_us r 3 h9)
    (cut3_2_7_us r 1 h8)
    (cut3_6_7_us r 2 h6)
    (cut3_7_z_6s r 7 h7)

theorem seed25446 (r : Model) : Yes (asgn r) (seeds 25446) :=
  moveClause r 25446 (sparseMask 0x223029902af033103a703bd051505c70719072f078107b5083d09e30a970b25312d312f3159315b315d315f32bd32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6619 r) rfl
  let h9 := neg h (eq6618 r) rfl
  let h10 := neg h (eq6617 r) rfl
  let h11 := neg h (eq6616 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6594 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq910 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 6 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 4 1 h21)
    (cut1_6_z_us r 4 2 h17)
    (cut1_7_z_6s r 4 h13)
    (cut1_4_z_7s r 4 h11)
    (cut2_1_z_us r 1 4 h24)
    (cut2_6_z_us r 1 2 h16)
    (cut2_7_z_6s r 1 h12)
    (cut2_4_z_7s r 1 h10)
    (cut6_1_z_us r 2 4 h23)
    (cut6_2_z_us r 2 1 h20)
    (cut6_7_z_us r 2 6 h14)
    (cut6_4_z_7s r 2 h5)
    (cut7_1_z_us r 6 4 h22)
    (cut7_2_z_us r 6 1 h19)
    (cut7_6_z_us r 6 2 h15)
    (cut7_4_z_us r 6 7 h18)
    (cut4_1_7_us r 4 h9)
    (cut4_2_7_us r 1 h8)
    (cut4_6_7_us r 2 h6)
    (cut4_7_z_6s r 7 h7)

theorem seed25447 (r : Model) : Yes (asgn r) (seeds 25447) :=
  moveClause r 25447 (sparseMask 0x1df029902af03a703bd060f06af072f078107b5083d09e30a9730e3312f3161316331653167322b322d33413351335334eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7073 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6623 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq6557 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 2 6 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_5_us r 1 h10)
    (cut1_6_5_us r 2 h16)
    (cut1_7_5_6s r h5)
    (cut1_5_z_7s r 5 h14)
    (cut2_1_z_5s r 1 h9)
    (cut2_6_z_us r 1 2 h19)
    (cut2_7_z_6s r 1 h15)
    (cut2_5_z_7s r 1 h13)
    (cut6_1_z_us r 2 5 h24)
    (cut6_2_z_us r 2 1 h22)
    (cut6_7_z_us r 2 6 h17)
    (cut6_5_z_7s r 2 h6)
    (cut7_1_z_us r 6 5 h23)
    (cut7_2_z_us r 6 1 h21)
    (cut7_6_z_us r 6 2 h18)
    (cut7_5_z_us r 6 7 h20)
    (cut5_1_7_us r 5 h12)
    (cut5_2_7_us r 1 h11)
    (cut5_6_7_us r 2 h7)
    (cut5_7_z_6s r 7 h8)

theorem seed25448 (r : Model) : Yes (asgn r) (seeds 25448) :=
  moveClause r 25448 (sparseMask 0x1fd03a703bd072f078107b5083d097909cd09e30a97312f3189318b32133217321f3297329933e73649) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7248 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 1 2 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h8)
    (cut1_6_10_us r 2 h11)
    (cut1_7_10_6s r h5)
    (cut1_10_z_7s r 10 h13)
    (cut2_1_z_10s r 1 h7)
    (cut2_6_z_us r 1 2 h18)
    (cut2_7_z_6s r 1 h14)
    (cut2_10_z_7s r 1 h12)
    (cut6_1_z_10s r 2 h10)
    (cut6_2_z_us r 2 1 h20)
    (cut6_7_z_us r 2 6 h16)
    (cut6_10_z_7s r 2 h6)
    (cut7_1_z_10s r 6 h9)
    (cut7_2_z_us r 6 1 h19)
    (cut7_6_z_us r 6 2 h17)
    (cut7_10_z_us r 6 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_2_z_up r 7 1)
    (cut10_6_z_up r 7 2)
    (cut10_7_z_up r 7 6)

theorem seed25449 (r : Model) : Yes (asgn r) (seeds 25449) :=
  moveClause r 25449 (sparseMask 0x1df029902c303a703d1061506c1072f0791086908e309e30a9730e33139319f31a131a331a5322b322d33453363336534ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7074 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6651 r) rfl
  let h15 := neg h (eq6600 r) rfl
  let h16 := neg h (eq6557 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 2 6 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_5_us r 1 h10)
    (cut1_6_5_us r 2 h16)
    (cut1_8_5_6s r h5)
    (cut1_5_z_8s r 5 h14)
    (cut2_1_z_5s r 1 h9)
    (cut2_6_z_us r 1 2 h19)
    (cut2_8_z_6s r 1 h15)
    (cut2_5_z_8s r 1 h13)
    (cut6_1_z_us r 2 5 h24)
    (cut6_2_z_us r 2 1 h22)
    (cut6_8_z_us r 2 6 h17)
    (cut6_5_z_8s r 2 h6)
    (cut8_1_z_us r 6 5 h23)
    (cut8_2_z_us r 6 1 h21)
    (cut8_6_z_us r 6 2 h18)
    (cut8_5_z_us r 6 8 h20)
    (cut5_1_8_us r 5 h12)
    (cut5_2_8_us r 1 h11)
    (cut5_6_8_us r 2 h7)
    (cut5_8_z_6s r 8 h8)

theorem seed25450 (r : Model) : Yes (asgn r) (seeds 25450) :=
  moveClause r 25450 (sparseMask 0x1eb02c303a703d1072f079107bb084b086908e308ef09e30a9731393169316d31af31b131b331b53251325333eb33ed3607) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7215 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6626 r) rfl
  let h15 := neg h (eq6624 r) rfl
  let h16 := neg h (eq6600 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq921 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 2 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_7_us r 1 h9)
    (cut1_6_7_us r 2 h15)
    (cut1_8_7_6s r h5)
    (cut1_7_z_8s r 7 h13)
    (cut2_1_z_7s r 1 h8)
    (cut2_6_z_us r 1 2 h21)
    (cut2_8_z_6s r 1 h16)
    (cut2_7_z_8s r 1 h12)
    (cut6_1_z_7s r 2 h14)
    (cut6_2_z_us r 2 1 h23)
    (cut6_8_z_us r 2 6 h18)
    (cut6_7_z_8s r 2 h7)
    (cut8_1_z_us r 6 7 h24)
    (cut8_2_z_us r 6 1 h22)
    (cut8_6_z_us r 6 2 h20)
    (cut8_7_z_us r 6 8 h19)
    (cut7_1_8_us r 7 h11)
    (cut7_2_8_us r 1 h10)
    (cut7_6_8_us r 2 h6)
    (cut7_8_z_us r 8 6 h17)

theorem seed25451 (r : Model) : Yes (asgn r) (seeds 25451) :=
  moveClause r 25451 (sparseMask 0x1eb02d403a703e2072f079e07c1085609010961096909e30a9731433169316d31e731e931eb31ed3251325333f933fb3609) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7216 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6688 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6626 r) rfl
  let h15 := neg h (eq6624 r) rfl
  let h16 := neg h (eq6605 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 2 6 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_7_us r 1 h9)
    (cut1_6_7_us r 2 h15)
    (cut1_9_7_6s r h5)
    (cut1_7_z_9s r 7 h13)
    (cut2_1_z_7s r 1 h8)
    (cut2_6_z_us r 1 2 h19)
    (cut2_9_z_6s r 1 h16)
    (cut2_7_z_9s r 1 h12)
    (cut6_1_z_7s r 2 h14)
    (cut6_2_z_us r 2 1 h20)
    (cut6_9_z_us r 2 6 h18)
    (cut6_7_z_9s r 2 h7)
    (cut9_1_z_up r 6 7 h21)
    (cut9_2_z_up r 6 1 h22)
    (cut9_6_z_up r 6 2 h23)
    (cut9_7_z_up r 6 9 h24)
    (cut7_1_9_us r 7 h11)
    (cut7_2_9_us r 1 h10)
    (cut7_6_9_us r 2 h6)
    (cut7_9_z_us r 9 6 h17)

theorem seed25452 (r : Model) : Yes (asgn r) (seeds 25452) :=
  moveClause r 25452 (sparseMask 0x1fd03a703e2072f079e09010961098109e30a97314331f731f932133217329732993403364d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7250 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6709 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq469 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 2 6 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h8)
    (cut1_6_10_us r 2 h10)
    (cut1_9_10_6s r h5)
    (cut1_10_z_9s r 10 h12)
    (cut2_1_z_10s r 1 h7)
    (cut2_6_z_us r 1 2 h15)
    (cut2_9_z_6s r 1 h13)
    (cut2_10_z_9s r 1 h11)
    (cut6_1_z_10s r 2 h9)
    (cut6_2_z_us r 2 1 h16)
    (cut6_9_z_us r 2 6 h14)
    (cut6_10_z_9s r 2 h6)
    (cut9_1_z_10p r 6)
    (cut9_2_z_up r 6 1 h17)
    (cut9_6_z_up r 6 2 h18)
    (cut9_10_z_up r 6 9)
    (cut10_1_z_up r 9 10)
    (cut10_2_z_up r 9 1)
    (cut10_6_z_up r 9 2)
    (cut10_9_z_up r 9 6)

theorem seed25453 (r : Model) : Yes (asgn r) (seeds 25453) :=
  moveClause r 25453 (sparseMask 0x2230299033103a7041f0719072f097509c709e30a970ac3314b314d31fb31fd31ff3201324f32a332a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6782 r) rfl
  let h6 := neg h (eq6781 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6700 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6698 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6610 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq469 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 6 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h18)
    (cut1_6_z_us r 3 2 h16)
    (cut1_10_z_6s r 3 h13)
    (cut1_3_z_10s r 3 h11)
    (cut2_1_z_us r 1 3 h20)
    (cut2_6_z_us r 1 2 h15)
    (cut2_10_z_6s r 1 h12)
    (cut2_3_z_10s r 1 h10)
    (cut6_1_z_us r 2 3 h19)
    (cut6_2_z_us r 2 1 h17)
    (cut6_10_z_us r 2 6 h14)
    (cut6_3_z_10s r 2 h5)
    (cut10_1_z_up r 6 3)
    (cut10_2_z_up r 6 1)
    (cut10_6_z_up r 6 2)
    (cut10_3_z_up r 6 10)
    (cut3_1_10_us r 3 h9)
    (cut3_2_10_us r 1 h8)
    (cut3_6_10_us r 2 h6)
    (cut3_10_z_6s r 10 h7)

theorem seed25454 (r : Model) : Yes (asgn r) (seeds 25454) :=
  moveClause r 25454 (sparseMask 0x2230299033103a705270719072f097509c709e30a970b25314b314d320332053207320932c332f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6610 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq921 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq469 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 6 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 4 1 h18)
    (cut1_6_z_us r 4 2 h16)
    (cut1_10_z_6s r 4 h13)
    (cut1_4_z_10s r 4 h11)
    (cut2_1_z_us r 1 4 h20)
    (cut2_6_z_us r 1 2 h15)
    (cut2_10_z_6s r 1 h12)
    (cut2_4_z_10s r 1 h10)
    (cut6_1_z_us r 2 4 h19)
    (cut6_2_z_us r 2 1 h17)
    (cut6_10_z_us r 2 6 h14)
    (cut6_4_z_10s r 2 h5)
    (cut10_1_z_up r 6 4)
    (cut10_2_z_up r 6 1)
    (cut10_6_z_up r 6 2)
    (cut10_4_z_up r 6 10)
    (cut4_1_10_us r 4 h9)
    (cut4_2_10_us r 1 h8)
    (cut4_6_10_us r 2 h6)
    (cut4_10_z_6s r 10 h7)

theorem seed25455 (r : Model) : Yes (asgn r) (seeds 25455) :=
  moveClause r 25455 (sparseMask 0x1df029903a70621072f097509c709e30a9730e3314d320b320d320f3211322b322d334d338b338d34f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7076 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6705 r) rfl
  let h15 := neg h (eq6610 r) rfl
  let h16 := neg h (eq6557 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 2 6 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_5_us r 1 h10)
    (cut1_6_5_us r 2 h16)
    (cut1_10_5_6s r h5)
    (cut1_5_z_10s r 5 h14)
    (cut2_1_z_5s r 1 h9)
    (cut2_6_z_us r 1 2 h18)
    (cut2_10_z_6s r 1 h15)
    (cut2_5_z_10s r 1 h13)
    (cut6_1_z_us r 2 5 h20)
    (cut6_2_z_us r 2 1 h19)
    (cut6_10_z_us r 2 6 h17)
    (cut6_5_z_10s r 2 h6)
    (cut10_1_z_up r 6 5)
    (cut10_2_z_up r 6 1)
    (cut10_6_z_up r 6 2)
    (cut10_5_z_up r 6 10)
    (cut5_1_10_us r 5 h12)
    (cut5_2_10_us r 1 h11)
    (cut5_6_10_us r 2 h7)
    (cut5_10_z_6s r 10 h8)

theorem seed25456 (r : Model) : Yes (asgn r) (seeds 25456) :=
  moveClause r 25456 (sparseMask 0x1eb03a7072f07c7097509c709cd09e30a97314d3169316d321b321d321f32213251325334073409360b) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7217 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6714 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6626 r) rfl
  let h15 := neg h (eq6624 r) rfl
  let h16 := neg h (eq6610 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 1 2 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_7_us r 1 h9)
    (cut1_6_7_us r 2 h15)
    (cut1_10_7_6s r h5)
    (cut1_7_z_10s r 7 h13)
    (cut2_1_z_7s r 1 h8)
    (cut2_6_z_us r 1 2 h19)
    (cut2_10_z_6s r 1 h16)
    (cut2_7_z_10s r 1 h12)
    (cut6_1_z_7s r 2 h14)
    (cut6_2_z_us r 2 1 h20)
    (cut6_10_z_us r 2 6 h18)
    (cut6_7_z_10s r 2 h7)
    (cut10_1_z_up r 6 7)
    (cut10_2_z_up r 6 1)
    (cut10_6_z_up r 6 2)
    (cut10_7_z_up r 6 10)
    (cut7_1_10_us r 7 h11)
    (cut7_2_10_us r 1 h10)
    (cut7_6_10_us r 2 h6)
    (cut7_10_z_us r 10 6 h17)

theorem seed25457 (r : Model) : Yes (asgn r) (seeds 25457) :=
  moveClause r 25457 (sparseMask 0x1e5029902af03a703bd060f06af06e7078107f3082d083d09e30aa130e330e5312d31633167323d323f3351335336033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7214 r) rfl
  let h6 := neg h (eq7213 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6623 r) rfl
  let h12 := neg h (eq6621 r) rfl
  let h13 := neg h (eq6594 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 2 7 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_6_us r 1 h10)
    (cut1_7_6_us r 2 h13)
    (cut1_5_6_7s r h6)
    (cut1_6_z_5s r 6 h15)
    (cut2_1_z_6s r 1 h9)
    (cut2_7_z_us r 1 2 h18)
    (cut2_5_z_7s r 1 h12)
    (cut2_6_z_5s r 1 h14)
    (cut7_1_z_us r 2 6 h23)
    (cut7_2_z_us r 2 1 h21)
    (cut7_5_z_us r 2 7 h20)
    (cut7_6_z_us r 2 5 h19)
    (cut5_1_7_6s r h5)
    (cut5_2_7_us r 1 h11)
    (cut5_7_z_us r 7 2 h17)
    (cut5_6_7_us r 5 h8)
    (cut6_1_z_us r 5 6 h24)
    (cut6_2_z_us r 5 1 h22)
    (cut6_7_z_us r 5 2 h16)
    (cut6_5_z_7s r 5 h7)

theorem seed25458 (r : Model) : Yes (asgn r) (seeds 25458) :=
  moveClause r 25458 (sparseMask 0x1f102c303bd03d1060f06af06c107f3082d084b086508ef09e30aa130f730f93163316731af31b3326732693357371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7354 r) rfl
  let h6 := neg h (eq7353 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq6567 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 2 7 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_8_us r 1 h9)
    (cut1_7_8_us r 2 h11)
    (cut1_5_8_7s r h6)
    (cut1_8_z_5s r 8 h15)
    (cut2_1_z_8s r 1 h8)
    (cut2_7_z_us r 1 2 h19)
    (cut2_5_z_7s r 1 h13)
    (cut2_8_z_5s r 1 h14)
    (cut7_1_z_8s r 2 h10)
    (cut7_2_z_us r 2 1 h23)
    (cut7_5_z_us r 2 7 h21)
    (cut7_8_z_us r 2 5 h16)
    (cut5_1_7_8s r h5)
    (cut5_2_7_us r 1 h12)
    (cut5_7_z_us r 7 2 h18)
    (cut5_8_7_us r 5 h7)
    (cut8_1_z_us r 5 8 h24)
    (cut8_2_z_us r 5 1 h22)
    (cut8_7_z_us r 5 2 h17)
    (cut8_5_z_us r 5 7 h20)

theorem seed25459 (r : Model) : Yes (asgn r) (seeds 25459) :=
  moveClause r 25459 (sparseMask 0x1fd03bd060f06af07f3082d097109cd09e30aa1310b310d31633167321b321f32973299335f374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 1 2 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h9)
    (cut1_7_10_us r 2 h11)
    (cut1_5_10_7s r h6)
    (cut1_10_z_5s r 10 h15)
    (cut2_1_z_10s r 1 h8)
    (cut2_7_z_us r 1 2 h18)
    (cut2_5_z_7s r 1 h13)
    (cut2_10_z_5s r 1 h14)
    (cut7_1_z_10s r 2 h10)
    (cut7_2_z_us r 2 1 h20)
    (cut7_5_z_us r 2 7 h19)
    (cut7_10_z_us r 2 5 h16)
    (cut5_1_7_10s r h5)
    (cut5_2_7_us r 1 h12)
    (cut5_7_z_us r 7 2 h17)
    (cut5_10_7_us r 5 h7)
    (cut10_1_z_up r 5 10)
    (cut10_2_z_up r 5 1)
    (cut10_7_z_up r 5 2)
    (cut10_5_z_up r 5 7)

theorem seed25460 (r : Model) : Yes (asgn r) (seeds 25460) :=
  moveClause r 25460 (sparseMask 0x1fd02c003bd03d107f3084b086d08ef097d09cc09d009e30aa1317731c331c5321b321f329732993753) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7381 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 2 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h7)
    (cut1_7_10_us r 2 h9)
    (cut1_8_10_7s r h5)
    (cut1_10_z_8s r 10 h11)
    (cut2_1_z_10s r 1 h6)
    (cut2_7_z_us r 1 2 h15)
    (cut2_8_z_7s r 1 h12)
    (cut2_10_z_8s r 1 h10)
    (cut7_1_z_10s r 2 h8)
    (cut7_2_z_us r 2 1 h17)
    (cut7_8_z_us r 2 7 h13)
    (cut7_10_z_8p r 2 h19)
    (cut8_1_z_10p r 7 h18)
    (cut8_2_z_us r 7 1 h16)
    (cut8_7_z_us r 7 2 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_2_z_up r 8 1)
    (cut10_7_z_up r 8 2)
    (cut10_8_z_up r 8 7)

theorem seed25461 (r : Model) : Yes (asgn r) (seeds 25461) :=
  moveClause r 25461 (sparseMask 0x1df02af03bd062107f3097909cd09e30aa130ed318b320b320d320f3211322b322d335f339133933505) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7086 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6706 r) rfl
  let h14 := neg h (eq6705 r) rfl
  let h15 := neg h (eq6641 r) rfl
  let h16 := neg h (eq6562 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 2 7 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_5_us r 1 h10)
    (cut1_7_5_us r 2 h16)
    (cut1_10_5_7s r h5)
    (cut1_5_z_10s r 5 h14)
    (cut2_1_z_5s r 1 h9)
    (cut2_7_z_us r 1 2 h18)
    (cut2_10_z_7s r 1 h15)
    (cut2_5_z_10s r 1 h13)
    (cut7_1_z_us r 2 5 h20)
    (cut7_2_z_us r 2 1 h19)
    (cut7_10_z_us r 2 7 h17)
    (cut7_5_z_10s r 2 h6)
    (cut10_1_z_up r 7 5)
    (cut10_2_z_up r 7 1)
    (cut10_7_z_up r 7 2)
    (cut10_5_z_up r 7 10)
    (cut5_1_10_us r 5 h12)
    (cut5_2_10_us r 1 h11)
    (cut5_7_10_us r 2 h7)
    (cut5_10_z_7s r 10 h8)

theorem seed25462 (r : Model) : Yes (asgn r) (seeds 25462) :=
  moveClause r 25462 (sparseMask 0x1e502af03bd06ff07f3097909cd09e30aa1312d318b3213321532173219323d323f33e734073409360b) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7217 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6709 r) rfl
  let h15 := neg h (eq6641 r) rfl
  let h16 := neg h (eq6594 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 2 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_6_us r 1 h10)
    (cut1_7_6_us r 2 h16)
    (cut1_10_6_7s r h5)
    (cut1_6_z_10s r 6 h14)
    (cut2_1_z_6s r 1 h9)
    (cut2_7_z_us r 1 2 h18)
    (cut2_10_z_7s r 1 h15)
    (cut2_6_z_10s r 1 h13)
    (cut7_1_z_us r 2 6 h20)
    (cut7_2_z_us r 2 1 h19)
    (cut7_10_z_us r 2 7 h17)
    (cut7_6_z_10s r 2 h6)
    (cut10_1_z_up r 7 6)
    (cut10_2_z_up r 7 1)
    (cut10_7_z_up r 7 2)
    (cut10_6_z_up r 7 10)
    (cut6_1_10_us r 6 h12)
    (cut6_2_10_us r 1 h11)
    (cut6_7_10_us r 2 h7)
    (cut6_10_z_7s r 10 h8)

theorem seed25463 (r : Model) : Yes (asgn r) (seeds 25463) :=
  moveClause r 25463 (sparseMask 0x1f702ae02c202d403d103e207bb084b085608a108ef08f609050968096e09e30aa9317f318131b131b531ef327f32813813) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6636 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 2 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_9_us r 1 h7)
    (cut1_8_9_us r 2 h8)
    (cut1_7_9_8s r h5)
    (cut1_9_z_7s r 9 h12)
    (cut2_1_z_9s r 1 h6)
    (cut2_8_z_us r 1 2 h14)
    (cut2_7_z_8s r 1 h10)
    (cut2_9_z_7s r 1 h11)
    (cut8_1_z_9p r 2 h18)
    (cut8_2_z_us r 2 1 h16)
    (cut8_7_z_us r 2 8 h15)
    (cut8_9_z_up r 2 7 h24)
    (cut7_1_8_9p r h17)
    (cut7_2_8_us r 1 h9)
    (cut7_8_z_us r 8 2 h13)
    (cut7_9_8_up r 7 h23)
    (cut9_1_z_up r 7 9 h19)
    (cut9_2_z_up r 7 1 h20)
    (cut9_8_z_up r 7 2 h22)
    (cut9_7_z_up r 7 8 h21)

theorem seed25464 (r : Model) : Yes (asgn r) (seeds 25464) :=
  moveClause r 25464 (sparseMask 0x1fd02ac02c003d107bb084b08a108ef097909cc09d009e30aa93189318b31b131b5322332973299382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6662 r) rfl
  let h10 := neg h (eq6660 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1106 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 2 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h7)
    (cut1_8_10_us r 2 h8)
    (cut1_7_10_8s r h5)
    (cut1_10_z_7s r 10 h12)
    (cut2_1_z_10s r 1 h6)
    (cut2_8_z_us r 1 2 h14)
    (cut2_7_z_8s r 1 h10)
    (cut2_10_z_7s r 1 h11)
    (cut8_1_z_10p r 2 h18)
    (cut8_2_z_us r 2 1 h16)
    (cut8_7_z_us r 2 8 h15)
    (cut8_10_z_up r 2 7 h20)
    (cut7_1_8_10p r h17)
    (cut7_2_8_us r 1 h9)
    (cut7_8_z_us r 8 2 h13)
    (cut7_10_8_up r 7 h19)
    (cut10_1_z_up r 7 10)
    (cut10_2_z_up r 7 1)
    (cut10_8_z_up r 7 2)
    (cut10_7_z_up r 7 8)

theorem seed25465 (r : Model) : Yes (asgn r) (seeds 25465) :=
  moveClause r 25465 (sparseMask 0x22302c302d4033103d103e2041904d804ea088f08a108f60909096e09e30aa90ac331bb31bd31c731c931cb31cd327b3293) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq6773 r) rfl
  let h6 := neg h (eq6761 r) rfl
  let h7 := neg h (eq6674 r) rfl
  let h8 := neg h (eq6673 r) rfl
  let h9 := neg h (eq6672 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq410 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq275 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 2 8 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h16)
    (cut1_8_z_us r 3 2 h14)
    (cut1_9_z_8s r 3 h12)
    (cut1_3_z_9s r 3 h10)
    (cut2_1_z_us r 1 3 h18)
    (cut2_8_z_us r 1 2 h13)
    (cut2_9_z_8s r 1 h11)
    (cut2_3_z_9s r 1 h9)
    (cut8_1_z_us r 2 3 h17)
    (cut8_2_z_us r 2 1 h15)
    (cut8_9_z_up r 2 8 h24)
    (cut8_3_z_9p r 2 h21)
    (cut9_1_z_up r 8 3 h19)
    (cut9_2_z_up r 8 1 h20)
    (cut9_8_z_up r 8 2 h23)
    (cut9_3_z_up r 8 9 h22)
    (cut3_1_9_us r 3 h8)
    (cut3_2_9_us r 1 h7)
    (cut3_8_9_us r 2 h5)
    (cut3_9_z_8s r 9 h6)

theorem seed25466 (r : Model) : Yes (asgn r) (seeds 25466) :=
  moveClause r 25466 (sparseMask 0x22302c3033103d1041f04d6088f08a1097d09d009e30aa90ac331c331c531fb31fd31ff3201327d32ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq6785 r) rfl
  let h6 := neg h (eq6762 r) rfl
  let h7 := neg h (eq6700 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq490 r) rfl
  let h16 := neg h (eq410 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq275 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 2 8 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h16)
    (cut1_8_z_us r 3 2 h14)
    (cut1_10_z_8s r 3 h12)
    (cut1_3_z_10s r 3 h10)
    (cut2_1_z_us r 1 3 h18)
    (cut2_8_z_us r 1 2 h13)
    (cut2_10_z_8s r 1 h11)
    (cut2_3_z_10s r 1 h9)
    (cut8_1_z_us r 2 3 h17)
    (cut8_2_z_us r 2 1 h15)
    (cut8_10_z_up r 2 8 h20)
    (cut8_3_z_10p r 2 h19)
    (cut10_1_z_up r 8 3)
    (cut10_2_z_up r 8 1)
    (cut10_8_z_up r 8 2)
    (cut10_3_z_up r 8 10)
    (cut3_1_10_us r 3 h8)
    (cut3_2_10_us r 1 h7)
    (cut3_8_10_us r 2 h5)
    (cut3_10_z_8s r 10 h6)

theorem seed25467 (r : Model) : Yes (asgn r) (seeds 25467) :=
  moveClause r 25467 (sparseMask 0x1e5029902d403a703e2052105ec0719072f079e092f094b096109e30aaf0b59314131d131d5323d323f32e732e9362b362d) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7234 r) rfl
  let h6 := neg h (eq7233 r) rfl
  let h7 := neg h (eq6816 r) rfl
  let h8 := neg h (eq6815 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq921 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 2 9 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_6_us r 1 h10)
    (cut1_9_6_us r 2 h13)
    (cut1_4_6_9s r h6)
    (cut1_6_z_us r 6 4 h18)
    (cut2_1_z_6s r 1 h9)
    (cut2_9_z_us r 1 2 h16)
    (cut2_4_z_9s r 1 h12)
    (cut2_6_z_us r 1 4 h17)
    (cut9_1_z_up r 2 6 h21)
    (cut9_2_z_up r 2 1 h22)
    (cut9_4_z_up r 2 9 h23)
    (cut9_6_z_up r 2 4 h24)
    (cut4_1_9_6s r h5)
    (cut4_2_9_us r 1 h11)
    (cut4_9_z_us r 9 2 h15)
    (cut4_6_9_us r 4 h8)
    (cut6_1_z_us r 4 6 h20)
    (cut6_2_z_us r 4 1 h19)
    (cut6_9_z_us r 4 2 h14)
    (cut6_4_z_9s r 4 h7)

theorem seed25468 (r : Model) : Yes (asgn r) (seeds 25468) :=
  moveClause r 25468 (sparseMask 0x1fd03e2052105ec092f094b0991099d09e30aaf0b7531d131d532273297329932f138a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6678 r) rfl
  let h12 := neg h (eq6676 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 2 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h9)
    (cut1_9_10_us r 2 h10)
    (cut1_4_10_9s r h6)
    (cut1_10_z_us r 10 4 h14)
    (cut2_1_z_10s r 1 h8)
    (cut2_9_z_us r 1 2 h16)
    (cut2_4_z_9s r 1 h12)
    (cut2_10_z_us r 1 4 h13)
    (cut9_1_z_10p r 2)
    (cut9_2_z_up r 2 1 h17)
    (cut9_4_z_up r 2 9 h18)
    (cut9_10_z_up r 2 4)
    (cut4_1_9_10s r h5)
    (cut4_2_9_us r 1 h11)
    (cut4_9_z_us r 9 2 h15)
    (cut4_10_9_us r 4 h7)
    (cut10_1_z_up r 4 10)
    (cut10_2_z_up r 4 1)
    (cut10_9_z_up r 4 2)
    (cut10_4_z_up r 4 9)

theorem seed25469 (r : Model) : Yes (asgn r) (seeds 25469) :=
  moveClause r 25469 (sparseMask 0x22302d4033103e2040104ea061b06d00921092f095709e30aaf0ac330cf30d130d330d531d731d931db31dd323932873289) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq6768 r) rfl
  let h6 := neg h (eq6767 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6682 r) rfl
  let h9 := neg h (eq6681 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6549 r) rfl
  let h14 := neg h (eq6548 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq410 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 2 9 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h19)
    (cut1_9_z_us r 3 2 h18)
    (cut1_5_z_9s r 3 h11)
    (cut1_3_z_5s r 3 h15)
    (cut2_1_z_us r 1 3 h20)
    (cut2_9_z_us r 1 2 h17)
    (cut2_5_z_9s r 1 h10)
    (cut2_3_z_5s r 1 h14)
    (cut9_1_z_up r 2 3 h21)
    (cut9_2_z_up r 2 1 h22)
    (cut9_5_z_up r 2 9 h24)
    (cut9_3_z_up r 2 5 h23)
    (cut5_1_9_us r 3 h9)
    (cut5_2_9_us r 1 h8)
    (cut5_9_z_us r 9 2 h16)
    (cut5_3_9_us r 5 h5)
    (cut3_1_5_us r 3 h13)
    (cut3_2_5_us r 1 h12)
    (cut3_9_5_us r 2 h7)
    (cut3_5_z_9s r 5 h6)

theorem seed25470 (r : Model) : Yes (asgn r) (seeds 25470) :=
  moveClause r 25470 (sparseMask 0x1e5029902d403a703e2061b06d006e7079e092f0957096109e30aaf30e330e5314131d931dd323d323f33773379362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7236 r) rfl
  let h6 := neg h (eq7235 r) rfl
  let h7 := neg h (eq6888 r) rfl
  let h8 := neg h (eq6887 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 2 9 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_6_us r 1 h10)
    (cut1_9_6_us r 2 h13)
    (cut1_5_6_9s r h6)
    (cut1_6_z_5s r 6 h15)
    (cut2_1_z_6s r 1 h9)
    (cut2_9_z_us r 1 2 h18)
    (cut2_5_z_9s r 1 h12)
    (cut2_6_z_5s r 1 h14)
    (cut9_1_z_up r 2 6 h21)
    (cut9_2_z_up r 2 1 h22)
    (cut9_5_z_up r 2 9 h23)
    (cut9_6_z_up r 2 5 h24)
    (cut5_1_9_6s r h5)
    (cut5_2_9_us r 1 h11)
    (cut5_9_z_us r 9 2 h17)
    (cut5_6_9_us r 5 h8)
    (cut6_1_z_us r 5 6 h20)
    (cut6_2_z_us r 5 1 h19)
    (cut6_9_z_us r 5 2 h16)
    (cut6_5_z_9s r 5 h7)

theorem seed25471 (r : Model) : Yes (asgn r) (seeds 25471) :=
  moveClause r 25471 (sparseMask 0x1fd03e2061b06d0092f0957097109e30aaf310b310d31d931dd322732973299338738ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6680 r) rfl
  let h13 := neg h (eq6578 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 1 2 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h9)
    (cut1_9_10_us r 2 h10)
    (cut1_5_10_9s r h6)
    (cut1_10_z_5s r 10 h14)
    (cut2_1_z_10s r 1 h8)
    (cut2_9_z_us r 1 2 h16)
    (cut2_5_z_9s r 1 h12)
    (cut2_10_z_5s r 1 h13)
    (cut9_1_z_10p r 2)
    (cut9_2_z_up r 2 1 h17)
    (cut9_5_z_up r 2 9 h18)
    (cut9_10_z_up r 2 5)
    (cut5_1_9_10s r h5)
    (cut5_2_9_us r 1 h11)
    (cut5_9_z_us r 9 2 h15)
    (cut5_10_9_us r 5 h7)
    (cut10_1_z_up r 5 10)
    (cut10_2_z_up r 5 1)
    (cut10_9_z_up r 5 2)
    (cut10_5_z_up r 5 9)

theorem seed25472 (r : Model) : Yes (asgn r) (seeds 25472) :=
  moveClause r 25472 (sparseMask 0x1df02d403e2060906d006f9079e092f096109e30aaf3101312131233125312731e131e331e5322b322d3349337733793527) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7103 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6588 r) rfl
  let h18 := neg h (eq6572 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 2 9 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_5_us r 1 h10)
    (cut1_9_5_us r 2 h18)
    (cut1_6_5_9s r h5)
    (cut1_5_z_6s r 5 h17)
    (cut2_1_z_5s r 1 h9)
    (cut2_9_z_us r 1 2 h20)
    (cut2_6_z_9s r 1 h13)
    (cut2_5_z_6s r 1 h16)
    (cut9_1_z_up r 2 5 h21)
    (cut9_2_z_up r 2 1 h22)
    (cut9_6_z_up r 2 9 h24)
    (cut9_5_z_up r 2 6 h23)
    (cut6_1_9_us r 5 h12)
    (cut6_2_9_us r 1 h11)
    (cut6_9_z_us r 9 2 h19)
    (cut6_5_9_us r 6 h6)
    (cut5_1_6_us r 5 h15)
    (cut5_2_6_us r 1 h14)
    (cut5_9_6_us r 2 h8)
    (cut5_6_z_9s r 6 h7)

theorem seed25473 (r : Model) : Yes (asgn r) (seeds 25473) :=
  moveClause r 25473 (sparseMask 0x1fd03e206f9079e092f0961097509e30aaf314b314d31e131e5322732973299340338af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6719 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6610 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 1 2 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h9)
    (cut1_9_10_us r 2 h10)
    (cut1_6_10_9s r h6)
    (cut1_10_z_6s r 10 h14)
    (cut2_1_z_10s r 1 h8)
    (cut2_9_z_us r 1 2 h16)
    (cut2_6_z_9s r 1 h12)
    (cut2_10_z_6s r 1 h13)
    (cut9_1_z_10p r 2)
    (cut9_2_z_up r 2 1 h17)
    (cut9_6_z_up r 2 9 h18)
    (cut9_10_z_up r 2 6)
    (cut6_1_9_10s r h5)
    (cut6_2_9_us r 1 h11)
    (cut6_9_z_us r 9 2 h15)
    (cut6_10_9_us r 6 h7)
    (cut10_1_z_up r 6 10)
    (cut10_2_z_up r 6 1)
    (cut10_9_z_up r 6 2)
    (cut10_6_z_up r 6 9)

theorem seed25474 (r : Model) : Yes (asgn r) (seeds 25474) :=
  moveClause r 25474 (sparseMask 0x1df02d403e2060f06d007c10856092f096909e30aaf3101316131633165316731e931eb31ed322b322d335b337d337f3529) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7104 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq6623 r) rfl
  let h15 := neg h (eq6622 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq6620 r) rfl
  let h18 := neg h (eq6572 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 2 9 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_5_us r 1 h10)
    (cut1_9_5_us r 2 h18)
    (cut1_7_5_9s r h5)
    (cut1_5_z_7s r 5 h17)
    (cut2_1_z_5s r 1 h9)
    (cut2_9_z_us r 1 2 h20)
    (cut2_7_z_9s r 1 h13)
    (cut2_5_z_7s r 1 h16)
    (cut9_1_z_up r 2 5 h21)
    (cut9_2_z_up r 2 1 h22)
    (cut9_7_z_up r 2 9 h24)
    (cut9_5_z_up r 2 7 h23)
    (cut7_1_9_us r 5 h12)
    (cut7_2_9_us r 1 h11)
    (cut7_9_z_us r 9 2 h19)
    (cut7_5_9_us r 7 h6)
    (cut5_1_7_us r 5 h15)
    (cut5_2_7_us r 1 h14)
    (cut5_9_7_us r 2 h8)
    (cut5_7_z_9s r 7 h7)

theorem seed25475 (r : Model) : Yes (asgn r) (seeds 25475) :=
  moveClause r 25475 (sparseMask 0x1e502d403e206ed079e07c10856092f096909e30aaf31413169316b316d316f31e931eb31ed323d323f33e333f933fb3633) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7237 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq6624 r) rfl
  let h18 := neg h (eq6604 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 2 9 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_6_us r 1 h10)
    (cut1_9_6_us r 2 h18)
    (cut1_7_6_9s r h5)
    (cut1_6_z_7s r 6 h17)
    (cut2_1_z_6s r 1 h9)
    (cut2_9_z_us r 1 2 h20)
    (cut2_7_z_9s r 1 h13)
    (cut2_6_z_7s r 1 h16)
    (cut9_1_z_up r 2 6 h21)
    (cut9_2_z_up r 2 1 h22)
    (cut9_7_z_up r 2 9 h24)
    (cut9_6_z_up r 2 7 h23)
    (cut7_1_9_us r 6 h12)
    (cut7_2_9_us r 1 h11)
    (cut7_9_z_us r 9 2 h19)
    (cut7_6_9_us r 7 h6)
    (cut6_1_7_us r 6 h15)
    (cut6_2_7_us r 1 h14)
    (cut6_9_7_us r 2 h8)
    (cut6_7_z_9s r 7 h7)

theorem seed25476 (r : Model) : Yes (asgn r) (seeds 25476) :=
  moveClause r 25476 (sparseMask 0x1fd02aa03e207c10856092f0969097909ca09e30aaf3189318b31e931ed32273297329938b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6688 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 2 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h7)
    (cut1_9_10_us r 2 h8)
    (cut1_7_10_9s r h5)
    (cut1_10_z_7s r 10 h12)
    (cut2_1_z_10s r 1 h6)
    (cut2_9_z_us r 1 2 h14)
    (cut2_7_z_9s r 1 h10)
    (cut2_10_z_7s r 1 h11)
    (cut9_1_z_10p r 2)
    (cut9_2_z_up r 2 1 h16)
    (cut9_7_z_up r 2 9 h17)
    (cut9_10_z_up r 2 7)
    (cut7_1_9_10p r h15)
    (cut7_2_9_us r 1 h9)
    (cut7_9_z_us r 9 2 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_1_z_up r 7 10)
    (cut10_2_z_up r 7 1)
    (cut10_9_z_up r 7 2)
    (cut10_7_z_up r 7 9)

theorem seed25477 (r : Model) : Yes (asgn r) (seeds 25477) :=
  moveClause r 25477 (sparseMask 0x1fd03d003e2087308f6092f096e097d09e30aaf31c331c531f132273297329938b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6692 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1177 r) rfl
  let h13 := pos h (eq489 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 1 2 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_10_us r 1 h7)
    (cut1_9_10_us r 2 h8)
    (cut1_8_10_9s r h5)
    (cut1_10_z_8s r 10 h11)
    (cut2_1_z_10s r 1 h6)
    (cut2_9_z_us r 1 2 h12)
    (cut2_8_z_9s r 1 h9)
    (cut2_10_z_8s r 1 h10)
    (cut9_1_z_10p r 2)
    (cut9_2_z_up r 2 1 h14)
    (cut9_8_z_up r 2 9 h15)
    (cut9_10_z_up r 2 8)
    (cut8_1_9_10p r )
    (cut8_2_9_up r 1 h13)
    (cut8_9_z_up r 9 2 h16)
    (cut8_10_9_up r 8)
    (cut10_1_z_up r 8 10)
    (cut10_2_z_up r 8 1)
    (cut10_9_z_up r 8 2)
    (cut10_8_z_up r 8 9)

theorem seed25478 (r : Model) : Yes (asgn r) (seeds 25478) :=
  moveClause r 25478 (sparseMask 0x223026703310375041f054705630991099d09a909b509e30ab30adf0b2531fb31fd31ff3201329b329d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6778 r) rfl
  let h6 := neg h (eq6777 r) rfl
  let h7 := neg h (eq6700 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6698 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq691 r) rfl
  let h16 := neg h (eq677 r) rfl
  let h17 := neg h (eq444 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq309 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 10 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_z_us r 4 1 h18)
    (cut1_10_z_us r 4 2 h14)
    (cut1_3_z_10s r 4 h10)
    (cut1_4_z_us r 4 3 h16)
    (cut2_1_z_us r 1 4 h20)
    (cut2_10_z_us r 1 2 h13)
    (cut2_3_z_10s r 1 h9)
    (cut2_4_z_us r 1 3 h15)
    (cut10_1_z_up r 2 4)
    (cut10_2_z_up r 2 1)
    (cut10_3_z_up r 2 10)
    (cut10_4_z_up r 2 3)
    (cut3_1_10_us r 4 h8)
    (cut3_2_10_us r 1 h7)
    (cut3_10_z_us r 10 2 h12)
    (cut3_4_10_us r 3 h6)
    (cut4_1_z_us r 3 4 h19)
    (cut4_2_z_us r 3 1 h17)
    (cut4_10_z_us r 3 2 h11)
    (cut4_3_z_10s r 3 h5)

theorem seed25479 (r : Model) : Yes (asgn r) (seeds 25479) :=
  moveClause r 25479 (sparseMask 0x1df0281038f041f063d0655099d09a909bf09e30ab30aed310b31fd3201322b322d329f32a135333535) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7110 r) rfl
  let h6 := neg h (eq7109 r) rfl
  let h7 := neg h (eq6780 r) rfl
  let h8 := neg h (eq6779 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6700 r) rfl
  let h12 := neg h (eq6698 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 2 10 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_5_us r 1 h10)
    (cut1_10_5_us r 2 h13)
    (cut1_3_5_10s r h6)
    (cut1_5_z_us r 5 3 h18)
    (cut2_1_z_5s r 1 h9)
    (cut2_10_z_us r 1 2 h16)
    (cut2_3_z_10s r 1 h12)
    (cut2_5_z_us r 1 3 h17)
    (cut10_1_z_up r 2 5)
    (cut10_2_z_up r 2 1)
    (cut10_3_z_up r 2 10)
    (cut10_5_z_up r 2 3)
    (cut3_1_10_5s r h5)
    (cut3_2_10_us r 1 h11)
    (cut3_10_z_us r 10 2 h15)
    (cut3_5_10_us r 3 h8)
    (cut5_1_z_us r 3 5 h20)
    (cut5_2_z_us r 3 1 h19)
    (cut5_10_z_us r 3 2 h14)
    (cut5_3_z_10s r 3 h7)

theorem seed25480 (r : Model) : Yes (asgn r) (seeds 25480) :=
  moveClause r 25480 (sparseMask 0x1f102c303d1041f04d6088f08a1099d09a909d009e30ab30b0b31c331fd32013267326932ab381b381d) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7482 r) rfl
  let h6 := neg h (eq7481 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 2 10 3 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_8_us r 1 h9)
    (cut1_10_8_us r 2 h12)
    (cut1_3_8_10s r h6)
    (cut1_8_z_us r 8 3 h16)
    (cut2_1_z_8s r 1 h8)
    (cut2_10_z_us r 1 2 h14)
    (cut2_3_z_10s r 1 h11)
    (cut2_8_z_us r 1 3 h15)
    (cut10_1_z_up r 2 8)
    (cut10_2_z_up r 2 1)
    (cut10_3_z_up r 2 10)
    (cut10_8_z_up r 2 3)
    (cut3_1_10_8s r h5)
    (cut3_2_10_us r 1 h10)
    (cut3_10_z_us r 10 2 h13)
    (cut3_8_10_us r 3 h7)
    (cut8_1_z_us r 3 8 h18)
    (cut8_2_z_us r 3 1 h17)
    (cut8_10_z_up r 3 2 h20)
    (cut8_3_z_10p r 3 h19)

theorem seed25481 (r : Model) : Yes (asgn r) (seeds 25481) :=
  moveClause r 25481 (sparseMask 0x1f702d403e2041f0921092f099d09a909e30ab30b1131f731fd3201327f328132ad38a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7550 r) rfl
  let h6 := neg h (eq7549 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 1 2 10 3 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_9_us r 1 h9)
    (cut1_10_9_us r 2 h12)
    (cut1_3_9_10s r h6)
    (cut1_9_z_us r 9 3 h16)
    (cut2_1_z_9s r 1 h8)
    (cut2_10_z_us r 1 2 h14)
    (cut2_3_z_10s r 1 h11)
    (cut2_9_z_us r 1 3 h15)
    (cut10_1_z_up r 2 9)
    (cut10_2_z_up r 2 1)
    (cut10_3_z_up r 2 10)
    (cut10_9_z_up r 2 3)
    (cut3_1_10_9s r h5)
    (cut3_2_10_us r 1 h10)
    (cut3_10_z_us r 10 2 h13)
    (cut3_9_10_us r 3 h7)
    (cut9_1_z_up r 3 9 h17)
    (cut9_2_z_up r 3 1 h18)
    (cut9_10_z_up r 3 2)
    (cut9_3_z_10p r 3)

theorem seed25482 (r : Model) : Yes (asgn r) (seeds 25482) :=
  moveClause r 25482 (sparseMask 0x1f702d403e205270921092f099d09b509e30ab30b7131f732053209327f3281330138a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 1 2 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_9_us r 1 h9)
    (cut1_10_9_us r 2 h12)
    (cut1_4_9_10s r h6)
    (cut1_9_z_us r 9 4 h16)
    (cut2_1_z_9s r 1 h8)
    (cut2_10_z_us r 1 2 h14)
    (cut2_4_z_10s r 1 h11)
    (cut2_9_z_us r 1 4 h15)
    (cut10_1_z_up r 2 9)
    (cut10_2_z_up r 2 1)
    (cut10_4_z_up r 2 10)
    (cut10_9_z_up r 2 4)
    (cut4_1_10_9s r h5)
    (cut4_2_10_us r 1 h10)
    (cut4_10_z_us r 10 2 h13)
    (cut4_9_10_us r 4 h7)
    (cut9_1_z_up r 4 9 h17)
    (cut9_2_z_up r 4 1 h18)
    (cut9_10_z_up r 4 2)
    (cut9_4_z_10p r 4)

theorem seed25483 (r : Model) : Yes (asgn r) (seeds 25483) :=
  moveClause r 25483 (sparseMask 0x2230331040106210991099d09bf09e30ab30ac330cf30d130d330d5320b320d320f3211323b329f32a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq6780 r) rfl
  let h6 := neg h (eq6779 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6708 r) rfl
  let h9 := neg h (eq6707 r) rfl
  let h10 := neg h (eq6706 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6549 r) rfl
  let h14 := neg h (eq6548 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq410 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 10 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h19)
    (cut1_10_z_us r 3 2 h18)
    (cut1_5_z_10s r 3 h11)
    (cut1_3_z_5s r 3 h15)
    (cut2_1_z_us r 1 3 h20)
    (cut2_10_z_us r 1 2 h17)
    (cut2_5_z_10s r 1 h10)
    (cut2_3_z_5s r 1 h14)
    (cut10_1_z_up r 2 3)
    (cut10_2_z_up r 2 1)
    (cut10_5_z_up r 2 10)
    (cut10_3_z_up r 2 5)
    (cut5_1_10_us r 3 h9)
    (cut5_2_10_us r 1 h8)
    (cut5_10_z_us r 10 2 h16)
    (cut5_3_10_us r 5 h5)
    (cut3_1_5_us r 3 h13)
    (cut3_2_5_us r 1 h12)
    (cut3_10_5_us r 2 h7)
    (cut3_5_z_10s r 5 h6)

theorem seed25484 (r : Model) : Yes (asgn r) (seeds 25484) :=
  moveClause r 25484 (sparseMask 0x1f702d403e2062108fd099d09bf09e30ab33101310331f7320d3211327f3281339b38ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 1 2 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_9_us r 1 h9)
    (cut1_10_9_us r 2 h12)
    (cut1_5_9_10s r h6)
    (cut1_9_z_5s r 9 h14)
    (cut2_1_z_9s r 1 h8)
    (cut2_10_z_us r 1 2 h16)
    (cut2_5_z_10s r 1 h11)
    (cut2_9_z_5s r 1 h13)
    (cut10_1_z_up r 2 9)
    (cut10_2_z_up r 2 1)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut5_1_10_9s r h5)
    (cut5_2_10_us r 1 h10)
    (cut5_10_z_us r 10 2 h15)
    (cut5_9_10_us r 5 h7)
    (cut9_1_z_up r 5 9 h17)
    (cut9_2_z_up r 5 1 h18)
    (cut9_10_z_up r 5 2)
    (cut9_5_z_10p r 5)

theorem seed25485 (r : Model) : Yes (asgn r) (seeds 25485) :=
  moveClause r 25485 (sparseMask 0x2230331040706ff0991099d09c709e30ab30ac331113113311531173213321532173219324f32a332a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq6782 r) rfl
  let h6 := neg h (eq6781 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6710 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6582 r) rfl
  let h14 := neg h (eq6581 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq410 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 10 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h19)
    (cut1_10_z_us r 3 2 h18)
    (cut1_6_z_10s r 3 h11)
    (cut1_3_z_6s r 3 h15)
    (cut2_1_z_us r 1 3 h20)
    (cut2_10_z_us r 1 2 h17)
    (cut2_6_z_10s r 1 h10)
    (cut2_3_z_6s r 1 h14)
    (cut10_1_z_up r 2 3)
    (cut10_2_z_up r 2 1)
    (cut10_6_z_up r 2 10)
    (cut10_3_z_up r 2 6)
    (cut6_1_10_us r 3 h9)
    (cut6_2_10_us r 1 h8)
    (cut6_10_z_us r 10 2 h16)
    (cut6_3_10_us r 6 h5)
    (cut3_1_6_us r 3 h13)
    (cut3_2_6_us r 1 h12)
    (cut3_10_6_us r 2 h7)
    (cut3_6_z_10s r 6 h6)

theorem seed25486 (r : Model) : Yes (asgn r) (seeds 25486) :=
  moveClause r 25486 (sparseMask 0x1df060906ff099d09c709e30ab3310b3121312331253127321532173219322b322d334d338b338d353b) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7113 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6712 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6588 r) rfl
  let h18 := neg h (eq6577 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1232 r) rfl
  fiveTest r.q 1 2 10 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_5_us r 1 h10)
    (cut1_10_5_us r 2 h18)
    (cut1_6_5_10s r h5)
    (cut1_5_z_6s r 5 h17)
    (cut2_1_z_5s r 1 h9)
    (cut2_10_z_us r 1 2 h20)
    (cut2_6_z_10s r 1 h13)
    (cut2_5_z_6s r 1 h16)
    (cut10_1_z_up r 2 5)
    (cut10_2_z_up r 2 1)
    (cut10_6_z_up r 2 10)
    (cut10_5_z_up r 2 6)
    (cut6_1_10_us r 5 h12)
    (cut6_2_10_us r 1 h11)
    (cut6_10_z_us r 10 2 h19)
    (cut6_5_10_us r 6 h6)
    (cut5_1_6_us r 5 h15)
    (cut5_2_6_us r 1 h14)
    (cut5_10_6_us r 2 h8)
    (cut5_6_z_10s r 6 h7)

theorem seed25487 (r : Model) : Yes (asgn r) (seeds 25487) :=
  moveClause r 25487 (sparseMask 0x1f102c303d106ff078e0869099d09c709d009e30ab33137313931c33215321932673269340d38273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 2 10 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_8_us r 1 h9)
    (cut1_10_8_us r 2 h12)
    (cut1_6_8_10s r h6)
    (cut1_8_z_6s r 8 h14)
    (cut2_1_z_8s r 1 h8)
    (cut2_10_z_us r 1 2 h16)
    (cut2_6_z_10s r 1 h11)
    (cut2_8_z_6s r 1 h13)
    (cut10_1_z_up r 2 8)
    (cut10_2_z_up r 2 1)
    (cut10_6_z_up r 2 10)
    (cut10_8_z_up r 2 6)
    (cut6_1_10_8s r h5)
    (cut6_2_10_us r 1 h10)
    (cut6_10_z_us r 10 2 h15)
    (cut6_8_10_us r 6 h7)
    (cut8_1_z_us r 6 8 h18)
    (cut8_2_z_us r 6 1 h17)
    (cut8_10_z_up r 6 2 h20)
    (cut8_6_z_10p r 6 h19)

theorem seed25488 (r : Model) : Yes (asgn r) (seeds 25488) :=
  moveClause r 25488 (sparseMask 0x1f702d403e206ff0901099d09c709e30ab33141314331f732153219327f3281341138af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6605 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTest r.q 1 2 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_2_9_us r 1 h9)
    (cut1_10_9_us r 2 h12)
    (cut1_6_9_10s r h6)
    (cut1_9_z_6s r 9 h14)
    (cut2_1_z_9s r 1 h8)
    (cut2_10_z_us r 1 2 h16)
    (cut2_6_z_10s r 1 h11)
    (cut2_9_z_6s r 1 h13)
    (cut10_1_z_up r 2 9)
    (cut10_2_z_up r 2 1)
    (cut10_6_z_up r 2 10)
    (cut10_9_z_up r 2 6)
    (cut6_1_10_9s r h5)
    (cut6_2_10_us r 1 h10)
    (cut6_10_z_us r 10 2 h15)
    (cut6_9_10_us r 6 h7)
    (cut9_1_z_up r 6 9 h17)
    (cut9_2_z_up r 6 1 h18)
    (cut9_10_z_up r 6 2)
    (cut9_6_z_10p r 6)

theorem seed25489 (r : Model) : Yes (asgn r) (seeds 25489) :=
  moveClause r 25489 (sparseMask 0x2230331040d07c70991099d09cd09e30ab30ac33151315331553157321b321d321f3221326532a732a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq520 r) rfl
  let h5 := neg h (eq6784 r) rfl
  let h6 := neg h (eq6783 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6614 r) rfl
  let h14 := neg h (eq6613 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq410 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 10 7 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 3 1 h19)
    (cut1_10_z_us r 3 2 h18)
    (cut1_7_z_10s r 3 h11)
    (cut1_3_z_7s r 3 h15)
    (cut2_1_z_us r 1 3 h20)
    (cut2_10_z_us r 1 2 h17)
    (cut2_7_z_10s r 1 h10)
    (cut2_3_z_7s r 1 h14)
    (cut10_1_z_up r 2 3)
    (cut10_2_z_up r 2 1)
    (cut10_7_z_up r 2 10)
    (cut10_3_z_up r 2 7)
    (cut7_1_10_us r 3 h9)
    (cut7_2_10_us r 1 h8)
    (cut7_10_z_us r 10 2 h16)
    (cut7_3_10_us r 7 h5)
    (cut3_1_7_us r 3 h13)
    (cut3_2_7_us r 1 h12)
    (cut3_10_7_us r 2 h7)
    (cut3_7_z_10s r 7 h6)

theorem seed25490 (r : Model) : Yes (asgn r) (seeds 25490) :=
  moveClause r 25490 (sparseMask 0x2230331051507c70991099d09cd09e30ab30b253159315b315d315f321b321d321f322132d132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6714 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6618 r) rfl
  let h14 := neg h (eq6617 r) rfl
  let h15 := neg h (eq6616 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq410 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 2 10 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_z_us r 4 1 h19)
    (cut1_10_z_us r 4 2 h18)
    (cut1_7_z_10s r 4 h11)
    (cut1_4_z_7s r 4 h15)
    (cut2_1_z_us r 1 4 h20)
    (cut2_10_z_us r 1 2 h17)
    (cut2_7_z_10s r 1 h10)
    (cut2_4_z_7s r 1 h14)
    (cut10_1_z_up r 2 4)
    (cut10_2_z_up r 2 1)
    (cut10_7_z_up r 2 10)
    (cut10_4_z_up r 2 7)
    (cut7_1_10_us r 4 h9)
    (cut7_2_10_us r 1 h8)
    (cut7_10_z_us r 10 2 h16)
    (cut7_4_10_us r 7 h5)
    (cut4_1_7_us r 4 h13)
    (cut4_2_7_us r 1 h12)
    (cut4_10_7_us r 2 h7)
    (cut4_7_z_10s r 7 h6)

theorem seed25491 (r : Model) : Yes (asgn r) (seeds 25491) :=
  moveClause r 25491 (sparseMask 0x1df060f07c7099d09cd09e30ab3310b3161316331653167321d321f3221322b322d335f33913393353d) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7114 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6716 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq6623 r) rfl
  let h15 := neg h (eq6622 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq6620 r) rfl
  let h18 := neg h (eq6577 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1232 r) rfl
  fiveTest r.q 1 2 10 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_5_us r 1 h10)
    (cut1_10_5_us r 2 h18)
    (cut1_7_5_10s r h5)
    (cut1_5_z_7s r 5 h17)
    (cut2_1_z_5s r 1 h9)
    (cut2_10_z_us r 1 2 h20)
    (cut2_7_z_10s r 1 h13)
    (cut2_5_z_7s r 1 h16)
    (cut10_1_z_up r 2 5)
    (cut10_2_z_up r 2 1)
    (cut10_7_z_up r 2 10)
    (cut10_5_z_up r 2 7)
    (cut7_1_10_us r 5 h12)
    (cut7_2_10_us r 1 h11)
    (cut7_10_z_us r 10 2 h19)
    (cut7_5_10_us r 7 h6)
    (cut5_1_7_us r 5 h15)
    (cut5_2_7_us r 1 h14)
    (cut5_10_7_us r 2 h8)
    (cut5_7_z_10s r 7 h7)

theorem seed25492 (r : Model) : Yes (asgn r) (seeds 25492) :=
  moveClause r 25492 (sparseMask 0x1e506ed07c7099d09cd09e30ab3314b3169316b316d316f321d321f3221323d323f33e7340734093649) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7248 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6716 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6714 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq6624 r) rfl
  let h18 := neg h (eq6609 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1232 r) rfl
  fiveTest r.q 1 2 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_2_6_us r 1 h10)
    (cut1_10_6_us r 2 h18)
    (cut1_7_6_10s r h5)
    (cut1_6_z_7s r 6 h17)
    (cut2_1_z_6s r 1 h9)
    (cut2_10_z_us r 1 2 h20)
    (cut2_7_z_10s r 1 h13)
    (cut2_6_z_7s r 1 h16)
    (cut10_1_z_up r 2 6)
    (cut10_2_z_up r 2 1)
    (cut10_7_z_up r 2 10)
    (cut10_6_z_up r 2 7)
    (cut7_1_10_us r 6 h12)
    (cut7_2_10_us r 1 h11)
    (cut7_10_z_us r 10 2 h19)
    (cut7_6_10_us r 7 h6)
    (cut6_1_7_us r 6 h15)
    (cut6_2_7_us r 1 h14)
    (cut6_10_7_us r 2 h8)
    (cut6_7_z_10s r 7 h7)

theorem seed25493 (r : Model) : Yes (asgn r) (seeds 25493) :=
  moveClause r 25493 (sparseMask 0x2230245028103310353038f043f045b049705090599063d0655066d068509f90a8b0ad10b2530d730d930db30dd322f3231) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq6724 r) rfl
  let h6 := neg h (eq6723 r) rfl
  let h7 := neg h (eq6554 r) rfl
  let h8 := neg h (eq6553 r) rfl
  let h9 := neg h (eq6552 r) rfl
  let h10 := neg h (eq6551 r) rfl
  let h11 := neg h (eq836 r) rfl
  let h12 := neg h (eq824 r) rfl
  let h13 := neg h (eq812 r) rfl
  let h14 := neg h (eq800 r) rfl
  let h15 := neg h (eq718 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := neg h (eq559 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq322 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq275 r) rfl
  fiveTest r.q 1 3 2 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h18)
    (cut1_2_z_us r 4 3 h21)
    (cut1_5_z_us r 4 2 h14)
    (cut1_4_z_5s r 4 h10)
    (cut3_1_z_us r 1 4 h23)
    (cut3_2_z_us r 1 3 h20)
    (cut3_5_z_us r 1 2 h12)
    (cut3_4_z_5s r 1 h6)
    (cut2_1_z_us r 3 4 h24)
    (cut2_3_z_us r 3 1 h17)
    (cut2_5_z_us r 3 2 h13)
    (cut2_4_z_5s r 3 h9)
    (cut5_1_z_us r 2 4 h22)
    (cut5_3_z_us r 2 1 h16)
    (cut5_2_z_us r 2 3 h19)
    (cut5_4_z_us r 2 5 h15)
    (cut4_1_5_us r 4 h8)
    (cut4_3_5_us r 1 h5)
    (cut4_2_5_us r 3 h7)
    (cut4_5_z_us r 5 2 h11)

theorem seed25494 (r : Model) : Yes (asgn r) (seeds 25494) :=
  moveClause r 25494 (sparseMask 0x1f102c30353038f03d1045b049704d90655066d06c1086508d509f90a8b0ad130f730f9318f3193319f31a3323732673269) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq6752 r) rfl
  let h6 := neg h (eq6751 r) rfl
  let h7 := neg h (eq6727 r) rfl
  let h8 := neg h (eq6653 r) rfl
  let h9 := neg h (eq6651 r) rfl
  let h10 := neg h (eq6645 r) rfl
  let h11 := neg h (eq6643 r) rfl
  let h12 := neg h (eq6568 r) rfl
  let h13 := neg h (eq6567 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq812 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq457 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 3 2 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_8_us r 1 h11)
    (cut1_2_8_us r 3 h6)
    (cut1_5_8_us r 2 h9)
    (cut1_8_z_5s r 8 h13)
    (cut3_1_z_8s r 1 h10)
    (cut3_2_z_us r 1 3 h23)
    (cut3_5_z_us r 1 2 h16)
    (cut3_8_z_5s r 1 h7)
    (cut2_1_z_8s r 3 h5)
    (cut2_3_z_us r 3 1 h20)
    (cut2_5_z_us r 3 2 h17)
    (cut2_8_z_5s r 3 h12)
    (cut5_1_z_8s r 2 h8)
    (cut5_3_z_us r 2 1 h19)
    (cut5_2_z_us r 2 3 h22)
    (cut5_8_z_us r 2 5 h14)
    (cut8_1_z_us r 5 8 h24)
    (cut8_3_z_us r 5 1 h18)
    (cut8_2_z_us r 5 3 h21)
    (cut8_5_z_us r 5 2 h15)

theorem seed25495 (r : Model) : Yes (asgn r) (seeds 25495) :=
  moveClause r 25495 (sparseMask 0x1f702d40353038f03e2045b049704ea0655066d06d008fd095709f90a8b0ad13101310331c731cb31d731db3239327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6681 r) rfl
  let h9 := neg h (eq6679 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6573 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 3 2 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h11)
    (cut1_2_9_us r 3 h6)
    (cut1_5_9_us r 2 h9)
    (cut1_9_z_5s r 9 h13)
    (cut3_1_z_9s r 1 h10)
    (cut3_2_z_us r 1 3 h20)
    (cut3_5_z_us r 1 2 h15)
    (cut3_9_z_5s r 1 h7)
    (cut2_1_z_9s r 3 h5)
    (cut2_3_z_us r 3 1 h18)
    (cut2_5_z_us r 3 2 h16)
    (cut2_9_z_5s r 3 h12)
    (cut5_1_z_9s r 2 h8)
    (cut5_3_z_us r 2 1 h17)
    (cut5_2_z_us r 2 3 h19)
    (cut5_9_z_us r 2 5 h14)
    (cut9_1_z_up r 5 9 h21)
    (cut9_3_z_up r 5 1 h23)
    (cut9_2_z_up r 5 3 h22)
    (cut9_5_z_up r 5 2 h24)

theorem seed25496 (r : Model) : Yes (asgn r) (seeds 25496) :=
  moveClause r 25496 (sparseMask 0x1fd0353038f045b04970655066d097109bf09f90a8b0ad1310b310d31fb31ff320b320f323b32973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6707 r) rfl
  let h9 := neg h (eq6705 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq812 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq457 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 1 3 2 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h11)
    (cut1_2_10_us r 3 h6)
    (cut1_5_10_us r 2 h9)
    (cut1_10_z_5s r 10 h13)
    (cut3_1_z_10s r 1 h10)
    (cut3_2_z_us r 1 3 h20)
    (cut3_5_z_us r 1 2 h15)
    (cut3_10_z_5s r 1 h7)
    (cut2_1_z_10s r 3 h5)
    (cut2_3_z_us r 3 1 h18)
    (cut2_5_z_us r 3 2 h16)
    (cut2_10_z_5s r 3 h12)
    (cut5_1_z_10s r 2 h8)
    (cut5_3_z_us r 2 1 h17)
    (cut5_2_z_us r 2 3 h19)
    (cut5_10_z_us r 2 5 h14)
    (cut10_1_z_up r 5 10)
    (cut10_3_z_up r 5 1)
    (cut10_2_z_up r 5 3)
    (cut10_5_z_up r 5 2)

theorem seed25497 (r : Model) : Yes (asgn r) (seeds 25497) :=
  moveClause r 25497 (sparseMask 0x223024502990331035303a7043f045b04af050f05b10719072f0745075b09f90a970ad10b253119311b311d311f32413243) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq6733 r) rfl
  let h6 := neg h (eq6732 r) rfl
  let h7 := neg h (eq6587 r) rfl
  let h8 := neg h (eq6586 r) rfl
  let h9 := neg h (eq6585 r) rfl
  let h10 := neg h (eq6584 r) rfl
  let h11 := neg h (eq943 r) rfl
  let h12 := neg h (eq932 r) rfl
  let h13 := neg h (eq921 r) rfl
  let h14 := neg h (eq910 r) rfl
  let h15 := neg h (eq730 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := neg h (eq559 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq275 r) rfl
  fiveTest r.q 1 3 2 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h18)
    (cut1_2_z_us r 4 3 h21)
    (cut1_6_z_us r 4 2 h14)
    (cut1_4_z_6s r 4 h10)
    (cut3_1_z_us r 1 4 h23)
    (cut3_2_z_us r 1 3 h20)
    (cut3_6_z_us r 1 2 h12)
    (cut3_4_z_6s r 1 h6)
    (cut2_1_z_us r 3 4 h24)
    (cut2_3_z_us r 3 1 h17)
    (cut2_6_z_us r 3 2 h13)
    (cut2_4_z_6s r 3 h9)
    (cut6_1_z_us r 2 4 h22)
    (cut6_3_z_us r 2 1 h16)
    (cut6_2_z_us r 2 3 h19)
    (cut6_4_z_us r 2 6 h15)
    (cut4_1_6_us r 4 h8)
    (cut4_3_6_us r 1 h5)
    (cut4_2_6_us r 3 h7)
    (cut4_6_z_us r 6 2 h11)

theorem seed25498 (r : Model) : Yes (asgn r) (seeds 25498) :=
  moveClause r 25498 (sparseMask 0x1df0299035303a7045b04af0609069b072f0745076f09f90a970ad130cf30d330e33121312331253127322b322d32453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6591 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6588 r) rfl
  let h13 := neg h (eq6557 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq559 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 3 2 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h15)
    (cut1_2_5_us r 3 h8)
    (cut1_6_5_us r 2 h13)
    (cut1_5_z_6s r 5 h12)
    (cut3_1_z_5s r 1 h14)
    (cut3_2_z_us r 1 3 h23)
    (cut3_6_z_us r 1 2 h17)
    (cut3_5_z_6s r 1 h6)
    (cut2_1_z_5s r 3 h7)
    (cut2_3_z_us r 3 1 h21)
    (cut2_6_z_us r 3 2 h18)
    (cut2_5_z_6s r 3 h11)
    (cut6_1_z_us r 2 5 h24)
    (cut6_3_z_us r 2 1 h20)
    (cut6_2_z_us r 2 3 h22)
    (cut6_5_z_us r 2 6 h19)
    (cut5_1_6_us r 5 h10)
    (cut5_3_6_us r 1 h5)
    (cut5_2_6_us r 3 h9)
    (cut5_6_z_us r 6 2 h16)

theorem seed25499 (r : Model) : Yes (asgn r) (seeds 25499) :=
  moveClause r 25499 (sparseMask 0x1fd035303a7045b04af072f0745097509c709f90a970ad1314b314d31fb31ff32133217324f32973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6711 r) rfl
  let h9 := neg h (eq6709 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6610 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq921 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq469 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 1 3 2 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h11)
    (cut1_2_10_us r 3 h6)
    (cut1_6_10_us r 2 h9)
    (cut1_10_z_6s r 10 h13)
    (cut3_1_z_10s r 1 h10)
    (cut3_2_z_us r 1 3 h20)
    (cut3_6_z_us r 1 2 h15)
    (cut3_10_z_6s r 1 h7)
    (cut2_1_z_10s r 3 h5)
    (cut2_3_z_us r 3 1 h18)
    (cut2_6_z_us r 3 2 h16)
    (cut2_10_z_6s r 3 h12)
    (cut6_1_z_10s r 2 h8)
    (cut6_3_z_us r 2 1 h17)
    (cut6_2_z_us r 2 3 h19)
    (cut6_10_z_us r 2 6 h14)
    (cut10_1_z_up r 6 10)
    (cut10_3_z_up r 6 1)
    (cut10_2_z_up r 6 3)
    (cut10_6_z_up r 6 2)

theorem seed25500 (r : Model) : Yes (asgn r) (seeds 25500) :=
  moveClause r 25500 (sparseMask 0x1df02af035303bd045b04c5060f06af07f30807082d09f90aa10ad130cf30d330ed3161316331653167322b322d3259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6623 r) rfl
  let h10 := neg h (eq6622 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6620 r) rfl
  let h13 := neg h (eq6562 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq559 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 3 2 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h15)
    (cut1_2_5_us r 3 h8)
    (cut1_7_5_us r 2 h13)
    (cut1_5_z_7s r 5 h12)
    (cut3_1_z_5s r 1 h14)
    (cut3_2_z_us r 1 3 h23)
    (cut3_7_z_us r 1 2 h17)
    (cut3_5_z_7s r 1 h6)
    (cut2_1_z_5s r 3 h7)
    (cut2_3_z_us r 3 1 h21)
    (cut2_7_z_us r 3 2 h18)
    (cut2_5_z_7s r 3 h11)
    (cut7_1_z_us r 2 5 h24)
    (cut7_3_z_us r 2 1 h20)
    (cut7_2_z_us r 2 3 h22)
    (cut7_5_z_us r 2 7 h19)
    (cut5_1_7_us r 5 h10)
    (cut5_3_7_us r 1 h5)
    (cut5_2_7_us r 3 h9)
    (cut5_7_z_us r 7 2 h16)

theorem seed25501 (r : Model) : Yes (asgn r) (seeds 25501) :=
  moveClause r 25501 (sparseMask 0x1fd035303bd045b04c507f30807097909cd09f90aa10ad13189318b31fb31ff321b321f326532973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1019 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 1 3 2 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h11)
    (cut1_2_10_us r 3 h6)
    (cut1_7_10_us r 2 h9)
    (cut1_10_z_7s r 10 h13)
    (cut3_1_z_10s r 1 h10)
    (cut3_2_z_us r 1 3 h20)
    (cut3_7_z_us r 1 2 h15)
    (cut3_10_z_7s r 1 h7)
    (cut2_1_z_10s r 3 h5)
    (cut2_3_z_us r 3 1 h18)
    (cut2_7_z_us r 3 2 h16)
    (cut2_10_z_7s r 3 h12)
    (cut7_1_z_10s r 2 h8)
    (cut7_3_z_us r 2 1 h17)
    (cut7_2_z_us r 2 3 h19)
    (cut7_10_z_us r 2 7 h14)
    (cut10_1_z_up r 7 10)
    (cut10_3_z_up r 7 1)
    (cut10_2_z_up r 7 3)
    (cut10_7_z_up r 7 2)

theorem seed25502 (r : Model) : Yes (asgn r) (seeds 25502) :=
  moveClause r 25502 (sparseMask 0x1df02c3035303d1045b04d9061506c108a108b308d509f90aa90ad130cf30d330f7319f31a131a331a5322b322d326f3271) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6756 r) rfl
  let h6 := neg h (eq6755 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6567 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1106 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq559 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 3 2 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h15)
    (cut1_2_5_us r 3 h8)
    (cut1_8_5_us r 2 h13)
    (cut1_5_z_8s r 5 h12)
    (cut3_1_z_5s r 1 h14)
    (cut3_2_z_us r 1 3 h23)
    (cut3_8_z_us r 1 2 h17)
    (cut3_5_z_8s r 1 h6)
    (cut2_1_z_5s r 3 h7)
    (cut2_3_z_us r 3 1 h21)
    (cut2_8_z_us r 3 2 h18)
    (cut2_5_z_8s r 3 h11)
    (cut8_1_z_us r 2 5 h24)
    (cut8_3_z_us r 2 1 h20)
    (cut8_2_z_us r 2 3 h22)
    (cut8_5_z_us r 2 8 h19)
    (cut5_1_8_us r 5 h10)
    (cut5_3_8_us r 1 h5)
    (cut5_2_8_us r 3 h9)
    (cut5_8_z_us r 8 2 h16)

theorem seed25503 (r : Model) : Yes (asgn r) (seeds 25503) :=
  moveClause r 25503 (sparseMask 0x1e502c3035303d1045b04d906f3079108a108b308e309f90aa90ad131113115313731a731a931ab31ad323d323f32733275) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq6758 r) rfl
  let h6 := neg h (eq6757 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6658 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq6599 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1115 r) rfl
  let h18 := neg h (eq1106 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq559 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 3 2 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_6_us r 1 h15)
    (cut1_2_6_us r 3 h8)
    (cut1_8_6_us r 2 h13)
    (cut1_6_z_8s r 6 h12)
    (cut3_1_z_6s r 1 h14)
    (cut3_2_z_us r 1 3 h23)
    (cut3_8_z_us r 1 2 h17)
    (cut3_6_z_8s r 1 h6)
    (cut2_1_z_6s r 3 h7)
    (cut2_3_z_us r 3 1 h21)
    (cut2_8_z_us r 3 2 h18)
    (cut2_6_z_8s r 3 h11)
    (cut8_1_z_us r 2 6 h24)
    (cut8_3_z_us r 2 1 h20)
    (cut8_2_z_us r 2 3 h22)
    (cut8_6_z_us r 2 8 h19)
    (cut6_1_8_us r 6 h10)
    (cut6_3_8_us r 1 h5)
    (cut6_2_8_us r 3 h9)
    (cut6_8_z_us r 8 2 h16)

theorem seed25504 (r : Model) : Yes (asgn r) (seeds 25504) :=
  moveClause r 25504 (sparseMask 0x1eb02d4035303e2045b04ea07c10856092f093d096909f90aaf0ad131513155317f31e731e931eb31ed32513253328f3291) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6772 r) rfl
  let h6 := neg h (eq6771 r) rfl
  let h7 := neg h (eq6741 r) rfl
  let h8 := neg h (eq6740 r) rfl
  let h9 := neg h (eq6690 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq6614 r) rfl
  let h15 := neg h (eq6612 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1177 r) rfl
  let h19 := neg h (eq559 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 3 2 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_7_us r 1 h15)
    (cut1_2_7_us r 3 h8)
    (cut1_9_7_us r 2 h13)
    (cut1_7_z_9s r 7 h12)
    (cut3_1_z_7s r 1 h14)
    (cut3_2_z_us r 1 3 h20)
    (cut3_9_z_us r 1 2 h17)
    (cut3_7_z_9s r 1 h6)
    (cut2_1_z_7s r 3 h7)
    (cut2_3_z_us r 3 1 h19)
    (cut2_9_z_us r 3 2 h18)
    (cut2_7_z_9s r 3 h11)
    (cut9_1_z_up r 2 7 h21)
    (cut9_3_z_up r 2 1 h23)
    (cut9_2_z_up r 2 3 h22)
    (cut9_7_z_up r 2 9 h24)
    (cut7_1_9_us r 7 h10)
    (cut7_3_9_us r 1 h5)
    (cut7_2_9_us r 3 h9)
    (cut7_9_z_us r 9 2 h16)

theorem seed25505 (r : Model) : Yes (asgn r) (seeds 25505) :=
  moveClause r 25505 (sparseMask 0x1fd035303e2045b04ea092f093d098109f90aaf0ad131f731f931fb31ff3227329532973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6774 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq6696 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq427 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTest r.q 1 3 2 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h10)
    (cut1_2_10_us r 3 h6)
    (cut1_9_10_us r 2 h8)
    (cut1_10_z_9s r 10 h12)
    (cut3_1_z_10s r 1 h9)
    (cut3_2_z_us r 1 3 h16)
    (cut3_9_z_us r 1 2 h13)
    (cut3_10_z_9s r 1 h7)
    (cut2_1_z_10s r 3 h5)
    (cut2_3_z_us r 3 1 h15)
    (cut2_9_z_us r 3 2 h14)
    (cut2_10_z_9s r 3 h11)
    (cut9_1_z_10p r 2)
    (cut9_3_z_up r 2 1 h18)
    (cut9_2_z_up r 2 3 h17)
    (cut9_10_z_up r 2 9)
    (cut10_1_z_up r 9 10)
    (cut10_3_z_up r 9 1)
    (cut10_2_z_up r 9 3)
    (cut10_9_z_up r 9 2)

theorem seed25506 (r : Model) : Yes (asgn r) (seeds 25506) :=
  moveClause r 25506 (sparseMask 0x1f102c0035303ce045b04d60879099d09a909d009f90ab30ad1318f319331c3322332253267326932ab) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6785 r) rfl
  let h6 := neg h (eq6752 r) rfl
  let h7 := neg h (eq6751 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq427 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 2 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_8_us r 1 h12)
    (cut1_2_8_us r 3 h7)
    (cut1_10_8_us r 2 h10)
    (cut1_8_z_10s r 8 h9)
    (cut3_1_z_8s r 1 h11)
    (cut3_2_z_us r 1 3 h16)
    (cut3_10_z_us r 1 2 h13)
    (cut3_8_z_10s r 1 h5)
    (cut2_1_z_8s r 3 h6)
    (cut2_3_z_us r 3 1 h15)
    (cut2_10_z_us r 3 2 h14)
    (cut2_8_z_10s r 3 h8)
    (cut10_1_z_up r 2 8)
    (cut10_3_z_up r 2 1)
    (cut10_2_z_up r 2 3)
    (cut10_8_z_up r 2 10)
    (cut8_1_10_up r 8 h17)
    (cut8_3_10_up r 1 h19)
    (cut8_2_10_up r 3 h18)
    (cut8_10_z_up r 10 2 h20)

theorem seed25507 (r : Model) : Yes (asgn r) (seeds 25507) :=
  moveClause r 25507 (sparseMask 0x1f102c30353037503d1045b047d04d90563057f05db088f08a108b308c509f90aa90adf0b33318f31933197319b32673269) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq6752 r) rfl
  let h6 := neg h (eq6751 r) rfl
  let h7 := neg h (eq6649 r) rfl
  let h8 := neg h (eq6647 r) rfl
  let h9 := neg h (eq6645 r) rfl
  let h10 := neg h (eq6643 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq691 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq559 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq444 r) rfl
  let h23 := neg h (eq427 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 3 4 2 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_8_us r 1 h10)
    (cut1_4_8_us r 3 h8)
    (cut1_2_8_us r 4 h6)
    (cut1_8_z_us r 8 2 h14)
    (cut3_1_z_8s r 1 h9)
    (cut3_4_z_us r 1 3 h16)
    (cut3_2_z_us r 1 4 h23)
    (cut3_8_z_us r 1 2 h12)
    (cut4_1_z_8s r 3 h7)
    (cut4_3_z_us r 3 1 h19)
    (cut4_2_z_us r 3 4 h22)
    (cut4_8_z_us r 3 2 h11)
    (cut2_1_z_8s r 4 h5)
    (cut2_3_z_us r 4 1 h20)
    (cut2_4_z_us r 4 3 h17)
    (cut2_8_z_us r 4 2 h13)
    (cut8_1_z_us r 2 8 h24)
    (cut8_3_z_us r 2 1 h18)
    (cut8_4_z_us r 2 3 h15)
    (cut8_2_z_us r 2 4 h21)

theorem seed25508 (r : Model) : Yes (asgn r) (seeds 25508) :=
  moveClause r 25508 (sparseMask 0x1f702d40353037503e2045b047d04ea0563057f05ec0921092f093d094b09f90aaf0adf0b3331c731cb31cf31d3327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6677 r) rfl
  let h8 := neg h (eq6675 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq444 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 1 3 4 2 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h10)
    (cut1_4_9_us r 3 h8)
    (cut1_2_9_us r 4 h6)
    (cut1_9_z_us r 9 2 h14)
    (cut3_1_z_9s r 1 h9)
    (cut3_4_z_us r 1 3 h15)
    (cut3_2_z_us r 1 4 h20)
    (cut3_9_z_us r 1 2 h12)
    (cut4_1_z_9s r 3 h7)
    (cut4_3_z_us r 3 1 h17)
    (cut4_2_z_us r 3 4 h19)
    (cut4_9_z_us r 3 2 h11)
    (cut2_1_z_9s r 4 h5)
    (cut2_3_z_us r 4 1 h18)
    (cut2_4_z_us r 4 3 h16)
    (cut2_9_z_us r 4 2 h13)
    (cut9_1_z_up r 2 9 h21)
    (cut9_3_z_up r 2 1 h23)
    (cut9_4_z_up r 2 3 h24)
    (cut9_2_z_up r 2 4 h22)

theorem seed25509 (r : Model) : Yes (asgn r) (seeds 25509) :=
  moveClause r 25509 (sparseMask 0x1fd03530375045b047d0563057f0991099d09a909b509f90ab30adf0b3331fb31ff3203320732973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6703 r) rfl
  let h8 := neg h (eq6701 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq1244 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq691 r) rfl
  let h17 := neg h (eq576 r) rfl
  let h18 := neg h (eq559 r) rfl
  let h19 := neg h (eq444 r) rfl
  let h20 := neg h (eq427 r) rfl
  fiveTest r.q 1 3 4 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h10)
    (cut1_4_10_us r 3 h8)
    (cut1_2_10_us r 4 h6)
    (cut1_10_z_us r 10 2 h14)
    (cut3_1_z_10s r 1 h9)
    (cut3_4_z_us r 1 3 h15)
    (cut3_2_z_us r 1 4 h20)
    (cut3_10_z_us r 1 2 h12)
    (cut4_1_z_10s r 3 h7)
    (cut4_3_z_us r 3 1 h17)
    (cut4_2_z_us r 3 4 h19)
    (cut4_10_z_us r 3 2 h11)
    (cut2_1_z_10s r 4 h5)
    (cut2_3_z_us r 4 1 h18)
    (cut2_4_z_us r 4 3 h16)
    (cut2_10_z_us r 4 2 h13)
    (cut10_1_z_up r 2 10)
    (cut10_3_z_up r 2 1)
    (cut10_4_z_up r 2 3)
    (cut10_2_z_up r 2 4)

theorem seed25510 (r : Model) : Yes (asgn r) (seeds 25510) :=
  moveClause r 25510 (sparseMask 0x1f702d4047d049704ea057f059905ec066d068506d008fd095709f90adf0b4d310131c731cb31cf31d331d731db323932b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq6790 r) rfl
  let h6 := neg h (eq6728 r) rfl
  let h7 := neg h (eq6681 r) rfl
  let h8 := neg h (eq6679 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq705 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 3 4 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h12)
    (cut1_4_9_us r 3 h10)
    (cut1_5_9_us r 4 h8)
    (cut1_9_z_5s r 9 h13)
    (cut3_1_z_9s r 1 h11)
    (cut3_4_z_us r 1 3 h18)
    (cut3_5_z_us r 1 4 h16)
    (cut3_9_z_5s r 1 h6)
    (cut4_1_z_9s r 3 h9)
    (cut4_3_z_us r 3 1 h20)
    (cut4_5_z_us r 3 4 h15)
    (cut4_9_z_5s r 3 h5)
    (cut5_1_z_9s r 4 h7)
    (cut5_3_z_us r 4 1 h19)
    (cut5_4_z_us r 4 3 h17)
    (cut5_9_z_us r 4 5 h14)
    (cut9_1_z_up r 5 9 h21)
    (cut9_3_z_up r 5 1 h22)
    (cut9_4_z_up r 5 3 h23)
    (cut9_5_z_up r 5 4 h24)

theorem seed25511 (r : Model) : Yes (asgn r) (seeds 25511) :=
  moveClause r 25511 (sparseMask 0x1fd047d0497057f0599066d0685097109bf09f90adf0b4d310b31fb31ff32033207320b320f323b32b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq6791 r) rfl
  let h6 := neg h (eq6729 r) rfl
  let h7 := neg h (eq6707 r) rfl
  let h8 := neg h (eq6705 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq718 r) rfl
  let h18 := neg h (eq705 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq576 r) rfl
  fiveTest r.q 1 3 4 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h12)
    (cut1_4_10_us r 3 h10)
    (cut1_5_10_us r 4 h8)
    (cut1_10_z_5s r 10 h13)
    (cut3_1_z_10s r 1 h11)
    (cut3_4_z_us r 1 3 h18)
    (cut3_5_z_us r 1 4 h16)
    (cut3_10_z_5s r 1 h6)
    (cut4_1_z_10s r 3 h9)
    (cut4_3_z_us r 3 1 h20)
    (cut4_5_z_us r 3 4 h15)
    (cut4_10_z_5s r 3 h5)
    (cut5_1_z_10s r 4 h7)
    (cut5_3_z_us r 4 1 h19)
    (cut5_4_z_us r 4 3 h17)
    (cut5_10_z_us r 4 5 h14)
    (cut10_1_z_up r 5 10)
    (cut10_3_z_up r 5 1)
    (cut10_4_z_up r 5 3)
    (cut10_5_z_up r 5 4)

theorem seed25512 (r : Model) : Yes (asgn r) (seeds 25512) :=
  moveClause r 25512 (sparseMask 0x1eb02af047d04af04c5057f05b105c70745075b078107b5083d09f90adf0b59312d315131553159315d3169316d324932bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq6794 r) rfl
  let h6 := neg h (eq6736 r) rfl
  let h7 := neg h (eq6626 r) rfl
  let h8 := neg h (eq6624 r) rfl
  let h9 := neg h (eq6618 r) rfl
  let h10 := neg h (eq6616 r) rfl
  let h11 := neg h (eq6614 r) rfl
  let h12 := neg h (eq6612 r) rfl
  let h13 := neg h (eq6594 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq943 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq705 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 3 4 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_7_us r 1 h12)
    (cut1_4_7_us r 3 h10)
    (cut1_6_7_us r 4 h8)
    (cut1_7_z_6s r 7 h13)
    (cut3_1_z_7s r 1 h11)
    (cut3_4_z_us r 1 3 h20)
    (cut3_6_z_us r 1 4 h17)
    (cut3_7_z_6s r 1 h6)
    (cut4_1_z_7s r 3 h9)
    (cut4_3_z_us r 3 1 h23)
    (cut4_6_z_us r 3 4 h16)
    (cut4_7_z_6s r 3 h5)
    (cut6_1_z_7s r 4 h7)
    (cut6_3_z_us r 4 1 h22)
    (cut6_4_z_us r 4 3 h19)
    (cut6_7_z_us r 4 6 h14)
    (cut7_1_z_us r 6 7 h24)
    (cut7_3_z_us r 6 1 h21)
    (cut7_4_z_us r 6 3 h18)
    (cut7_6_z_us r 6 4 h15)

theorem seed25513 (r : Model) : Yes (asgn r) (seeds 25513) :=
  moveClause r 25513 (sparseMask 0x1f702d4047d04af04ea057f05b105ec0745075b079e0901096109f90adf0b59314131c731cb31cf31d331df31e3324d32c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq6796 r) rfl
  let h6 := neg h (eq6738 r) rfl
  let h7 := neg h (eq6685 r) rfl
  let h8 := neg h (eq6683 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq730 r) rfl
  let h18 := neg h (eq705 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 3 4 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h12)
    (cut1_4_9_us r 3 h10)
    (cut1_6_9_us r 4 h8)
    (cut1_9_z_6s r 9 h13)
    (cut3_1_z_9s r 1 h11)
    (cut3_4_z_us r 1 3 h18)
    (cut3_6_z_us r 1 4 h16)
    (cut3_9_z_6s r 1 h6)
    (cut4_1_z_9s r 3 h9)
    (cut4_3_z_us r 3 1 h20)
    (cut4_6_z_us r 3 4 h15)
    (cut4_9_z_6s r 3 h5)
    (cut6_1_z_9s r 4 h7)
    (cut6_3_z_us r 4 1 h19)
    (cut6_4_z_us r 4 3 h17)
    (cut6_9_z_us r 4 6 h14)
    (cut9_1_z_up r 6 9 h21)
    (cut9_3_z_up r 6 1 h22)
    (cut9_4_z_up r 6 3 h23)
    (cut9_6_z_up r 6 4 h24)

theorem seed25514 (r : Model) : Yes (asgn r) (seeds 25514) :=
  moveClause r 25514 (sparseMask 0x1fd047d04af057f05b10745075b097509c709f90adf0b59314b31fb31ff3203320732133217324f32c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq6797 r) rfl
  let h6 := neg h (eq6739 r) rfl
  let h7 := neg h (eq6711 r) rfl
  let h8 := neg h (eq6709 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq943 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq730 r) rfl
  let h18 := neg h (eq705 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq576 r) rfl
  fiveTest r.q 1 3 4 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h12)
    (cut1_4_10_us r 3 h10)
    (cut1_6_10_us r 4 h8)
    (cut1_10_z_6s r 10 h13)
    (cut3_1_z_10s r 1 h11)
    (cut3_4_z_us r 1 3 h18)
    (cut3_6_z_us r 1 4 h16)
    (cut3_10_z_6s r 1 h6)
    (cut4_1_z_10s r 3 h9)
    (cut4_3_z_us r 3 1 h20)
    (cut4_6_z_us r 3 4 h15)
    (cut4_10_z_6s r 3 h5)
    (cut6_1_z_10s r 4 h7)
    (cut6_3_z_us r 4 1 h19)
    (cut6_4_z_us r 4 3 h17)
    (cut6_10_z_us r 4 6 h14)
    (cut10_1_z_up r 6 10)
    (cut10_3_z_up r 6 1)
    (cut10_4_z_up r 6 3)
    (cut10_6_z_up r 6 4)

theorem seed25515 (r : Model) : Yes (asgn r) (seeds 25515) :=
  moveClause r 25515 (sparseMask 0x1f702d4047d04c504ea057f05c705ec0807081b08560905096909f90adf0b63317f31c731cb31cf31d331e731eb326332cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6803 r) rfl
  let h6 := neg h (eq6749 r) rfl
  let h7 := neg h (eq6689 r) rfl
  let h8 := neg h (eq6687 r) rfl
  let h9 := neg h (eq6677 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq705 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 3 4 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h12)
    (cut1_4_9_us r 3 h10)
    (cut1_7_9_us r 4 h8)
    (cut1_9_z_7s r 9 h13)
    (cut3_1_z_9s r 1 h11)
    (cut3_4_z_us r 1 3 h18)
    (cut3_7_z_us r 1 4 h16)
    (cut3_9_z_7s r 1 h6)
    (cut4_1_z_9s r 3 h9)
    (cut4_3_z_us r 3 1 h20)
    (cut4_7_z_us r 3 4 h15)
    (cut4_9_z_7s r 3 h5)
    (cut7_1_z_9s r 4 h7)
    (cut7_3_z_us r 4 1 h19)
    (cut7_4_z_us r 4 3 h17)
    (cut7_9_z_us r 4 7 h14)
    (cut9_1_z_up r 7 9 h21)
    (cut9_3_z_up r 7 1 h22)
    (cut9_4_z_up r 7 3 h23)
    (cut9_7_z_up r 7 4 h24)

theorem seed25516 (r : Model) : Yes (asgn r) (seeds 25516) :=
  moveClause r 25516 (sparseMask 0x1df02c3047d04d9057f05db061506c108b308c508d509f90adf0b6b30cf30d330d730db30f7319f31a3326f327132d332d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq6806 r) rfl
  let h6 := neg h (eq6805 r) rfl
  let h7 := neg h (eq6756 r) rfl
  let h8 := neg h (eq6755 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6567 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1115 r) rfl
  let h19 := neg h (eq866 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq705 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq576 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 3 4 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h15)
    (cut1_4_5_us r 3 h13)
    (cut1_8_5_us r 4 h11)
    (cut1_5_z_8s r 5 h10)
    (cut3_1_z_5s r 1 h14)
    (cut3_4_z_us r 1 3 h21)
    (cut3_8_z_us r 1 4 h18)
    (cut3_5_z_8s r 1 h8)
    (cut4_1_z_5s r 3 h12)
    (cut4_3_z_us r 3 1 h23)
    (cut4_8_z_us r 3 4 h17)
    (cut4_5_z_8s r 3 h6)
    (cut8_1_z_us r 4 5 h24)
    (cut8_3_z_us r 4 1 h22)
    (cut8_4_z_us r 4 3 h20)
    (cut8_5_z_us r 4 8 h19)
    (cut5_1_8_us r 5 h9)
    (cut5_3_8_us r 1 h7)
    (cut5_4_8_us r 3 h5)
    (cut5_8_z_us r 8 4 h16)

theorem seed25517 (r : Model) : Yes (asgn r) (seeds 25517) :=
  moveClause r 25517 (sparseMask 0x1f702c202d4047d04d904ea057f05db05ec08b308c508f60909096e09f90adf0b6b31bb31c731cb31cf31d331ef327b32df) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6811 r) rfl
  let h6 := neg h (eq6761 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6677 r) rfl
  let h9 := neg h (eq6675 r) rfl
  let h10 := neg h (eq6673 r) rfl
  let h11 := neg h (eq6671 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq576 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 3 4 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h11)
    (cut1_4_9_us r 3 h9)
    (cut1_8_9_us r 4 h7)
    (cut1_9_z_8s r 9 h12)
    (cut3_1_z_9s r 1 h10)
    (cut3_4_z_us r 1 3 h16)
    (cut3_8_z_us r 1 4 h14)
    (cut3_9_z_8s r 1 h6)
    (cut4_1_z_9s r 3 h8)
    (cut4_3_z_us r 3 1 h18)
    (cut4_8_z_us r 3 4 h13)
    (cut4_9_z_8s r 3 h5)
    (cut8_1_z_9p r 4 h19)
    (cut8_3_z_us r 4 1 h17)
    (cut8_4_z_us r 4 3 h15)
    (cut8_9_z_up r 4 8 h24)
    (cut9_1_z_up r 8 9 h20)
    (cut9_3_z_up r 8 1 h21)
    (cut9_4_z_up r 8 3 h22)
    (cut9_8_z_up r 8 4 h23)

theorem seed25518 (r : Model) : Yes (asgn r) (seeds 25518) :=
  moveClause r 25518 (sparseMask 0x1fd02c0047d04d9057f05db08b308c5097d09d009f90adf0b6b31c331fb31ff320332073223327d32e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6812 r) rfl
  let h6 := neg h (eq6762 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1124 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq576 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 4 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h11)
    (cut1_4_10_us r 3 h9)
    (cut1_8_10_us r 4 h7)
    (cut1_10_z_8s r 10 h12)
    (cut3_1_z_10s r 1 h10)
    (cut3_4_z_us r 1 3 h16)
    (cut3_8_z_us r 1 4 h14)
    (cut3_10_z_8s r 1 h6)
    (cut4_1_z_10s r 3 h8)
    (cut4_3_z_us r 3 1 h18)
    (cut4_8_z_us r 3 4 h13)
    (cut4_10_z_8s r 3 h5)
    (cut8_1_z_10p r 4 h19)
    (cut8_3_z_us r 4 1 h17)
    (cut8_4_z_us r 4 3 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_3_z_up r 8 1)
    (cut10_4_z_up r 8 3)
    (cut10_8_z_up r 8 4)

theorem seed25519 (r : Model) : Yes (asgn r) (seeds 25519) :=
  moveClause r 25519 (sparseMask 0x1e502d4047d04ea057f05ec06f9079e093d094b096109f90adf0b71311131153119311d314131df31e3328b328d32e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6770 r) rfl
  let h8 := neg h (eq6769 r) rfl
  let h9 := neg h (eq6685 r) rfl
  let h10 := neg h (eq6683 r) rfl
  let h11 := neg h (eq6604 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq705 r) rfl
  let h20 := neg h (eq576 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 3 4 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_6_us r 1 h15)
    (cut1_4_6_us r 3 h13)
    (cut1_9_6_us r 4 h11)
    (cut1_6_z_9s r 6 h10)
    (cut3_1_z_6s r 1 h14)
    (cut3_4_z_us r 1 3 h19)
    (cut3_9_z_us r 1 4 h18)
    (cut3_6_z_9s r 1 h8)
    (cut4_1_z_6s r 3 h12)
    (cut4_3_z_us r 3 1 h20)
    (cut4_9_z_us r 3 4 h17)
    (cut4_6_z_9s r 3 h6)
    (cut9_1_z_up r 4 6 h21)
    (cut9_3_z_up r 4 1 h22)
    (cut9_4_z_up r 4 3 h23)
    (cut9_6_z_up r 4 9 h24)
    (cut6_1_9_us r 6 h9)
    (cut6_3_9_us r 1 h7)
    (cut6_4_9_us r 3 h5)
    (cut6_9_z_us r 9 4 h16)

theorem seed25520 (r : Model) : Yes (asgn r) (seeds 25520) :=
  moveClause r 25520 (sparseMask 0x1fd047d04ea057f05ec093d094b098109f90adf0b7131f731fb31ff320332073227329532f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6820 r) rfl
  let h6 := neg h (eq6774 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq576 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 1 3 4 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h11)
    (cut1_4_10_us r 3 h9)
    (cut1_9_10_us r 4 h7)
    (cut1_10_z_9s r 10 h12)
    (cut3_1_z_10s r 1 h10)
    (cut3_4_z_us r 1 3 h15)
    (cut3_9_z_us r 1 4 h14)
    (cut3_10_z_9s r 1 h6)
    (cut4_1_z_10s r 3 h8)
    (cut4_3_z_us r 3 1 h16)
    (cut4_9_z_us r 3 4 h13)
    (cut4_10_z_9s r 3 h5)
    (cut9_1_z_10p r 4)
    (cut9_3_z_up r 4 1 h17)
    (cut9_4_z_up r 4 3 h18)
    (cut9_10_z_up r 4 9)
    (cut10_1_z_up r 9 10)
    (cut10_3_z_up r 9 1)
    (cut10_4_z_up r 9 3)
    (cut10_9_z_up r 9 4)

theorem seed25521 (r : Model) : Yes (asgn r) (seeds 25521) :=
  moveClause r 25521 (sparseMask 0x1f102c0047d04d6057f05d8087909a909b509d009f90adf0b75318f31933197319b31c3322332ab32ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6669 r) rfl
  let h9 := neg h (eq6649 r) rfl
  let h10 := neg h (eq6647 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq705 r) rfl
  let h16 := neg h (eq576 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 4 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_8_us r 1 h12)
    (cut1_4_8_us r 3 h10)
    (cut1_10_8_us r 4 h8)
    (cut1_8_z_10s r 8 h7)
    (cut3_1_z_8s r 1 h11)
    (cut3_4_z_us r 1 3 h15)
    (cut3_10_z_us r 1 4 h14)
    (cut3_8_z_10s r 1 h6)
    (cut4_1_z_8s r 3 h9)
    (cut4_3_z_us r 3 1 h16)
    (cut4_10_z_us r 3 4 h13)
    (cut4_8_z_10s r 3 h5)
    (cut10_1_z_up r 4 8)
    (cut10_3_z_up r 4 1)
    (cut10_4_z_up r 4 3)
    (cut10_8_z_up r 4 10)
    (cut8_1_10_up r 8 h17)
    (cut8_3_10_up r 1 h18)
    (cut8_4_10_up r 3 h19)
    (cut8_10_z_up r 10 4 h20)

theorem seed25522 (r : Model) : Yes (asgn r) (seeds 25522) :=
  moveClause r 25522 (sparseMask 0x1f702d402f3038f03e2049704ea0655066d06d00921093d095709f90aaf0aed30d130d5310331c731cb31d731db351b351d) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7098 r) rfl
  let h6 := neg h (eq7097 r) rfl
  let h7 := neg h (eq6681 r) rfl
  let h8 := neg h (eq6679 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6573 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 3 5 2 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h10)
    (cut1_5_9_us r 3 h8)
    (cut1_2_9_5s r h6)
    (cut1_9_z_us r 9 2 h16)
    (cut3_1_z_9s r 1 h9)
    (cut3_5_z_us r 1 3 h17)
    (cut3_2_z_5s r 1 h12)
    (cut3_9_z_us r 1 2 h15)
    (cut5_1_z_9s r 3 h7)
    (cut5_3_z_us r 3 1 h19)
    (cut5_2_z_us r 3 5 h20)
    (cut5_9_z_us r 3 2 h14)
    (cut2_1_5_9s r h5)
    (cut2_3_5_us r 1 h13)
    (cut2_5_z_us r 5 3 h18)
    (cut2_9_5_us r 2 h11)
    (cut9_1_z_up r 2 9 h21)
    (cut9_3_z_up r 2 1 h23)
    (cut9_5_z_up r 2 3 h24)
    (cut9_2_z_up r 2 5 h22)

theorem seed25523 (r : Model) : Yes (asgn r) (seeds 25523) :=
  moveClause r 25523 (sparseMask 0x1fd02f3038f04970655066d099109a909bf09f90ab30aed30d130d5310d31fb31ff320b320f352f3531) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7108 r) rfl
  let h6 := neg h (eq7107 r) rfl
  let h7 := neg h (eq6707 r) rfl
  let h8 := neg h (eq6705 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq6578 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTest r.q 1 3 5 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h10)
    (cut1_5_10_us r 3 h8)
    (cut1_2_10_5s r h6)
    (cut1_10_z_us r 10 2 h16)
    (cut3_1_z_10s r 1 h9)
    (cut3_5_z_us r 1 3 h17)
    (cut3_2_z_5s r 1 h12)
    (cut3_10_z_us r 1 2 h15)
    (cut5_1_z_10s r 3 h7)
    (cut5_3_z_us r 3 1 h19)
    (cut5_2_z_us r 3 5 h20)
    (cut5_10_z_us r 3 2 h14)
    (cut2_1_5_10s r h5)
    (cut2_3_5_us r 1 h13)
    (cut2_5_z_us r 5 3 h18)
    (cut2_10_5_us r 2 h11)
    (cut10_1_z_up r 2 10)
    (cut10_3_z_up r 2 1)
    (cut10_5_z_up r 2 3)
    (cut10_2_z_up r 2 5)

theorem seed25524 (r : Model) : Yes (asgn r) (seeds 25524) :=
  moveClause r 25524 (sparseMask 0x2450281029902f903a7043f049704af063d066d069b06e7076f09f90a5f0aed30e330e531133117312331273233323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6725 r) rfl
  let h8 := neg h (eq6591 r) rfl
  let h9 := neg h (eq6589 r) rfl
  let h10 := neg h (eq6583 r) rfl
  let h11 := neg h (eq6581 r) rfl
  let h12 := neg h (eq6558 r) rfl
  let h13 := neg h (eq6557 r) rfl
  let h14 := neg h (eq953 r) rfl
  let h15 := neg h (eq847 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq334 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 5 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h20)
    (cut1_5_z_us r 2 3 h17)
    (cut1_6_z_5s r 2 h13)
    (cut1_2_z_6s r 2 h6)
    (cut3_1_z_us r 1 2 h24)
    (cut3_5_z_us r 1 3 h16)
    (cut3_6_z_5s r 1 h7)
    (cut3_2_z_6s r 1 h10)
    (cut5_1_z_us r 3 2 h23)
    (cut5_3_z_us r 3 1 h19)
    (cut5_6_z_us r 3 5 h14)
    (cut5_2_z_6s r 3 h8)
    (cut6_1_z_us r 5 2 h22)
    (cut6_3_z_us r 5 1 h18)
    (cut6_5_z_us r 5 3 h15)
    (cut6_2_z_us r 5 6 h21)
    (cut2_1_6_us r 2 h5)
    (cut2_3_6_us r 1 h11)
    (cut2_5_6_us r 3 h9)
    (cut2_6_z_5s r 6 h12)

theorem seed25525 (r : Model) : Yes (asgn r) (seeds 25525) :=
  moveClause r 25525 (sparseMask 0x1eb02af049704af04c5066d069b06af06e7076f078107b5083d09f90aed312d3151315531613165316d32333249334134ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7083 r) rfl
  let h6 := neg h (eq6860 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6725 r) rfl
  let h9 := neg h (eq6626 r) rfl
  let h10 := neg h (eq6622 r) rfl
  let h11 := neg h (eq6620 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq857 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq824 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 3 5 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_7_us r 1 h13)
    (cut1_5_7_us r 3 h11)
    (cut1_6_7_5s r h5)
    (cut1_7_z_6s r 7 h14)
    (cut3_1_z_7s r 1 h12)
    (cut3_5_z_us r 1 3 h20)
    (cut3_6_z_5s r 1 h8)
    (cut3_7_z_6s r 1 h7)
    (cut5_1_z_7s r 3 h10)
    (cut5_3_z_us r 3 1 h23)
    (cut5_6_z_us r 3 5 h17)
    (cut5_7_z_6s r 3 h6)
    (cut6_1_z_7s r 5 h9)
    (cut6_3_z_us r 5 1 h22)
    (cut6_5_z_us r 5 3 h19)
    (cut6_7_z_us r 5 6 h15)
    (cut7_1_z_us r 6 7 h24)
    (cut7_3_z_us r 6 1 h21)
    (cut7_5_z_us r 6 3 h18)
    (cut7_6_z_us r 6 5 h16)

theorem seed25526 (r : Model) : Yes (asgn r) (seeds 25526) :=
  moveClause r 25526 (sparseMask 0x1f102c3049704af04d9066d069b06c106e7076f0791086908e309f90aed3137318f3193319f31a331ab3233324b33453513) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7093 r) rfl
  let h6 := neg h (eq6862 r) rfl
  let h7 := neg h (eq6737 r) rfl
  let h8 := neg h (eq6725 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6651 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq824 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 3 5 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_8_us r 1 h13)
    (cut1_5_8_us r 3 h11)
    (cut1_6_8_5s r h5)
    (cut1_8_z_6s r 8 h14)
    (cut3_1_z_8s r 1 h12)
    (cut3_5_z_us r 1 3 h20)
    (cut3_6_z_5s r 1 h8)
    (cut3_8_z_6s r 1 h7)
    (cut5_1_z_8s r 3 h10)
    (cut5_3_z_us r 3 1 h23)
    (cut5_6_z_us r 3 5 h17)
    (cut5_8_z_6s r 3 h6)
    (cut6_1_z_8s r 5 h9)
    (cut6_3_z_us r 5 1 h22)
    (cut6_5_z_us r 5 3 h19)
    (cut6_8_z_us r 5 6 h15)
    (cut8_1_z_us r 6 8 h24)
    (cut8_3_z_us r 6 1 h21)
    (cut8_5_z_us r 6 3 h18)
    (cut8_6_z_us r 6 5 h16)

theorem seed25527 (r : Model) : Yes (asgn r) (seeds 25527) :=
  moveClause r 25527 (sparseMask 0x1f702d4049704af04ea066d069b06d006e7076f079e0901096109f90aed314131c731cb31d731db31e33233324d33493527) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7103 r) rfl
  let h6 := neg h (eq6864 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6725 r) rfl
  let h9 := neg h (eq6685 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 3 5 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h13)
    (cut1_5_9_us r 3 h11)
    (cut1_6_9_5s r h5)
    (cut1_9_z_6s r 9 h14)
    (cut3_1_z_9s r 1 h12)
    (cut3_5_z_us r 1 3 h18)
    (cut3_6_z_5s r 1 h8)
    (cut3_9_z_6s r 1 h7)
    (cut5_1_z_9s r 3 h10)
    (cut5_3_z_us r 3 1 h20)
    (cut5_6_z_us r 3 5 h16)
    (cut5_9_z_6s r 3 h6)
    (cut6_1_z_9s r 5 h9)
    (cut6_3_z_us r 5 1 h19)
    (cut6_5_z_us r 5 3 h17)
    (cut6_9_z_us r 5 6 h15)
    (cut9_1_z_up r 6 9 h21)
    (cut9_3_z_up r 6 1 h22)
    (cut9_5_z_up r 6 3 h23)
    (cut9_6_z_up r 6 5 h24)

theorem seed25528 (r : Model) : Yes (asgn r) (seeds 25528) :=
  moveClause r 25528 (sparseMask 0x1fd049704af066d069b06e7076f097509c709f90aed314b31fb31ff320b320f32173233324f334d353b) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7113 r) rfl
  let h6 := neg h (eq6866 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6725 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq847 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTest r.q 1 3 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h13)
    (cut1_5_10_us r 3 h11)
    (cut1_6_10_5s r h5)
    (cut1_10_z_6s r 10 h14)
    (cut3_1_z_10s r 1 h12)
    (cut3_5_z_us r 1 3 h18)
    (cut3_6_z_5s r 1 h8)
    (cut3_10_z_6s r 1 h7)
    (cut5_1_z_10s r 3 h10)
    (cut5_3_z_us r 3 1 h20)
    (cut5_6_z_us r 3 5 h16)
    (cut5_10_z_6s r 3 h6)
    (cut6_1_z_10s r 5 h9)
    (cut6_3_z_us r 5 1 h19)
    (cut6_5_z_us r 5 3 h17)
    (cut6_10_z_us r 5 6 h15)
    (cut10_1_z_up r 6 10)
    (cut10_3_z_up r 6 1)
    (cut10_5_z_up r 6 3)
    (cut10_6_z_up r 6 5)

theorem seed25529 (r : Model) : Yes (asgn r) (seeds 25529) :=
  moveClause r 25529 (sparseMask 0x245028102af02ff03bd043f049704c5063d066d06af07b1082d09f90a5f0aed30ed30ef3153315731633167323532513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6726 r) rfl
  let h8 := neg h (eq6623 r) rfl
  let h9 := neg h (eq6621 r) rfl
  let h10 := neg h (eq6615 r) rfl
  let h11 := neg h (eq6613 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6562 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 5 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h20)
    (cut1_5_z_us r 2 3 h17)
    (cut1_7_z_5s r 2 h13)
    (cut1_2_z_7s r 2 h6)
    (cut3_1_z_us r 1 2 h24)
    (cut3_5_z_us r 1 3 h16)
    (cut3_7_z_5s r 1 h7)
    (cut3_2_z_7s r 1 h10)
    (cut5_1_z_us r 3 2 h23)
    (cut5_3_z_us r 3 1 h19)
    (cut5_7_z_us r 3 5 h14)
    (cut5_2_z_7s r 3 h8)
    (cut7_1_z_us r 5 2 h22)
    (cut7_3_z_us r 5 1 h18)
    (cut7_5_z_us r 5 3 h15)
    (cut7_2_z_us r 5 7 h21)
    (cut2_1_7_us r 2 h5)
    (cut2_3_7_us r 1 h11)
    (cut2_5_7_us r 3 h9)
    (cut2_7_z_5s r 7 h12)

theorem seed25530 (r : Model) : Yes (asgn r) (seeds 25530) :=
  moveClause r 25530 (sparseMask 0x245028102af043f049704c5051505c7063d066d06af07b1082d09f90aed0b2530ed3159315d32353255325732b132c532c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq6799 r) rfl
  let h6 := neg h (eq6798 r) rfl
  let h7 := neg h (eq6788 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6618 r) rfl
  let h12 := neg h (eq6616 r) rfl
  let h13 := neg h (eq6562 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq800 r) rfl
  let h18 := neg h (eq741 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 5 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h21)
    (cut1_5_z_us r 4 3 h17)
    (cut1_7_z_5s r 4 h13)
    (cut1_4_z_7s r 4 h12)
    (cut3_1_z_us r 1 4 h24)
    (cut3_5_z_us r 1 3 h16)
    (cut3_7_z_5s r 1 h10)
    (cut3_4_z_7s r 1 h9)
    (cut5_1_z_us r 3 4 h23)
    (cut5_3_z_us r 3 1 h20)
    (cut5_7_z_us r 3 5 h14)
    (cut5_4_z_7s r 3 h5)
    (cut7_1_z_us r 5 4 h22)
    (cut7_3_z_us r 5 1 h19)
    (cut7_5_z_us r 5 3 h15)
    (cut7_4_z_us r 5 7 h18)
    (cut4_1_7_us r 4 h11)
    (cut4_3_7_us r 1 h8)
    (cut4_5_7_us r 3 h6)
    (cut4_7_z_5s r 7 h7)

theorem seed25531 (r : Model) : Yes (asgn r) (seeds 25531) :=
  moveClause r 25531 (sparseMask 0x1e502af049704c5066d06af06ed078107b1082d083d09f90aed31113115312131253169316d3235325d325f3351335334eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7073 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6626 r) rfl
  let h12 := neg h (eq6624 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6582 r) rfl
  let h16 := neg h (eq6580 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 3 5 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_6_us r 1 h16)
    (cut1_5_6_us r 3 h14)
    (cut1_7_6_5s r h5)
    (cut1_6_z_7s r 6 h12)
    (cut3_1_z_6s r 1 h15)
    (cut3_5_z_us r 1 3 h21)
    (cut3_7_z_5s r 1 h10)
    (cut3_6_z_7s r 1 h9)
    (cut5_1_z_6s r 3 h13)
    (cut5_3_z_us r 3 1 h23)
    (cut5_7_z_us r 3 5 h18)
    (cut5_6_z_7s r 3 h7)
    (cut7_1_z_us r 5 6 h24)
    (cut7_3_z_us r 5 1 h22)
    (cut7_5_z_us r 5 3 h20)
    (cut7_6_z_us r 5 7 h19)
    (cut6_1_7_us r 6 h11)
    (cut6_3_7_us r 1 h8)
    (cut6_5_7_us r 3 h6)
    (cut6_7_z_us r 7 5 h17)

theorem seed25532 (r : Model) : Yes (asgn r) (seeds 25532) :=
  moveClause r 25532 (sparseMask 0x1f102c3049704c504d9066d06af06c107b1082d084b086d08ef09f90aed3175318f3193319f31a331b33235326133573515) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7094 r) rfl
  let h6 := neg h (eq6871 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6726 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6651 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq6630 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq824 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 3 5 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_8_us r 1 h13)
    (cut1_5_8_us r 3 h11)
    (cut1_7_8_5s r h5)
    (cut1_8_z_7s r 8 h14)
    (cut3_1_z_8s r 1 h12)
    (cut3_5_z_us r 1 3 h20)
    (cut3_7_z_5s r 1 h8)
    (cut3_8_z_7s r 1 h7)
    (cut5_1_z_8s r 3 h10)
    (cut5_3_z_us r 3 1 h23)
    (cut5_7_z_us r 3 5 h17)
    (cut5_8_z_7s r 3 h6)
    (cut7_1_z_8s r 5 h9)
    (cut7_3_z_us r 5 1 h22)
    (cut7_5_z_us r 5 3 h19)
    (cut7_8_z_us r 5 7 h15)
    (cut8_1_z_us r 7 8 h24)
    (cut8_3_z_us r 7 1 h21)
    (cut8_5_z_us r 7 3 h18)
    (cut8_7_z_us r 7 5 h16)

theorem seed25533 (r : Model) : Yes (asgn r) (seeds 25533) :=
  moveClause r 25533 (sparseMask 0x1fd049704c5066d06af07b1082d097909cd09f90aed318931fb31ff320b320f321f32353265335f353d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7114 r) rfl
  let h6 := neg h (eq6875 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6726 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTest r.q 1 3 5 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h13)
    (cut1_5_10_us r 3 h11)
    (cut1_7_10_5s r h5)
    (cut1_10_z_7s r 10 h14)
    (cut3_1_z_10s r 1 h12)
    (cut3_5_z_us r 1 3 h18)
    (cut3_7_z_5s r 1 h8)
    (cut3_10_z_7s r 1 h7)
    (cut5_1_z_10s r 3 h10)
    (cut5_3_z_us r 3 1 h20)
    (cut5_7_z_us r 3 5 h16)
    (cut5_10_z_7s r 3 h6)
    (cut7_1_z_10s r 5 h9)
    (cut7_3_z_us r 5 1 h19)
    (cut7_5_z_us r 5 3 h17)
    (cut7_10_z_us r 5 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_3_z_up r 7 1)
    (cut10_5_z_up r 7 3)
    (cut10_7_z_up r 7 5)

theorem seed25534 (r : Model) : Yes (asgn r) (seeds 25534) :=
  moveClause r 25534 (sparseMask 0x1f702c202d4049704d904ea066d06c106d0086508d508f60909096e09f90aed31bb31c731cb31d731db3237327b336f352b) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7105 r) rfl
  let h6 := neg h (eq6883 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6727 r) rfl
  let h9 := neg h (eq6681 r) rfl
  let h10 := neg h (eq6679 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq6665 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 3 5 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h12)
    (cut1_5_9_us r 3 h10)
    (cut1_8_9_5s r h5)
    (cut1_9_z_8s r 9 h13)
    (cut3_1_z_9s r 1 h11)
    (cut3_5_z_us r 1 3 h16)
    (cut3_8_z_5s r 1 h8)
    (cut3_9_z_8s r 1 h7)
    (cut5_1_z_9s r 3 h9)
    (cut5_3_z_us r 3 1 h18)
    (cut5_8_z_us r 3 5 h14)
    (cut5_9_z_8s r 3 h6)
    (cut8_1_z_9p r 5 h19)
    (cut8_3_z_us r 5 1 h17)
    (cut8_5_z_us r 5 3 h15)
    (cut8_9_z_up r 5 8 h24)
    (cut9_1_z_up r 8 9 h20)
    (cut9_3_z_up r 8 1 h21)
    (cut9_5_z_up r 8 3 h22)
    (cut9_8_z_up r 8 5 h23)

theorem seed25535 (r : Model) : Yes (asgn r) (seeds 25535) :=
  moveClause r 25535 (sparseMask 0x1fd02c0049704d9066d06c1086508d5097d09d009f90aed31c331fb31ff320b320f3237327d3373353f) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7115 r) rfl
  let h6 := neg h (eq6885 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6727 r) rfl
  let h9 := neg h (eq6707 r) rfl
  let h10 := neg h (eq6705 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 5 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h12)
    (cut1_5_10_us r 3 h10)
    (cut1_8_10_5s r h5)
    (cut1_10_z_8s r 10 h13)
    (cut3_1_z_10s r 1 h11)
    (cut3_5_z_us r 1 3 h16)
    (cut3_8_z_5s r 1 h8)
    (cut3_10_z_8s r 1 h7)
    (cut5_1_z_10s r 3 h9)
    (cut5_3_z_us r 3 1 h18)
    (cut5_8_z_us r 3 5 h14)
    (cut5_10_z_8s r 3 h6)
    (cut8_1_z_10p r 5 h19)
    (cut8_3_z_us r 5 1 h17)
    (cut8_5_z_us r 5 3 h15)
    (cut8_10_z_up r 5 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_3_z_up r 8 1)
    (cut10_5_z_up r 8 3)
    (cut10_8_z_up r 8 5)

theorem seed25536 (r : Model) : Yes (asgn r) (seeds 25536) :=
  moveClause r 25536 (sparseMask 0x1e502d4049704ea066d06d006f9079e08fd0957096109f90aed311131153121312531df31e33239328b328d3377337934ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7075 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6582 r) rfl
  let h16 := neg h (eq6580 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 3 5 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_6_us r 1 h16)
    (cut1_5_6_us r 3 h14)
    (cut1_9_6_5s r h5)
    (cut1_6_z_9s r 6 h12)
    (cut3_1_z_6s r 1 h15)
    (cut3_5_z_us r 1 3 h19)
    (cut3_9_z_5s r 1 h10)
    (cut3_6_z_9s r 1 h9)
    (cut5_1_z_6s r 3 h13)
    (cut5_3_z_us r 3 1 h20)
    (cut5_9_z_us r 3 5 h18)
    (cut5_6_z_9s r 3 h7)
    (cut9_1_z_up r 5 6 h21)
    (cut9_3_z_up r 5 1 h22)
    (cut9_5_z_up r 5 3 h23)
    (cut9_6_z_up r 5 9 h24)
    (cut6_1_9_us r 6 h11)
    (cut6_3_9_us r 1 h8)
    (cut6_5_9_us r 3 h6)
    (cut6_9_z_us r 9 5 h17)

theorem seed25537 (r : Model) : Yes (asgn r) (seeds 25537) :=
  moveClause r 25537 (sparseMask 0x24502810311043f0497063d066d097109bf09f90a5f0aed310b310d31fd3201320d3211323b32973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6708 r) rfl
  let h9 := neg h (eq6706 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 5 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h18)
    (cut1_5_z_us r 2 3 h16)
    (cut1_10_z_5s r 2 h13)
    (cut1_2_z_10s r 2 h6)
    (cut3_1_z_us r 1 2 h20)
    (cut3_5_z_us r 1 3 h15)
    (cut3_10_z_5s r 1 h7)
    (cut3_2_z_10s r 1 h10)
    (cut5_1_z_us r 3 2 h19)
    (cut5_3_z_us r 3 1 h17)
    (cut5_10_z_us r 3 5 h14)
    (cut5_2_z_10s r 3 h8)
    (cut10_1_z_up r 5 2)
    (cut10_3_z_up r 5 1)
    (cut10_5_z_up r 5 3)
    (cut10_2_z_up r 5 10)
    (cut2_1_10_us r 2 h5)
    (cut2_3_10_us r 1 h11)
    (cut2_5_10_us r 3 h9)
    (cut2_10_z_5s r 10 h12)

theorem seed25538 (r : Model) : Yes (asgn r) (seeds 25538) :=
  moveClause r 25538 (sparseMask 0x2450281043f04970527063d066d097109bf09f90aed0b25310b32033207323b329b329d32b732f332f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6822 r) rfl
  let h6 := neg h (eq6821 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq800 r) rfl
  let h17 := neg h (eq589 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq322 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 5 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h18)
    (cut1_5_z_us r 4 3 h16)
    (cut1_10_z_5s r 4 h13)
    (cut1_4_z_10s r 4 h12)
    (cut3_1_z_us r 1 4 h20)
    (cut3_5_z_us r 1 3 h15)
    (cut3_10_z_5s r 1 h10)
    (cut3_4_z_10s r 1 h9)
    (cut5_1_z_us r 3 4 h19)
    (cut5_3_z_us r 3 1 h17)
    (cut5_10_z_us r 3 5 h14)
    (cut5_4_z_10s r 3 h5)
    (cut10_1_z_up r 5 4)
    (cut10_3_z_up r 5 1)
    (cut10_5_z_up r 5 3)
    (cut10_4_z_up r 5 10)
    (cut4_1_10_us r 4 h11)
    (cut4_3_10_us r 1 h8)
    (cut4_5_10_us r 3 h6)
    (cut4_10_z_5s r 10 h7)

theorem seed25539 (r : Model) : Yes (asgn r) (seeds 25539) :=
  moveClause r 25539 (sparseMask 0x1e50497066d06ff097109bf09c709f90aed311131153121312532133217323b32a332a5338b338d34f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7076 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6582 r) rfl
  let h16 := neg h (eq6580 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq824 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTest r.q 1 3 5 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_6_us r 1 h16)
    (cut1_5_6_us r 3 h14)
    (cut1_10_6_5s r h5)
    (cut1_6_z_10s r 6 h12)
    (cut3_1_z_6s r 1 h15)
    (cut3_5_z_us r 1 3 h19)
    (cut3_10_z_5s r 1 h10)
    (cut3_6_z_10s r 1 h9)
    (cut5_1_z_6s r 3 h13)
    (cut5_3_z_us r 3 1 h20)
    (cut5_10_z_us r 3 5 h18)
    (cut5_6_z_10s r 3 h7)
    (cut10_1_z_up r 5 6)
    (cut10_3_z_up r 5 1)
    (cut10_5_z_up r 5 3)
    (cut10_6_z_up r 5 10)
    (cut6_1_10_us r 6 h11)
    (cut6_3_10_us r 1 h8)
    (cut6_5_10_us r 3 h6)
    (cut6_10_z_us r 10 5 h17)

theorem seed25540 (r : Model) : Yes (asgn r) (seeds 25540) :=
  moveClause r 25540 (sparseMask 0x1f102c0049704d6066d06be0879097109bf09d009f90aed318f3193319f31a33223323b32ab33973519) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7096 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6729 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6651 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 5 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_8_us r 1 h13)
    (cut1_5_8_us r 3 h11)
    (cut1_10_8_5s r h5)
    (cut1_8_z_10s r 8 h9)
    (cut3_1_z_8s r 1 h12)
    (cut3_5_z_us r 1 3 h15)
    (cut3_10_z_5s r 1 h8)
    (cut3_8_z_10s r 1 h7)
    (cut5_1_z_8s r 3 h10)
    (cut5_3_z_us r 3 1 h16)
    (cut5_10_z_us r 3 5 h14)
    (cut5_8_z_10s r 3 h6)
    (cut10_1_z_up r 5 8)
    (cut10_3_z_up r 5 1)
    (cut10_5_z_up r 5 3)
    (cut10_8_z_up r 5 10)
    (cut8_1_10_up r 8 h17)
    (cut8_3_10_up r 1 h18)
    (cut8_5_10_up r 3 h19)
    (cut8_10_z_up r 10 5 h20)

theorem seed25541 (r : Model) : Yes (asgn r) (seeds 25541) :=
  moveClause r 25541 (sparseMask 0x1f70497066d090f097109bf09f90aed31c731cb31d731db3227323b32ad339b352d) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7106 r) rfl
  let h6 := neg h (eq6905 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6729 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  fiveTest r.q 1 3 5 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_9_us r 1 h13)
    (cut1_5_9_us r 3 h11)
    (cut1_10_9_5s r h5)
    (cut1_9_z_10s r 9 h9)
    (cut3_1_z_9s r 1 h12)
    (cut3_5_z_us r 1 3 h15)
    (cut3_10_z_5s r 1 h8)
    (cut3_9_z_10s r 1 h7)
    (cut5_1_z_9s r 3 h10)
    (cut5_3_z_us r 3 1 h16)
    (cut5_10_z_us r 3 5 h14)
    (cut5_9_z_10s r 3 h6)
    (cut10_1_z_up r 5 9)
    (cut10_3_z_up r 5 1)
    (cut10_5_z_up r 5 3)
    (cut10_9_z_up r 5 10)
    (cut9_1_10_up r 9)
    (cut9_3_10_up r 1)
    (cut9_5_10_up r 3)
    (cut9_10_z_up r 10 5)

theorem seed25542 (r : Model) : Yes (asgn r) (seeds 25542) :=
  moveClause r 25542 (sparseMask 0x1fd02f903a704af072f0745099109a909c709f90ab30af931133117314d31fb31ff321332173639363b) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7241 r) rfl
  let h6 := neg h (eq7240 r) rfl
  let h7 := neg h (eq6711 r) rfl
  let h8 := neg h (eq6709 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq6610 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTest r.q 1 3 6 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h10)
    (cut1_6_10_us r 3 h8)
    (cut1_2_10_6s r h6)
    (cut1_10_z_us r 10 2 h16)
    (cut3_1_z_10s r 1 h9)
    (cut3_6_z_us r 1 3 h17)
    (cut3_2_z_6s r 1 h12)
    (cut3_10_z_us r 1 2 h15)
    (cut6_1_z_10s r 3 h7)
    (cut6_3_z_us r 3 1 h19)
    (cut6_2_z_us r 3 6 h20)
    (cut6_10_z_us r 3 2 h14)
    (cut2_1_6_10s r h5)
    (cut2_3_6_us r 1 h13)
    (cut2_6_z_us r 6 3 h18)
    (cut2_10_6_us r 2 h11)
    (cut10_1_z_up r 2 10)
    (cut10_3_z_up r 2 1)
    (cut10_6_z_up r 2 3)
    (cut10_2_z_up r 2 6)

theorem seed25543 (r : Model) : Yes (asgn r) (seeds 25543) :=
  moveClause r 25543 (sparseMask 0x245029902f303a7043f04af0609069b07190745076f09f90a5f0af930d130d530e53121312331253127322b322d32453247) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6735 r) rfl
  let h6 := neg h (eq6734 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6591 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6588 r) rfl
  let h13 := neg h (eq6558 r) rfl
  let h14 := neg h (eq6550 r) rfl
  let h15 := neg h (eq6548 r) rfl
  let h16 := neg h (eq953 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 6 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h21)
    (cut1_6_z_us r 2 3 h18)
    (cut1_5_z_6s r 2 h12)
    (cut1_2_z_5s r 2 h8)
    (cut3_1_z_us r 1 2 h24)
    (cut3_6_z_us r 1 3 h17)
    (cut3_5_z_6s r 1 h6)
    (cut3_2_z_5s r 1 h14)
    (cut6_1_z_us r 3 2 h23)
    (cut6_3_z_us r 3 1 h20)
    (cut6_5_z_us r 3 6 h19)
    (cut6_2_z_us r 3 5 h22)
    (cut5_1_6_us r 2 h10)
    (cut5_3_6_us r 1 h5)
    (cut5_6_z_us r 6 3 h16)
    (cut5_2_6_us r 5 h9)
    (cut2_1_5_us r 2 h7)
    (cut2_3_5_us r 1 h15)
    (cut2_6_5_us r 3 h13)
    (cut2_5_z_6s r 5 h11)

theorem seed25544 (r : Model) : Yes (asgn r) (seeds 25544) :=
  moveClause r 25544 (sparseMask 0x1eb02af04af04c50609069b06af0745076f078107b1083d09f90af930ed315131553169316d323532453247334136033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7214 r) rfl
  let h6 := neg h (eq7213 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6626 r) rfl
  let h12 := neg h (eq6624 r) rfl
  let h13 := neg h (eq6614 r) rfl
  let h14 := neg h (eq6612 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 3 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_7_us r 1 h14)
    (cut1_6_7_us r 3 h12)
    (cut1_5_7_6s r h6)
    (cut1_7_z_5s r 7 h15)
    (cut3_1_z_7s r 1 h13)
    (cut3_6_z_us r 1 3 h19)
    (cut3_5_z_6s r 1 h9)
    (cut3_7_z_5s r 1 h10)
    (cut6_1_z_7s r 3 h11)
    (cut6_3_z_us r 3 1 h23)
    (cut6_5_z_us r 3 6 h21)
    (cut6_7_z_us r 3 5 h16)
    (cut5_1_6_7s r h5)
    (cut5_3_6_us r 1 h8)
    (cut5_6_z_us r 6 3 h18)
    (cut5_7_6_us r 5 h7)
    (cut7_1_z_us r 5 7 h24)
    (cut7_3_z_us r 5 1 h22)
    (cut7_6_z_us r 5 3 h17)
    (cut7_5_z_us r 5 6 h20)

theorem seed25545 (r : Model) : Yes (asgn r) (seeds 25545) :=
  moveClause r 25545 (sparseMask 0x1fd04af0609069b0745076f097109c709f90af9310b31fb31ff32133217323b32453247334d36453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6699 r) rfl
  let h14 := neg h (eq6697 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTest r.q 1 3 6 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h14)
    (cut1_6_10_us r 3 h12)
    (cut1_5_10_6s r h6)
    (cut1_10_z_5s r 10 h15)
    (cut3_1_z_10s r 1 h13)
    (cut3_6_z_us r 1 3 h18)
    (cut3_5_z_6s r 1 h9)
    (cut3_10_z_5s r 1 h10)
    (cut6_1_z_10s r 3 h11)
    (cut6_3_z_us r 3 1 h20)
    (cut6_5_z_us r 3 6 h19)
    (cut6_10_z_us r 3 5 h16)
    (cut5_1_6_10s r h5)
    (cut5_3_6_us r 1 h8)
    (cut5_6_z_us r 6 3 h17)
    (cut5_10_6_us r 5 h7)
    (cut10_1_z_up r 5 10)
    (cut10_3_z_up r 5 1)
    (cut10_6_z_up r 5 3)
    (cut10_5_z_up r 5 6)

theorem seed25546 (r : Model) : Yes (asgn r) (seeds 25546) :=
  moveClause r 25546 (sparseMask 0x245029902af02ff03bd043f04af04c507190745078107b5083d09f90a5f0af9312d312f31533157316b316f324932513253) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq385 r) rfl
  let h5 := neg h (eq6741 r) rfl
  let h6 := neg h (eq6740 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6615 r) rfl
  let h11 := neg h (eq6613 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6594 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq910 r) rfl
  let h18 := neg h (eq612 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 6 7 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h20)
    (cut1_6_z_us r 2 3 h17)
    (cut1_7_z_6s r 2 h13)
    (cut1_2_z_7s r 2 h6)
    (cut3_1_z_us r 1 2 h24)
    (cut3_6_z_us r 1 3 h16)
    (cut3_7_z_6s r 1 h7)
    (cut3_2_z_7s r 1 h10)
    (cut6_1_z_us r 3 2 h23)
    (cut6_3_z_us r 3 1 h19)
    (cut6_7_z_us r 3 6 h14)
    (cut6_2_z_7s r 3 h8)
    (cut7_1_z_us r 6 2 h22)
    (cut7_3_z_us r 6 1 h18)
    (cut7_6_z_us r 6 3 h15)
    (cut7_2_z_us r 6 7 h21)
    (cut2_1_7_us r 2 h5)
    (cut2_3_7_us r 1 h11)
    (cut2_6_7_us r 3 h9)
    (cut2_7_z_6s r 7 h12)

theorem seed25547 (r : Model) : Yes (asgn r) (seeds 25547) :=
  moveClause r 25547 (sparseMask 0x1df029902af04af04c5060f06af0745078107b5083d09f90af930cf30d330e33161316532493259325b33413351335334eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7073 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6745 r) rfl
  let h10 := neg h (eq6744 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq6549 r) rfl
  let h16 := neg h (eq6547 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 3 6 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h16)
    (cut1_6_5_us r 3 h14)
    (cut1_7_5_6s r h5)
    (cut1_5_z_7s r 5 h13)
    (cut3_1_z_5s r 1 h15)
    (cut3_6_z_us r 1 3 h19)
    (cut3_7_z_6s r 1 h11)
    (cut3_5_z_7s r 1 h10)
    (cut6_1_z_us r 3 5 h24)
    (cut6_3_z_us r 3 1 h22)
    (cut6_7_z_us r 3 6 h17)
    (cut6_5_z_7s r 3 h6)
    (cut7_1_z_us r 6 5 h23)
    (cut7_3_z_us r 6 1 h21)
    (cut7_6_z_us r 6 3 h18)
    (cut7_5_z_us r 6 7 h20)
    (cut5_1_7_us r 5 h12)
    (cut5_3_7_us r 1 h9)
    (cut5_6_7_us r 3 h7)
    (cut5_7_z_6s r 7 h8)

theorem seed25548 (r : Model) : Yes (asgn r) (seeds 25548) :=
  moveClause r 25548 (sparseMask 0x1f102c304af04c504d907450781079107b5083d084b086d08ef09f90af93175318f319331a731ab31b33249326133df361d) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7226 r) rfl
  let h6 := neg h (eq6939 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6736 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq6630 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq932 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 3 6 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_8_us r 1 h13)
    (cut1_6_8_us r 3 h11)
    (cut1_7_8_6s r h5)
    (cut1_8_z_7s r 8 h14)
    (cut3_1_z_8s r 1 h12)
    (cut3_6_z_us r 1 3 h20)
    (cut3_7_z_6s r 1 h8)
    (cut3_8_z_7s r 1 h7)
    (cut6_1_z_8s r 3 h10)
    (cut6_3_z_us r 3 1 h23)
    (cut6_7_z_us r 3 6 h17)
    (cut6_8_z_7s r 3 h6)
    (cut7_1_z_8s r 6 h9)
    (cut7_3_z_us r 6 1 h22)
    (cut7_6_z_us r 6 3 h19)
    (cut7_8_z_us r 6 7 h15)
    (cut8_1_z_us r 7 8 h24)
    (cut8_3_z_us r 7 1 h21)
    (cut8_6_z_us r 7 3 h18)
    (cut8_7_z_us r 7 6 h16)

theorem seed25549 (r : Model) : Yes (asgn r) (seeds 25549) :=
  moveClause r 25549 (sparseMask 0x1fd04af04c50745078107b5083d097909cd09f90af9318931fb31ff32133217321f3249326533e73649) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7248 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6736 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTest r.q 1 3 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h13)
    (cut1_6_10_us r 3 h11)
    (cut1_7_10_6s r h5)
    (cut1_10_z_7s r 10 h14)
    (cut3_1_z_10s r 1 h12)
    (cut3_6_z_us r 1 3 h18)
    (cut3_7_z_6s r 1 h8)
    (cut3_10_z_7s r 1 h7)
    (cut6_1_z_10s r 3 h10)
    (cut6_3_z_us r 3 1 h20)
    (cut6_7_z_us r 3 6 h16)
    (cut6_10_z_7s r 3 h6)
    (cut7_1_z_10s r 6 h9)
    (cut7_3_z_us r 6 1 h19)
    (cut7_6_z_us r 6 3 h17)
    (cut7_10_z_us r 6 7 h15)
    (cut10_1_z_up r 7 10)
    (cut10_3_z_up r 7 1)
    (cut10_6_z_up r 7 3)
    (cut10_7_z_up r 7 6)

theorem seed25550 (r : Model) : Yes (asgn r) (seeds 25550) :=
  moveClause r 25550 (sparseMask 0x1fd02c004af04d907450791086908e3097d09d009f90af931c331fb31ff32133217324b327d33f5364b) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7249 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6737 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6709 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6669 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h12)
    (cut1_6_10_us r 3 h10)
    (cut1_8_10_6s r h5)
    (cut1_10_z_8s r 10 h13)
    (cut3_1_z_10s r 1 h11)
    (cut3_6_z_us r 1 3 h16)
    (cut3_8_z_6s r 1 h8)
    (cut3_10_z_8s r 1 h7)
    (cut6_1_z_10s r 3 h9)
    (cut6_3_z_us r 3 1 h18)
    (cut6_8_z_us r 3 6 h14)
    (cut6_10_z_8s r 3 h6)
    (cut8_1_z_10p r 6 h19)
    (cut8_3_z_us r 6 1 h17)
    (cut8_6_z_us r 6 3 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_3_z_up r 8 1)
    (cut10_6_z_up r 8 3)
    (cut10_8_z_up r 8 6)

theorem seed25551 (r : Model) : Yes (asgn r) (seeds 25551) :=
  moveClause r 25551 (sparseMask 0x245029902d4043f04af04ea052105ec07190745079e0901096109f90af90b25314131cf31d3324d3283328532c132e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 3 6 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h18)
    (cut1_6_z_us r 4 3 h16)
    (cut1_9_z_6s r 4 h13)
    (cut1_4_z_9s r 4 h12)
    (cut3_1_z_us r 1 4 h20)
    (cut3_6_z_us r 1 3 h15)
    (cut3_9_z_6s r 1 h10)
    (cut3_4_z_9s r 1 h9)
    (cut6_1_z_us r 3 4 h19)
    (cut6_3_z_us r 3 1 h17)
    (cut6_9_z_us r 3 6 h14)
    (cut6_4_z_9s r 3 h5)
    (cut9_1_z_up r 6 4 h21)
    (cut9_3_z_up r 6 1 h22)
    (cut9_6_z_up r 6 3 h24)
    (cut9_4_z_up r 6 9 h23)
    (cut4_1_9_us r 4 h11)
    (cut4_3_9_us r 1 h8)
    (cut4_6_9_us r 3 h6)
    (cut4_9_z_6s r 9 h7)

theorem seed25552 (r : Model) : Yes (asgn r) (seeds 25552) :=
  moveClause r 25552 (sparseMask 0x1df029902d404af04ea061b06d00745079e0901096109f90af930cf30d330e331d731db324d3287328933493377337934ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7075 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq6549 r) rfl
  let h16 := neg h (eq6547 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 3 6 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h16)
    (cut1_6_5_us r 3 h14)
    (cut1_9_5_6s r h5)
    (cut1_5_z_9s r 5 h13)
    (cut3_1_z_5s r 1 h15)
    (cut3_6_z_us r 1 3 h18)
    (cut3_9_z_6s r 1 h11)
    (cut3_5_z_9s r 1 h10)
    (cut6_1_z_us r 3 5 h20)
    (cut6_3_z_us r 3 1 h19)
    (cut6_9_z_us r 3 6 h17)
    (cut6_5_z_9s r 3 h6)
    (cut9_1_z_up r 6 5 h21)
    (cut9_3_z_up r 6 1 h22)
    (cut9_6_z_up r 6 3 h24)
    (cut9_5_z_up r 6 9 h23)
    (cut5_1_9_us r 5 h12)
    (cut5_3_9_us r 1 h9)
    (cut5_6_9_us r 3 h7)
    (cut5_9_z_6s r 9 h8)

theorem seed25553 (r : Model) : Yes (asgn r) (seeds 25553) :=
  moveClause r 25553 (sparseMask 0x24502990311043f04af07190745097509c709f90a5f0af9314b314d31fd320132153219324f32973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6739 r) rfl
  let h8 := neg h (eq6712 r) rfl
  let h9 := neg h (eq6710 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6610 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 6 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h18)
    (cut1_6_z_us r 2 3 h16)
    (cut1_10_z_6s r 2 h13)
    (cut1_2_z_10s r 2 h6)
    (cut3_1_z_us r 1 2 h20)
    (cut3_6_z_us r 1 3 h15)
    (cut3_10_z_6s r 1 h7)
    (cut3_2_z_10s r 1 h10)
    (cut6_1_z_us r 3 2 h19)
    (cut6_3_z_us r 3 1 h17)
    (cut6_10_z_us r 3 6 h14)
    (cut6_2_z_10s r 3 h8)
    (cut10_1_z_up r 6 2)
    (cut10_3_z_up r 6 1)
    (cut10_6_z_up r 6 3)
    (cut10_2_z_up r 6 10)
    (cut2_1_10_us r 2 h5)
    (cut2_3_10_us r 1 h11)
    (cut2_6_10_us r 3 h9)
    (cut2_10_z_6s r 10 h12)

theorem seed25554 (r : Model) : Yes (asgn r) (seeds 25554) :=
  moveClause r 25554 (sparseMask 0x2450299043f04af052707190745097509c709f90af90b25314b32033207324f329b329d32c332f732f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6824 r) rfl
  let h6 := neg h (eq6823 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq910 r) rfl
  let h17 := neg h (eq601 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq334 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 6 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h18)
    (cut1_6_z_us r 4 3 h16)
    (cut1_10_z_6s r 4 h13)
    (cut1_4_z_10s r 4 h12)
    (cut3_1_z_us r 1 4 h20)
    (cut3_6_z_us r 1 3 h15)
    (cut3_10_z_6s r 1 h10)
    (cut3_4_z_10s r 1 h9)
    (cut6_1_z_us r 3 4 h19)
    (cut6_3_z_us r 3 1 h17)
    (cut6_10_z_us r 3 6 h14)
    (cut6_4_z_10s r 3 h5)
    (cut10_1_z_up r 6 4)
    (cut10_3_z_up r 6 1)
    (cut10_6_z_up r 6 3)
    (cut10_4_z_up r 6 10)
    (cut4_1_10_us r 4 h11)
    (cut4_3_10_us r 1 h8)
    (cut4_6_10_us r 3 h6)
    (cut4_10_z_6s r 10 h7)

theorem seed25555 (r : Model) : Yes (asgn r) (seeds 25555) :=
  moveClause r 25555 (sparseMask 0x1df029904af06210745097509c709f90af930cf30d330e3320b320f324f329f32a1334d338b338d34f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7076 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq6549 r) rfl
  let h16 := neg h (eq6547 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 3 6 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h16)
    (cut1_6_5_us r 3 h14)
    (cut1_10_5_6s r h5)
    (cut1_5_z_10s r 5 h13)
    (cut3_1_z_5s r 1 h15)
    (cut3_6_z_us r 1 3 h18)
    (cut3_10_z_6s r 1 h11)
    (cut3_5_z_10s r 1 h10)
    (cut6_1_z_us r 3 5 h20)
    (cut6_3_z_us r 3 1 h19)
    (cut6_10_z_us r 3 6 h17)
    (cut6_5_z_10s r 3 h6)
    (cut10_1_z_up r 6 5)
    (cut10_3_z_up r 6 1)
    (cut10_6_z_up r 6 3)
    (cut10_5_z_up r 6 10)
    (cut5_1_10_us r 5 h12)
    (cut5_3_10_us r 1 h9)
    (cut5_6_10_us r 3 h7)
    (cut5_10_z_6s r 10 h8)

theorem seed25556 (r : Model) : Yes (asgn r) (seeds 25556) :=
  moveClause r 25556 (sparseMask 0x1eb04af074507c7097509c709cd09f90af9315131553169316d321b321f324f32a732a934073409360b) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7217 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6614 r) rfl
  let h16 := neg h (eq6612 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTest r.q 1 3 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_7_us r 1 h16)
    (cut1_6_7_us r 3 h14)
    (cut1_10_7_6s r h5)
    (cut1_7_z_10s r 7 h12)
    (cut3_1_z_7s r 1 h15)
    (cut3_6_z_us r 1 3 h19)
    (cut3_10_z_6s r 1 h10)
    (cut3_7_z_10s r 1 h9)
    (cut6_1_z_7s r 3 h13)
    (cut6_3_z_us r 3 1 h20)
    (cut6_10_z_us r 3 6 h18)
    (cut6_7_z_10s r 3 h7)
    (cut10_1_z_up r 6 7)
    (cut10_3_z_up r 6 1)
    (cut10_6_z_up r 6 3)
    (cut10_7_z_up r 6 10)
    (cut7_1_10_us r 7 h11)
    (cut7_3_10_us r 1 h8)
    (cut7_6_10_us r 3 h6)
    (cut7_10_z_us r 10 6 h17)

theorem seed25557 (r : Model) : Yes (asgn r) (seeds 25557) :=
  moveClause r 25557 (sparseMask 0x1fd02ff03bd04c507f30807099109a909cd09f90ab30b0331533157318b31fb31ff321b321f373f3741) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7372 r) rfl
  let h6 := neg h (eq7371 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6713 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq6641 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 1 3 7 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h10)
    (cut1_7_10_us r 3 h8)
    (cut1_2_10_7s r h6)
    (cut1_10_z_us r 10 2 h16)
    (cut3_1_z_10s r 1 h9)
    (cut3_7_z_us r 1 3 h17)
    (cut3_2_z_7s r 1 h12)
    (cut3_10_z_us r 1 2 h15)
    (cut7_1_z_10s r 3 h7)
    (cut7_3_z_us r 3 1 h19)
    (cut7_2_z_us r 3 7 h20)
    (cut7_10_z_us r 3 2 h14)
    (cut2_1_7_10s r h5)
    (cut2_3_7_us r 1 h13)
    (cut2_7_z_us r 7 3 h18)
    (cut2_10_7_us r 2 h11)
    (cut10_1_z_up r 2 10)
    (cut10_3_z_up r 2 1)
    (cut10_7_z_up r 2 3)
    (cut10_2_z_up r 2 7)

theorem seed25558 (r : Model) : Yes (asgn r) (seeds 25558) :=
  moveClause r 25558 (sparseMask 0x223024502af0331035303bd043f045b04c5051505c707df07f30807081b09f90a5f0b030b333159315b315d315f32553257) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6743 r) rfl
  let h6 := neg h (eq6742 r) rfl
  let h7 := neg h (eq6619 r) rfl
  let h8 := neg h (eq6618 r) rfl
  let h9 := neg h (eq6617 r) rfl
  let h10 := neg h (eq6616 r) rfl
  let h11 := neg h (eq1039 r) rfl
  let h12 := neg h (eq1029 r) rfl
  let h13 := neg h (eq1019 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := neg h (eq612 r) rfl
  let h17 := neg h (eq559 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq427 r) rfl
  let h21 := neg h (eq410 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq292 r) rfl
  let h24 := neg h (eq275 r) rfl
  fiveTest r.q 1 3 7 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h18)
    (cut1_7_z_us r 2 3 h14)
    (cut1_4_z_7s r 2 h10)
    (cut1_2_z_us r 2 4 h21)
    (cut3_1_z_us r 1 2 h23)
    (cut3_7_z_us r 1 3 h12)
    (cut3_4_z_7s r 1 h6)
    (cut3_2_z_us r 1 4 h20)
    (cut7_1_z_us r 3 2 h22)
    (cut7_3_z_us r 3 1 h16)
    (cut7_4_z_us r 3 7 h15)
    (cut7_2_z_us r 3 4 h19)
    (cut4_1_7_us r 2 h8)
    (cut4_3_7_us r 1 h5)
    (cut4_7_z_us r 7 3 h11)
    (cut4_2_7_us r 4 h7)
    (cut2_1_z_us r 4 2 h24)
    (cut2_3_z_us r 4 1 h17)
    (cut2_7_z_us r 4 3 h13)
    (cut2_4_z_7s r 4 h9)

theorem seed25559 (r : Model) : Yes (asgn r) (seeds 25559) :=
  moveClause r 25559 (sparseMask 0x1e5029902af04af04c5051505c70719074507810807081b083d09f90b030b5931113115312d3255325732c932cb35ff3601) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7212 r) rfl
  let h6 := neg h (eq7211 r) rfl
  let h7 := neg h (eq6801 r) rfl
  let h8 := neg h (eq6800 r) rfl
  let h9 := neg h (eq6743 r) rfl
  let h10 := neg h (eq6742 r) rfl
  let h11 := neg h (eq6594 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 3 7 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_6_us r 1 h13)
    (cut1_7_6_us r 3 h11)
    (cut1_4_6_7s r h6)
    (cut1_6_z_us r 6 4 h19)
    (cut3_1_z_6s r 1 h12)
    (cut3_7_z_us r 1 3 h16)
    (cut3_4_z_7s r 1 h10)
    (cut3_6_z_us r 1 4 h18)
    (cut7_1_z_us r 3 6 h23)
    (cut7_3_z_us r 3 1 h21)
    (cut7_4_z_us r 3 7 h20)
    (cut7_6_z_us r 3 4 h17)
    (cut4_1_7_6s r h5)
    (cut4_3_7_us r 1 h9)
    (cut4_7_z_us r 7 3 h15)
    (cut4_6_7_us r 4 h8)
    (cut6_1_z_us r 4 6 h24)
    (cut6_3_z_us r 4 1 h22)
    (cut6_7_z_us r 4 3 h14)
    (cut6_4_z_7s r 4 h7)

theorem seed25560 (r : Model) : Yes (asgn r) (seeds 25560) :=
  moveClause r 25560 (sparseMask 0x1f702d404c504ea051505c705ec0807081b08560921093d096909f90b030b7131c731cb31e731eb3255325732cf372f3731) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7364 r) rfl
  let h6 := neg h (eq7363 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 3 7 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h13)
    (cut1_7_9_us r 3 h11)
    (cut1_4_9_7s r h6)
    (cut1_9_z_us r 9 4 h16)
    (cut3_1_z_9s r 1 h12)
    (cut3_7_z_us r 1 3 h18)
    (cut3_4_z_7s r 1 h9)
    (cut3_9_z_us r 1 4 h15)
    (cut7_1_z_9s r 3 h10)
    (cut7_3_z_us r 3 1 h20)
    (cut7_4_z_us r 3 7 h19)
    (cut7_9_z_us r 3 4 h14)
    (cut4_1_7_9s r h5)
    (cut4_3_7_us r 1 h8)
    (cut4_7_z_us r 7 3 h17)
    (cut4_9_7_us r 4 h7)
    (cut9_1_z_up r 4 9 h21)
    (cut9_3_z_up r 4 1 h22)
    (cut9_7_z_up r 4 3 h24)
    (cut9_4_z_up r 4 7 h23)

theorem seed25561 (r : Model) : Yes (asgn r) (seeds 25561) :=
  moveClause r 25561 (sparseMask 0x24502af02f303bd043f04c5060f06af07df0807082d09f90a5f0b0330d130d530ef3161316331653167322b322d3259325b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq6745 r) rfl
  let h6 := neg h (eq6744 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6623 r) rfl
  let h10 := neg h (eq6622 r) rfl
  let h11 := neg h (eq6621 r) rfl
  let h12 := neg h (eq6620 r) rfl
  let h13 := neg h (eq6563 r) rfl
  let h14 := neg h (eq6550 r) rfl
  let h15 := neg h (eq6548 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 7 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h21)
    (cut1_7_z_us r 2 3 h18)
    (cut1_5_z_7s r 2 h12)
    (cut1_2_z_5s r 2 h8)
    (cut3_1_z_us r 1 2 h24)
    (cut3_7_z_us r 1 3 h17)
    (cut3_5_z_7s r 1 h6)
    (cut3_2_z_5s r 1 h14)
    (cut7_1_z_us r 3 2 h23)
    (cut7_3_z_us r 3 1 h20)
    (cut7_5_z_us r 3 7 h19)
    (cut7_2_z_us r 3 5 h22)
    (cut5_1_7_us r 2 h10)
    (cut5_3_7_us r 1 h5)
    (cut5_7_z_us r 7 3 h16)
    (cut5_2_7_us r 5 h9)
    (cut2_1_5_us r 2 h7)
    (cut2_3_5_us r 1 h15)
    (cut2_7_5_us r 3 h13)
    (cut2_5_z_7s r 5 h11)

theorem seed25562 (r : Model) : Yes (asgn r) (seeds 25562) :=
  moveClause r 25562 (sparseMask 0x1e5029902af04af04c5060f06af06e707810807082d083d09f90b0330e331113115312d32333259325b3351335336033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7214 r) rfl
  let h6 := neg h (eq7213 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6745 r) rfl
  let h10 := neg h (eq6744 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6594 r) rfl
  let h13 := neg h (eq6582 r) rfl
  let h14 := neg h (eq6580 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 3 7 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_6_us r 1 h14)
    (cut1_7_6_us r 3 h12)
    (cut1_5_6_7s r h6)
    (cut1_6_z_5s r 6 h15)
    (cut3_1_z_6s r 1 h13)
    (cut3_7_z_us r 1 3 h18)
    (cut3_5_z_7s r 1 h10)
    (cut3_6_z_5s r 1 h11)
    (cut7_1_z_us r 3 6 h23)
    (cut7_3_z_us r 3 1 h21)
    (cut7_5_z_us r 3 7 h20)
    (cut7_6_z_us r 3 5 h19)
    (cut5_1_7_6s r h5)
    (cut5_3_7_us r 1 h9)
    (cut5_7_z_us r 7 3 h17)
    (cut5_6_7_us r 5 h8)
    (cut6_1_z_us r 5 6 h24)
    (cut6_3_z_us r 5 1 h22)
    (cut6_7_z_us r 5 3 h16)
    (cut6_5_z_7s r 5 h7)

theorem seed25563 (r : Model) : Yes (asgn r) (seeds 25563) :=
  moveClause r 25563 (sparseMask 0x1fd04c5060f06af0807082d097109cd09f90b03310b31fb31ff321b321f323b3259325b335f374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6699 r) rfl
  let h14 := neg h (eq6697 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 1 3 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h14)
    (cut1_7_10_us r 3 h12)
    (cut1_5_10_7s r h6)
    (cut1_10_z_5s r 10 h15)
    (cut3_1_z_10s r 1 h13)
    (cut3_7_z_us r 1 3 h18)
    (cut3_5_z_7s r 1 h9)
    (cut3_10_z_5s r 1 h10)
    (cut7_1_z_10s r 3 h11)
    (cut7_3_z_us r 3 1 h20)
    (cut7_5_z_us r 3 7 h19)
    (cut7_10_z_us r 3 5 h16)
    (cut5_1_7_10s r h5)
    (cut5_3_7_us r 1 h8)
    (cut5_7_z_us r 7 3 h17)
    (cut5_10_7_us r 5 h7)
    (cut10_1_z_up r 5 10)
    (cut10_3_z_up r 5 1)
    (cut10_7_z_up r 5 3)
    (cut10_5_z_up r 5 7)

theorem seed25564 (r : Model) : Yes (asgn r) (seeds 25564) :=
  moveClause r 25564 (sparseMask 0x24502af043f04c5050f05c706ed078107df0807083d09f90b030b253119311d3169316d32413243325d325f32bd32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq649 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6586 r) rfl
  let h15 := neg h (eq6584 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq545 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 7 6 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h22)
    (cut1_7_z_us r 4 3 h18)
    (cut1_6_z_7s r 4 h13)
    (cut1_4_z_6s r 4 h15)
    (cut3_1_z_us r 1 4 h24)
    (cut3_7_z_us r 1 3 h17)
    (cut3_6_z_7s r 1 h9)
    (cut3_4_z_6s r 1 h11)
    (cut7_1_z_us r 3 4 h23)
    (cut7_3_z_us r 3 1 h21)
    (cut7_6_z_us r 3 7 h19)
    (cut7_4_z_us r 3 6 h20)
    (cut6_1_7_us r 4 h12)
    (cut6_3_7_us r 1 h8)
    (cut6_7_z_us r 7 3 h16)
    (cut6_4_7_us r 6 h5)
    (cut4_1_6_us r 4 h14)
    (cut4_3_6_us r 1 h10)
    (cut4_7_6_us r 3 h7)
    (cut4_6_z_7s r 6 h6)

theorem seed25565 (r : Model) : Yes (asgn r) (seeds 25565) :=
  moveClause r 25565 (sparseMask 0x1df02af04c5060906af06ed07810807083d09f90b0330cf30d330ed31213125316d32453247325d325f33413351335334ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7083 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6590 r) rfl
  let h15 := neg h (eq6588 r) rfl
  let h16 := neg h (eq6562 r) rfl
  let h17 := neg h (eq6549 r) rfl
  let h18 := neg h (eq6547 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq1029 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 3 7 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h18)
    (cut1_7_5_us r 3 h16)
    (cut1_6_5_7s r h5)
    (cut1_5_z_6s r 5 h15)
    (cut3_1_z_5s r 1 h17)
    (cut3_7_z_us r 1 3 h20)
    (cut3_6_z_7s r 1 h10)
    (cut3_5_z_6s r 1 h12)
    (cut7_1_z_us r 3 5 h24)
    (cut7_3_z_us r 3 1 h23)
    (cut7_6_z_us r 3 7 h21)
    (cut7_5_z_us r 3 6 h22)
    (cut6_1_7_us r 5 h13)
    (cut6_3_7_us r 1 h9)
    (cut6_7_z_us r 7 3 h19)
    (cut6_5_7_us r 6 h6)
    (cut5_1_6_us r 5 h14)
    (cut5_3_6_us r 1 h11)
    (cut5_7_6_us r 3 h8)
    (cut5_6_z_7s r 6 h7)

theorem seed25566 (r : Model) : Yes (asgn r) (seeds 25566) :=
  moveClause r 25566 (sparseMask 0x1f102c304c504d906ed078107910807083d084b086908ef09f90b033137318f319331af31b3324b325d325f33df371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq6645 r) rfl
  let h14 := neg h (eq6643 r) rfl
  let h15 := neg h (eq6599 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 3 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_8_us r 1 h14)
    (cut1_7_8_us r 3 h12)
    (cut1_6_8_7s r h6)
    (cut1_8_z_6s r 8 h15)
    (cut3_1_z_8s r 1 h13)
    (cut3_7_z_us r 1 3 h19)
    (cut3_6_z_7s r 1 h9)
    (cut3_8_z_6s r 1 h10)
    (cut7_1_z_8s r 3 h11)
    (cut7_3_z_us r 3 1 h23)
    (cut7_6_z_us r 3 7 h21)
    (cut7_8_z_us r 3 6 h16)
    (cut6_1_7_8s r h5)
    (cut6_3_7_us r 1 h8)
    (cut6_7_z_us r 7 3 h18)
    (cut6_8_7_us r 6 h7)
    (cut8_1_z_us r 6 8 h24)
    (cut8_3_z_us r 6 1 h22)
    (cut8_7_z_us r 6 3 h17)
    (cut8_6_z_us r 6 7 h20)

theorem seed25567 (r : Model) : Yes (asgn r) (seeds 25567) :=
  moveClause r 25567 (sparseMask 0x1fd04c506ed07810807083d097509cd09f90b03314b31fb31ff321b321f324f325d325f33e7374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6699 r) rfl
  let h14 := neg h (eq6697 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 1 3 7 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h14)
    (cut1_7_10_us r 3 h12)
    (cut1_6_10_7s r h6)
    (cut1_10_z_6s r 10 h15)
    (cut3_1_z_10s r 1 h13)
    (cut3_7_z_us r 1 3 h18)
    (cut3_6_z_7s r 1 h9)
    (cut3_10_z_6s r 1 h10)
    (cut7_1_z_10s r 3 h11)
    (cut7_3_z_us r 3 1 h20)
    (cut7_6_z_us r 3 7 h19)
    (cut7_10_z_us r 3 6 h16)
    (cut6_1_7_10s r h5)
    (cut6_3_7_us r 1 h8)
    (cut6_7_z_us r 7 3 h17)
    (cut6_10_7_us r 6 h7)
    (cut10_1_z_up r 6 10)
    (cut10_3_z_up r 6 1)
    (cut10_7_z_up r 6 3)
    (cut10_6_z_up r 6 7)

theorem seed25568 (r : Model) : Yes (asgn r) (seeds 25568) :=
  moveClause r 25568 (sparseMask 0x24502af02c3043f04c504d9051b05db07df0807084b086d08ef09f90b030b2531753197319b3261326b326d32cd32db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq6810 r) rfl
  let h6 := neg h (eq6809 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6748 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq6630 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq1029 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := neg h (eq622 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq545 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 7 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h21)
    (cut1_7_z_us r 4 3 h17)
    (cut1_8_z_7s r 4 h13)
    (cut1_4_z_8s r 4 h12)
    (cut3_1_z_us r 1 4 h24)
    (cut3_7_z_us r 1 3 h16)
    (cut3_8_z_7s r 1 h10)
    (cut3_4_z_8s r 1 h9)
    (cut7_1_z_us r 3 4 h23)
    (cut7_3_z_us r 3 1 h20)
    (cut7_8_z_us r 3 7 h14)
    (cut7_4_z_8s r 3 h5)
    (cut8_1_z_us r 7 4 h22)
    (cut8_3_z_us r 7 1 h19)
    (cut8_7_z_us r 7 3 h15)
    (cut8_4_z_us r 7 8 h18)
    (cut4_1_8_us r 4 h11)
    (cut4_3_8_us r 1 h8)
    (cut4_7_8_us r 3 h6)
    (cut4_8_z_7s r 8 h7)

theorem seed25569 (r : Model) : Yes (asgn r) (seeds 25569) :=
  moveClause r 25569 (sparseMask 0x24502af02d4030b03e2043f04c504ea07df080708560905096909f90a5f0b03317f318131c931cd31e931ed3263327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6674 r) rfl
  let h11 := neg h (eq6672 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 3 7 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h18)
    (cut1_7_z_us r 2 3 h16)
    (cut1_9_z_7s r 2 h13)
    (cut1_2_z_9s r 2 h6)
    (cut3_1_z_us r 1 2 h20)
    (cut3_7_z_us r 1 3 h15)
    (cut3_9_z_7s r 1 h7)
    (cut3_2_z_9s r 1 h10)
    (cut7_1_z_us r 3 2 h19)
    (cut7_3_z_us r 3 1 h17)
    (cut7_9_z_us r 3 7 h14)
    (cut7_2_z_9s r 3 h8)
    (cut9_1_z_up r 7 2 h21)
    (cut9_3_z_up r 7 1 h23)
    (cut9_7_z_up r 7 3 h24)
    (cut9_2_z_up r 7 9 h22)
    (cut2_1_9_us r 2 h5)
    (cut2_3_9_us r 1 h11)
    (cut2_7_9_us r 3 h9)
    (cut2_9_z_7s r 9 h12)

theorem seed25570 (r : Model) : Yes (asgn r) (seeds 25570) :=
  moveClause r 25570 (sparseMask 0x24502af02d4043f04c504ea052105ec07df080708560905096909f90b030b25317f31cf31d332633283328532cf32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 3 7 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h18)
    (cut1_7_z_us r 4 3 h16)
    (cut1_9_z_7s r 4 h13)
    (cut1_4_z_9s r 4 h12)
    (cut3_1_z_us r 1 4 h20)
    (cut3_7_z_us r 1 3 h15)
    (cut3_9_z_7s r 1 h10)
    (cut3_4_z_9s r 1 h9)
    (cut7_1_z_us r 3 4 h19)
    (cut7_3_z_us r 3 1 h17)
    (cut7_9_z_us r 3 7 h14)
    (cut7_4_z_9s r 3 h5)
    (cut9_1_z_up r 7 4 h21)
    (cut9_3_z_up r 7 1 h22)
    (cut9_7_z_up r 7 3 h24)
    (cut9_4_z_up r 7 9 h23)
    (cut4_1_9_us r 4 h11)
    (cut4_3_9_us r 1 h8)
    (cut4_7_9_us r 3 h6)
    (cut4_9_z_7s r 9 h7)

theorem seed25571 (r : Model) : Yes (asgn r) (seeds 25571) :=
  moveClause r 25571 (sparseMask 0x1f102c202d404c504d804ea0807084a0856087308ee08f609050969096e09f90b03318f319331af31b331ef326332933723) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7357 r) rfl
  let h6 := neg h (eq6773 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq354 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 3 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_8_us r 1 h12)
    (cut1_7_8_us r 3 h10)
    (cut1_9_8_7s r h5)
    (cut1_8_z_9s r 8 h8)
    (cut3_1_z_8s r 1 h11)
    (cut3_7_z_us r 1 3 h14)
    (cut3_9_z_7s r 1 h7)
    (cut3_8_z_9s r 1 h6)
    (cut7_1_z_8s r 3 h9)
    (cut7_3_z_us r 3 1 h15)
    (cut7_9_z_us r 3 7 h13)
    (cut7_8_z_9p r 3 h22)
    (cut9_1_z_up r 7 8 h17)
    (cut9_3_z_up r 7 1 h19)
    (cut9_7_z_up r 7 3 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut8_1_9_up r 8 h16)
    (cut8_3_9_up r 1 h18)
    (cut8_7_9_up r 3 h20)
    (cut8_9_z_up r 9 7 h24)

theorem seed25572 (r : Model) : Yes (asgn r) (seeds 25572) :=
  moveClause r 25572 (sparseMask 0x24502af0311043f04c507df0807097909cd09f90a5f0b033189318b31fd3201321d3221326532973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 7 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h18)
    (cut1_7_z_us r 2 3 h16)
    (cut1_10_z_7s r 2 h13)
    (cut1_2_z_10s r 2 h6)
    (cut3_1_z_us r 1 2 h20)
    (cut3_7_z_us r 1 3 h15)
    (cut3_10_z_7s r 1 h7)
    (cut3_2_z_10s r 1 h10)
    (cut7_1_z_us r 3 2 h19)
    (cut7_3_z_us r 3 1 h17)
    (cut7_10_z_us r 3 7 h14)
    (cut7_2_z_10s r 3 h8)
    (cut10_1_z_up r 7 2)
    (cut10_3_z_up r 7 1)
    (cut10_7_z_up r 7 3)
    (cut10_2_z_up r 7 10)
    (cut2_1_10_us r 2 h5)
    (cut2_3_10_us r 1 h11)
    (cut2_7_10_us r 3 h9)
    (cut2_10_z_7s r 10 h12)

theorem seed25573 (r : Model) : Yes (asgn r) (seeds 25573) :=
  moveClause r 25573 (sparseMask 0x24502af043f04c5052707df0807097909cd09f90b030b253189320332073265329b329d32d132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 3 7 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h18)
    (cut1_7_z_us r 4 3 h16)
    (cut1_10_z_7s r 4 h13)
    (cut1_4_z_10s r 4 h12)
    (cut3_1_z_us r 1 4 h20)
    (cut3_7_z_us r 1 3 h15)
    (cut3_10_z_7s r 1 h10)
    (cut3_4_z_10s r 1 h9)
    (cut7_1_z_us r 3 4 h19)
    (cut7_3_z_us r 3 1 h17)
    (cut7_10_z_us r 3 7 h14)
    (cut7_4_z_10s r 3 h5)
    (cut10_1_z_up r 7 4)
    (cut10_3_z_up r 7 1)
    (cut10_7_z_up r 7 3)
    (cut10_4_z_up r 7 10)
    (cut4_1_10_us r 4 h11)
    (cut4_3_10_us r 1 h8)
    (cut4_7_10_us r 3 h6)
    (cut4_10_z_7s r 10 h7)

theorem seed25574 (r : Model) : Yes (asgn r) (seeds 25574) :=
  moveClause r 25574 (sparseMask 0x1df02af04c506210807097909cd09f90b0330cf30d330ed320b320f3265329f32a1335f339133933505) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7086 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6780 r) rfl
  let h10 := neg h (eq6779 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq6549 r) rfl
  let h16 := neg h (eq6547 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 3 7 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h16)
    (cut1_7_5_us r 3 h14)
    (cut1_10_5_7s r h5)
    (cut1_5_z_10s r 5 h13)
    (cut3_1_z_5s r 1 h15)
    (cut3_7_z_us r 1 3 h18)
    (cut3_10_z_7s r 1 h11)
    (cut3_5_z_10s r 1 h10)
    (cut7_1_z_us r 3 5 h20)
    (cut7_3_z_us r 3 1 h19)
    (cut7_10_z_us r 3 7 h17)
    (cut7_5_z_10s r 3 h6)
    (cut10_1_z_up r 7 5)
    (cut10_3_z_up r 7 1)
    (cut10_7_z_up r 7 3)
    (cut10_5_z_up r 7 10)
    (cut5_1_10_us r 5 h12)
    (cut5_3_10_us r 1 h9)
    (cut5_7_10_us r 3 h7)
    (cut5_10_z_7s r 10 h8)

theorem seed25575 (r : Model) : Yes (asgn r) (seeds 25575) :=
  moveClause r 25575 (sparseMask 0x1e502af04c506ff0807097909cd09f90b0331113115312d32133217326532a332a533e734073409360b) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7217 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq6582 r) rfl
  let h16 := neg h (eq6580 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 3 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_6_us r 1 h16)
    (cut1_7_6_us r 3 h14)
    (cut1_10_6_7s r h5)
    (cut1_6_z_10s r 6 h13)
    (cut3_1_z_6s r 1 h15)
    (cut3_7_z_us r 1 3 h18)
    (cut3_10_z_7s r 1 h11)
    (cut3_6_z_10s r 1 h10)
    (cut7_1_z_us r 3 6 h20)
    (cut7_3_z_us r 3 1 h19)
    (cut7_10_z_us r 3 7 h17)
    (cut7_6_z_10s r 3 h6)
    (cut10_1_z_up r 7 6)
    (cut10_3_z_up r 7 1)
    (cut10_7_z_up r 7 3)
    (cut10_6_z_up r 7 10)
    (cut6_1_10_us r 6 h12)
    (cut6_3_10_us r 1 h9)
    (cut6_7_10_us r 3 h7)
    (cut6_10_z_7s r 10 h8)

theorem seed25576 (r : Model) : Yes (asgn r) (seeds 25576) :=
  moveClause r 25576 (sparseMask 0x1f102c004c504d608070848087908ec097909cd09d009f90b03318f319331af31b33223326532ab3725) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7358 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6661 r) rfl
  let h10 := neg h (eq6659 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_8_us r 1 h12)
    (cut1_7_8_us r 3 h10)
    (cut1_10_8_7s r h5)
    (cut1_8_z_10s r 8 h8)
    (cut3_1_z_8s r 1 h11)
    (cut3_7_z_us r 1 3 h14)
    (cut3_10_z_7s r 1 h7)
    (cut3_8_z_10s r 1 h6)
    (cut7_1_z_8s r 3 h9)
    (cut7_3_z_us r 3 1 h15)
    (cut7_10_z_us r 3 7 h13)
    (cut7_8_z_10p r 3 h19)
    (cut10_1_z_up r 7 8)
    (cut10_3_z_up r 7 1)
    (cut10_7_z_up r 7 3)
    (cut10_8_z_up r 7 10)
    (cut8_1_10_up r 8 h16)
    (cut8_3_10_up r 1 h17)
    (cut8_7_10_up r 3 h18)
    (cut8_10_z_up r 10 7 h20)

theorem seed25577 (r : Model) : Yes (asgn r) (seeds 25577) :=
  moveClause r 25577 (sparseMask 0x1df028102c3049704d9051b05db063d066d06c108b308c508d509f90b0b0b4d30cf30d330f7326b326d32d332d5350f3511) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7092 r) rfl
  let h6 := neg h (eq7091 r) rfl
  let h7 := neg h (eq6806 r) rfl
  let h8 := neg h (eq6805 r) rfl
  let h9 := neg h (eq6754 r) rfl
  let h10 := neg h (eq6753 r) rfl
  let h11 := neg h (eq6567 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq589 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 3 8 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_5_us r 1 h13)
    (cut1_8_5_us r 3 h11)
    (cut1_4_5_8s r h6)
    (cut1_5_z_us r 5 4 h19)
    (cut3_1_z_5s r 1 h12)
    (cut3_8_z_us r 1 3 h16)
    (cut3_4_z_8s r 1 h10)
    (cut3_5_z_us r 1 4 h18)
    (cut8_1_z_us r 3 5 h23)
    (cut8_3_z_us r 3 1 h21)
    (cut8_4_z_us r 3 8 h20)
    (cut8_5_z_us r 3 4 h17)
    (cut4_1_8_5s r h5)
    (cut4_3_8_us r 1 h9)
    (cut4_8_z_us r 8 3 h15)
    (cut4_5_8_us r 4 h8)
    (cut5_1_z_us r 4 5 h24)
    (cut5_3_z_us r 4 1 h22)
    (cut5_8_z_us r 4 3 h14)
    (cut5_4_z_8s r 4 h7)

theorem seed25578 (r : Model) : Yes (asgn r) (seeds 25578) :=
  moveClause r 25578 (sparseMask 0x1e5029902c304af04d9051b05db07190745079108b308c508e309f90b0b0b59311131153137326b326d32d732d936153617) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7223 r) rfl
  let h6 := neg h (eq7222 r) rfl
  let h7 := neg h (eq6808 r) rfl
  let h8 := neg h (eq6807 r) rfl
  let h9 := neg h (eq6754 r) rfl
  let h10 := neg h (eq6753 r) rfl
  let h11 := neg h (eq6599 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 3 8 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_6_us r 1 h13)
    (cut1_8_6_us r 3 h11)
    (cut1_4_6_8s r h6)
    (cut1_6_z_us r 6 4 h19)
    (cut3_1_z_6s r 1 h12)
    (cut3_8_z_us r 1 3 h16)
    (cut3_4_z_8s r 1 h10)
    (cut3_6_z_us r 1 4 h18)
    (cut8_1_z_us r 3 6 h23)
    (cut8_3_z_us r 3 1 h21)
    (cut8_4_z_us r 3 8 h20)
    (cut8_6_z_us r 3 4 h17)
    (cut4_1_8_6s r h5)
    (cut4_3_8_us r 1 h9)
    (cut4_8_z_us r 8 3 h15)
    (cut4_6_8_us r 4 h8)
    (cut6_1_z_us r 4 6 h24)
    (cut6_3_z_us r 4 1 h22)
    (cut6_8_z_us r 4 3 h14)
    (cut6_4_z_8s r 4 h7)

theorem seed25579 (r : Model) : Yes (asgn r) (seeds 25579) :=
  moveClause r 25579 (sparseMask 0x1eb02af02c304c504d9051b05db07df0807084b08b308c508ef09f90b0b0b63315131553175326b326d32db32dd37173719) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7352 r) rfl
  let h6 := neg h (eq7351 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6754 r) rfl
  let h10 := neg h (eq6753 r) rfl
  let h11 := neg h (eq6630 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 3 8 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_7_us r 1 h13)
    (cut1_8_7_us r 3 h11)
    (cut1_4_7_8s r h6)
    (cut1_7_z_us r 7 4 h19)
    (cut3_1_z_7s r 1 h12)
    (cut3_8_z_us r 1 3 h16)
    (cut3_4_z_8s r 1 h10)
    (cut3_7_z_us r 1 4 h18)
    (cut8_1_z_us r 3 7 h23)
    (cut8_3_z_us r 3 1 h21)
    (cut8_4_z_us r 3 8 h20)
    (cut8_7_z_us r 3 4 h17)
    (cut4_1_8_7s r h5)
    (cut4_3_8_us r 1 h9)
    (cut4_8_z_us r 8 3 h15)
    (cut4_7_8_us r 4 h8)
    (cut7_1_z_us r 4 7 h24)
    (cut7_3_z_us r 4 1 h22)
    (cut7_8_z_us r 4 3 h14)
    (cut7_4_z_8s r 4 h7)

theorem seed25580 (r : Model) : Yes (asgn r) (seeds 25580) :=
  moveClause r 25580 (sparseMask 0x1f702c202d404d904ea051b05db05ec08b308c508f60921093d096e09f90b0b0b7131c731cb31ef326b326d32df38073809) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7472 r) rfl
  let h6 := neg h (eq7471 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 3 8 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h12)
    (cut1_8_9_us r 3 h10)
    (cut1_4_9_8s r h6)
    (cut1_9_z_us r 9 4 h14)
    (cut3_1_z_9s r 1 h11)
    (cut3_8_z_us r 1 3 h16)
    (cut3_4_z_8s r 1 h9)
    (cut3_9_z_us r 1 4 h13)
    (cut8_1_z_9p r 3 h19)
    (cut8_3_z_us r 3 1 h18)
    (cut8_4_z_us r 3 8 h17)
    (cut8_9_z_up r 3 4 h24)
    (cut4_1_8_9s r h5)
    (cut4_3_8_us r 1 h8)
    (cut4_8_z_us r 8 3 h15)
    (cut4_9_8_us r 4 h7)
    (cut9_1_z_up r 4 9 h20)
    (cut9_3_z_up r 4 1 h21)
    (cut9_8_z_up r 4 3 h23)
    (cut9_4_z_up r 4 8 h22)

theorem seed25581 (r : Model) : Yes (asgn r) (seeds 25581) :=
  moveClause r 25581 (sparseMask 0x1fd02c004d9051b05db08b308c5099109a909d009f90b0b0b7531fb31ff3223326b326d32e1381f3821) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7484 r) rfl
  let h6 := neg h (eq7483 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 8 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h12)
    (cut1_8_10_us r 3 h10)
    (cut1_4_10_8s r h6)
    (cut1_10_z_us r 10 4 h14)
    (cut3_1_z_10s r 1 h11)
    (cut3_8_z_us r 1 3 h16)
    (cut3_4_z_8s r 1 h9)
    (cut3_10_z_us r 1 4 h13)
    (cut8_1_z_10p r 3 h19)
    (cut8_3_z_us r 3 1 h18)
    (cut8_4_z_us r 3 8 h17)
    (cut8_10_z_up r 3 4 h20)
    (cut4_1_8_10s r h5)
    (cut4_3_8_us r 1 h8)
    (cut4_8_z_us r 8 3 h15)
    (cut4_10_8_us r 4 h7)
    (cut10_1_z_up r 4 10)
    (cut10_3_z_up r 4 1)
    (cut10_8_z_up r 4 3)
    (cut10_4_z_up r 4 8)

theorem seed25582 (r : Model) : Yes (asgn r) (seeds 25582) :=
  moveClause r 25582 (sparseMask 0x1f702c202d404d904ea061506c106d008b308d508f608fd096e09f90b0b310131c731cb31ef3239326f3271336f380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7474 r) rfl
  let h6 := neg h (eq7473 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 3 8 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h13)
    (cut1_8_9_us r 3 h11)
    (cut1_5_9_8s r h6)
    (cut1_9_z_5s r 9 h14)
    (cut3_1_z_9s r 1 h12)
    (cut3_8_z_us r 1 3 h16)
    (cut3_5_z_8s r 1 h9)
    (cut3_9_z_5s r 1 h10)
    (cut8_1_z_9p r 3 h19)
    (cut8_3_z_us r 3 1 h18)
    (cut8_5_z_us r 3 8 h17)
    (cut8_9_z_up r 3 5 h24)
    (cut5_1_8_9s r h5)
    (cut5_3_8_us r 1 h8)
    (cut5_8_z_us r 8 3 h15)
    (cut5_9_8_us r 5 h7)
    (cut9_1_z_up r 5 9 h20)
    (cut9_3_z_up r 5 1 h21)
    (cut9_8_z_up r 5 3 h23)
    (cut9_5_z_up r 5 8 h22)

theorem seed25583 (r : Model) : Yes (asgn r) (seeds 25583) :=
  moveClause r 25583 (sparseMask 0x1fd02c004d9061506c108b308d5097109d009f90b0b310b31fb31ff3223323b326f3271337338233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h13)
    (cut1_8_10_us r 3 h11)
    (cut1_5_10_8s r h6)
    (cut1_10_z_5s r 10 h14)
    (cut3_1_z_10s r 1 h12)
    (cut3_8_z_us r 1 3 h16)
    (cut3_5_z_8s r 1 h9)
    (cut3_10_z_5s r 1 h10)
    (cut8_1_z_10p r 3 h19)
    (cut8_3_z_us r 3 1 h18)
    (cut8_5_z_us r 3 8 h17)
    (cut8_10_z_up r 3 5 h20)
    (cut5_1_8_10s r h5)
    (cut5_3_8_us r 1 h8)
    (cut5_8_z_us r 8 3 h15)
    (cut5_10_8_us r 5 h7)
    (cut10_1_z_up r 5 10)
    (cut10_3_z_up r 5 1)
    (cut10_8_z_up r 5 3)
    (cut10_5_z_up r 5 8)

theorem seed25584 (r : Model) : Yes (asgn r) (seeds 25584) :=
  moveClause r 25584 (sparseMask 0x1df02c304d9060906c106f3079108b308e309f90b0b30cf30d330f73121312531ab32453247327332753345336333653513) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7093 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6757 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6657 r) rfl
  let h14 := neg h (eq6590 r) rfl
  let h15 := neg h (eq6588 r) rfl
  let h16 := neg h (eq6567 r) rfl
  let h17 := neg h (eq6549 r) rfl
  let h18 := neg h (eq6547 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 3 8 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h18)
    (cut1_8_5_us r 3 h16)
    (cut1_6_5_8s r h5)
    (cut1_5_z_6s r 5 h15)
    (cut3_1_z_5s r 1 h17)
    (cut3_8_z_us r 1 3 h20)
    (cut3_6_z_8s r 1 h10)
    (cut3_5_z_6s r 1 h12)
    (cut8_1_z_us r 3 5 h24)
    (cut8_3_z_us r 3 1 h23)
    (cut8_6_z_us r 3 8 h21)
    (cut8_5_z_us r 3 6 h22)
    (cut6_1_8_us r 5 h13)
    (cut6_3_8_us r 1 h9)
    (cut6_8_z_us r 8 3 h19)
    (cut6_5_8_us r 6 h6)
    (cut5_1_6_us r 5 h14)
    (cut5_3_6_us r 1 h11)
    (cut5_8_6_us r 3 h8)
    (cut5_6_z_8s r 6 h7)

theorem seed25585 (r : Model) : Yes (asgn r) (seeds 25585) :=
  moveClause r 25585 (sparseMask 0x1eb02af02c304c504d906f3079107b5084b08b308e308ef09f90b0b312d31513155317532493273327533eb33ed371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6757 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq6614 r) rfl
  let h14 := neg h (eq6612 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1115 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 3 8 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_7_us r 1 h14)
    (cut1_8_7_us r 3 h12)
    (cut1_6_7_8s r h6)
    (cut1_7_z_6s r 7 h15)
    (cut3_1_z_7s r 1 h13)
    (cut3_8_z_us r 1 3 h18)
    (cut3_6_z_8s r 1 h10)
    (cut3_7_z_6s r 1 h11)
    (cut8_1_z_us r 3 7 h23)
    (cut8_3_z_us r 3 1 h21)
    (cut8_6_z_us r 3 8 h20)
    (cut8_7_z_us r 3 6 h19)
    (cut6_1_8_7s r h5)
    (cut6_3_8_us r 1 h9)
    (cut6_8_z_us r 8 3 h17)
    (cut6_7_8_us r 6 h8)
    (cut7_1_z_us r 6 7 h24)
    (cut7_3_z_us r 6 1 h22)
    (cut7_8_z_us r 6 3 h16)
    (cut7_6_z_8s r 6 h7)

theorem seed25586 (r : Model) : Yes (asgn r) (seeds 25586) :=
  moveClause r 25586 (sparseMask 0x1f702c202d404d904ea06f30791079e08b308e308f60901096e09f90b0b314131c731cb31ef324d3273327533f1380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7476 r) rfl
  let h6 := neg h (eq7475 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 3 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_9_us r 1 h13)
    (cut1_8_9_us r 3 h11)
    (cut1_6_9_8s r h6)
    (cut1_9_z_6s r 9 h14)
    (cut3_1_z_9s r 1 h12)
    (cut3_8_z_us r 1 3 h16)
    (cut3_6_z_8s r 1 h9)
    (cut3_9_z_6s r 1 h10)
    (cut8_1_z_9p r 3 h19)
    (cut8_3_z_us r 3 1 h18)
    (cut8_6_z_us r 3 8 h17)
    (cut8_9_z_up r 3 6 h24)
    (cut6_1_8_9s r h5)
    (cut6_3_8_us r 1 h8)
    (cut6_8_z_us r 8 3 h15)
    (cut6_9_8_us r 6 h7)
    (cut9_1_z_up r 6 9 h20)
    (cut9_3_z_up r 6 1 h21)
    (cut9_8_z_up r 6 3 h23)
    (cut9_6_z_up r 6 8 h22)

theorem seed25587 (r : Model) : Yes (asgn r) (seeds 25587) :=
  moveClause r 25587 (sparseMask 0x1df02c304d9060f06c107bb084b08b308ef09f90b0b30cf30d330f73161316531b33259325b3277327933573369336b3515) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7094 r) rfl
  let h6 := neg h (eq6881 r) rfl
  let h7 := neg h (eq6880 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6745 r) rfl
  let h12 := neg h (eq6744 r) rfl
  let h13 := neg h (eq6661 r) rfl
  let h14 := neg h (eq6622 r) rfl
  let h15 := neg h (eq6620 r) rfl
  let h16 := neg h (eq6567 r) rfl
  let h17 := neg h (eq6549 r) rfl
  let h18 := neg h (eq6547 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 3 8 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h18)
    (cut1_8_5_us r 3 h16)
    (cut1_7_5_8s r h5)
    (cut1_5_z_7s r 5 h15)
    (cut3_1_z_5s r 1 h17)
    (cut3_8_z_us r 1 3 h20)
    (cut3_7_z_8s r 1 h10)
    (cut3_5_z_7s r 1 h12)
    (cut8_1_z_us r 3 5 h24)
    (cut8_3_z_us r 3 1 h23)
    (cut8_7_z_us r 3 8 h21)
    (cut8_5_z_us r 3 7 h22)
    (cut7_1_8_us r 5 h13)
    (cut7_3_8_us r 1 h9)
    (cut7_8_z_us r 8 3 h19)
    (cut7_5_8_us r 7 h6)
    (cut5_1_7_us r 5 h14)
    (cut5_3_7_us r 1 h11)
    (cut5_8_7_us r 3 h8)
    (cut5_7_z_8s r 7 h7)

theorem seed25588 (r : Model) : Yes (asgn r) (seeds 25588) :=
  moveClause r 25588 (sparseMask 0x24502c302d4030b03d003e2043f04d904ea088f08b308f60909096e09f90a5f0b0b31bb31bd31c931cd31f1327b327f3281) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq391 r) rfl
  let h5 := neg h (eq6764 r) rfl
  let h6 := neg h (eq6763 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6674 r) rfl
  let h10 := neg h (eq6672 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq545 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq292 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 3 8 9 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h16)
    (cut1_8_z_us r 2 3 h14)
    (cut1_9_z_8s r 2 h12)
    (cut1_2_z_9s r 2 h6)
    (cut3_1_z_us r 1 2 h18)
    (cut3_8_z_us r 1 3 h13)
    (cut3_9_z_8s r 1 h7)
    (cut3_2_z_9s r 1 h9)
    (cut8_1_z_us r 3 2 h17)
    (cut8_3_z_us r 3 1 h15)
    (cut8_9_z_up r 3 8 h24)
    (cut8_2_z_9p r 3 h20)
    (cut9_1_z_up r 8 2 h19)
    (cut9_3_z_up r 8 1 h22)
    (cut9_8_z_up r 8 3 h23)
    (cut9_2_z_up r 8 9 h21)
    (cut2_1_9_us r 2 h5)
    (cut2_3_9_us r 1 h10)
    (cut2_8_9_us r 3 h8)
    (cut2_9_z_8s r 9 h11)

theorem seed25589 (r : Model) : Yes (asgn r) (seeds 25589) :=
  moveClause r 25589 (sparseMask 0x24502c302d4043f04d904ea052105da05ec088f08b308f60909096e09f90b0b0b2531bb31cf31d3327b3283328532df32ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq6819 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6766 r) rfl
  let h8 := neg h (eq6765 r) rfl
  let h9 := neg h (eq6761 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq545 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq292 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 3 8 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h16)
    (cut1_8_z_us r 4 3 h14)
    (cut1_9_z_8s r 4 h12)
    (cut1_4_z_9s r 4 h11)
    (cut3_1_z_us r 1 4 h18)
    (cut3_8_z_us r 1 3 h13)
    (cut3_9_z_8s r 1 h9)
    (cut3_4_z_9s r 1 h8)
    (cut8_1_z_us r 3 4 h17)
    (cut8_3_z_us r 3 1 h15)
    (cut8_9_z_up r 3 8 h24)
    (cut8_4_z_9p r 3 h21)
    (cut9_1_z_up r 8 4 h19)
    (cut9_3_z_up r 8 1 h20)
    (cut9_8_z_up r 8 3 h23)
    (cut9_4_z_up r 8 9 h22)
    (cut4_1_9_us r 4 h10)
    (cut4_3_9_us r 1 h7)
    (cut4_8_9_us r 3 h5)
    (cut4_9_z_8s r 9 h6)

theorem seed25590 (r : Model) : Yes (asgn r) (seeds 25590) :=
  moveClause r 25590 (sparseMask 0x1fd02c004d904ea08b308f60909096e098109f90b0b31f731fb31ff3223327b3295382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq6774 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq353 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 1 3 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_10_us r 1 h10)
    (cut1_8_10_us r 3 h8)
    (cut1_9_10_8s r h5)
    (cut1_10_z_9s r 10 h11)
    (cut3_1_z_10s r 1 h9)
    (cut3_8_z_us r 1 3 h12)
    (cut3_9_z_8s r 1 h7)
    (cut3_10_z_9s r 1 h6)
    (cut8_1_z_10p r 3 h14)
    (cut8_3_z_us r 3 1 h13)
    (cut8_9_z_up r 3 8 h17)
    (cut8_10_z_9p r 3)
    (cut9_1_z_10p r 8)
    (cut9_3_z_up r 8 1 h15)
    (cut9_8_z_up r 8 3 h16)
    (cut9_10_z_up r 8 9)
    (cut10_1_z_up r 9 10)
    (cut10_3_z_up r 9 1)
    (cut10_8_z_up r 9 3)
    (cut10_9_z_up r 9 8)

theorem seed25591 (r : Model) : Yes (asgn r) (seeds 25591) :=
  moveClause r 25591 (sparseMask 0x24502c3031103ce043f04d9088f08b3097d09d009f90a5f0b0b31c331c531fd32013225327d32973299) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq6776 r) rfl
  let h6 := neg h (eq6775 r) rfl
  let h7 := neg h (eq6762 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6700 r) rfl
  let h10 := neg h (eq6698 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq545 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq292 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 8 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h16)
    (cut1_8_z_us r 2 3 h14)
    (cut1_10_z_8s r 2 h12)
    (cut1_2_z_10s r 2 h6)
    (cut3_1_z_us r 1 2 h18)
    (cut3_8_z_us r 1 3 h13)
    (cut3_10_z_8s r 1 h7)
    (cut3_2_z_10s r 1 h9)
    (cut8_1_z_us r 3 2 h17)
    (cut8_3_z_us r 3 1 h15)
    (cut8_10_z_up r 3 8 h20)
    (cut8_2_z_10p r 3 h19)
    (cut10_1_z_up r 8 2)
    (cut10_3_z_up r 8 1)
    (cut10_8_z_up r 8 3)
    (cut10_2_z_up r 8 10)
    (cut2_1_10_us r 2 h5)
    (cut2_3_10_us r 1 h10)
    (cut2_8_10_us r 3 h8)
    (cut2_10_z_8s r 10 h11)

theorem seed25592 (r : Model) : Yes (asgn r) (seeds 25592) :=
  moveClause r 25592 (sparseMask 0x24502c3043f04d9052705d8088f08b3097d09d009f90b0b0b2531c332033207327d329b329d32e132ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq6827 r) rfl
  let h6 := neg h (eq6812 r) rfl
  let h7 := neg h (eq6778 r) rfl
  let h8 := neg h (eq6777 r) rfl
  let h9 := neg h (eq6762 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1115 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq545 r) rfl
  let h17 := neg h (eq355 r) rfl
  let h18 := neg h (eq292 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 8 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 4 1 h16)
    (cut1_8_z_us r 4 3 h14)
    (cut1_10_z_8s r 4 h12)
    (cut1_4_z_10s r 4 h11)
    (cut3_1_z_us r 1 4 h18)
    (cut3_8_z_us r 1 3 h13)
    (cut3_10_z_8s r 1 h9)
    (cut3_4_z_10s r 1 h8)
    (cut8_1_z_us r 3 4 h17)
    (cut8_3_z_us r 3 1 h15)
    (cut8_10_z_up r 3 8 h20)
    (cut8_4_z_10p r 3 h19)
    (cut10_1_z_up r 8 4)
    (cut10_3_z_up r 8 1)
    (cut10_8_z_up r 8 3)
    (cut10_4_z_up r 8 10)
    (cut4_1_10_us r 4 h10)
    (cut4_3_10_us r 1 h7)
    (cut4_8_10_us r 3 h5)
    (cut4_10_z_8s r 10 h6)

theorem seed25593 (r : Model) : Yes (asgn r) (seeds 25593) :=
  moveClause r 25593 (sparseMask 0x1df02c304d9062106be08b3097d09d009f90b0b30cf30d330f7320b320f327d329f32a1337333973519) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7096 r) rfl
  let h6 := neg h (eq6903 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6567 r) rfl
  let h14 := neg h (eq6549 r) rfl
  let h15 := neg h (eq6547 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 8 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_5_us r 1 h15)
    (cut1_8_5_us r 3 h13)
    (cut1_10_5_8s r h5)
    (cut1_5_z_10s r 5 h12)
    (cut3_1_z_5s r 1 h14)
    (cut3_8_z_us r 1 3 h16)
    (cut3_10_z_8s r 1 h10)
    (cut3_5_z_10s r 1 h9)
    (cut8_1_z_us r 3 5 h18)
    (cut8_3_z_us r 3 1 h17)
    (cut8_10_z_up r 3 8 h20)
    (cut8_5_z_10p r 3 h19)
    (cut10_1_z_up r 8 5)
    (cut10_3_z_up r 8 1)
    (cut10_8_z_up r 8 3)
    (cut10_5_z_up r 8 10)
    (cut5_1_10_us r 5 h11)
    (cut5_3_10_us r 1 h8)
    (cut5_8_10_us r 3 h6)
    (cut5_10_z_8s r 10 h7)

theorem seed25594 (r : Model) : Yes (asgn r) (seeds 25594) :=
  moveClause r 25594 (sparseMask 0x1eb02c304d907c7084808b308ec097d09cc09d009f90b0b315131553175321b321f327d32a732a93725) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7358 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6630 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 3 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_7_us r 1 h13)
    (cut1_8_7_us r 3 h11)
    (cut1_10_7_8s r h5)
    (cut1_7_z_10s r 7 h10)
    (cut3_1_z_7s r 1 h12)
    (cut3_8_z_us r 1 3 h14)
    (cut3_10_z_8s r 1 h8)
    (cut3_7_z_10s r 1 h7)
    (cut8_1_z_us r 3 7 h16)
    (cut8_3_z_us r 3 1 h15)
    (cut8_10_z_up r 3 8 h20)
    (cut8_7_z_10p r 3 h17)
    (cut10_1_z_up r 8 7)
    (cut10_3_z_up r 8 1)
    (cut10_8_z_up r 8 3)
    (cut10_7_z_up r 8 10)
    (cut7_1_10_us r 7 h9)
    (cut7_3_10_us r 1 h6)
    (cut7_8_10_up r 3 h18)
    (cut7_10_z_8p r 10 h19)

theorem seed25595 (r : Model) : Yes (asgn r) (seeds 25595) :=
  moveClause r 25595 (sparseMask 0x223024502d40331035303e2043f045b04ea052105ec0921092f093d094b09f90a5f0b110b3331cf31d131d331d532833285) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6766 r) rfl
  let h6 := neg h (eq6765 r) rfl
  let h7 := neg h (eq6678 r) rfl
  let h8 := neg h (eq6677 r) rfl
  let h9 := neg h (eq6676 r) rfl
  let h10 := neg h (eq6675 r) rfl
  let h11 := neg h (eq1191 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq559 r) rfl
  let h16 := neg h (eq545 r) rfl
  let h17 := neg h (eq427 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq292 r) rfl
  let h20 := neg h (eq275 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq759 r) rfl
  fiveTest r.q 1 3 9 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_3_z_us r 2 1 h16)
    (cut1_9_z_us r 2 3 h14)
    (cut1_4_z_9s r 2 h10)
    (cut1_2_z_us r 2 4 h18)
    (cut3_1_z_us r 1 2 h19)
    (cut3_9_z_us r 1 3 h12)
    (cut3_4_z_9s r 1 h6)
    (cut3_2_z_us r 1 4 h17)
    (cut9_1_z_up r 3 2 h21)
    (cut9_3_z_up r 3 1 h23)
    (cut9_4_z_up r 3 9 h24)
    (cut9_2_z_up r 3 4 h22)
    (cut4_1_9_us r 2 h8)
    (cut4_3_9_us r 1 h5)
    (cut4_9_z_us r 9 3 h11)
    (cut4_2_9_us r 4 h7)
    (cut2_1_z_us r 4 2 h20)
    (cut2_3_z_us r 4 1 h15)
    (cut2_9_z_us r 4 3 h13)
    (cut2_4_z_9s r 4 h9)

theorem seed25596 (r : Model) : Yes (asgn r) (seeds 25596) :=
  moveClause r 25596 (sparseMask 0x1df028102d4049704ea052105ec063d066d06d0093d094b095709f90b110b4d30cf30d331013283328532e332e535233525) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7102 r) rfl
  let h6 := neg h (eq7101 r) rfl
  let h7 := neg h (eq6814 r) rfl
  let h8 := neg h (eq6813 r) rfl
  let h9 := neg h (eq6766 r) rfl
  let h10 := neg h (eq6765 r) rfl
  let h11 := neg h (eq6572 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTest r.q 1 3 9 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_5_us r 1 h13)
    (cut1_9_5_us r 3 h11)
    (cut1_4_5_9s r h6)
    (cut1_5_z_us r 5 4 h18)
    (cut3_1_z_5s r 1 h12)
    (cut3_9_z_us r 1 3 h16)
    (cut3_4_z_9s r 1 h10)
    (cut3_5_z_us r 1 4 h17)
    (cut9_1_z_up r 3 5 h21)
    (cut9_3_z_up r 3 1 h22)
    (cut9_4_z_up r 3 9 h23)
    (cut9_5_z_up r 3 4 h24)
    (cut4_1_9_5s r h5)
    (cut4_3_9_us r 1 h9)
    (cut4_9_z_us r 9 3 h15)
    (cut4_5_9_us r 4 h8)
    (cut5_1_z_us r 4 5 h20)
    (cut5_3_z_us r 4 1 h19)
    (cut5_9_z_us r 4 3 h14)
    (cut5_4_z_9s r 4 h7)

theorem seed25597 (r : Model) : Yes (asgn r) (seeds 25597) :=
  moveClause r 25597 (sparseMask 0x1e5029902d404af04ea052105ec07190745079e093d094b096109f90b110b593111311531413283328532e732e9362b362d) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7234 r) rfl
  let h6 := neg h (eq7233 r) rfl
  let h7 := neg h (eq6816 r) rfl
  let h8 := neg h (eq6815 r) rfl
  let h9 := neg h (eq6766 r) rfl
  let h10 := neg h (eq6765 r) rfl
  let h11 := neg h (eq6604 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 1 3 9 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_6_us r 1 h13)
    (cut1_9_6_us r 3 h11)
    (cut1_4_6_9s r h6)
    (cut1_6_z_us r 6 4 h18)
    (cut3_1_z_6s r 1 h12)
    (cut3_9_z_us r 1 3 h16)
    (cut3_4_z_9s r 1 h10)
    (cut3_6_z_us r 1 4 h17)
    (cut9_1_z_up r 3 6 h21)
    (cut9_3_z_up r 3 1 h22)
    (cut9_4_z_up r 3 9 h23)
    (cut9_6_z_up r 3 4 h24)
    (cut4_1_9_6s r h5)
    (cut4_3_9_us r 1 h9)
    (cut4_9_z_us r 9 3 h15)
    (cut4_6_9_us r 4 h8)
    (cut6_1_z_us r 4 6 h20)
    (cut6_3_z_us r 4 1 h19)
    (cut6_9_z_us r 4 3 h14)
    (cut6_4_z_9s r 4 h7)

theorem seed25598 (r : Model) : Yes (asgn r) (seeds 25598) :=
  moveClause r 25598 (sparseMask 0x1eb02af02d404c504ea052105ec07df08070856093d094b096909f90b110b6331513155317f3283328532eb32ed372f3731) (by decide +kernel) fun h =>
  let h0 := neg h (eq247 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7364 r) rfl
  let h6 := neg h (eq7363 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6766 r) rfl
  let h10 := neg h (eq6765 r) rfl
  let h11 := neg h (eq6635 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 3 9 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_7_us r 1 h13)
    (cut1_9_7_us r 3 h11)
    (cut1_4_7_9s r h6)
    (cut1_7_z_us r 7 4 h18)
    (cut3_1_z_7s r 1 h12)
    (cut3_9_z_us r 1 3 h16)
    (cut3_4_z_9s r 1 h10)
    (cut3_7_z_us r 1 4 h17)
    (cut9_1_z_up r 3 7 h21)
    (cut9_3_z_up r 3 1 h22)
    (cut9_4_z_up r 3 9 h23)
    (cut9_7_z_up r 3 4 h24)
    (cut4_1_9_7s r h5)
    (cut4_3_9_us r 1 h9)
    (cut4_9_z_us r 9 3 h15)
    (cut4_7_9_us r 4 h8)
    (cut7_1_z_us r 4 7 h20)
    (cut7_3_z_us r 4 1 h19)
    (cut7_9_z_us r 4 3 h14)
    (cut7_4_z_9s r 4 h7)

theorem seed25599 (r : Model) : Yes (asgn r) (seeds 25599) :=
  moveClause r 25599 (sparseMask 0x1f102c302d404d904ea052105da05ec088f08b308f6093d094b096e09f90b110b6b318f319331bb3283328532ef38073809) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7472 r) rfl
  let h6 := neg h (eq7471 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 3 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_3_8_us r 1 h12)
    (cut1_9_8_us r 3 h10)
    (cut1_4_8_9s r h6)
    (cut1_8_z_us r 8 4 h16)
    (cut3_1_z_8s r 1 h11)
    (cut3_9_z_us r 1 3 h14)
    (cut3_4_z_9s r 1 h9)
    (cut3_8_z_us r 1 4 h15)
    (cut9_1_z_up r 3 8 h19)
    (cut9_3_z_up r 3 1 h20)
    (cut9_4_z_up r 3 9 h22)
    (cut9_8_z_up r 3 4 h23)
    (cut4_1_9_8s r h5)
    (cut4_3_9_us r 1 h8)
    (cut4_9_z_us r 9 3 h13)
    (cut4_8_9_us r 4 h7)
    (cut8_1_z_us r 4 8 h18)
    (cut8_3_z_us r 4 1 h17)
    (cut8_9_z_up r 4 3 h24)
    (cut8_4_z_9p r 4 h21)

end ElevenFiveSAT
