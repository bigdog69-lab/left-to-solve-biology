import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed27840 (r : Model) : Yes (asgn r) (seeds 27840) :=
  moveClause r 27840 (sparseMask 0x4d9052705c405d807bb084b08b308ef097909cc09d00b0b0b41326532773279329b329d32d132ff388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 7 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_z_us r 4 3 h14)
    (cut3_7_z_8s r 4 h11)
    (cut3_10_z_7s r 4 h12)
    (cut3_4_z_10s r 4 h9)
    (cut8_3_z_us r 3 4 h16)
    (cut8_7_z_us r 3 8 h15)
    (cut8_10_z_up r 3 7 h20)
    (cut8_4_z_10p r 3 h18)
    (cut7_3_8_us r 4 h10)
    (cut7_8_z_us r 8 3 h13)
    (cut7_10_8_up r 7 h19)
    (cut7_4_8_10p r h17)
    (cut10_3_z_up r 7 4)
    (cut10_8_z_up r 7 3)
    (cut10_7_z_up r 7 8)
    (cut10_4_z_up r 7 10)
    (cut4_3_10_us r 4 h8)
    (cut4_8_10_us r 3 h6)
    (cut4_7_10_8s r h5)
    (cut4_10_z_7s r 10 h7)

theorem seed27841 (r : Model) : Yes (asgn r) (seeds 27841) :=
  moveClause r 27841 (sparseMask 0xc5018304d9062106ac06be084b08ef097909cc09d00b0b32373279329f32a1335f339735a935b1389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq7172 r) rfl
  let h7 := neg h (eq7168 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6760 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq855 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 8 7 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_5_us r 3 h13)
    (cut3_7_5_8s r h6)
    (cut3_10_5_7s r h7)
    (cut3_5_z_10s r 5 h11)
    (cut8_3_z_us r 3 5 h16)
    (cut8_7_z_us r 3 8 h15)
    (cut8_10_z_up r 3 7 h20)
    (cut8_5_z_10p r 3 h18)
    (cut7_3_8_us r 5 h12)
    (cut7_8_z_us r 8 3 h14)
    (cut7_10_8_up r 7 h19)
    (cut7_5_8_10p r h17)
    (cut10_3_z_up r 7 5)
    (cut10_8_z_up r 7 3)
    (cut10_7_z_up r 7 8)
    (cut10_5_z_up r 7 10)
    (cut5_3_10_us r 5 h10)
    (cut5_8_10_us r 3 h8)
    (cut5_7_10_8s r h5)
    (cut5_10_z_7s r 10 h9)

theorem seed27842 (r : Model) : Yes (asgn r) (seeds 27842) :=
  moveClause r 27842 (sparseMask 0xc9018304d906ff077e078e083a084b08ef097909cc09d00b0b324b327932a332a533e7340d36a336ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6737 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 3 8 7 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_6_us r 3 h12)
    (cut3_7_6_8s r h5)
    (cut3_10_6_7s r h6)
    (cut3_6_z_10s r 6 h10)
    (cut8_3_z_us r 3 6 h15)
    (cut8_7_z_us r 3 8 h14)
    (cut8_10_z_up r 3 7 h20)
    (cut8_6_z_10p r 3 h17)
    (cut7_3_8_us r 6 h11)
    (cut7_8_z_us r 8 3 h13)
    (cut7_10_8_up r 7 h19)
    (cut7_6_8_10p r h16)
    (cut10_3_z_up r 7 6)
    (cut10_8_z_up r 7 3)
    (cut10_7_z_up r 7 8)
    (cut10_6_z_up r 7 10)
    (cut6_3_10_us r 6 h9)
    (cut6_8_10_us r 3 h7)
    (cut6_7_10_8p r h18)
    (cut6_10_z_7s r 10 h8)

theorem seed27843 (r : Model) : Yes (asgn r) (seeds 27843) :=
  moveClause r 27843 (sparseMask 0x401049704d904ea052105da05ec066d06c106d008d508f60909096e0b0b0b4d323732df32e332e532ef336f35b335b735b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7176 r) rfl
  let h6 := neg h (eq7175 r) rfl
  let h7 := neg h (eq7173 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6811 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 8 9 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_5_us r 3 h13)
    (cut3_9_5_8s r h7)
    (cut3_4_5_9s r h6)
    (cut3_5_z_us r 5 4 h16)
    (cut8_3_z_us r 3 5 h17)
    (cut8_9_z_up r 3 8 h24)
    (cut8_4_z_9p r 3 h20)
    (cut8_5_z_us r 3 4 h15)
    (cut9_3_z_up r 8 5 h19)
    (cut9_8_z_up r 8 3 h23)
    (cut9_4_z_up r 8 9 h21)
    (cut9_5_z_up r 8 4 h22)
    (cut4_3_9_5s r h5)
    (cut4_8_9_us r 3 h9)
    (cut4_9_z_8s r 9 h12)
    (cut4_5_9_us r 4 h11)
    (cut5_3_z_us r 4 5 h18)
    (cut5_8_z_us r 4 3 h14)
    (cut5_9_z_8s r 4 h8)
    (cut5_4_z_9s r 4 h10)

theorem seed27844 (r : Model) : Yes (asgn r) (seeds 27844) :=
  moveClause r 27844 (sparseMask 0x40d04c504d904ea052105da05ec0807084b085608ef08f609090968096e0b0b0b63326132df32eb32ed32ef379f37a337a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7422 r) rfl
  let h6 := neg h (eq7421 r) rfl
  let h7 := neg h (eq7419 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6811 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 8 9 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h12)
    (cut3_9_7_8s r h7)
    (cut3_4_7_9s r h6)
    (cut3_7_z_us r 7 4 h15)
    (cut8_3_z_us r 3 7 h16)
    (cut8_9_z_up r 3 8 h24)
    (cut8_4_z_9p r 3 h19)
    (cut8_7_z_us r 3 4 h14)
    (cut9_3_z_up r 8 7 h18)
    (cut9_8_z_up r 8 3 h22)
    (cut9_4_z_up r 8 9 h20)
    (cut9_7_z_up r 8 4 h21)
    (cut4_3_9_7s r h5)
    (cut4_8_9_us r 3 h8)
    (cut4_9_z_8s r 9 h11)
    (cut4_7_9_us r 4 h10)
    (cut7_3_z_us r 4 7 h17)
    (cut7_8_z_us r 4 3 h13)
    (cut7_9_z_8p r 4 h23)
    (cut7_4_z_9s r 4 h9)

theorem seed27845 (r : Model) : Yes (asgn r) (seeds 27845) :=
  moveClause r 27845 (sparseMask 0x41f04d6052105da05ec08f60909096e09a909d00b0b0b7532ab32df32ef32f1387538cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq7526 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6785 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h11)
    (cut3_9_10_8s r h7)
    (cut3_4_10_9s r h6)
    (cut3_10_z_us r 10 4 h12)
    (cut8_3_z_10p r 3 h13)
    (cut8_9_z_up r 3 8 h17)
    (cut8_4_z_9p r 3 h14)
    (cut8_10_z_up r 3 4 h18)
    (cut9_3_z_10p r 8)
    (cut9_8_z_up r 8 3 h16)
    (cut9_4_z_up r 8 9 h15)
    (cut9_10_z_up r 8 4)
    (cut4_3_9_10s r h5)
    (cut4_8_9_us r 3 h9)
    (cut4_9_z_8s r 9 h10)
    (cut4_10_9_us r 4 h8)
    (cut10_3_z_up r 4 10)
    (cut10_8_z_up r 4 3)
    (cut10_9_z_up r 4 8)
    (cut10_4_z_up r 4 9)

theorem seed27846 (r : Model) : Yes (asgn r) (seeds 27846) :=
  moveClause r 27846 (sparseMask 0x40d04c504d904ea061b06c006d007b1084b085608ef08f609090968096e0b0b32353261336f337d337f3383379f37a737a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7424 r) rfl
  let h6 := neg h (eq7423 r) rfl
  let h7 := neg h (eq7419 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6883 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 8 9 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h12)
    (cut3_9_7_8s r h7)
    (cut3_5_7_9s r h6)
    (cut3_7_z_5s r 7 h13)
    (cut8_3_z_us r 3 7 h16)
    (cut8_9_z_up r 3 8 h24)
    (cut8_5_z_9p r 3 h19)
    (cut8_7_z_us r 3 5 h15)
    (cut9_3_z_up r 8 7 h18)
    (cut9_8_z_up r 8 3 h22)
    (cut9_5_z_up r 8 9 h20)
    (cut9_7_z_up r 8 5 h21)
    (cut5_3_9_7s r h5)
    (cut5_8_9_us r 3 h8)
    (cut5_9_z_8s r 9 h11)
    (cut5_7_9_us r 5 h10)
    (cut7_3_z_us r 5 7 h17)
    (cut7_8_z_us r 5 3 h14)
    (cut7_9_z_8p r 5 h23)
    (cut7_5_z_9s r 5 h9)

theorem seed27847 (r : Model) : Yes (asgn r) (seeds 27847) :=
  moveClause r 27847 (sparseMask 0x41f04d6061b06c006d008f60909096e097109d00b0b323b32ab336f33833387387538cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7526 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6785 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h11)
    (cut3_9_10_8s r h7)
    (cut3_5_10_9s r h6)
    (cut3_10_z_5s r 10 h12)
    (cut8_3_z_10p r 3 h13)
    (cut8_9_z_up r 3 8 h17)
    (cut8_5_z_9p r 3 h14)
    (cut8_10_z_up r 3 5 h18)
    (cut9_3_z_10p r 8)
    (cut9_8_z_up r 8 3 h16)
    (cut9_5_z_up r 8 9 h15)
    (cut9_10_z_up r 8 5)
    (cut5_3_9_10s r h5)
    (cut5_8_9_us r 3 h9)
    (cut5_9_z_8s r 9 h10)
    (cut5_10_9_us r 5 h8)
    (cut10_3_z_up r 5 10)
    (cut10_8_z_up r 5 3)
    (cut10_9_z_up r 5 8)
    (cut10_5_z_up r 5 9)

theorem seed27848 (r : Model) : Yes (asgn r) (seeds 27848) :=
  moveClause r 27848 (sparseMask 0x41f04d606f90790079e08f60909096e097509d00b0b324f32ab33f133ff3403387538d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq7526 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6785 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq969 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h11)
    (cut3_9_10_8s r h7)
    (cut3_6_10_9s r h6)
    (cut3_10_z_6s r 10 h12)
    (cut8_3_z_10p r 3 h13)
    (cut8_9_z_up r 3 8 h17)
    (cut8_6_z_9p r 3 h14)
    (cut8_10_z_up r 3 6 h18)
    (cut9_3_z_10p r 8)
    (cut9_8_z_up r 8 3 h16)
    (cut9_6_z_up r 8 9 h15)
    (cut9_10_z_up r 8 6)
    (cut6_3_9_10s r h5)
    (cut6_8_9_us r 3 h9)
    (cut6_9_z_8s r 9 h10)
    (cut6_10_9_us r 6 h8)
    (cut10_3_z_up r 6 10)
    (cut10_8_z_up r 6 3)
    (cut10_9_z_up r 6 8)
    (cut10_6_z_up r 6 9)

theorem seed27849 (r : Model) : Yes (asgn r) (seeds 27849) :=
  moveClause r 27849 (sparseMask 0x41f04c004d607c1084a085608ee08f609090968096e097909ca09d00b0b326532ab387538d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7526 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := pos h (eq609 r) rfl
  let h10 := pos h (eq620 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_10_us r 3 h7)
    (cut3_9_10_8s r h6)
    (cut3_7_10_9s r h5)
    (cut3_10_z_7s r 10 h8)
    (cut8_3_z_10p r 3 h10)
    (cut8_9_z_up r 3 8 h16)
    (cut8_7_z_9p r 3 h11)
    (cut8_10_z_up r 3 7 h18)
    (cut9_3_z_10p r 8)
    (cut9_8_z_up r 8 3 h14)
    (cut9_7_z_up r 8 9 h12)
    (cut9_10_z_up r 8 7)
    (cut7_3_9_10p r h9)
    (cut7_8_9_up r 3 h13)
    (cut7_9_z_8p r 9 h15)
    (cut7_10_9_up r 7 h17)
    (cut10_3_z_up r 7 10)
    (cut10_8_z_up r 7 3)
    (cut10_9_z_up r 7 8)
    (cut10_7_z_up r 7 9)

theorem seed27850 (r : Model) : Yes (asgn r) (seeds 27850) :=
  moveClause r 27850 (sparseMask 0x40104d904ea062106be08f60909096e09810b0b3237329f32a13387339735b335c1389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7180 r) rfl
  let h7 := neg h (eq7173 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6727 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 3 8 9 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_5_us r 3 h12)
    (cut3_9_5_8s r h7)
    (cut3_10_5_9s r h6)
    (cut3_5_z_10s r 5 h11)
    (cut8_3_z_us r 3 5 h13)
    (cut8_9_z_up r 3 8 h17)
    (cut8_10_z_9p r 3)
    (cut8_5_z_10p r 3 h15)
    (cut9_3_z_up r 8 5 h14)
    (cut9_8_z_up r 8 3 h16)
    (cut9_10_z_up r 8 9)
    (cut9_5_z_10p r 8)
    (cut10_3_z_up r 9 5)
    (cut10_8_z_up r 9 3)
    (cut10_9_z_up r 9 8)
    (cut10_5_z_up r 9 10)
    (cut5_3_10_us r 5 h10)
    (cut5_8_10_us r 3 h8)
    (cut5_9_10_8s r h5)
    (cut5_10_z_9s r 10 h9)

theorem seed27851 (r : Model) : Yes (asgn r) (seeds 27851) :=
  moveClause r 27851 (sparseMask 0x401049704d9052705d8066d06c108d5097d09d00b0b0b4d323732e132f332f532ff337335b535c335c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7182 r) rfl
  let h6 := neg h (eq7181 r) rfl
  let h7 := neg h (eq7174 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6812 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq824 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq589 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 4 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_5_us r 3 h13)
    (cut3_10_5_8s r h7)
    (cut3_4_5_10s r h6)
    (cut3_5_z_us r 5 4 h16)
    (cut8_3_z_us r 3 5 h17)
    (cut8_10_z_up r 3 8 h20)
    (cut8_4_z_10p r 3 h19)
    (cut8_5_z_us r 3 4 h15)
    (cut10_3_z_up r 8 5)
    (cut10_8_z_up r 8 3)
    (cut10_4_z_up r 8 10)
    (cut10_5_z_up r 8 4)
    (cut4_3_10_5s r h5)
    (cut4_8_10_us r 3 h9)
    (cut4_10_z_8s r 10 h12)
    (cut4_5_10_us r 4 h11)
    (cut5_3_z_us r 4 5 h18)
    (cut5_8_z_us r 4 3 h14)
    (cut5_10_z_8s r 4 h8)
    (cut5_4_z_10s r 4 h10)

theorem seed27852 (r : Model) : Yes (asgn r) (seeds 27852) :=
  moveClause r 27852 (sparseMask 0x40704af04d9052705d80745079108e3097d09d00b0b0b59324b32e132f732f932ff33f536b136c136c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7309 r) rfl
  let h6 := neg h (eq7308 r) rfl
  let h7 := neg h (eq7300 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6812 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq932 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h13)
    (cut3_10_6_8s r h7)
    (cut3_4_6_10s r h6)
    (cut3_6_z_us r 6 4 h16)
    (cut8_3_z_us r 3 6 h17)
    (cut8_10_z_up r 3 8 h20)
    (cut8_4_z_10p r 3 h19)
    (cut8_6_z_us r 3 4 h15)
    (cut10_3_z_up r 8 6)
    (cut10_8_z_up r 8 3)
    (cut10_4_z_up r 8 10)
    (cut10_6_z_up r 8 4)
    (cut4_3_10_6s r h5)
    (cut4_8_10_us r 3 h9)
    (cut4_10_z_8s r 10 h12)
    (cut4_6_10_us r 4 h11)
    (cut6_3_z_us r 4 6 h18)
    (cut6_8_z_us r 4 3 h14)
    (cut6_10_z_8s r 4 h8)
    (cut6_4_z_10s r 4 h10)

theorem seed27853 (r : Model) : Yes (asgn r) (seeds 27853) :=
  moveClause r 27853 (sparseMask 0x40d04c504d9052705d80807084b08ef097d09cc09d00b0b0b63326132e132fb32fd32ff37a137b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq7420 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6812 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h12)
    (cut3_10_7_8s r h7)
    (cut3_4_7_10s r h6)
    (cut3_7_z_us r 7 4 h15)
    (cut8_3_z_us r 3 7 h16)
    (cut8_10_z_up r 3 8 h20)
    (cut8_4_z_10p r 3 h18)
    (cut8_7_z_us r 3 4 h14)
    (cut10_3_z_up r 8 7)
    (cut10_8_z_up r 8 3)
    (cut10_4_z_up r 8 10)
    (cut10_7_z_up r 8 4)
    (cut4_3_10_7s r h5)
    (cut4_8_10_us r 3 h8)
    (cut4_10_z_8s r 10 h11)
    (cut4_7_10_us r 4 h10)
    (cut7_3_z_us r 4 7 h17)
    (cut7_8_z_us r 4 3 h13)
    (cut7_10_z_8p r 4 h19)
    (cut7_4_z_10s r 4 h9)

theorem seed27854 (r : Model) : Yes (asgn r) (seeds 27854) :=
  moveClause r 27854 (sparseMask 0x41904d804ea052705d808f6093d096e097d09d00b0b0b71329332e132ff3301386538cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq7518 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6812 r) rfl
  let h11 := neg h (eq6773 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_9_us r 3 h11)
    (cut3_10_9_8s r h7)
    (cut3_4_9_10s r h6)
    (cut3_9_z_us r 9 4 h12)
    (cut8_3_z_9p r 3 h13)
    (cut8_10_z_up r 3 8 h18)
    (cut8_4_z_10p r 3 h15)
    (cut8_9_z_up r 3 4 h17)
    (cut10_3_z_up r 8 9)
    (cut10_8_z_up r 8 3)
    (cut10_4_z_up r 8 10)
    (cut10_9_z_up r 8 4)
    (cut4_3_10_9s r h5)
    (cut4_8_10_us r 3 h9)
    (cut4_10_z_8s r 10 h10)
    (cut4_9_10_us r 4 h8)
    (cut9_3_z_up r 4 9 h14)
    (cut9_8_z_up r 4 3 h16)
    (cut9_10_z_up r 4 8)
    (cut9_4_z_10p r 4)

theorem seed27855 (r : Model) : Yes (asgn r) (seeds 27855) :=
  moveClause r 27855 (sparseMask 0x40704af04d9062106be06e7079108e3097d09d00b0b3233324b3373338b338d339733f536b136c536c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7311 r) rfl
  let h6 := neg h (eq7310 r) rfl
  let h7 := neg h (eq7300 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6885 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq601 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_6_us r 3 h13)
    (cut3_10_6_8s r h7)
    (cut3_5_6_10s r h6)
    (cut3_6_z_5s r 6 h14)
    (cut8_3_z_us r 3 6 h17)
    (cut8_10_z_up r 3 8 h20)
    (cut8_5_z_10p r 3 h19)
    (cut8_6_z_us r 3 5 h16)
    (cut10_3_z_up r 8 6)
    (cut10_8_z_up r 8 3)
    (cut10_5_z_up r 8 10)
    (cut10_6_z_up r 8 5)
    (cut5_3_10_6s r h5)
    (cut5_8_10_us r 3 h9)
    (cut5_10_z_8s r 10 h12)
    (cut5_6_10_us r 5 h11)
    (cut6_3_z_us r 5 6 h18)
    (cut6_8_z_us r 5 3 h15)
    (cut6_10_z_8s r 5 h8)
    (cut6_5_z_10s r 5 h10)

theorem seed27856 (r : Model) : Yes (asgn r) (seeds 27856) :=
  moveClause r 27856 (sparseMask 0x40d04c504d9062106be07b1084b08ef097d09cc09d00b0b32353261337333913393339737a137b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq7420 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6885 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h12)
    (cut3_10_7_8s r h7)
    (cut3_5_7_10s r h6)
    (cut3_7_z_5s r 7 h13)
    (cut8_3_z_us r 3 7 h16)
    (cut8_10_z_up r 3 8 h20)
    (cut8_5_z_10p r 3 h18)
    (cut8_7_z_us r 3 5 h15)
    (cut10_3_z_up r 8 7)
    (cut10_8_z_up r 8 3)
    (cut10_5_z_up r 8 10)
    (cut10_7_z_up r 8 5)
    (cut5_3_10_7s r h5)
    (cut5_8_10_us r 3 h8)
    (cut5_10_z_8s r 10 h11)
    (cut5_7_10_us r 5 h10)
    (cut7_3_z_us r 5 7 h17)
    (cut7_8_z_us r 5 3 h14)
    (cut7_10_z_8p r 5 h19)
    (cut7_5_z_10s r 5 h9)

theorem seed27857 (r : Model) : Yes (asgn r) (seeds 27857) :=
  moveClause r 27857 (sparseMask 0x41904d804ea062106be08f608fd096e097d09d00b0b3239329333733397339b386538cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7518 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq6773 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_9_us r 3 h11)
    (cut3_10_9_8s r h7)
    (cut3_5_9_10s r h6)
    (cut3_9_z_5s r 9 h12)
    (cut8_3_z_9p r 3 h13)
    (cut8_10_z_up r 3 8 h18)
    (cut8_5_z_10p r 3 h15)
    (cut8_9_z_up r 3 5 h17)
    (cut10_3_z_up r 8 9)
    (cut10_8_z_up r 8 3)
    (cut10_5_z_up r 8 10)
    (cut10_9_z_up r 8 5)
    (cut5_3_10_9s r h5)
    (cut5_8_10_us r 3 h9)
    (cut5_10_z_8s r 10 h10)
    (cut5_9_10_us r 5 h8)
    (cut9_3_z_up r 5 9 h14)
    (cut9_8_z_up r 5 3 h16)
    (cut9_10_z_up r 5 8)
    (cut9_5_z_10p r 5)

theorem seed27858 (r : Model) : Yes (asgn r) (seeds 27858) :=
  moveClause r 27858 (sparseMask 0x40104d9060906c106ff078e097d09d00b0b32373245324732a53345338b338d33f5340d35b535c73701) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7340 r) rfl
  let h6 := neg h (eq7183 r) rfl
  let h7 := neg h (eq7174 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6782 r) rfl
  let h14 := neg h (eq6735 r) rfl
  let h15 := neg h (eq6734 r) rfl
  let h16 := neg h (eq6727 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_5_us r 3 h16)
    (cut3_10_5_8s r h7)
    (cut3_6_5_10s r h6)
    (cut3_5_z_6s r 5 h15)
    (cut8_3_z_us r 3 5 h18)
    (cut8_10_z_up r 3 8 h20)
    (cut8_6_z_10p r 3 h19)
    (cut8_5_z_us r 3 6 h17)
    (cut10_3_z_up r 8 5)
    (cut10_8_z_up r 8 3)
    (cut10_6_z_up r 8 10)
    (cut10_5_z_up r 8 6)
    (cut6_3_10_us r 5 h13)
    (cut6_8_10_us r 3 h8)
    (cut6_10_z_8s r 10 h9)
    (cut6_5_10_us r 6 h10)
    (cut5_3_6_us r 5 h14)
    (cut5_8_6_us r 3 h12)
    (cut5_10_6_8s r h5)
    (cut5_6_z_10s r 6 h11)

theorem seed27859 (r : Model) : Yes (asgn r) (seeds 27859) :=
  moveClause r 27859 (sparseMask 0x40d04c504d906ff078e07b5084b08ef097d09cc09d00b0b3249326133f534073409340d37a137bb37bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7434 r) rfl
  let h6 := neg h (eq7433 r) rfl
  let h7 := neg h (eq7420 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6950 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq6736 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_7_us r 3 h12)
    (cut3_10_7_8s r h7)
    (cut3_6_7_10s r h6)
    (cut3_7_z_6s r 7 h13)
    (cut8_3_z_us r 3 7 h16)
    (cut8_10_z_up r 3 8 h20)
    (cut8_6_z_10p r 3 h18)
    (cut8_7_z_us r 3 6 h15)
    (cut10_3_z_up r 8 7)
    (cut10_8_z_up r 8 3)
    (cut10_6_z_up r 8 10)
    (cut10_7_z_up r 8 6)
    (cut6_3_10_7s r h5)
    (cut6_8_10_us r 3 h8)
    (cut6_10_z_8s r 10 h11)
    (cut6_7_10_us r 6 h10)
    (cut7_3_z_us r 6 7 h17)
    (cut7_8_z_us r 6 3 h14)
    (cut7_10_z_8p r 6 h19)
    (cut7_6_z_10s r 6 h9)

theorem seed27860 (r : Model) : Yes (asgn r) (seeds 27860) :=
  moveClause r 27860 (sparseMask 0x40104d9060f06c107c7084808ec097d09cc09d00b0b32373259325b32a933573391339335b535c937ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7184 r) rfl
  let h7 := neg h (eq7174 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6871 r) rfl
  let h11 := neg h (eq6784 r) rfl
  let h12 := neg h (eq6745 r) rfl
  let h13 := neg h (eq6744 r) rfl
  let h14 := neg h (eq6727 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 7 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_5_us r 3 h14)
    (cut3_10_5_8s r h7)
    (cut3_7_5_10s r h6)
    (cut3_5_z_7s r 5 h13)
    (cut8_3_z_us r 3 5 h16)
    (cut8_10_z_up r 3 8 h20)
    (cut8_7_z_10p r 3 h17)
    (cut8_5_z_us r 3 7 h15)
    (cut10_3_z_up r 8 5)
    (cut10_8_z_up r 8 3)
    (cut10_7_z_up r 8 10)
    (cut10_5_z_up r 8 7)
    (cut7_3_10_us r 5 h11)
    (cut7_8_10_up r 3 h18)
    (cut7_10_z_8p r 10 h19)
    (cut7_5_10_us r 7 h8)
    (cut5_3_7_us r 5 h12)
    (cut5_8_7_us r 3 h10)
    (cut5_10_7_8s r h5)
    (cut5_7_z_10s r 7 h9)

theorem seed27861 (r : Model) : Yes (asgn r) (seeds 27861) :=
  moveClause r 27861 (sparseMask 0x40704d906ed079107c7084808ec097d09c609cc09d00b0b324b325d325f32a933df3407340936b136c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq7300 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1143 r) rfl
  let h18 := pos h (eq1252 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_6_us r 3 h13)
    (cut3_10_6_8s r h6)
    (cut3_7_6_10s r h5)
    (cut3_6_z_7s r 6 h12)
    (cut8_3_z_us r 3 6 h15)
    (cut8_10_z_up r 3 8 h20)
    (cut8_7_z_10p r 3 h16)
    (cut8_6_z_us r 3 7 h14)
    (cut10_3_z_up r 8 6)
    (cut10_8_z_up r 8 3)
    (cut10_7_z_up r 8 10)
    (cut10_6_z_up r 8 7)
    (cut7_3_10_us r 6 h10)
    (cut7_8_10_up r 3 h17)
    (cut7_10_z_8p r 10 h19)
    (cut7_6_10_us r 7 h7)
    (cut6_3_7_us r 6 h11)
    (cut6_8_7_us r 3 h9)
    (cut6_10_7_8p r h18)
    (cut6_7_z_10s r 7 h8)

theorem seed27862 (r : Model) : Yes (asgn r) (seeds 27862) :=
  moveClause r 27862 (sparseMask 0x41904c004d804ea07c7084808ec08f609050966096e097d09cc09d00b0b32633293386538d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq526 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7518 r) rfl
  let h7 := neg h (eq6773 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := pos h (eq609 r) rfl
  let h10 := pos h (eq621 r) rfl
  let h11 := pos h (eq630 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_8_9_us r 3 h7)
    (cut3_10_9_8s r h6)
    (cut3_7_9_10s r h5)
    (cut3_9_z_7s r 9 h8)
    (cut8_3_z_9p r 3 h10)
    (cut8_10_z_up r 3 8 h18)
    (cut8_7_z_10p r 3 h12)
    (cut8_9_z_up r 3 7 h16)
    (cut10_3_z_up r 8 9)
    (cut10_8_z_up r 8 3)
    (cut10_7_z_up r 8 10)
    (cut10_9_z_up r 8 7)
    (cut7_3_10_9p r h9)
    (cut7_8_10_up r 3 h13)
    (cut7_10_z_8p r 10 h17)
    (cut7_9_10_up r 7 h15)
    (cut9_3_z_up r 7 9 h11)
    (cut9_8_z_up r 7 3 h14)
    (cut9_10_z_up r 7 8)
    (cut9_7_z_10p r 7)

theorem seed27863 (r : Model) : Yes (asgn r) (seeds 27863) :=
  moveClause r 27863 (sparseMask 0x4d9052105da08b3090f097d09d00b0b0b41327d3283328532ad32ef33013881) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6766 r) rfl
  let h10 := neg h (eq6765 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_z_us r 4 3 h12)
    (cut3_10_z_8s r 4 h11)
    (cut3_9_z_10s r 4 h8)
    (cut3_4_z_9s r 4 h10)
    (cut8_3_z_us r 3 4 h13)
    (cut8_10_z_up r 3 8 h15)
    (cut8_9_z_10p r 3)
    (cut8_4_z_9p r 3 h14)
    (cut10_3_z_up r 8 4)
    (cut10_8_z_up r 8 3)
    (cut10_9_z_up r 8 10)
    (cut10_4_z_up r 8 9)
    (cut9_3_10_up r 4)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)
    (cut9_4_10_up r 9)
    (cut4_3_9_us r 4 h9)
    (cut4_8_9_us r 3 h7)
    (cut4_10_9_8s r h5)
    (cut4_9_z_10s r 9 h6)

theorem seed27864 (r : Model) : Yes (asgn r) (seeds 27864) :=
  moveClause r 27864 (sparseMask 0x40104d9061b06c0090f097d09d00b0b3237328732893383339b35b535cd3895) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7186 r) rfl
  let h7 := neg h (eq7174 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6768 r) rfl
  let h11 := neg h (eq6767 r) rfl
  let h12 := neg h (eq6727 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_5_us r 3 h12)
    (cut3_10_5_8s r h7)
    (cut3_9_5_10s r h6)
    (cut3_5_z_9s r 5 h11)
    (cut8_3_z_us r 3 5 h13)
    (cut8_10_z_up r 3 8 h15)
    (cut8_9_z_10p r 3)
    (cut8_5_z_9p r 3 h14)
    (cut10_3_z_up r 8 5)
    (cut10_8_z_up r 8 3)
    (cut10_9_z_up r 8 10)
    (cut10_5_z_up r 8 9)
    (cut9_3_10_up r 5)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)
    (cut9_5_10_up r 9)
    (cut5_3_9_us r 5 h10)
    (cut5_8_9_us r 3 h9)
    (cut5_10_9_8s r h5)
    (cut5_9_z_10s r 9 h8)

theorem seed27865 (r : Model) : Yes (asgn r) (seeds 27865) :=
  moveClause r 27865 (sparseMask 0x40d04d907c1084a08ee090f0966097d09d00b0b3261328f329137a137c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6772 r) rfl
  let h8 := neg h (eq6771 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq622 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTest r.q 3 8 10 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_8_7_us r 3 h9)
    (cut3_10_7_8s r h6)
    (cut3_9_7_10s r h5)
    (cut3_7_z_9s r 7 h8)
    (cut8_3_z_us r 3 7 h10)
    (cut8_10_z_up r 3 8 h14)
    (cut8_9_z_10p r 3)
    (cut8_7_z_9p r 3 h11)
    (cut10_3_z_up r 8 7)
    (cut10_8_z_up r 8 3)
    (cut10_9_z_up r 8 10)
    (cut10_7_z_up r 8 9)
    (cut9_3_10_up r 7)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)
    (cut9_7_10_up r 9)
    (cut7_3_9_us r 7 h7)
    (cut7_8_9_up r 3 h12)
    (cut7_10_9_8p r )
    (cut7_9_z_10p r 9 h13)

theorem seed27866 (r : Model) : Yes (asgn r) (seeds 27866) :=
  moveClause r 27866 (sparseMask 0x1f00c501c0028102d4049704ea063d066d06d009130921095709e10a1d0b11309f30a530cf30d330fd3105323933233325) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq6846 r) rfl
  let h6 := neg h (eq6845 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6574 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6549 r) rfl
  let h11 := neg h (eq6547 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 3 9 0 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_5_us r 3 h7)
    (cut3_0_5_9s r h5)
    (cut3_1_5_us r 0 h10)
    (cut3_5_z_us r 5 1 h17)
    (cut9_3_z_up r 3 5 h23)
    (cut9_0_z_up r 3 9 h21)
    (cut9_1_z_up r 3 0 h22)
    (cut9_5_z_up r 3 1 h24)
    (cut0_3_9_5s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut0_1_9_us r 0 h13)
    (cut0_5_9_us r 1 h9)
    (cut1_3_z_5s r 0 h11)
    (cut1_9_z_us r 0 3 h15)
    (cut1_0_z_9s r 0 h12)
    (cut1_5_z_us r 0 1 h18)
    (cut5_3_z_us r 1 5 h19)
    (cut5_9_z_us r 1 3 h14)
    (cut5_0_z_9s r 1 h8)
    (cut5_1_z_us r 1 0 h20)

theorem seed27867 (r : Model) : Yes (asgn r) (seeds 27867) :=
  moveClause r 27867 (sparseMask 0x1f00c901c0029902d404af04ea07190745079e09130921096109e10a2b0b11309f30a531113115313d3145324d33b533b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1303 r) rfl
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
  fiveTestAlt r.q 3 9 0 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h7)
    (cut3_0_6_9s r h5)
    (cut3_1_6_us r 0 h10)
    (cut3_6_z_us r 6 1 h17)
    (cut9_3_z_up r 3 6 h23)
    (cut9_0_z_up r 3 9 h21)
    (cut9_1_z_up r 3 0 h22)
    (cut9_6_z_up r 3 1 h24)
    (cut0_3_9_6s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut0_1_9_us r 0 h13)
    (cut0_6_9_us r 1 h9)
    (cut1_3_z_6s r 0 h11)
    (cut1_9_z_us r 0 3 h15)
    (cut1_0_z_9s r 0 h12)
    (cut1_6_z_us r 0 1 h18)
    (cut6_3_z_us r 1 6 h19)
    (cut6_9_z_us r 1 3 h14)
    (cut6_0_z_9s r 1 h8)
    (cut6_1_z_us r 1 0 h20)

theorem seed27868 (r : Model) : Yes (asgn r) (seeds 27868) :=
  moveClause r 27868 (sparseMask 0x1f00cd01c002af02d404c504ea07df0807085609130921096909e10a370b11309f30a531513155317b3183326334233425) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq6974 r) rfl
  let h6 := neg h (eq6973 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6614 r) rfl
  let h11 := neg h (eq6612 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 0 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h7)
    (cut3_0_7_9s r h5)
    (cut3_1_7_us r 0 h10)
    (cut3_7_z_us r 7 1 h17)
    (cut9_3_z_up r 3 7 h23)
    (cut9_0_z_up r 3 9 h21)
    (cut9_1_z_up r 3 0 h22)
    (cut9_7_z_up r 3 1 h24)
    (cut0_3_9_7s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut0_1_9_us r 0 h13)
    (cut0_7_9_us r 1 h9)
    (cut1_3_z_7s r 0 h11)
    (cut1_9_z_us r 0 3 h15)
    (cut1_0_z_9s r 0 h12)
    (cut1_7_z_us r 0 1 h18)
    (cut7_3_z_us r 1 7 h19)
    (cut7_9_z_us r 1 3 h14)
    (cut7_0_z_9s r 1 h8)
    (cut7_1_z_us r 1 0 h20)

theorem seed27869 (r : Model) : Yes (asgn r) (seeds 27869) :=
  moveClause r 27869 (sparseMask 0x1f00d101aa01c002c302d404d904ea088f08b308f609130921096e09e10a410b11309f30a5318f319331b7327b34633465) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7006 r) rfl
  let h6 := neg h (eq7005 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6645 r) rfl
  let h10 := neg h (eq6643 r) rfl
  let h11 := neg h (eq6526 r) rfl
  let h12 := neg h (eq6523 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 9 0 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h7)
    (cut3_0_8_9s r h5)
    (cut3_1_8_us r 0 h9)
    (cut3_8_z_us r 8 1 h15)
    (cut9_3_z_up r 3 8 h22)
    (cut9_0_z_up r 3 9 h20)
    (cut9_1_z_up r 3 0 h21)
    (cut9_8_z_up r 3 1 h23)
    (cut0_3_9_8s r h6)
    (cut0_9_z_us r 9 3 h14)
    (cut0_1_9_us r 0 h12)
    (cut0_8_9_us r 1 h8)
    (cut1_3_z_8s r 0 h10)
    (cut1_9_z_us r 0 3 h13)
    (cut1_0_z_9s r 0 h11)
    (cut1_8_z_us r 0 1 h16)
    (cut8_3_z_us r 1 8 h17)
    (cut8_9_z_up r 1 3 h24)
    (cut8_0_z_9p r 1 h19)
    (cut8_1_z_us r 1 0 h18)

theorem seed27870 (r : Model) : Yes (asgn r) (seeds 27870) :=
  moveClause r 27870 (sparseMask 0x1f00c501c0038f03e2049704ea0655066d06d00913092f09570a5d0a8b0b1130a130a730d130d530fd3105323933233325) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq6846 r) rfl
  let h6 := neg h (eq6845 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6574 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6550 r) rfl
  let h11 := neg h (eq6548 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 3 9 0 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_5_us r 3 h7)
    (cut3_0_5_9s r h5)
    (cut3_2_5_us r 0 h10)
    (cut3_5_z_us r 5 2 h17)
    (cut9_3_z_up r 3 5 h23)
    (cut9_0_z_up r 3 9 h21)
    (cut9_2_z_up r 3 0 h22)
    (cut9_5_z_up r 3 2 h24)
    (cut0_3_9_5s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut0_2_9_us r 0 h13)
    (cut0_5_9_us r 2 h9)
    (cut2_3_z_5s r 0 h11)
    (cut2_9_z_us r 0 3 h15)
    (cut2_0_z_9s r 0 h12)
    (cut2_5_z_us r 0 2 h18)
    (cut5_3_z_us r 2 5 h19)
    (cut5_9_z_us r 2 3 h14)
    (cut5_0_z_9s r 2 h8)
    (cut5_2_z_us r 2 0 h20)

theorem seed27871 (r : Model) : Yes (asgn r) (seeds 27871) :=
  moveClause r 27871 (sparseMask 0x1f00c901c003a703e204af04ea072f0745079e0913092f09610a5d0a970b1130a130a731133117313d3145324d33b533b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1357 r) rfl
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
  fiveTestAlt r.q 3 9 0 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h7)
    (cut3_0_6_9s r h5)
    (cut3_2_6_us r 0 h10)
    (cut3_6_z_us r 6 2 h17)
    (cut9_3_z_up r 3 6 h23)
    (cut9_0_z_up r 3 9 h21)
    (cut9_2_z_up r 3 0 h22)
    (cut9_6_z_up r 3 2 h24)
    (cut0_3_9_6s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut0_2_9_us r 0 h13)
    (cut0_6_9_us r 2 h9)
    (cut2_3_z_6s r 0 h11)
    (cut2_9_z_us r 0 3 h15)
    (cut2_0_z_9s r 0 h12)
    (cut2_6_z_us r 0 2 h18)
    (cut6_3_z_us r 2 6 h19)
    (cut6_9_z_us r 2 3 h14)
    (cut6_0_z_9s r 2 h8)
    (cut6_2_z_us r 2 0 h20)

theorem seed27872 (r : Model) : Yes (asgn r) (seeds 27872) :=
  moveClause r 27872 (sparseMask 0x1f00cd01c003bd03e204c504ea07f3080708560913092f09690a5d0aa10b1130a130a731533157317b3183326334233425) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq6974 r) rfl
  let h6 := neg h (eq6973 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6637 r) rfl
  let h9 := neg h (eq6633 r) rfl
  let h10 := neg h (eq6615 r) rfl
  let h11 := neg h (eq6613 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 0 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h7)
    (cut3_0_7_9s r h5)
    (cut3_2_7_us r 0 h10)
    (cut3_7_z_us r 7 2 h17)
    (cut9_3_z_up r 3 7 h23)
    (cut9_0_z_up r 3 9 h21)
    (cut9_2_z_up r 3 0 h22)
    (cut9_7_z_up r 3 2 h24)
    (cut0_3_9_7s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut0_2_9_us r 0 h13)
    (cut0_7_9_us r 2 h9)
    (cut2_3_z_7s r 0 h11)
    (cut2_9_z_us r 0 3 h15)
    (cut2_0_z_9s r 0 h12)
    (cut2_7_z_us r 0 2 h18)
    (cut7_3_z_us r 2 7 h19)
    (cut7_9_z_us r 2 3 h14)
    (cut7_0_z_9s r 2 h8)
    (cut7_2_z_us r 2 0 h20)

theorem seed27873 (r : Model) : Yes (asgn r) (seeds 27873) :=
  moveClause r 27873 (sparseMask 0x1f00d101aa01c003d103e204d904ea08a108b308f60913092f096e0a5d0aa90b1130a130a73191319531b7327b34633465) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7006 r) rfl
  let h6 := neg h (eq7005 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6663 r) rfl
  let h9 := neg h (eq6646 r) rfl
  let h10 := neg h (eq6644 r) rfl
  let h11 := neg h (eq6527 r) rfl
  let h12 := neg h (eq6524 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 9 0 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h7)
    (cut3_0_8_9s r h5)
    (cut3_2_8_us r 0 h9)
    (cut3_8_z_us r 8 2 h15)
    (cut9_3_z_up r 3 8 h22)
    (cut9_0_z_up r 3 9 h20)
    (cut9_2_z_up r 3 0 h21)
    (cut9_8_z_up r 3 2 h23)
    (cut0_3_9_8s r h6)
    (cut0_9_z_us r 9 3 h14)
    (cut0_2_9_us r 0 h12)
    (cut0_8_9_us r 2 h8)
    (cut2_3_z_8s r 0 h10)
    (cut2_9_z_us r 0 3 h13)
    (cut2_0_z_9s r 0 h11)
    (cut2_8_z_us r 0 2 h16)
    (cut8_3_z_us r 2 8 h17)
    (cut8_9_z_up r 2 3 h24)
    (cut8_0_z_9p r 2 h19)
    (cut8_2_z_us r 2 0 h18)

theorem seed27874 (r : Model) : Yes (asgn r) (seeds 27874) :=
  moveClause r 27874 (sparseMask 0x1f00c501c0049704ea059905ec066d068506d00913094b09570b110b230b4d30c730c930fd3105322f3231323933233325) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq6846 r) rfl
  let h6 := neg h (eq6845 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 3 9 0 4 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_5_us r 3 h7)
    (cut3_0_5_9s r h5)
    (cut3_4_5_us r 0 h9)
    (cut3_5_z_us r 5 4 h18)
    (cut9_3_z_up r 3 5 h22)
    (cut9_0_z_up r 3 9 h21)
    (cut9_4_z_up r 3 0 h23)
    (cut9_5_z_up r 3 4 h24)
    (cut0_3_9_5s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut0_4_9_us r 0 h13)
    (cut0_5_9_us r 4 h11)
    (cut4_3_z_5s r 0 h8)
    (cut4_9_z_us r 0 3 h15)
    (cut4_0_z_9s r 0 h12)
    (cut4_5_z_us r 0 4 h17)
    (cut5_3_z_us r 4 5 h20)
    (cut5_9_z_us r 4 3 h14)
    (cut5_0_z_9s r 4 h10)
    (cut5_4_z_us r 4 0 h19)

theorem seed27875 (r : Model) : Yes (asgn r) (seeds 27875) :=
  moveClause r 27875 (sparseMask 0x1f00c901c004af04ea05b105ec0745075b079e0913094b09610b110b230b5930c730c9313d314532413243324d33b533b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1454 r) rfl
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
  fiveTestAlt r.q 3 9 0 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h7)
    (cut3_0_6_9s r h5)
    (cut3_4_6_us r 0 h9)
    (cut3_6_z_us r 6 4 h18)
    (cut9_3_z_up r 3 6 h22)
    (cut9_0_z_up r 3 9 h21)
    (cut9_4_z_up r 3 0 h23)
    (cut9_6_z_up r 3 4 h24)
    (cut0_3_9_6s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut0_4_9_us r 0 h13)
    (cut0_6_9_us r 4 h11)
    (cut4_3_z_6s r 0 h8)
    (cut4_9_z_us r 0 3 h15)
    (cut4_0_z_9s r 0 h12)
    (cut4_6_z_us r 0 4 h17)
    (cut6_3_z_us r 4 6 h20)
    (cut6_9_z_us r 4 3 h14)
    (cut6_0_z_9s r 4 h10)
    (cut6_4_z_us r 4 0 h19)

theorem seed27876 (r : Model) : Yes (asgn r) (seeds 27876) :=
  moveClause r 27876 (sparseMask 0x1f00cd01c004c504ea05c705ec0807081b08560913094b09690b110b230b6330c730c9317b318332553257326334233425) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6974 r) rfl
  let h6 := neg h (eq6973 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6637 r) rfl
  let h11 := neg h (eq6633 r) rfl
  let h12 := neg h (eq6544 r) rfl
  let h13 := neg h (eq6543 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 0 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h7)
    (cut3_0_7_9s r h5)
    (cut3_4_7_us r 0 h9)
    (cut3_7_z_us r 7 4 h18)
    (cut9_3_z_up r 3 7 h22)
    (cut9_0_z_up r 3 9 h21)
    (cut9_4_z_up r 3 0 h23)
    (cut9_7_z_up r 3 4 h24)
    (cut0_3_9_7s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut0_4_9_us r 0 h13)
    (cut0_7_9_us r 4 h11)
    (cut4_3_z_7s r 0 h8)
    (cut4_9_z_us r 0 3 h15)
    (cut4_0_z_9s r 0 h12)
    (cut4_7_z_us r 0 4 h17)
    (cut7_3_z_us r 4 7 h20)
    (cut7_9_z_us r 4 3 h14)
    (cut7_0_z_9s r 4 h10)
    (cut7_4_z_us r 4 0 h19)

theorem seed27877 (r : Model) : Yes (asgn r) (seeds 27877) :=
  moveClause r 27877 (sparseMask 0x1f00c901c004af04ea069b06d006e7076f079e0913095709610b110b8130fd31053145323332453247324d334733b533b7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq6919 r) rfl
  let h6 := neg h (eq6918 r) rfl
  let h7 := neg h (eq6863 r) rfl
  let h8 := neg h (eq6738 r) rfl
  let h9 := neg h (eq6735 r) rfl
  let h10 := neg h (eq6734 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6574 r) rfl
  let h14 := neg h (eq6570 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1163 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 3 9 0 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h8)
    (cut3_0_6_9s r h5)
    (cut3_5_6_us r 0 h10)
    (cut3_6_z_5s r 6 h11)
    (cut9_3_z_up r 3 6 h22)
    (cut9_0_z_up r 3 9 h21)
    (cut9_5_z_up r 3 0 h23)
    (cut9_6_z_up r 3 5 h24)
    (cut0_3_9_6s r h6)
    (cut0_9_z_us r 9 3 h17)
    (cut0_5_9_us r 0 h14)
    (cut0_6_9_5s r h7)
    (cut5_3_z_6s r 0 h9)
    (cut5_9_z_us r 0 3 h16)
    (cut5_0_z_9s r 0 h13)
    (cut5_6_z_us r 0 5 h18)
    (cut6_3_z_us r 5 6 h20)
    (cut6_9_z_us r 5 3 h15)
    (cut6_0_z_9s r 5 h12)
    (cut6_5_z_us r 5 0 h19)

theorem seed27878 (r : Model) : Yes (asgn r) (seeds 27878) :=
  moveClause r 27878 (sparseMask 0x1f00c501c004af04ea0609069b06d0076f079e091309610b110bc7313d3145323332393245324733233325334933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq774 r) rfl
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
  fiveTestAlt r.q 3 9 0 6 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_5_us r 3 h12)
    (cut3_0_5_9s r h8)
    (cut3_6_5_us r 0 h13)
    (cut3_5_z_6s r 5 h11)
    (cut9_3_z_up r 3 5 h22)
    (cut9_0_z_up r 3 9 h21)
    (cut9_6_z_up r 3 0 h24)
    (cut9_5_z_up r 3 6 h23)
    (cut0_3_9_5s r h9)
    (cut0_9_z_us r 9 3 h17)
    (cut0_6_9_us r 0 h15)
    (cut0_5_9_6s r h6)
    (cut6_3_z_us r 0 5 h20)
    (cut6_9_z_us r 0 3 h16)
    (cut6_0_z_9s r 0 h14)
    (cut6_5_z_us r 0 6 h19)
    (cut5_3_6_us r 5 h10)
    (cut5_9_6_us r 3 h7)
    (cut5_0_6_9s r h5)
    (cut5_6_z_us r 6 0 h18)

theorem seed27879 (r : Model) : Yes (asgn r) (seeds 27879) :=
  moveClause r 27879 (sparseMask 0x1f00c501c004c504ea060f06af06d0082d0856091309690b110c0b317b3183323532393259325b33233325335b343b343d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6986 r) rfl
  let h6 := neg h (eq6985 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6846 r) rfl
  let h9 := neg h (eq6845 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq6637 r) rfl
  let h15 := neg h (eq6633 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1163 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 0 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_5_us r 3 h12)
    (cut3_0_5_9s r h8)
    (cut3_7_5_us r 0 h13)
    (cut3_5_z_7s r 5 h11)
    (cut9_3_z_up r 3 5 h22)
    (cut9_0_z_up r 3 9 h21)
    (cut9_7_z_up r 3 0 h24)
    (cut9_5_z_up r 3 7 h23)
    (cut0_3_9_5s r h9)
    (cut0_9_z_us r 9 3 h17)
    (cut0_7_9_us r 0 h15)
    (cut0_5_9_7s r h6)
    (cut7_3_z_us r 0 5 h20)
    (cut7_9_z_us r 0 3 h16)
    (cut7_0_z_9s r 0 h14)
    (cut7_5_z_us r 0 7 h19)
    (cut5_3_7_us r 5 h10)
    (cut5_9_7_us r 3 h7)
    (cut5_0_7_9s r h5)
    (cut5_7_z_us r 7 0 h18)

theorem seed27880 (r : Model) : Yes (asgn r) (seeds 27880) :=
  moveClause r 27880 (sparseMask 0x1f00c901c004c504ea06ed0781079e083d0856091309690b110c0b317b31833249324d325d325f33b533b733e334473449) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6992 r) rfl
  let h6 := neg h (eq6991 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6919 r) rfl
  let h9 := neg h (eq6918 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6738 r) rfl
  let h13 := neg h (eq6736 r) rfl
  let h14 := neg h (eq6637 r) rfl
  let h15 := neg h (eq6633 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1163 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 0 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_6_us r 3 h12)
    (cut3_0_6_9s r h8)
    (cut3_7_6_us r 0 h13)
    (cut3_6_z_7s r 6 h11)
    (cut9_3_z_up r 3 6 h22)
    (cut9_0_z_up r 3 9 h21)
    (cut9_7_z_up r 3 0 h24)
    (cut9_6_z_up r 3 7 h23)
    (cut0_3_9_6s r h9)
    (cut0_9_z_us r 9 3 h17)
    (cut0_7_9_us r 0 h15)
    (cut0_6_9_7s r h6)
    (cut7_3_z_us r 0 6 h20)
    (cut7_9_z_us r 0 3 h16)
    (cut7_0_z_9s r 0 h14)
    (cut7_6_z_us r 0 7 h19)
    (cut6_3_7_us r 6 h10)
    (cut6_9_7_us r 3 h7)
    (cut6_0_7_9s r h5)
    (cut6_7_z_us r 7 0 h18)

theorem seed27881 (r : Model) : Yes (asgn r) (seeds 27881) :=
  moveClause r 27881 (sparseMask 0x1f00d901c0085609130969097909cd0b110c0b317b3183326532a732a932ad3459348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7028 r) rfl
  let h6 := neg h (eq7027 r) rfl
  let h7 := neg h (eq7000 r) rfl
  let h8 := neg h (eq6786 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6633 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 0 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h8)
    (cut3_0_10_9s r h5)
    (cut3_7_10_us r 0 h10)
    (cut3_10_z_7s r 10 h11)
    (cut9_3_z_10p r 3)
    (cut9_0_z_up r 3 9 h17)
    (cut9_7_z_up r 3 0 h18)
    (cut9_10_z_up r 3 7)
    (cut0_3_9_10s r h6)
    (cut0_9_z_us r 9 3 h16)
    (cut0_7_9_us r 0 h13)
    (cut0_10_9_7s r h7)
    (cut7_3_z_10s r 0 h9)
    (cut7_9_z_us r 0 3 h15)
    (cut7_0_z_9s r 0 h12)
    (cut7_10_z_us r 0 7 h14)
    (cut10_3_z_up r 7 10)
    (cut10_9_z_up r 7 3)
    (cut10_0_z_up r 7 9)
    (cut10_7_z_up r 7 0)

theorem seed27882 (r : Model) : Yes (asgn r) (seeds 27882) :=
  moveClause r 27882 (sparseMask 0x1f00c501aa01c004d904ea061506c106d008d508f60913096e0b110c4d31b732373239326f327133233325336f34733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6846 r) rfl
  let h9 := neg h (eq6845 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq6663 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 9 0 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_5_us r 3 h12)
    (cut3_0_5_9s r h8)
    (cut3_8_5_us r 0 h13)
    (cut3_5_z_8s r 5 h11)
    (cut9_3_z_up r 3 5 h21)
    (cut9_0_z_up r 3 9 h20)
    (cut9_8_z_up r 3 0 h23)
    (cut9_5_z_up r 3 8 h22)
    (cut0_3_9_5s r h9)
    (cut0_9_z_us r 9 3 h15)
    (cut0_8_9_us r 0 h14)
    (cut0_5_9_8s r h6)
    (cut8_3_z_us r 0 5 h18)
    (cut8_9_z_up r 0 3 h24)
    (cut8_0_z_9p r 0 h19)
    (cut8_5_z_us r 0 8 h17)
    (cut5_3_8_us r 5 h10)
    (cut5_9_8_us r 3 h7)
    (cut5_0_8_9s r h5)
    (cut5_8_z_us r 8 0 h16)

theorem seed27883 (r : Model) : Yes (asgn r) (seeds 27883) :=
  moveClause r 27883 (sparseMask 0x1f00c901aa01c004d904ea06f30791079e08e308f60913096e0b110c4d31b7324b324d3273327533b533b733f1347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6919 r) rfl
  let h9 := neg h (eq6918 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6738 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6663 r) rfl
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
  fiveTestAlt r.q 3 9 0 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_6_us r 3 h12)
    (cut3_0_6_9s r h8)
    (cut3_8_6_us r 0 h13)
    (cut3_6_z_8s r 6 h11)
    (cut9_3_z_up r 3 6 h21)
    (cut9_0_z_up r 3 9 h20)
    (cut9_8_z_up r 3 0 h23)
    (cut9_6_z_up r 3 8 h22)
    (cut0_3_9_6s r h9)
    (cut0_9_z_us r 9 3 h15)
    (cut0_8_9_us r 0 h14)
    (cut0_6_9_8s r h6)
    (cut8_3_z_us r 0 6 h18)
    (cut8_9_z_up r 0 3 h24)
    (cut8_0_z_9p r 0 h19)
    (cut8_6_z_us r 0 8 h17)
    (cut6_3_8_us r 6 h10)
    (cut6_9_8_us r 3 h7)
    (cut6_0_8_9s r h5)
    (cut6_8_z_us r 8 0 h16)

theorem seed27884 (r : Model) : Yes (asgn r) (seeds 27884) :=
  moveClause r 27884 (sparseMask 0x1f00d901aa01c004d608f60913096e097d09d00b110c4d31b7327d32ab32ad3489348f3491) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1216 r) rfl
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
  fiveTestAlt r.q 3 9 0 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h8)
    (cut3_0_10_9s r h5)
    (cut3_8_10_us r 0 h9)
    (cut3_10_z_8s r 10 h10)
    (cut9_3_z_10p r 3)
    (cut9_0_z_up r 3 9 h14)
    (cut9_8_z_up r 3 0 h16)
    (cut9_10_z_up r 3 8)
    (cut0_3_9_10s r h6)
    (cut0_9_z_us r 9 3 h12)
    (cut0_8_9_us r 0 h11)
    (cut0_10_9_8s r h7)
    (cut8_3_z_10p r 0 h15)
    (cut8_9_z_up r 0 3 h17)
    (cut8_0_z_9p r 0 h13)
    (cut8_10_z_up r 0 8 h18)
    (cut10_3_z_up r 8 10)
    (cut10_9_z_up r 8 3)
    (cut10_0_z_up r 8 9)
    (cut10_8_z_up r 8 0)

theorem seed27885 (r : Model) : Yes (asgn r) (seeds 27885) :=
  moveClause r 27885 (sparseMask 0x5500c5014501c002d4049704ea0625066d06d00913092109570a4f0b110b8130733079309f30a531d731db3239351f3521) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7100 r) rfl
  let h6 := neg h (eq7099 r) rfl
  let h7 := neg h (eq6728 r) rfl
  let h8 := neg h (eq6681 r) rfl
  let h9 := neg h (eq6679 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6523 r) rfl
  let h12 := neg h (eq6504 r) rfl
  let h13 := neg h (eq6501 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 3 9 1 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_5_us r 3 h7)
    (cut3_1_5_9s r h5)
    (cut3_0_5_us r 1 h12)
    (cut3_5_z_us r 5 0 h17)
    (cut9_3_z_up r 3 5 h23)
    (cut9_1_z_up r 3 9 h22)
    (cut9_0_z_up r 3 1 h21)
    (cut9_5_z_up r 3 0 h24)
    (cut1_3_9_5s r h6)
    (cut1_9_z_us r 9 3 h15)
    (cut1_0_9_us r 1 h10)
    (cut1_5_9_us r 0 h9)
    (cut0_3_z_5s r 1 h13)
    (cut0_9_z_us r 1 3 h16)
    (cut0_1_z_9s r 1 h11)
    (cut0_5_z_us r 1 0 h18)
    (cut5_3_z_us r 0 5 h19)
    (cut5_9_z_us r 0 3 h14)
    (cut5_1_z_9s r 0 h8)
    (cut5_0_z_us r 0 1 h20)

theorem seed27886 (r : Model) : Yes (asgn r) (seeds 27886) :=
  moveClause r 27886 (sparseMask 0x5500c9016d01c002d404af04ea07030745079e0913092109610a4f0b110bc7307f3085309f30a531df31e3324d36273629) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7232 r) rfl
  let h6 := neg h (eq7231 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6685 r) rfl
  let h9 := neg h (eq6683 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6523 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 3 9 1 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h7)
    (cut3_1_6_9s r h5)
    (cut3_0_6_us r 1 h12)
    (cut3_6_z_us r 6 0 h17)
    (cut9_3_z_up r 3 6 h23)
    (cut9_1_z_up r 3 9 h22)
    (cut9_0_z_up r 3 1 h21)
    (cut9_6_z_up r 3 0 h24)
    (cut1_3_9_6s r h6)
    (cut1_9_z_us r 9 3 h15)
    (cut1_0_9_us r 1 h10)
    (cut1_6_9_us r 0 h9)
    (cut0_3_z_6s r 1 h13)
    (cut0_9_z_us r 1 3 h16)
    (cut0_1_z_9s r 1 h11)
    (cut0_6_z_us r 1 0 h18)
    (cut6_3_z_us r 0 6 h19)
    (cut6_9_z_us r 0 3 h14)
    (cut6_1_z_9s r 0 h8)
    (cut6_0_z_us r 0 1 h20)

theorem seed27887 (r : Model) : Yes (asgn r) (seeds 27887) :=
  moveClause r 27887 (sparseMask 0x5500cd018f01c002d404c504ea07cb080708560913092109690a4f0b110c0b308b3091309f30a531e731eb3263372b372d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7362 r) rfl
  let h6 := neg h (eq7361 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6523 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 1 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h7)
    (cut3_1_7_9s r h5)
    (cut3_0_7_us r 1 h12)
    (cut3_7_z_us r 7 0 h17)
    (cut9_3_z_up r 3 7 h23)
    (cut9_1_z_up r 3 9 h22)
    (cut9_0_z_up r 3 1 h21)
    (cut9_7_z_up r 3 0 h24)
    (cut1_3_9_7s r h6)
    (cut1_9_z_us r 9 3 h15)
    (cut1_0_9_us r 1 h10)
    (cut1_7_9_us r 0 h9)
    (cut0_3_z_7s r 1 h13)
    (cut0_9_z_us r 1 3 h16)
    (cut0_1_z_9s r 1 h11)
    (cut0_7_z_us r 1 0 h18)
    (cut7_3_z_us r 0 7 h19)
    (cut7_9_z_us r 0 3 h14)
    (cut7_1_z_9s r 0 h8)
    (cut7_0_z_us r 0 1 h20)

theorem seed27888 (r : Model) : Yes (asgn r) (seeds 27888) :=
  moveClause r 27888 (sparseMask 0x5500d101ab01c002c202d404d904ea087d08b308f609130921096e0a4f0b110c4d3097309d309f30a531ef327b38033805) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7470 r) rfl
  let h6 := neg h (eq7469 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6526 r) rfl
  let h10 := neg h (eq6523 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 9 1 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h7)
    (cut3_1_8_9s r h5)
    (cut3_0_8_us r 1 h11)
    (cut3_8_z_us r 8 0 h15)
    (cut9_3_z_up r 3 8 h22)
    (cut9_1_z_up r 3 9 h21)
    (cut9_0_z_up r 3 1 h19)
    (cut9_8_z_up r 3 0 h23)
    (cut1_3_9_8s r h6)
    (cut1_9_z_us r 9 3 h13)
    (cut1_0_9_us r 1 h9)
    (cut1_8_9_us r 0 h8)
    (cut0_3_z_8s r 1 h12)
    (cut0_9_z_us r 1 3 h14)
    (cut0_1_z_9s r 1 h10)
    (cut0_8_z_us r 1 0 h16)
    (cut8_3_z_us r 0 8 h17)
    (cut8_9_z_up r 0 3 h24)
    (cut8_1_z_9p r 0 h20)
    (cut8_0_z_us r 0 1 h18)

theorem seed27889 (r : Model) : Yes (asgn r) (seeds 27889) :=
  moveClause r 27889 (sparseMask 0x5500c502d4038f03e2049704ea0655066d06d00921092f095709e30a8b0b1130d130d531d731db3239327f3281351f3521) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7100 r) rfl
  let h6 := neg h (eq7099 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6550 r) rfl
  let h13 := neg h (eq6548 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 3 9 1 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_5_us r 3 h9)
    (cut3_1_5_9s r h5)
    (cut3_2_5_us r 1 h12)
    (cut3_5_z_us r 5 2 h17)
    (cut9_3_z_up r 3 5 h23)
    (cut9_1_z_up r 3 9 h21)
    (cut9_2_z_up r 3 1 h22)
    (cut9_5_z_up r 3 2 h24)
    (cut1_3_9_5s r h6)
    (cut1_9_z_us r 9 3 h16)
    (cut1_2_9_us r 1 h8)
    (cut1_5_9_us r 2 h11)
    (cut2_3_z_5s r 1 h13)
    (cut2_9_z_us r 1 3 h15)
    (cut2_1_z_9s r 1 h7)
    (cut2_5_z_us r 1 2 h18)
    (cut5_3_z_us r 2 5 h19)
    (cut5_9_z_us r 2 3 h14)
    (cut5_1_z_9s r 2 h10)
    (cut5_2_z_us r 2 1 h20)

theorem seed27890 (r : Model) : Yes (asgn r) (seeds 27890) :=
  moveClause r 27890 (sparseMask 0x5500c902d403a703e204af04ea072f0745079e0921092f096109e30a970b113113311731df31e3324d327f328136273629) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7232 r) rfl
  let h6 := neg h (eq7231 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 3 9 1 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h9)
    (cut3_1_6_9s r h5)
    (cut3_2_6_us r 1 h12)
    (cut3_6_z_us r 6 2 h17)
    (cut9_3_z_up r 3 6 h23)
    (cut9_1_z_up r 3 9 h21)
    (cut9_2_z_up r 3 1 h22)
    (cut9_6_z_up r 3 2 h24)
    (cut1_3_9_6s r h6)
    (cut1_9_z_us r 9 3 h16)
    (cut1_2_9_us r 1 h8)
    (cut1_6_9_us r 2 h11)
    (cut2_3_z_6s r 1 h13)
    (cut2_9_z_us r 1 3 h15)
    (cut2_1_z_9s r 1 h7)
    (cut2_6_z_us r 1 2 h18)
    (cut6_3_z_us r 2 6 h19)
    (cut6_9_z_us r 2 3 h14)
    (cut6_1_z_9s r 2 h10)
    (cut6_2_z_us r 2 1 h20)

theorem seed27891 (r : Model) : Yes (asgn r) (seeds 27891) :=
  moveClause r 27891 (sparseMask 0x5500cd02d403bd03e204c504ea07f3080708560921092f096909e30aa10b113153315731e731eb3263327f3281372b372d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7362 r) rfl
  let h6 := neg h (eq7361 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 1 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h9)
    (cut3_1_7_9s r h5)
    (cut3_2_7_us r 1 h12)
    (cut3_7_z_us r 7 2 h17)
    (cut9_3_z_up r 3 7 h23)
    (cut9_1_z_up r 3 9 h21)
    (cut9_2_z_up r 3 1 h22)
    (cut9_7_z_up r 3 2 h24)
    (cut1_3_9_7s r h6)
    (cut1_9_z_us r 9 3 h16)
    (cut1_2_9_us r 1 h8)
    (cut1_7_9_us r 2 h11)
    (cut2_3_z_7s r 1 h13)
    (cut2_9_z_us r 1 3 h15)
    (cut2_1_z_9s r 1 h7)
    (cut2_7_z_us r 1 2 h18)
    (cut7_3_z_us r 2 7 h19)
    (cut7_9_z_us r 2 3 h14)
    (cut7_1_z_9s r 2 h10)
    (cut7_2_z_us r 2 1 h20)

theorem seed27892 (r : Model) : Yes (asgn r) (seeds 27892) :=
  moveClause r 27892 (sparseMask 0x5500d902d403e20921092f099d09a909e30ab30b1131f731fd3201327f328132ad38a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1371 r) rfl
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
  fiveTestAlt r.q 3 9 1 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h7)
    (cut3_1_10_9s r h5)
    (cut3_2_10_us r 1 h10)
    (cut3_10_z_us r 10 2 h13)
    (cut9_3_z_10p r 3)
    (cut9_1_z_up r 3 9 h17)
    (cut9_2_z_up r 3 1 h18)
    (cut9_10_z_up r 3 2)
    (cut1_3_9_10s r h6)
    (cut1_9_z_us r 9 3 h16)
    (cut1_2_9_us r 1 h9)
    (cut1_10_9_us r 2 h12)
    (cut2_3_z_10s r 1 h11)
    (cut2_9_z_us r 1 3 h15)
    (cut2_1_z_9s r 1 h8)
    (cut2_10_z_us r 1 2 h14)
    (cut10_3_z_up r 2 10)
    (cut10_9_z_up r 2 3)
    (cut10_1_z_up r 2 9)
    (cut10_2_z_up r 2 1)

theorem seed27893 (r : Model) : Yes (asgn r) (seeds 27893) :=
  moveClause r 27893 (sparseMask 0x5500c902d404af04ea05b105ec0745075b079e0921094b09610a0d0b110b5931cf31d331df31e332413243324d36273629) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7232 r) rfl
  let h6 := neg h (eq7231 r) rfl
  let h7 := neg h (eq6738 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6677 r) rfl
  let h13 := neg h (eq6675 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 3 9 1 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h7)
    (cut3_1_6_9s r h5)
    (cut3_4_6_us r 1 h9)
    (cut3_6_z_us r 6 4 h18)
    (cut9_3_z_up r 3 6 h22)
    (cut9_1_z_up r 3 9 h21)
    (cut9_4_z_up r 3 1 h23)
    (cut9_6_z_up r 3 4 h24)
    (cut1_3_9_6s r h6)
    (cut1_9_z_us r 9 3 h16)
    (cut1_4_9_us r 1 h13)
    (cut1_6_9_us r 4 h11)
    (cut4_3_z_6s r 1 h8)
    (cut4_9_z_us r 1 3 h15)
    (cut4_1_z_9s r 1 h12)
    (cut4_6_z_us r 1 4 h17)
    (cut6_3_z_us r 4 6 h20)
    (cut6_9_z_us r 4 3 h14)
    (cut6_1_z_9s r 4 h10)
    (cut6_4_z_us r 4 1 h19)

theorem seed27894 (r : Model) : Yes (asgn r) (seeds 27894) :=
  moveClause r 27894 (sparseMask 0x5500cd02d404c504ea05c705ec0807081b08560921094b09690a0d0b110b6331cf31d331e731eb325532573263372b372d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7362 r) rfl
  let h6 := neg h (eq7361 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6677 r) rfl
  let h13 := neg h (eq6675 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 1 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h7)
    (cut3_1_7_9s r h5)
    (cut3_4_7_us r 1 h9)
    (cut3_7_z_us r 7 4 h18)
    (cut9_3_z_up r 3 7 h22)
    (cut9_1_z_up r 3 9 h21)
    (cut9_4_z_up r 3 1 h23)
    (cut9_7_z_up r 3 4 h24)
    (cut1_3_9_7s r h6)
    (cut1_9_z_us r 9 3 h16)
    (cut1_4_9_us r 1 h13)
    (cut1_7_9_us r 4 h11)
    (cut4_3_z_7s r 1 h8)
    (cut4_9_z_us r 1 3 h15)
    (cut4_1_z_9s r 1 h12)
    (cut4_7_z_us r 1 4 h17)
    (cut7_3_z_us r 4 7 h20)
    (cut7_9_z_us r 4 3 h14)
    (cut7_1_z_9s r 4 h10)
    (cut7_4_z_us r 4 1 h19)

theorem seed27895 (r : Model) : Yes (asgn r) (seeds 27895) :=
  moveClause r 27895 (sparseMask 0x5500d102c202d404d904ea05db05ec08b308c508f60921094b096e0a0d0b110b6b31cf31d331ef326b326d327b38033805) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7470 r) rfl
  let h6 := neg h (eq7469 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1191 r) rfl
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
  fiveTestAlt r.q 3 9 1 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h7)
    (cut3_1_8_9s r h5)
    (cut3_4_8_us r 1 h9)
    (cut3_8_z_us r 8 4 h16)
    (cut9_3_z_up r 3 8 h21)
    (cut9_1_z_up r 3 9 h20)
    (cut9_4_z_up r 3 1 h22)
    (cut9_8_z_up r 3 4 h23)
    (cut1_3_9_8s r h6)
    (cut1_9_z_us r 9 3 h14)
    (cut1_4_9_us r 1 h12)
    (cut1_8_9_us r 4 h10)
    (cut4_3_z_8s r 1 h8)
    (cut4_9_z_us r 1 3 h13)
    (cut4_1_z_9s r 1 h11)
    (cut4_8_z_us r 1 4 h15)
    (cut8_3_z_us r 4 8 h18)
    (cut8_9_z_up r 4 3 h24)
    (cut8_1_z_9p r 4 h19)
    (cut8_4_z_us r 4 1 h17)

theorem seed27896 (r : Model) : Yes (asgn r) (seeds 27896) :=
  moveClause r 27896 (sparseMask 0x5500d902d405ec0921094b09a909b50a0d0b110b7531cf31d331f7329b329d32ad38a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7550 r) rfl
  let h6 := neg h (eq7549 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 3 9 1 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h7)
    (cut3_1_10_9s r h5)
    (cut3_4_10_us r 1 h9)
    (cut3_10_z_us r 10 4 h14)
    (cut9_3_z_10p r 3)
    (cut9_1_z_up r 3 9 h17)
    (cut9_4_z_up r 3 1 h18)
    (cut9_10_z_up r 3 4)
    (cut1_3_9_10s r h6)
    (cut1_9_z_us r 9 3 h16)
    (cut1_4_9_us r 1 h12)
    (cut1_10_9_us r 4 h10)
    (cut4_3_z_10s r 1 h8)
    (cut4_9_z_us r 1 3 h15)
    (cut4_1_z_9s r 1 h11)
    (cut4_10_z_us r 1 4 h13)
    (cut10_3_z_up r 4 10)
    (cut10_9_z_up r 4 3)
    (cut10_1_z_up r 4 9)
    (cut10_4_z_up r 4 1)

theorem seed27897 (r : Model) : Yes (asgn r) (seeds 27897) :=
  moveClause r 27897 (sparseMask 0x5500c902d404af04ea069b06d006e7076f079e0921095709610a1d0b1131d731db31e3323332453247324d352736273629) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7232 r) rfl
  let h6 := neg h (eq7231 r) rfl
  let h7 := neg h (eq7103 r) rfl
  let h8 := neg h (eq6738 r) rfl
  let h9 := neg h (eq6735 r) rfl
  let h10 := neg h (eq6734 r) rfl
  let h11 := neg h (eq6725 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6681 r) rfl
  let h14 := neg h (eq6679 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 3 9 1 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h8)
    (cut3_1_6_9s r h5)
    (cut3_5_6_us r 1 h10)
    (cut3_6_z_5s r 6 h11)
    (cut9_3_z_up r 3 6 h22)
    (cut9_1_z_up r 3 9 h21)
    (cut9_5_z_up r 3 1 h23)
    (cut9_6_z_up r 3 5 h24)
    (cut1_3_9_6s r h6)
    (cut1_9_z_us r 9 3 h17)
    (cut1_5_9_us r 1 h14)
    (cut1_6_9_5s r h7)
    (cut5_3_z_6s r 1 h9)
    (cut5_9_z_us r 1 3 h16)
    (cut5_1_z_9s r 1 h13)
    (cut5_6_z_us r 1 5 h18)
    (cut6_3_z_us r 5 6 h20)
    (cut6_9_z_us r 5 3 h15)
    (cut6_1_z_9s r 5 h12)
    (cut6_5_z_us r 5 1 h19)

theorem seed27898 (r : Model) : Yes (asgn r) (seeds 27898) :=
  moveClause r 27898 (sparseMask 0x5500c902d404c504ea06ed0781079e083d0856092109690a370b1131e731eb3249324d325d325f33e33627362937373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq7232 r) rfl
  let h8 := neg h (eq7231 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6738 r) rfl
  let h13 := neg h (eq6736 r) rfl
  let h14 := neg h (eq6689 r) rfl
  let h15 := neg h (eq6687 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 1 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_6_us r 3 h12)
    (cut3_1_6_9s r h7)
    (cut3_7_6_us r 1 h13)
    (cut3_6_z_7s r 6 h11)
    (cut9_3_z_up r 3 6 h22)
    (cut9_1_z_up r 3 9 h21)
    (cut9_7_z_up r 3 1 h24)
    (cut9_6_z_up r 3 7 h23)
    (cut1_3_9_6s r h8)
    (cut1_9_z_us r 9 3 h17)
    (cut1_7_9_us r 1 h15)
    (cut1_6_9_7s r h6)
    (cut7_3_z_us r 1 6 h20)
    (cut7_9_z_us r 1 3 h16)
    (cut7_1_z_9s r 1 h14)
    (cut7_6_z_us r 1 7 h19)
    (cut6_3_7_us r 6 h10)
    (cut6_9_7_us r 3 h9)
    (cut6_1_7_9s r h5)
    (cut6_7_z_us r 7 1 h18)

theorem seed27899 (r : Model) : Yes (asgn r) (seeds 27899) :=
  moveClause r 27899 (sparseMask 0x5500c902c202d404d904ea06f30791079e08e308f60921096e0a410b1131ef324b324d3273327533f136273629380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7476 r) rfl
  let h6 := neg h (eq7475 r) rfl
  let h7 := neg h (eq7232 r) rfl
  let h8 := neg h (eq7231 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6738 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq6691 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 9 1 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_6_us r 3 h12)
    (cut3_1_6_9s r h7)
    (cut3_8_6_us r 1 h13)
    (cut3_6_z_8s r 6 h11)
    (cut9_3_z_up r 3 6 h21)
    (cut9_1_z_up r 3 9 h20)
    (cut9_8_z_up r 3 1 h23)
    (cut9_6_z_up r 3 8 h22)
    (cut1_3_9_6s r h8)
    (cut1_9_z_us r 9 3 h15)
    (cut1_8_9_us r 1 h14)
    (cut1_6_9_8s r h6)
    (cut8_3_z_us r 1 6 h18)
    (cut8_9_z_up r 1 3 h24)
    (cut8_1_z_9p r 1 h19)
    (cut8_6_z_us r 1 8 h17)
    (cut6_3_8_us r 6 h10)
    (cut6_9_8_us r 3 h9)
    (cut6_1_8_9s r h5)
    (cut6_8_z_us r 8 1 h16)

theorem seed27900 (r : Model) : Yes (asgn r) (seeds 27900) :=
  moveClause r 27900 (sparseMask 0x5500cd02ae02c202d404d904ea07bb084b085608ef08f609210968096e0a410b1131ef3261326332773279372b372d3813) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7362 r) rfl
  let h7 := neg h (eq7361 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6691 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 9 1 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_7_us r 3 h10)
    (cut3_1_7_9s r h6)
    (cut3_8_7_us r 1 h11)
    (cut3_7_z_8s r 7 h9)
    (cut9_3_z_up r 3 7 h20)
    (cut9_1_z_up r 3 9 h19)
    (cut9_8_z_up r 3 1 h22)
    (cut9_7_z_up r 3 8 h21)
    (cut1_3_9_7s r h7)
    (cut1_9_z_us r 9 3 h13)
    (cut1_8_9_us r 1 h12)
    (cut1_7_9_8s r h5)
    (cut8_3_z_us r 1 7 h16)
    (cut8_9_z_up r 1 3 h24)
    (cut8_1_z_9p r 1 h18)
    (cut8_7_z_us r 1 8 h15)
    (cut7_3_8_us r 7 h8)
    (cut7_9_8_up r 3 h23)
    (cut7_1_8_9p r h17)
    (cut7_8_z_us r 8 1 h14)

theorem seed27901 (r : Model) : Yes (asgn r) (seeds 27901) :=
  moveClause r 27901 (sparseMask 0x5500c502d404ea0621092109bf0a4d0b1131f73239323b329f32a1339b351f352138ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq7100 r) rfl
  let h8 := neg h (eq7099 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 3 9 1 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_5_us r 3 h13)
    (cut3_1_5_9s r h7)
    (cut3_10_5_us r 1 h12)
    (cut3_5_z_10s r 5 h11)
    (cut9_3_z_up r 3 5 h18)
    (cut9_1_z_up r 3 9 h17)
    (cut9_10_z_up r 3 1)
    (cut9_5_z_10p r 3)
    (cut1_3_9_5s r h8)
    (cut1_9_z_us r 9 3 h16)
    (cut1_10_9_us r 1 h14)
    (cut1_5_9_10s r h6)
    (cut10_3_z_up r 1 5)
    (cut10_9_z_up r 1 3)
    (cut10_1_z_up r 1 9)
    (cut10_5_z_up r 1 10)
    (cut5_3_10_us r 5 h10)
    (cut5_9_10_us r 3 h9)
    (cut5_1_10_9s r h5)
    (cut5_10_z_us r 10 1 h15)

theorem seed27902 (r : Model) : Yes (asgn r) (seeds 27902) :=
  moveClause r 27902 (sparseMask 0x5500c902d404ea06ff092109c70a4d0b1131f7324d324f32a332a534113627362938af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq7232 r) rfl
  let h8 := neg h (eq7231 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 3 9 1 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_6_us r 3 h13)
    (cut3_1_6_9s r h7)
    (cut3_10_6_us r 1 h12)
    (cut3_6_z_10s r 6 h11)
    (cut9_3_z_up r 3 6 h18)
    (cut9_1_z_up r 3 9 h17)
    (cut9_10_z_up r 3 1)
    (cut9_6_z_10p r 3)
    (cut1_3_9_6s r h8)
    (cut1_9_z_us r 9 3 h16)
    (cut1_10_9_us r 1 h14)
    (cut1_6_9_10s r h6)
    (cut10_3_z_up r 1 6)
    (cut10_9_z_up r 1 3)
    (cut10_1_z_up r 1 9)
    (cut10_6_z_up r 1 10)
    (cut6_3_10_us r 6 h10)
    (cut6_9_10_us r 3 h9)
    (cut6_1_10_9s r h5)
    (cut6_10_z_us r 10 1 h15)

theorem seed27903 (r : Model) : Yes (asgn r) (seeds 27903) :=
  moveClause r 27903 (sparseMask 0x5500cd02aa02d404ea07c70921096609cd0a4d0b1131f73263326532a732a9372b372d38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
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
  fiveTestAlt r.q 3 9 1 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_7_us r 3 h11)
    (cut3_1_7_9s r h6)
    (cut3_10_7_us r 1 h10)
    (cut3_7_z_10s r 7 h9)
    (cut9_3_z_up r 3 7 h17)
    (cut9_1_z_up r 3 9 h16)
    (cut9_10_z_up r 3 1)
    (cut9_7_z_10p r 3)
    (cut1_3_9_7s r h7)
    (cut1_9_z_us r 9 3 h14)
    (cut1_10_9_us r 1 h12)
    (cut1_7_9_10s r h5)
    (cut10_3_z_up r 1 7)
    (cut10_9_z_up r 1 3)
    (cut10_1_z_up r 1 9)
    (cut10_7_z_up r 1 10)
    (cut7_3_10_us r 7 h8)
    (cut7_9_10_up r 3 h18)
    (cut7_1_10_9p r h15)
    (cut7_10_z_us r 10 1 h13)

theorem seed27904 (r : Model) : Yes (asgn r) (seeds 27904) :=
  moveClause r 27904 (sparseMask 0x5500d102d404d604ea0879092109d00a4d0b1131f7327b327d32ab3803380538b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1086 r) rfl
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
  fiveTestAlt r.q 3 9 1 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_8_us r 3 h10)
    (cut3_1_8_9s r h6)
    (cut3_10_8_us r 1 h9)
    (cut3_8_z_10s r 8 h8)
    (cut9_3_z_up r 3 8 h15)
    (cut9_1_z_up r 3 9 h13)
    (cut9_10_z_up r 3 1)
    (cut9_8_z_10p r 3)
    (cut1_3_9_8s r h7)
    (cut1_9_z_us r 9 3 h12)
    (cut1_10_9_us r 1 h11)
    (cut1_8_9_10s r h5)
    (cut10_3_z_up r 1 8)
    (cut10_9_z_up r 1 3)
    (cut10_1_z_up r 1 9)
    (cut10_8_z_up r 1 10)
    (cut8_3_10_up r 8 h14)
    (cut8_9_10_up r 3)
    (cut8_1_10_9p r )
    (cut8_10_z_up r 10 1 h16)

theorem seed27905 (r : Model) : Yes (asgn r) (seeds 27905) :=
  moveClause r 27905 (sparseMask 0x9b00cd018f01c003e204c504ea07cb080708560913092f096909d10b110c0b308b309130a130a731e931ed3263376b376d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1543 r) rfl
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
  fiveTestAlt r.q 3 9 2 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h7)
    (cut3_2_7_9s r h5)
    (cut3_0_7_us r 2 h12)
    (cut3_7_z_us r 7 0 h17)
    (cut9_3_z_up r 3 7 h23)
    (cut9_2_z_up r 3 9 h22)
    (cut9_0_z_up r 3 2 h21)
    (cut9_7_z_up r 3 0 h24)
    (cut2_3_9_7s r h6)
    (cut2_9_z_us r 9 3 h15)
    (cut2_0_9_us r 2 h10)
    (cut2_7_9_us r 0 h9)
    (cut0_3_z_7s r 2 h13)
    (cut0_9_z_us r 2 3 h16)
    (cut0_2_z_9s r 2 h11)
    (cut0_7_z_us r 2 0 h18)
    (cut7_3_z_us r 0 7 h19)
    (cut7_9_z_us r 0 3 h14)
    (cut7_2_z_9s r 0 h8)
    (cut7_0_z_us r 0 2 h20)

theorem seed27906 (r : Model) : Yes (asgn r) (seeds 27906) :=
  moveClause r 27906 (sparseMask 0x9b00d101ab01c003d003e204d904ea087d08b308f60913092f096e09d10b110c4d3097309d30a130a731f1327b382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7492 r) rfl
  let h6 := neg h (eq7491 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6692 r) rfl
  let h9 := neg h (eq6527 r) rfl
  let h10 := neg h (eq6524 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1177 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 9 2 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h7)
    (cut3_2_8_9s r h5)
    (cut3_0_8_us r 2 h11)
    (cut3_8_z_us r 8 0 h15)
    (cut9_3_z_up r 3 8 h22)
    (cut9_2_z_up r 3 9 h21)
    (cut9_0_z_up r 3 2 h19)
    (cut9_8_z_up r 3 0 h23)
    (cut2_3_9_8s r h6)
    (cut2_9_z_us r 9 3 h13)
    (cut2_0_9_us r 2 h9)
    (cut2_8_9_us r 0 h8)
    (cut0_3_z_8s r 2 h12)
    (cut0_9_z_us r 2 3 h14)
    (cut0_2_z_9s r 2 h10)
    (cut0_8_z_us r 2 0 h16)
    (cut8_3_z_us r 0 8 h17)
    (cut8_9_z_up r 0 3 h24)
    (cut8_2_z_9p r 0 h20)
    (cut8_0_z_us r 0 2 h18)

theorem seed27907 (r : Model) : Yes (asgn r) (seeds 27907) :=
  moveClause r 27907 (sparseMask 0x9b00cd02af02d403e204c504ea07df080708560921092f09690a370a5f0b113151315531e931ed3263327f3281376b376d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7394 r) rfl
  let h6 := neg h (eq7393 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 2 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h9)
    (cut3_2_7_9s r h5)
    (cut3_1_7_us r 2 h12)
    (cut3_7_z_us r 7 1 h17)
    (cut9_3_z_up r 3 7 h23)
    (cut9_2_z_up r 3 9 h22)
    (cut9_1_z_up r 3 2 h21)
    (cut9_7_z_up r 3 1 h24)
    (cut2_3_9_7s r h6)
    (cut2_9_z_us r 9 3 h15)
    (cut2_1_9_us r 2 h7)
    (cut2_7_9_us r 1 h11)
    (cut1_3_z_7s r 2 h13)
    (cut1_9_z_us r 2 3 h16)
    (cut1_2_z_9s r 2 h8)
    (cut1_7_z_us r 2 1 h18)
    (cut7_3_z_us r 1 7 h19)
    (cut7_9_z_us r 1 3 h14)
    (cut7_2_z_9s r 1 h10)
    (cut7_1_z_us r 1 2 h20)

theorem seed27908 (r : Model) : Yes (asgn r) (seeds 27908) :=
  moveClause r 27908 (sparseMask 0x9b00cd03e204c504ea05c705ec0807081b0856092f094b09690a7d0b110b6331d131d531e931ed325532573263376b376d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1459 r) rfl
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
  fiveTestAlt r.q 3 9 2 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h7)
    (cut3_2_7_9s r h5)
    (cut3_4_7_us r 2 h9)
    (cut3_7_z_us r 7 4 h18)
    (cut9_3_z_up r 3 7 h22)
    (cut9_2_z_up r 3 9 h21)
    (cut9_4_z_up r 3 2 h23)
    (cut9_7_z_up r 3 4 h24)
    (cut2_3_9_7s r h6)
    (cut2_9_z_us r 9 3 h16)
    (cut2_4_9_us r 2 h13)
    (cut2_7_9_us r 4 h11)
    (cut4_3_z_7s r 2 h8)
    (cut4_9_z_us r 2 3 h15)
    (cut4_2_z_9s r 2 h12)
    (cut4_7_z_us r 2 4 h17)
    (cut7_3_z_us r 4 7 h20)
    (cut7_9_z_us r 4 3 h14)
    (cut7_2_z_9s r 4 h10)
    (cut7_4_z_us r 4 2 h19)

theorem seed27909 (r : Model) : Yes (asgn r) (seeds 27909) :=
  moveClause r 27909 (sparseMask 0x9b00d103d003e204d904ea05db05ec08b308c508f6092f094b096e0a7d0b110b6b31d131d531f1326b326d327b382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1463 r) rfl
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
  fiveTestAlt r.q 3 9 2 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h7)
    (cut3_2_8_9s r h5)
    (cut3_4_8_us r 2 h9)
    (cut3_8_z_us r 8 4 h16)
    (cut9_3_z_up r 3 8 h21)
    (cut9_2_z_up r 3 9 h20)
    (cut9_4_z_up r 3 2 h22)
    (cut9_8_z_up r 3 4 h23)
    (cut2_3_9_8s r h6)
    (cut2_9_z_us r 9 3 h14)
    (cut2_4_9_us r 2 h12)
    (cut2_8_9_us r 4 h10)
    (cut4_3_z_8s r 2 h8)
    (cut4_9_z_us r 2 3 h13)
    (cut4_2_z_9s r 2 h11)
    (cut4_8_z_us r 2 4 h15)
    (cut8_3_z_us r 4 8 h18)
    (cut8_9_z_up r 4 3 h24)
    (cut8_2_z_9p r 4 h19)
    (cut8_4_z_us r 4 2 h17)

theorem seed27910 (r : Model) : Yes (asgn r) (seeds 27910) :=
  moveClause r 27910 (sparseMask 0x9b00d103d003e204d904ea084b0856086d08ef08f6092f0969096e0aa10b1131e931ed326132773279327b377b382f3831) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7492 r) rfl
  let h6 := neg h (eq7491 r) rfl
  let h7 := neg h (eq7401 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6748 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 9 2 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h8)
    (cut3_2_8_9s r h5)
    (cut3_7_8_us r 2 h10)
    (cut3_8_z_7s r 8 h11)
    (cut9_3_z_up r 3 8 h21)
    (cut9_2_z_up r 3 9 h20)
    (cut9_7_z_up r 3 2 h22)
    (cut9_8_z_up r 3 7 h23)
    (cut2_3_9_8s r h6)
    (cut2_9_z_us r 9 3 h15)
    (cut2_7_9_us r 2 h13)
    (cut2_8_9_7s r h7)
    (cut7_3_z_8s r 2 h9)
    (cut7_9_z_us r 2 3 h14)
    (cut7_2_z_9s r 2 h12)
    (cut7_8_z_us r 2 7 h16)
    (cut8_3_z_us r 7 8 h18)
    (cut8_9_z_up r 7 3 h24)
    (cut8_2_z_9p r 7 h19)
    (cut8_7_z_us r 7 2 h17)

theorem seed27911 (r : Model) : Yes (asgn r) (seeds 27911) :=
  moveClause r 27911 (sparseMask 0x9b00cd03b803e204ea07c7092f096609cd0ab30b1131f93263326532a732a9376b376d38c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7394 r) rfl
  let h7 := neg h (eq7393 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1177 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 3 9 2 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_7_us r 3 h11)
    (cut3_2_7_9s r h6)
    (cut3_10_7_us r 2 h10)
    (cut3_7_z_10s r 7 h9)
    (cut9_3_z_up r 3 7 h17)
    (cut9_2_z_up r 3 9 h16)
    (cut9_10_z_up r 3 2)
    (cut9_7_z_10p r 3)
    (cut2_3_9_7s r h7)
    (cut2_9_z_us r 9 3 h14)
    (cut2_10_9_us r 2 h12)
    (cut2_7_9_10s r h5)
    (cut10_3_z_up r 2 7)
    (cut10_9_z_up r 2 3)
    (cut10_2_z_up r 2 9)
    (cut10_7_z_up r 2 10)
    (cut7_3_10_us r 7 h8)
    (cut7_9_10_up r 3 h18)
    (cut7_2_10_9p r h15)
    (cut7_10_z_us r 10 2 h13)

theorem seed27912 (r : Model) : Yes (asgn r) (seeds 27912) :=
  moveClause r 27912 (sparseMask 0x9b00d103e204d604ea0879092f09d00ab30b1131f9327b327d32ab382f383138c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1086 r) rfl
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
  fiveTestAlt r.q 3 9 2 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_8_us r 3 h10)
    (cut3_2_8_9s r h6)
    (cut3_10_8_us r 2 h9)
    (cut3_8_z_10s r 8 h8)
    (cut9_3_z_up r 3 8 h15)
    (cut9_2_z_up r 3 9 h13)
    (cut9_10_z_up r 3 2)
    (cut9_8_z_10p r 3)
    (cut2_3_9_8s r h7)
    (cut2_9_z_us r 9 3 h12)
    (cut2_10_9_us r 2 h11)
    (cut2_8_9_10s r h5)
    (cut10_3_z_up r 2 8)
    (cut10_9_z_up r 2 3)
    (cut10_2_z_up r 2 9)
    (cut10_8_z_up r 2 10)
    (cut8_3_10_up r 8 h14)
    (cut8_9_10_up r 3)
    (cut8_2_10_9p r )
    (cut8_10_z_up r 10 2 h16)

theorem seed27913 (r : Model) : Yes (asgn r) (seeds 27913) :=
  moveClause r 27913 (sparseMask 0xc9010f016d01c004af04ea05ec07030745079e0913094b096109fd0b110bc7307f308530c730c9324d32e732e936b336b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq137 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7302 r) rfl
  let h6 := neg h (eq7301 r) rfl
  let h7 := neg h (eq6816 r) rfl
  let h8 := neg h (eq6815 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6544 r) rfl
  let h11 := neg h (eq6543 r) rfl
  let h12 := neg h (eq6510 r) rfl
  let h13 := neg h (eq6507 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 3 9 4 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h9)
    (cut3_4_6_9s r h6)
    (cut3_0_6_us r 4 h12)
    (cut3_6_z_us r 6 0 h17)
    (cut9_3_z_up r 3 6 h22)
    (cut9_4_z_up r 3 9 h23)
    (cut9_0_z_up r 3 4 h21)
    (cut9_6_z_up r 3 0 h24)
    (cut4_3_9_6s r h5)
    (cut4_9_z_us r 9 3 h15)
    (cut4_0_9_us r 4 h10)
    (cut4_6_9_us r 0 h8)
    (cut0_3_z_6s r 4 h13)
    (cut0_9_z_us r 4 3 h16)
    (cut0_4_z_9s r 4 h11)
    (cut0_6_z_us r 4 0 h18)
    (cut6_3_z_us r 0 6 h19)
    (cut6_9_z_us r 0 3 h14)
    (cut6_4_z_9s r 0 h7)
    (cut6_0_z_us r 0 4 h20)

theorem seed27914 (r : Model) : Yes (asgn r) (seeds 27914) :=
  moveClause r 27914 (sparseMask 0xc9010f03a703e204af04ea05ec072f0745079e092f094b09610a970b110b333113311731d131d5324d32e732e936b336b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq137 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7302 r) rfl
  let h6 := neg h (eq7301 r) rfl
  let h7 := neg h (eq6816 r) rfl
  let h8 := neg h (eq6815 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq932 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 3 9 4 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h9)
    (cut3_4_6_9s r h6)
    (cut3_2_6_us r 4 h12)
    (cut3_6_z_us r 6 2 h17)
    (cut9_3_z_up r 3 6 h22)
    (cut9_4_z_up r 3 9 h23)
    (cut9_2_z_up r 3 4 h21)
    (cut9_6_z_up r 3 2 h24)
    (cut4_3_9_6s r h5)
    (cut4_9_z_us r 9 3 h15)
    (cut4_2_9_us r 4 h10)
    (cut4_6_9_us r 2 h8)
    (cut2_3_z_6s r 4 h13)
    (cut2_9_z_us r 4 3 h16)
    (cut2_4_z_9s r 4 h11)
    (cut2_6_z_us r 4 2 h18)
    (cut6_3_z_us r 2 6 h19)
    (cut6_9_z_us r 2 3 h14)
    (cut6_4_z_9s r 2 h7)
    (cut6_2_z_us r 2 4 h20)

theorem seed27915 (r : Model) : Yes (asgn r) (seeds 27915) :=
  moveClause r 27915 (sparseMask 0x40d04c504ea052105ec06af06d007b1082d0856094b095709690b110b4d32353259325b326332e332e532ed35e937a337a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7422 r) rfl
  let h6 := neg h (eq7421 r) rfl
  let h7 := neg h (eq7200 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6814 r) rfl
  let h10 := neg h (eq6813 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6745 r) rfl
  let h13 := neg h (eq6744 r) rfl
  let h14 := neg h (eq6726 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 9 4 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h11)
    (cut3_4_7_9s r h6)
    (cut3_5_7_us r 4 h13)
    (cut3_7_z_5s r 7 h14)
    (cut9_3_z_up r 3 7 h21)
    (cut9_4_z_up r 3 9 h22)
    (cut9_5_z_up r 3 4 h23)
    (cut9_7_z_up r 3 5 h24)
    (cut4_3_9_7s r h5)
    (cut4_9_z_us r 9 3 h17)
    (cut4_5_9_us r 4 h10)
    (cut4_7_9_5s r h7)
    (cut5_3_z_7s r 4 h12)
    (cut5_9_z_us r 4 3 h16)
    (cut5_4_z_9s r 4 h9)
    (cut5_7_z_us r 4 5 h18)
    (cut7_3_z_us r 5 7 h20)
    (cut7_9_z_us r 5 3 h15)
    (cut7_4_z_9s r 5 h8)
    (cut7_5_z_us r 5 4 h19)

theorem seed27916 (r : Model) : Yes (asgn r) (seeds 27916) :=
  moveClause r 27916 (sparseMask 0x41f052105ec06d0094b0957097109bf0b110b4d323b329f32a132ad32e332e535ed38cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq7202 r) rfl
  let h8 := neg h (eq6814 r) rfl
  let h9 := neg h (eq6813 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 3 9 4 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h10)
    (cut3_4_10_9s r h6)
    (cut3_5_10_us r 4 h12)
    (cut3_10_z_5s r 10 h13)
    (cut9_3_z_10p r 3)
    (cut9_4_z_up r 3 9 h17)
    (cut9_5_z_up r 3 4 h18)
    (cut9_10_z_up r 3 5)
    (cut4_3_9_10s r h5)
    (cut4_9_z_us r 9 3 h16)
    (cut4_5_9_us r 4 h9)
    (cut4_10_9_5s r h7)
    (cut5_3_z_10s r 4 h11)
    (cut5_9_z_us r 4 3 h15)
    (cut5_4_z_9s r 4 h8)
    (cut5_10_z_us r 4 5 h14)
    (cut10_3_z_up r 5 10)
    (cut10_9_z_up r 5 3)
    (cut10_4_z_up r 5 9)
    (cut10_5_z_up r 5 4)

theorem seed27917 (r : Model) : Yes (asgn r) (seeds 27917) :=
  moveClause r 27917 (sparseMask 0x40104af04ea052105ec0609069b06d0076f079e094b09610b110b59323332393245324732e732e9334935b735b936e336e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7326 r) rfl
  let h6 := neg h (eq7325 r) rfl
  let h7 := neg h (eq7176 r) rfl
  let h8 := neg h (eq7175 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6735 r) rfl
  let h13 := neg h (eq6734 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq6725 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTest r.q 3 9 4 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_5_us r 3 h14)
    (cut3_4_5_9s r h8)
    (cut3_6_5_us r 4 h15)
    (cut3_5_z_6s r 5 h13)
    (cut9_3_z_up r 3 5 h21)
    (cut9_4_z_up r 3 9 h22)
    (cut9_6_z_up r 3 4 h24)
    (cut9_5_z_up r 3 6 h23)
    (cut4_3_9_5s r h7)
    (cut4_9_z_us r 9 3 h17)
    (cut4_6_9_us r 4 h11)
    (cut4_5_9_6s r h6)
    (cut6_3_z_us r 4 5 h20)
    (cut6_9_z_us r 4 3 h16)
    (cut6_4_z_9s r 4 h10)
    (cut6_5_z_us r 4 6 h19)
    (cut5_3_6_us r 5 h12)
    (cut5_9_6_us r 3 h9)
    (cut5_4_6_9s r h5)
    (cut5_6_z_us r 6 4 h18)

theorem seed27918 (r : Model) : Yes (asgn r) (seeds 27918) :=
  moveClause r 27918 (sparseMask 0x40d04c504ea052105ec0781079e07b5083d0856094b096109690b110b593249325d325f326332e732e932ed36e737a337a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7422 r) rfl
  let h6 := neg h (eq7421 r) rfl
  let h7 := neg h (eq7327 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6747 r) rfl
  let h13 := neg h (eq6746 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 9 4 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h11)
    (cut3_4_7_9s r h6)
    (cut3_6_7_us r 4 h13)
    (cut3_7_z_6s r 7 h14)
    (cut9_3_z_up r 3 7 h21)
    (cut9_4_z_up r 3 9 h22)
    (cut9_6_z_up r 3 4 h23)
    (cut9_7_z_up r 3 6 h24)
    (cut4_3_9_7s r h5)
    (cut4_9_z_us r 9 3 h17)
    (cut4_6_9_us r 4 h10)
    (cut4_7_9_6s r h7)
    (cut6_3_z_7s r 4 h12)
    (cut6_9_z_us r 4 3 h16)
    (cut6_4_z_9s r 4 h9)
    (cut6_7_z_us r 4 6 h18)
    (cut7_3_z_us r 6 7 h20)
    (cut7_9_z_us r 6 3 h15)
    (cut7_4_z_9s r 6 h8)
    (cut7_6_z_us r 6 4 h19)

theorem seed27919 (r : Model) : Yes (asgn r) (seeds 27919) :=
  moveClause r 27919 (sparseMask 0x41304d904ea052105da05ec0791079e086908e308f6094b0961096e0b110b59324b32733275327b32e732e936e938573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq7328 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6758 r) rfl
  let h12 := neg h (eq6757 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 4 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h10)
    (cut3_4_8_9s r h6)
    (cut3_6_8_us r 4 h12)
    (cut3_8_z_6s r 8 h13)
    (cut9_3_z_up r 3 8 h19)
    (cut9_4_z_up r 3 9 h21)
    (cut9_6_z_up r 3 4 h22)
    (cut9_8_z_up r 3 6 h23)
    (cut4_3_9_8s r h5)
    (cut4_9_z_us r 9 3 h15)
    (cut4_6_9_us r 4 h9)
    (cut4_8_9_6s r h7)
    (cut6_3_z_8s r 4 h11)
    (cut6_9_z_us r 4 3 h14)
    (cut6_4_z_9s r 4 h8)
    (cut6_8_z_us r 4 6 h16)
    (cut8_3_z_us r 6 8 h18)
    (cut8_9_z_up r 6 3 h24)
    (cut8_4_z_9p r 6 h20)
    (cut8_6_z_us r 6 4 h17)

theorem seed27920 (r : Model) : Yes (asgn r) (seeds 27920) :=
  moveClause r 27920 (sparseMask 0x41304d904ea052105da05ec084b0856086d08ef08f6094b0969096e0b110b63326132773279327b32eb32ed37d738573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq7447 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6759 r) rfl
  let h13 := neg h (eq6748 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 4 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h10)
    (cut3_4_8_9s r h6)
    (cut3_7_8_us r 4 h12)
    (cut3_8_z_7s r 8 h13)
    (cut9_3_z_up r 3 8 h19)
    (cut9_4_z_up r 3 9 h21)
    (cut9_7_z_up r 3 4 h22)
    (cut9_8_z_up r 3 7 h23)
    (cut4_3_9_8s r h5)
    (cut4_9_z_us r 9 3 h15)
    (cut4_7_9_us r 4 h9)
    (cut4_8_9_7s r h7)
    (cut7_3_z_8s r 4 h11)
    (cut7_9_z_us r 4 3 h14)
    (cut7_4_z_9s r 4 h8)
    (cut7_8_z_us r 4 7 h16)
    (cut8_3_z_us r 7 8 h18)
    (cut8_9_z_up r 7 3 h24)
    (cut8_4_z_9p r 7 h20)
    (cut8_7_z_us r 7 4 h17)

theorem seed27921 (r : Model) : Yes (asgn r) (seeds 27921) :=
  moveClause r 27921 (sparseMask 0x41f052105ec0856094b0969097909cd0b110b63326532a732a932ad32eb32ed37d938cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq7448 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6784 r) rfl
  let h12 := neg h (eq6783 r) rfl
  let h13 := neg h (eq6750 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 3 9 4 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h10)
    (cut3_4_10_9s r h6)
    (cut3_7_10_us r 4 h12)
    (cut3_10_z_7s r 10 h13)
    (cut9_3_z_10p r 3)
    (cut9_4_z_up r 3 9 h17)
    (cut9_7_z_up r 3 4 h18)
    (cut9_10_z_up r 3 7)
    (cut4_3_9_10s r h5)
    (cut4_9_z_us r 9 3 h16)
    (cut4_7_9_us r 4 h9)
    (cut4_10_9_7s r h7)
    (cut7_3_z_10s r 4 h11)
    (cut7_9_z_us r 4 3 h15)
    (cut7_4_z_9s r 4 h8)
    (cut7_10_z_us r 4 7 h14)
    (cut10_3_z_up r 7 10)
    (cut10_9_z_up r 7 3)
    (cut10_4_z_up r 7 9)
    (cut10_7_z_up r 7 4)

theorem seed27922 (r : Model) : Yes (asgn r) (seeds 27922) :=
  moveClause r 27922 (sparseMask 0x40d04d904ea052105c605da05ec07bb084b085608ef08f6094b0968096e0b110b6b326132633277327932ef37a337a5387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq7422 r) rfl
  let h7 := neg h (eq7421 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq740 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 4 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_7_us r 3 h11)
    (cut3_4_7_9s r h7)
    (cut3_8_7_us r 4 h12)
    (cut3_7_z_8s r 7 h10)
    (cut9_3_z_up r 3 7 h17)
    (cut9_4_z_up r 3 9 h20)
    (cut9_8_z_up r 3 4 h22)
    (cut9_7_z_up r 3 8 h21)
    (cut4_3_9_7s r h6)
    (cut4_9_z_us r 9 3 h13)
    (cut4_8_9_us r 4 h8)
    (cut4_7_9_8s r h5)
    (cut8_3_z_us r 4 7 h16)
    (cut8_9_z_up r 4 3 h24)
    (cut8_4_z_9p r 4 h19)
    (cut8_7_z_us r 4 8 h15)
    (cut7_3_8_us r 7 h9)
    (cut7_9_8_up r 3 h23)
    (cut7_4_8_9p r h18)
    (cut7_8_z_us r 8 4 h14)

theorem seed27923 (r : Model) : Yes (asgn r) (seeds 27923) :=
  moveClause r 27923 (sparseMask 0x41f04d6052105da05ec08f6094b096e097d09d00b110b6b327d32ab32ad32ef388138cb38cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7570 r) rfl
  let h6 := neg h (eq7569 r) rfl
  let h7 := neg h (eq7532 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 3 9 4 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h9)
    (cut3_4_10_9s r h6)
    (cut3_8_10_us r 4 h10)
    (cut3_10_z_8s r 10 h11)
    (cut9_3_z_10p r 3)
    (cut9_4_z_up r 3 9 h15)
    (cut9_8_z_up r 3 4 h16)
    (cut9_10_z_up r 3 8)
    (cut4_3_9_10s r h5)
    (cut4_9_z_us r 9 3 h12)
    (cut4_8_9_us r 4 h8)
    (cut4_10_9_8s r h7)
    (cut8_3_z_10p r 4 h13)
    (cut8_9_z_up r 4 3 h17)
    (cut8_4_z_9p r 4 h14)
    (cut8_10_z_up r 4 8 h18)
    (cut10_3_z_up r 8 10)
    (cut10_9_z_up r 8 3)
    (cut10_4_z_up r 8 9)
    (cut10_8_z_up r 8 4)

theorem seed27924 (r : Model) : Yes (asgn r) (seeds 27924) :=
  moveClause r 27924 (sparseMask 0x40104ea052105ec0621094b09bf0b110b753239323b329f32a132f1339b35b735b938db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7176 r) rfl
  let h8 := neg h (eq7175 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq6728 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 3 9 4 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_5_us r 3 h14)
    (cut3_4_5_9s r h8)
    (cut3_10_5_us r 4 h13)
    (cut3_5_z_10s r 5 h12)
    (cut9_3_z_up r 3 5 h17)
    (cut9_4_z_up r 3 9 h18)
    (cut9_10_z_up r 3 4)
    (cut9_5_z_10p r 3)
    (cut4_3_9_5s r h7)
    (cut4_9_z_us r 9 3 h16)
    (cut4_10_9_us r 4 h10)
    (cut4_5_9_10s r h6)
    (cut10_3_z_up r 4 5)
    (cut10_9_z_up r 4 3)
    (cut10_4_z_up r 4 9)
    (cut10_5_z_up r 4 10)
    (cut5_3_10_us r 5 h11)
    (cut5_9_10_us r 3 h9)
    (cut5_4_10_9s r h5)
    (cut5_10_z_us r 10 4 h15)

theorem seed27925 (r : Model) : Yes (asgn r) (seeds 27925) :=
  moveClause r 27925 (sparseMask 0x40704ea052105ec06ff094b09c70b110b75324d324f32a332a532f1341136b336b538df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7302 r) rfl
  let h8 := neg h (eq7301 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6782 r) rfl
  let h12 := neg h (eq6781 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTest r.q 3 9 4 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_6_us r 3 h14)
    (cut3_4_6_9s r h8)
    (cut3_10_6_us r 4 h13)
    (cut3_6_z_10s r 6 h12)
    (cut9_3_z_up r 3 6 h17)
    (cut9_4_z_up r 3 9 h18)
    (cut9_10_z_up r 3 4)
    (cut9_6_z_10p r 3)
    (cut4_3_9_6s r h7)
    (cut4_9_z_us r 9 3 h16)
    (cut4_10_9_us r 4 h10)
    (cut4_6_9_10s r h6)
    (cut10_3_z_up r 4 6)
    (cut10_9_z_up r 4 3)
    (cut10_4_z_up r 4 9)
    (cut10_6_z_up r 4 10)
    (cut6_3_10_us r 6 h11)
    (cut6_9_10_us r 3 h9)
    (cut6_4_10_9s r h5)
    (cut6_10_z_us r 10 4 h15)

theorem seed27926 (r : Model) : Yes (asgn r) (seeds 27926) :=
  moveClause r 27926 (sparseMask 0x40d04ea052105c205ec07c7094b096609cd0b110b753263326532a732a932f137a337a538e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7422 r) rfl
  let h7 := neg h (eq7421 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1191 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 3 9 4 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_7_us r 3 h12)
    (cut3_4_7_9s r h7)
    (cut3_10_7_us r 4 h11)
    (cut3_7_z_10s r 7 h10)
    (cut9_3_z_up r 3 7 h15)
    (cut9_4_z_up r 3 9 h17)
    (cut9_10_z_up r 3 4)
    (cut9_7_z_10p r 3)
    (cut4_3_9_7s r h6)
    (cut4_9_z_us r 9 3 h14)
    (cut4_10_9_us r 4 h8)
    (cut4_7_9_10s r h5)
    (cut10_3_z_up r 4 7)
    (cut10_9_z_up r 4 3)
    (cut10_4_z_up r 4 9)
    (cut10_7_z_up r 4 10)
    (cut7_3_10_us r 7 h9)
    (cut7_9_10_up r 3 h18)
    (cut7_4_10_9p r h16)
    (cut7_10_z_us r 10 4 h13)

theorem seed27927 (r : Model) : Yes (asgn r) (seeds 27927) :=
  moveClause r 27927 (sparseMask 0x41304d604ea052105ec0879094b09d00b110b75327b327d32ab32f13857385938e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7512 r) rfl
  let h7 := neg h (eq7511 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq1191 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 3 9 4 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_8_us r 3 h11)
    (cut3_4_8_9s r h7)
    (cut3_10_8_us r 4 h10)
    (cut3_8_z_10s r 8 h9)
    (cut9_3_z_up r 3 8 h14)
    (cut9_4_z_up r 3 9 h15)
    (cut9_10_z_up r 3 4)
    (cut9_8_z_10p r 3)
    (cut4_3_9_8s r h6)
    (cut4_9_z_us r 9 3 h12)
    (cut4_10_9_us r 4 h8)
    (cut4_8_9_10s r h5)
    (cut10_3_z_up r 4 8)
    (cut10_9_z_up r 4 3)
    (cut10_4_z_up r 4 9)
    (cut10_8_z_up r 4 10)
    (cut8_3_10_up r 8 h13)
    (cut8_9_10_up r 3)
    (cut8_4_10_9p r )
    (cut8_10_z_up r 10 4 h16)

theorem seed27928 (r : Model) : Yes (asgn r) (seeds 27928) :=
  moveClause r 27928 (sparseMask 0xc9013d02f303a703e204af04ea06d00745079e095709610a970b1130e5310331d931dd324d337733793543354536b736b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq160 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7304 r) rfl
  let h6 := neg h (eq7303 r) rfl
  let h7 := neg h (eq7118 r) rfl
  let h8 := neg h (eq7117 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := neg h (eq6682 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6558 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq601 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 3 9 5 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h11)
    (cut3_5_6_9s r h6)
    (cut3_2_6_5s r h7)
    (cut3_6_z_us r 6 2 h18)
    (cut9_3_z_up r 3 6 h22)
    (cut9_5_z_up r 3 9 h23)
    (cut9_2_z_up r 3 5 h21)
    (cut9_6_z_up r 3 2 h24)
    (cut5_3_9_6s r h5)
    (cut5_9_z_us r 9 3 h17)
    (cut5_2_9_us r 5 h12)
    (cut5_6_9_us r 2 h10)
    (cut2_3_5_6s r h8)
    (cut2_9_5_us r 3 h14)
    (cut2_5_z_9s r 5 h13)
    (cut2_6_5_us r 2 h15)
    (cut6_3_z_us r 2 6 h19)
    (cut6_9_z_us r 2 3 h16)
    (cut6_5_z_9s r 2 h9)
    (cut6_2_z_us r 2 5 h20)

theorem seed27929 (r : Model) : Yes (asgn r) (seeds 27929) :=
  moveClause r 27929 (sparseMask 0x41304d904ea050905db05ec061b06c006d008b308f60957096e0b110b6b327b32b332b532e332e5338335ab35ad385b385d) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7514 r) rfl
  let h6 := neg h (eq7513 r) rfl
  let h7 := neg h (eq7170 r) rfl
  let h8 := neg h (eq7169 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6761 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 5 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h14)
    (cut3_5_8_9s r h6)
    (cut3_4_8_5s r h8)
    (cut3_8_z_us r 8 4 h16)
    (cut9_3_z_up r 3 8 h19)
    (cut9_5_z_up r 3 9 h22)
    (cut9_4_z_up r 3 5 h20)
    (cut9_8_z_up r 3 4 h23)
    (cut5_3_9_8s r h5)
    (cut5_9_z_us r 9 3 h15)
    (cut5_4_9_us r 5 h10)
    (cut5_8_9_us r 4 h9)
    (cut4_3_5_8s r h7)
    (cut4_9_5_us r 3 h12)
    (cut4_5_z_9s r 5 h11)
    (cut4_8_5_us r 4 h13)
    (cut8_3_z_us r 4 8 h18)
    (cut8_9_z_up r 4 3 h24)
    (cut8_5_z_9p r 4 h21)
    (cut8_4_z_us r 4 5 h17)

theorem seed27930 (r : Model) : Yes (asgn r) (seeds 27930) :=
  moveClause r 27930 (sparseMask 0x41f050905ec061b06d0095709a90b110b7532ad32b532b732e332e5338735c335c538cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq646 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7182 r) rfl
  let h8 := neg h (eq7181 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6786 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 3 9 5 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h14)
    (cut3_5_10_9s r h6)
    (cut3_4_10_5s r h8)
    (cut3_10_z_us r 10 4 h15)
    (cut9_3_z_10p r 3)
    (cut9_5_z_up r 3 9 h18)
    (cut9_4_z_up r 3 5 h17)
    (cut9_10_z_up r 3 4)
    (cut5_3_9_10s r h5)
    (cut5_9_z_us r 9 3 h16)
    (cut5_4_9_us r 5 h10)
    (cut5_10_9_us r 4 h9)
    (cut4_3_5_10s r h7)
    (cut4_9_5_us r 3 h13)
    (cut4_5_z_9s r 5 h11)
    (cut4_10_5_us r 4 h12)
    (cut10_3_z_up r 4 10)
    (cut10_9_z_up r 4 3)
    (cut10_5_z_up r 4 9)
    (cut10_4_z_up r 4 5)

theorem seed27931 (r : Model) : Yes (asgn r) (seeds 27931) :=
  moveClause r 27931 (sparseMask 0x40d04c504ea061b06d006e70781079e07b5083d08560957096109690b113249325f326333773379337f35a3370337a737a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7424 r) rfl
  let h6 := neg h (eq7423 r) rfl
  let h7 := neg h (eq7341 r) rfl
  let h8 := neg h (eq7165 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 9 5 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h12)
    (cut3_5_7_9s r h6)
    (cut3_6_7_5s r h8)
    (cut3_7_z_6s r 7 h14)
    (cut9_3_z_up r 3 7 h21)
    (cut9_5_z_up r 3 9 h22)
    (cut9_6_z_up r 3 5 h23)
    (cut9_7_z_up r 3 6 h24)
    (cut5_3_9_7s r h5)
    (cut5_9_z_us r 9 3 h17)
    (cut5_6_9_us r 5 h11)
    (cut5_7_9_6s r h7)
    (cut6_3_z_7s r 5 h13)
    (cut6_9_z_us r 5 3 h16)
    (cut6_5_z_9s r 5 h10)
    (cut6_7_z_us r 5 6 h18)
    (cut7_3_z_us r 6 7 h20)
    (cut7_9_z_us r 6 3 h15)
    (cut7_5_z_9s r 6 h9)
    (cut7_6_z_us r 6 5 h19)

theorem seed27932 (r : Model) : Yes (asgn r) (seeds 27932) :=
  moveClause r 27932 (sparseMask 0x41f061b06d006e7079e09570961097509c70b11324f32a532ad3377337935c7370738cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7343 r) rfl
  let h8 := neg h (eq7183 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6786 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 9 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h11)
    (cut3_5_10_9s r h6)
    (cut3_6_10_5s r h8)
    (cut3_10_z_6s r 10 h13)
    (cut9_3_z_10p r 3)
    (cut9_5_z_up r 3 9 h17)
    (cut9_6_z_up r 3 5 h18)
    (cut9_10_z_up r 3 6)
    (cut5_3_9_10s r h5)
    (cut5_9_z_us r 9 3 h16)
    (cut5_6_9_us r 5 h10)
    (cut5_10_9_6s r h7)
    (cut6_3_z_10s r 5 h12)
    (cut6_9_z_us r 5 3 h15)
    (cut6_5_z_9s r 5 h9)
    (cut6_10_z_us r 5 6 h14)
    (cut10_3_z_up r 6 10)
    (cut10_9_z_up r 6 3)
    (cut10_5_z_up r 6 9)
    (cut10_6_z_up r 6 5)

theorem seed27933 (r : Model) : Yes (asgn r) (seeds 27933) :=
  moveClause r 27933 (sparseMask 0x40704c504ea061b06d006ed0781079e07b1083d0856095709690b11324d325d325f337d337f33e3359736b736b937ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq7304 r) rfl
  let h8 := neg h (eq7303 r) rfl
  let h9 := neg h (eq7159 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6891 r) rfl
  let h12 := neg h (eq6890 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6746 r) rfl
  let h15 := neg h (eq6738 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 9 5 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_6_us r 3 h15)
    (cut3_5_6_9s r h8)
    (cut3_7_6_5s r h9)
    (cut3_6_z_7s r 6 h14)
    (cut9_3_z_up r 3 6 h21)
    (cut9_5_z_up r 3 9 h22)
    (cut9_7_z_up r 3 5 h24)
    (cut9_6_z_up r 3 7 h23)
    (cut5_3_9_6s r h7)
    (cut5_9_z_us r 9 3 h17)
    (cut5_7_9_us r 5 h12)
    (cut5_6_9_7s r h6)
    (cut7_3_z_us r 5 6 h20)
    (cut7_9_z_us r 5 3 h16)
    (cut7_5_z_9s r 5 h11)
    (cut7_6_z_us r 5 7 h19)
    (cut6_3_7_us r 6 h13)
    (cut6_9_7_us r 3 h10)
    (cut6_5_7_9s r h5)
    (cut6_7_z_us r 7 5 h18)

theorem seed27934 (r : Model) : Yes (asgn r) (seeds 27934) :=
  moveClause r 27934 (sparseMask 0x41f061b06d007b1085609570969097909cd0b11326532a932ad337d337f35c937f538cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7462 r) rfl
  let h8 := neg h (eq7184 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6786 r) rfl
  let h12 := neg h (eq6784 r) rfl
  let h13 := neg h (eq6750 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 3 9 5 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h11)
    (cut3_5_10_9s r h6)
    (cut3_7_10_5s r h8)
    (cut3_10_z_7s r 10 h13)
    (cut9_3_z_10p r 3)
    (cut9_5_z_up r 3 9 h17)
    (cut9_7_z_up r 3 5 h18)
    (cut9_10_z_up r 3 7)
    (cut5_3_9_10s r h5)
    (cut5_9_z_us r 9 3 h16)
    (cut5_7_9_us r 5 h10)
    (cut5_10_9_7s r h7)
    (cut7_3_z_10s r 5 h12)
    (cut7_9_z_us r 5 3 h15)
    (cut7_5_z_9s r 5 h9)
    (cut7_10_z_us r 5 7 h14)
    (cut10_3_z_up r 7 10)
    (cut10_9_z_up r 7 3)
    (cut10_5_z_up r 7 9)
    (cut10_7_z_up r 7 5)

theorem seed27935 (r : Model) : Yes (asgn r) (seeds 27935) :=
  moveClause r 27935 (sparseMask 0x40704d904ea061b06c006d006f30791079e086508e308f60957096e0b11324d32733275338333f1359936b736b9388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7304 r) rfl
  let h8 := neg h (eq7303 r) rfl
  let h9 := neg h (eq7160 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6893 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_6_us r 3 h14)
    (cut3_5_6_9s r h8)
    (cut3_8_6_5s r h9)
    (cut3_6_z_8s r 6 h13)
    (cut9_3_z_up r 3 6 h19)
    (cut9_5_z_up r 3 9 h21)
    (cut9_8_z_up r 3 5 h23)
    (cut9_6_z_up r 3 8 h22)
    (cut5_3_9_6s r h7)
    (cut5_9_z_us r 9 3 h15)
    (cut5_8_9_us r 5 h11)
    (cut5_6_9_8s r h6)
    (cut8_3_z_us r 5 6 h18)
    (cut8_9_z_up r 5 3 h24)
    (cut8_5_z_9p r 5 h20)
    (cut8_6_z_us r 5 8 h17)
    (cut6_3_8_us r 6 h12)
    (cut6_9_8_us r 3 h10)
    (cut6_5_8_9s r h5)
    (cut6_8_z_us r 8 5 h16)

theorem seed27936 (r : Model) : Yes (asgn r) (seeds 27936) :=
  moveClause r 27936 (sparseMask 0x40d04d904ea061b06ae06c006d007bb084b0856086508ef08f609570968096e0b11326332773279338335a537a737a93893) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7424 r) rfl
  let h7 := neg h (eq7423 r) rfl
  let h8 := neg h (eq7166 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq1197 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq856 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 5 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_7_us r 3 h12)
    (cut3_5_7_9s r h7)
    (cut3_8_7_5s r h8)
    (cut3_7_z_8s r 7 h11)
    (cut9_3_z_up r 3 7 h17)
    (cut9_5_z_up r 3 9 h20)
    (cut9_8_z_up r 3 5 h22)
    (cut9_7_z_up r 3 8 h21)
    (cut5_3_9_7s r h6)
    (cut5_9_z_us r 9 3 h13)
    (cut5_8_9_us r 5 h9)
    (cut5_7_9_8s r h5)
    (cut8_3_z_us r 5 7 h16)
    (cut8_9_z_up r 5 3 h24)
    (cut8_5_z_9p r 5 h19)
    (cut8_7_z_us r 5 8 h15)
    (cut7_3_8_us r 7 h10)
    (cut7_9_8_up r 3 h23)
    (cut7_5_8_9p r h18)
    (cut7_8_z_us r 8 5 h14)

theorem seed27937 (r : Model) : Yes (asgn r) (seeds 27937) :=
  moveClause r 27937 (sparseMask 0x41f04d6061b06c006d0086508f60957096e097d09d00b11327d32ad338335cb389538cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7542 r) rfl
  let h8 := neg h (eq7185 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6762 r) rfl
  let h12 := neg h (eq1197 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 3 9 5 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h10)
    (cut3_5_10_9s r h6)
    (cut3_8_10_5s r h8)
    (cut3_10_z_8s r 10 h11)
    (cut9_3_z_10p r 3)
    (cut9_5_z_up r 3 9 h15)
    (cut9_8_z_up r 3 5 h16)
    (cut9_10_z_up r 3 8)
    (cut5_3_9_10s r h5)
    (cut5_9_z_us r 9 3 h12)
    (cut5_8_9_us r 5 h9)
    (cut5_10_9_8s r h7)
    (cut8_3_z_10p r 5 h13)
    (cut8_9_z_up r 5 3 h17)
    (cut8_5_z_9p r 5 h14)
    (cut8_10_z_up r 5 8 h18)
    (cut10_3_z_up r 8 10)
    (cut10_9_z_up r 8 3)
    (cut10_5_z_up r 8 9)
    (cut10_8_z_up r 8 5)

theorem seed27938 (r : Model) : Yes (asgn r) (seeds 27938) :=
  moveClause r 27938 (sparseMask 0x4ea0527061b06d0093d095709710b110b41323b32873289329b329d32b73301338738db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6791 r) rfl
  let h10 := neg h (eq6778 r) rfl
  let h11 := neg h (eq6777 r) rfl
  let h12 := neg h (eq6768 r) rfl
  let h13 := neg h (eq6767 r) rfl
  let h14 := neg h (eq6729 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 3 9 5 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_z_us r 4 3 h16)
    (cut3_5_z_9s r 4 h13)
    (cut3_10_z_5s r 4 h14)
    (cut3_4_z_10s r 4 h11)
    (cut9_3_z_up r 3 4 h17)
    (cut9_5_z_up r 3 9 h18)
    (cut9_10_z_up r 3 5)
    (cut9_4_z_10p r 3)
    (cut5_3_9_us r 4 h12)
    (cut5_9_z_us r 9 3 h15)
    (cut5_10_9_us r 5 h7)
    (cut5_4_9_10s r h5)
    (cut10_3_z_up r 5 4)
    (cut10_9_z_up r 5 3)
    (cut10_5_z_up r 5 9)
    (cut10_4_z_up r 5 10)
    (cut4_3_10_us r 4 h10)
    (cut4_9_10_us r 3 h8)
    (cut4_5_10_9s r h6)
    (cut4_10_z_5s r 10 h9)

theorem seed27939 (r : Model) : Yes (asgn r) (seeds 27939) :=
  moveClause r 27939 (sparseMask 0xc9013d04ea06d006ff0957097109c70b11324d32a332a533873411359d36b736b938e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq160 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7304 r) rfl
  let h8 := neg h (eq7303 r) rfl
  let h9 := neg h (eq7162 r) rfl
  let h10 := neg h (eq6964 r) rfl
  let h11 := neg h (eq6895 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 3 9 5 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_6_us r 3 h14)
    (cut3_5_6_9s r h8)
    (cut3_10_6_5s r h9)
    (cut3_6_z_10s r 6 h13)
    (cut9_3_z_up r 3 6 h17)
    (cut9_5_z_up r 3 9 h18)
    (cut9_10_z_up r 3 5)
    (cut9_6_z_10p r 3)
    (cut5_3_9_6s r h7)
    (cut5_9_z_us r 9 3 h16)
    (cut5_10_9_us r 5 h11)
    (cut5_6_9_10s r h6)
    (cut10_3_z_up r 5 6)
    (cut10_9_z_up r 5 3)
    (cut10_5_z_up r 5 9)
    (cut10_6_z_up r 5 10)
    (cut6_3_10_us r 6 h12)
    (cut6_9_10_us r 3 h10)
    (cut6_5_10_9s r h5)
    (cut6_10_z_us r 10 5 h15)

theorem seed27940 (r : Model) : Yes (asgn r) (seeds 27940) :=
  moveClause r 27940 (sparseMask 0x40d04ea061b06aa06d007c709570966097109cd0b11326332a732a9338735a937a737a938eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7424 r) rfl
  let h7 := neg h (eq7423 r) rfl
  let h8 := neg h (eq7168 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6783 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 3 9 5 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_7_us r 3 h12)
    (cut3_5_7_9s r h7)
    (cut3_10_7_5s r h8)
    (cut3_7_z_10s r 7 h11)
    (cut9_3_z_up r 3 7 h15)
    (cut9_5_z_up r 3 9 h17)
    (cut9_10_z_up r 3 5)
    (cut9_7_z_10p r 3)
    (cut5_3_9_7s r h6)
    (cut5_9_z_us r 9 3 h14)
    (cut5_10_9_us r 5 h9)
    (cut5_7_9_10s r h5)
    (cut10_3_z_up r 5 7)
    (cut10_9_z_up r 5 3)
    (cut10_5_z_up r 5 9)
    (cut10_7_z_up r 5 10)
    (cut7_3_10_us r 7 h10)
    (cut7_9_10_up r 3 h18)
    (cut7_5_10_9p r h16)
    (cut7_10_z_us r 10 5 h13)

theorem seed27941 (r : Model) : Yes (asgn r) (seeds 27941) :=
  moveClause r 27941 (sparseMask 0x41304d604ea061b06d008790957097109d00b11327b32ab338735b5385b385d38ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7514 r) rfl
  let h7 := neg h (eq7513 r) rfl
  let h8 := neg h (eq7174 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6785 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq1197 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 3 9 5 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_8_us r 3 h11)
    (cut3_5_8_9s r h7)
    (cut3_10_8_5s r h8)
    (cut3_8_z_10s r 8 h10)
    (cut9_3_z_up r 3 8 h14)
    (cut9_5_z_up r 3 9 h15)
    (cut9_10_z_up r 3 5)
    (cut9_8_z_10p r 3)
    (cut5_3_9_8s r h6)
    (cut5_9_z_us r 9 3 h12)
    (cut5_10_9_us r 5 h9)
    (cut5_8_9_10s r h5)
    (cut10_3_z_up r 5 8)
    (cut10_9_z_up r 5 3)
    (cut10_5_z_up r 5 9)
    (cut10_8_z_up r 5 10)
    (cut8_3_10_up r 8 h13)
    (cut8_9_10_up r 3)
    (cut8_5_10_9p r )
    (cut8_10_z_up r 10 5 h16)

theorem seed27942 (r : Model) : Yes (asgn r) (seeds 27942) :=
  moveClause r 27942 (sparseMask 0xcd016502f903bd03e204c504ea079e08070856096109690aa10b11312f314331e131e5326333f933fb364f365137ab37ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7426 r) rfl
  let h6 := neg h (eq7425 r) rfl
  let h7 := neg h (eq7252 r) rfl
  let h8 := neg h (eq7251 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 6 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h11)
    (cut3_6_7_9s r h6)
    (cut3_2_7_6s r h7)
    (cut3_7_z_us r 7 2 h18)
    (cut9_3_z_up r 3 7 h22)
    (cut9_6_z_up r 3 9 h23)
    (cut9_2_z_up r 3 6 h21)
    (cut9_7_z_up r 3 2 h24)
    (cut6_3_9_7s r h5)
    (cut6_9_z_us r 9 3 h17)
    (cut6_2_9_us r 6 h12)
    (cut6_7_9_us r 2 h10)
    (cut2_3_6_7s r h8)
    (cut2_9_6_us r 3 h14)
    (cut2_6_z_9s r 6 h13)
    (cut2_7_6_us r 2 h15)
    (cut7_3_z_us r 2 7 h19)
    (cut7_9_z_us r 2 3 h16)
    (cut7_6_z_9s r 2 h9)
    (cut7_2_z_us r 2 6 h20)

theorem seed27943 (r : Model) : Yes (asgn r) (seeds 27943) :=
  moveClause r 27943 (sparseMask 0x41304d904ea050f05db05ec06f90790079e08b308f60961096e0b110b6b327b32bf32c132e732e933ff36a536a7385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq7295 r) rfl
  let h8 := neg h (eq7294 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq6761 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 6 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h14)
    (cut3_6_8_9s r h6)
    (cut3_4_8_6s r h8)
    (cut3_8_z_us r 8 4 h16)
    (cut9_3_z_up r 3 8 h19)
    (cut9_6_z_up r 3 9 h22)
    (cut9_4_z_up r 3 6 h20)
    (cut9_8_z_up r 3 4 h23)
    (cut6_3_9_8s r h5)
    (cut6_9_z_us r 9 3 h15)
    (cut6_4_9_us r 6 h10)
    (cut6_8_9_us r 4 h9)
    (cut4_3_6_8s r h7)
    (cut4_9_6_us r 3 h12)
    (cut4_6_z_9s r 6 h11)
    (cut4_8_6_us r 4 h13)
    (cut8_3_z_us r 4 8 h18)
    (cut8_9_z_up r 4 3 h24)
    (cut8_6_z_9p r 4 h21)
    (cut8_4_z_us r 4 6 h17)

theorem seed27944 (r : Model) : Yes (asgn r) (seeds 27944) :=
  moveClause r 27944 (sparseMask 0x41f050f05ec06f9079e096109a90b110b7532ad32c132c332e732e9340336c136c338d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq7309 r) rfl
  let h8 := neg h (eq7308 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6815 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := neg h (eq6786 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 9 6 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h14)
    (cut3_6_10_9s r h6)
    (cut3_4_10_6s r h8)
    (cut3_10_z_us r 10 4 h15)
    (cut9_3_z_10p r 3)
    (cut9_6_z_up r 3 9 h18)
    (cut9_4_z_up r 3 6 h17)
    (cut9_10_z_up r 3 4)
    (cut6_3_9_10s r h5)
    (cut6_9_z_us r 9 3 h16)
    (cut6_4_9_us r 6 h10)
    (cut6_10_9_us r 4 h9)
    (cut4_3_6_10s r h7)
    (cut4_9_6_us r 3 h13)
    (cut4_6_z_9s r 6 h11)
    (cut4_10_6_us r 4 h12)
    (cut10_3_z_up r 4 10)
    (cut10_9_z_up r 4 3)
    (cut10_6_z_up r 4 9)
    (cut10_4_z_up r 4 6)

theorem seed27945 (r : Model) : Yes (asgn r) (seeds 27945) :=
  moveClause r 27945 (sparseMask 0x40d04c504ea060906af06d006f9079e07b10856096109690b1132353263334133493377337933f933fb369b369d37ab37ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7426 r) rfl
  let h6 := neg h (eq7425 r) rfl
  let h7 := neg h (eq7290 r) rfl
  let h8 := neg h (eq7289 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6888 r) rfl
  let h12 := neg h (eq6887 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := neg h (eq6860 r) rfl
  let h15 := neg h (eq6749 r) rfl
  let h16 := neg h (eq6726 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 3 9 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h15)
    (cut3_6_7_9s r h6)
    (cut3_5_7_6s r h8)
    (cut3_7_z_5s r 7 h16)
    (cut9_3_z_up r 3 7 h21)
    (cut9_6_z_up r 3 9 h23)
    (cut9_5_z_up r 3 6 h22)
    (cut9_7_z_up r 3 5 h24)
    (cut6_3_9_7s r h5)
    (cut6_9_z_us r 9 3 h18)
    (cut6_5_9_us r 6 h11)
    (cut6_7_9_us r 5 h10)
    (cut5_3_6_7s r h7)
    (cut5_9_6_us r 3 h13)
    (cut5_6_z_9s r 6 h12)
    (cut5_7_6_us r 5 h14)
    (cut7_3_z_us r 5 7 h20)
    (cut7_9_z_us r 5 3 h17)
    (cut7_6_z_9s r 5 h9)
    (cut7_5_z_us r 5 6 h19)

theorem seed27946 (r : Model) : Yes (asgn r) (seeds 27946) :=
  moveClause r 27946 (sparseMask 0x41304d904ea060906c106d006f90790079e086508f60961096e0b113237327b334533493377337933ff36a936ab385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq7297 r) rfl
  let h8 := neg h (eq7296 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6761 r) rfl
  let h15 := neg h (eq6727 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 6 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h14)
    (cut3_6_8_9s r h6)
    (cut3_5_8_6s r h8)
    (cut3_8_z_5s r 8 h15)
    (cut9_3_z_up r 3 8 h19)
    (cut9_6_z_up r 3 9 h22)
    (cut9_5_z_up r 3 6 h20)
    (cut9_8_z_up r 3 5 h23)
    (cut6_3_9_8s r h5)
    (cut6_9_z_us r 9 3 h16)
    (cut6_5_9_us r 6 h10)
    (cut6_8_9_us r 5 h9)
    (cut5_3_6_8s r h7)
    (cut5_9_6_us r 3 h12)
    (cut5_6_z_9s r 6 h11)
    (cut5_8_6_us r 5 h13)
    (cut8_3_z_us r 5 8 h18)
    (cut8_9_z_up r 5 3 h24)
    (cut8_6_z_9p r 5 h21)
    (cut8_5_z_us r 5 6 h17)

theorem seed27947 (r : Model) : Yes (asgn r) (seeds 27947) :=
  moveClause r 27947 (sparseMask 0xc5016504c504ea060f06af06d0079e07b50856096109690b1132393259325b328d3341335b33f933fb359735bb37ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq7177 r) rfl
  let h8 := neg h (eq7159 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6770 r) rfl
  let h14 := neg h (eq6745 r) rfl
  let h15 := neg h (eq6744 r) rfl
  let h16 := neg h (eq6728 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 6 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_5_us r 3 h16)
    (cut3_6_5_9s r h7)
    (cut3_7_5_6s r h8)
    (cut3_5_z_7s r 5 h15)
    (cut9_3_z_up r 3 5 h21)
    (cut9_6_z_up r 3 9 h23)
    (cut9_7_z_up r 3 6 h24)
    (cut9_5_z_up r 3 7 h22)
    (cut6_3_9_us r 5 h13)
    (cut6_9_z_us r 9 3 h18)
    (cut6_7_9_us r 6 h10)
    (cut6_5_9_7s r h5)
    (cut7_3_z_us r 6 5 h20)
    (cut7_9_z_us r 6 3 h17)
    (cut7_6_z_9s r 6 h9)
    (cut7_5_z_us r 6 7 h19)
    (cut5_3_7_us r 5 h14)
    (cut5_9_7_us r 3 h11)
    (cut5_6_7_9s r h6)
    (cut5_7_z_6s r 7 h12)

theorem seed27948 (r : Model) : Yes (asgn r) (seeds 27948) :=
  moveClause r 27948 (sparseMask 0x41304d904ea06f90790079e07b5084b0856086d08e208ef08f609610969096e0b1132613279327b33f933fb36ad385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq7298 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq969 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1138 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 6 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h10)
    (cut3_6_8_9s r h6)
    (cut3_7_8_6s r h7)
    (cut3_8_z_7s r 8 h12)
    (cut9_3_z_up r 3 8 h18)
    (cut9_6_z_up r 3 9 h20)
    (cut9_7_z_up r 3 6 h21)
    (cut9_8_z_up r 3 7 h23)
    (cut6_3_9_8s r h5)
    (cut6_9_z_us r 9 3 h14)
    (cut6_7_9_us r 6 h9)
    (cut6_8_9_7p r h22)
    (cut7_3_z_8s r 6 h11)
    (cut7_9_z_us r 6 3 h13)
    (cut7_6_z_9s r 6 h8)
    (cut7_8_z_us r 6 7 h15)
    (cut8_3_z_us r 7 8 h17)
    (cut8_9_z_up r 7 3 h24)
    (cut8_6_z_9p r 7 h19)
    (cut8_7_z_us r 7 6 h16)

theorem seed27949 (r : Model) : Yes (asgn r) (seeds 27949) :=
  moveClause r 27949 (sparseMask 0x41f06f9079e07b5085609610969097909c409cd0b11326532a932ad33f933fb36c938d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq7312 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6786 r) rfl
  let h11 := neg h (eq6784 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1251 r) rfl
  fiveTest r.q 3 9 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h10)
    (cut3_6_10_9s r h6)
    (cut3_7_10_6s r h7)
    (cut3_10_z_7s r 10 h12)
    (cut9_3_z_10p r 3)
    (cut9_6_z_up r 3 9 h16)
    (cut9_7_z_up r 3 6 h17)
    (cut9_10_z_up r 3 7)
    (cut6_3_9_10s r h5)
    (cut6_9_z_us r 9 3 h15)
    (cut6_7_9_us r 6 h9)
    (cut6_10_9_7p r h18)
    (cut7_3_z_10s r 6 h11)
    (cut7_9_z_us r 6 3 h14)
    (cut7_6_z_9s r 6 h8)
    (cut7_10_z_us r 6 7 h13)
    (cut10_3_z_up r 7 10)
    (cut10_9_z_up r 7 3)
    (cut10_6_z_up r 7 9)
    (cut10_7_z_up r 7 6)

theorem seed27950 (r : Model) : Yes (asgn r) (seeds 27950) :=
  moveClause r 27950 (sparseMask 0x4d904ea051b05db05ec06f90790079e086908f6093d0961096e0b110b41324b326b326d328b328d32bf32df33ff387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6795 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6754 r) rfl
  let h13 := neg h (eq6753 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 6 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_z_us r 4 3 h16)
    (cut3_6_z_9s r 4 h11)
    (cut3_8_z_6s r 4 h14)
    (cut3_4_z_8s r 4 h13)
    (cut9_3_z_up r 3 4 h19)
    (cut9_6_z_up r 3 9 h22)
    (cut9_8_z_up r 3 6 h23)
    (cut9_4_z_up r 3 8 h20)
    (cut6_3_9_us r 4 h10)
    (cut6_9_z_us r 9 3 h15)
    (cut6_8_9_us r 6 h7)
    (cut6_4_9_8s r h5)
    (cut8_3_z_us r 6 4 h18)
    (cut8_9_z_up r 6 3 h24)
    (cut8_6_z_9p r 6 h21)
    (cut8_4_z_us r 6 8 h17)
    (cut4_3_8_us r 4 h12)
    (cut4_9_8_us r 3 h8)
    (cut4_6_8_9s r h6)
    (cut4_8_z_6s r 8 h9)

theorem seed27951 (r : Model) : Yes (asgn r) (seeds 27951) :=
  moveClause r 27951 (sparseMask 0x41f04d606f90790079e086908f60961096e097d09c209d00b11327d32ad33ff36cb38d338d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7574 r) rfl
  let h6 := neg h (eq7573 r) rfl
  let h7 := neg h (eq7313 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6786 r) rfl
  let h10 := neg h (eq6762 r) rfl
  let h11 := neg h (eq1202 r) rfl
  let h12 := pos h (eq620 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1250 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 3 9 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h9)
    (cut3_6_10_9s r h6)
    (cut3_8_10_6s r h7)
    (cut3_10_z_8s r 10 h10)
    (cut9_3_z_10p r 3)
    (cut9_6_z_up r 3 9 h14)
    (cut9_8_z_up r 3 6 h15)
    (cut9_10_z_up r 3 8)
    (cut6_3_9_10s r h5)
    (cut6_9_z_us r 9 3 h11)
    (cut6_8_9_us r 6 h8)
    (cut6_10_9_8p r h17)
    (cut8_3_z_10p r 6 h12)
    (cut8_9_z_up r 6 3 h16)
    (cut8_6_z_9p r 6 h13)
    (cut8_10_z_up r 6 8 h18)
    (cut10_3_z_up r 8 10)
    (cut10_9_z_up r 8 3)
    (cut10_6_z_up r 8 9)
    (cut10_8_z_up r 8 6)

theorem seed27952 (r : Model) : Yes (asgn r) (seeds 27952) :=
  moveClause r 27952 (sparseMask 0x4ea052706f9079e093d096109750b110b41324f328b328d329b329d32c33301340338df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6797 r) rfl
  let h10 := neg h (eq6778 r) rfl
  let h11 := neg h (eq6777 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6739 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 9 6 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_z_us r 4 3 h16)
    (cut3_6_z_9s r 4 h13)
    (cut3_10_z_6s r 4 h14)
    (cut3_4_z_10s r 4 h11)
    (cut9_3_z_up r 3 4 h17)
    (cut9_6_z_up r 3 9 h18)
    (cut9_10_z_up r 3 6)
    (cut9_4_z_10p r 3)
    (cut6_3_9_us r 4 h12)
    (cut6_9_z_us r 9 3 h15)
    (cut6_10_9_us r 6 h7)
    (cut6_4_9_10s r h5)
    (cut10_3_z_up r 6 4)
    (cut10_9_z_up r 6 3)
    (cut10_6_z_up r 6 9)
    (cut10_4_z_up r 6 10)
    (cut4_3_10_us r 4 h10)
    (cut4_9_10_us r 3 h8)
    (cut4_6_10_9s r h6)
    (cut4_10_z_6s r 10 h9)

theorem seed27953 (r : Model) : Yes (asgn r) (seeds 27953) :=
  moveClause r 27953 (sparseMask 0x41304d604ea06f9079e087908de0961097509d00b11327b32ab340336b1385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq7300 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6785 r) rfl
  let h10 := neg h (eq6761 r) rfl
  let h11 := neg h (eq1202 r) rfl
  let h12 := pos h (eq620 r) rfl
  let h13 := pos h (eq630 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1136 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 3 9 6 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_8_us r 3 h10)
    (cut3_6_8_9s r h6)
    (cut3_10_8_6s r h7)
    (cut3_8_z_10s r 8 h9)
    (cut9_3_z_up r 3 8 h13)
    (cut9_6_z_up r 3 9 h14)
    (cut9_10_z_up r 3 6)
    (cut9_8_z_10p r 3)
    (cut6_3_9_8s r h5)
    (cut6_9_z_us r 9 3 h11)
    (cut6_10_9_us r 6 h8)
    (cut6_8_9_10p r h15)
    (cut10_3_z_up r 6 8)
    (cut10_9_z_up r 6 3)
    (cut10_6_z_up r 6 9)
    (cut10_8_z_up r 6 10)
    (cut8_3_10_up r 8 h12)
    (cut8_9_10_up r 3)
    (cut8_6_10_9p r )
    (cut8_10_z_up r 10 6 h16)

theorem seed27954 (r : Model) : Yes (asgn r) (seeds 27954) :=
  moveClause r 27954 (sparseMask 0x4700c9018701c004af04ea0745079e0856096109690b110bc731293131317b317d3183324d329133ad33af33f933fb36bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7305 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6915 r) rfl
  let h9 := neg h (eq6914 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := neg h (eq6637 r) rfl
  let h13 := neg h (eq6634 r) rfl
  let h14 := neg h (eq6633 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 7 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h11)
    (cut3_7_6_9s r h5)
    (cut3_0_6_7s r h8)
    (cut3_6_z_us r 6 0 h19)
    (cut9_3_z_up r 3 6 h22)
    (cut9_7_z_up r 3 9 h24)
    (cut9_0_z_up r 3 7 h21)
    (cut9_6_z_up r 3 0 h23)
    (cut7_3_9_us r 6 h10)
    (cut7_9_z_us r 9 3 h17)
    (cut7_0_9_us r 7 h12)
    (cut7_6_9_us r 0 h6)
    (cut0_3_7_6s r h9)
    (cut0_9_7_us r 3 h13)
    (cut0_7_z_9s r 7 h14)
    (cut0_6_7_us r 0 h16)
    (cut6_3_z_us r 0 6 h20)
    (cut6_9_z_us r 0 3 h18)
    (cut6_7_z_9s r 0 h7)
    (cut6_0_z_7s r 0 h15)

theorem seed27955 (r : Model) : Yes (asgn r) (seeds 27955) :=
  moveClause r 27955 (sparseMask 0xc9018704af04ea051505ec0745079e0856096109690b110b59324d329132c932cb32cf32eb32ed33f933fb3697369936bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7305 r) rfl
  let h6 := neg h (eq7288 r) rfl
  let h7 := neg h (eq7287 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6817 r) rfl
  let h12 := neg h (eq6803 r) rfl
  let h13 := neg h (eq6801 r) rfl
  let h14 := neg h (eq6800 r) rfl
  let h15 := neg h (eq6772 r) rfl
  let h16 := neg h (eq6738 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 3 9 7 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h16)
    (cut3_7_6_9s r h5)
    (cut3_4_6_7s r h7)
    (cut3_6_z_us r 6 4 h19)
    (cut9_3_z_up r 3 6 h21)
    (cut9_7_z_up r 3 9 h24)
    (cut9_4_z_up r 3 7 h22)
    (cut9_6_z_up r 3 4 h23)
    (cut7_3_9_us r 6 h15)
    (cut7_9_z_us r 9 3 h17)
    (cut7_4_9_us r 7 h10)
    (cut7_6_9_us r 4 h8)
    (cut4_3_7_6s r h6)
    (cut4_9_7_us r 3 h12)
    (cut4_7_z_9s r 7 h11)
    (cut4_6_7_us r 4 h14)
    (cut6_3_z_us r 4 6 h20)
    (cut6_9_z_us r 4 3 h18)
    (cut6_7_z_9s r 4 h9)
    (cut6_4_z_7s r 4 h13)

theorem seed27956 (r : Model) : Yes (asgn r) (seeds 27956) :=
  moveClause r 27956 (sparseMask 0x41304c404d904ea051505db05ec07c1084a085608b308ee08f60969096e0b110b6b327b32cd32cf32eb32ed379337953863) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq7414 r) rfl
  let h7 := neg h (eq7413 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6803 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6761 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1115 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 7 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h12)
    (cut3_7_8_9s r h5)
    (cut3_4_8_7s r h7)
    (cut3_8_z_us r 8 4 h14)
    (cut9_3_z_up r 3 8 h18)
    (cut9_7_z_up r 3 9 h21)
    (cut9_4_z_up r 3 7 h19)
    (cut9_8_z_up r 3 4 h23)
    (cut7_3_9_8p r h17)
    (cut7_9_z_us r 9 3 h13)
    (cut7_4_9_us r 7 h8)
    (cut7_8_9_up r 4 h22)
    (cut4_3_7_8s r h6)
    (cut4_9_7_us r 3 h10)
    (cut4_7_z_9s r 7 h9)
    (cut4_8_7_us r 4 h11)
    (cut8_3_z_us r 4 8 h16)
    (cut8_9_z_up r 4 3 h24)
    (cut8_7_z_9p r 4 h20)
    (cut8_4_z_us r 4 7 h15)

theorem seed27957 (r : Model) : Yes (asgn r) (seeds 27957) :=
  moveClause r 27957 (sparseMask 0x41f04c0051505ec07c10856096909a909ca0b110b7532ad32cf32d132eb32ed37b337b538d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7430 r) rfl
  let h7 := neg h (eq7429 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6804 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6786 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 9 7 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h12)
    (cut3_7_10_9s r h5)
    (cut3_4_10_7s r h7)
    (cut3_10_z_us r 10 4 h13)
    (cut9_3_z_10p r 3)
    (cut9_7_z_up r 3 9 h17)
    (cut9_4_z_up r 3 7 h16)
    (cut9_10_z_up r 3 4)
    (cut7_3_9_10p r h15)
    (cut7_9_z_us r 9 3 h14)
    (cut7_4_9_us r 7 h8)
    (cut7_10_9_up r 4 h18)
    (cut4_3_7_10s r h6)
    (cut4_9_7_us r 3 h11)
    (cut4_7_z_9s r 7 h9)
    (cut4_10_7_us r 4 h10)
    (cut10_3_z_up r 4 10)
    (cut10_9_z_up r 4 3)
    (cut10_7_z_up r 4 9)
    (cut10_4_z_up r 4 7)

theorem seed27958 (r : Model) : Yes (asgn r) (seeds 27958) :=
  moveClause r 27958 (sparseMask 0x41304c404d904ea060f06c106d007c1084a0856086508ee08f60969096e0b113237327b3357335b337d337f379737993863) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq7416 r) rfl
  let h7 := neg h (eq7415 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6873 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6761 r) rfl
  let h13 := neg h (eq6727 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 7 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h12)
    (cut3_7_8_9s r h5)
    (cut3_5_8_7s r h7)
    (cut3_8_z_5s r 8 h13)
    (cut9_3_z_up r 3 8 h18)
    (cut9_7_z_up r 3 9 h21)
    (cut9_5_z_up r 3 7 h19)
    (cut9_8_z_up r 3 5 h23)
    (cut7_3_9_8p r h17)
    (cut7_9_z_us r 9 3 h14)
    (cut7_5_9_us r 7 h8)
    (cut7_8_9_up r 5 h22)
    (cut5_3_7_8s r h6)
    (cut5_9_7_us r 3 h10)
    (cut5_7_z_9s r 7 h9)
    (cut5_8_7_us r 5 h11)
    (cut8_3_z_us r 5 8 h16)
    (cut8_9_z_up r 5 3 h24)
    (cut8_7_z_9p r 5 h20)
    (cut8_5_z_us r 5 7 h15)

theorem seed27959 (r : Model) : Yes (asgn r) (seeds 27959) :=
  moveClause r 27959 (sparseMask 0x41f04c0060f06d007c108560969097109ca0b11323b32ad335b335f337d337f37b737b938d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7432 r) rfl
  let h7 := neg h (eq7431 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6786 r) rfl
  let h13 := neg h (eq6729 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 9 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h12)
    (cut3_7_10_9s r h5)
    (cut3_5_10_7s r h7)
    (cut3_10_z_5s r 10 h13)
    (cut9_3_z_10p r 3)
    (cut9_7_z_up r 3 9 h17)
    (cut9_5_z_up r 3 7 h16)
    (cut9_10_z_up r 3 5)
    (cut7_3_9_10p r h15)
    (cut7_9_z_us r 9 3 h14)
    (cut7_5_9_us r 7 h8)
    (cut7_10_9_up r 5 h18)
    (cut5_3_7_10s r h6)
    (cut5_9_7_us r 3 h11)
    (cut5_7_z_9s r 7 h9)
    (cut5_10_7_us r 5 h10)
    (cut10_3_z_up r 5 10)
    (cut10_9_z_up r 5 3)
    (cut10_7_z_up r 5 9)
    (cut10_5_z_up r 5 7)

theorem seed27960 (r : Model) : Yes (asgn r) (seeds 27960) :=
  moveClause r 27960 (sparseMask 0x41304c404d904ea06ed0791079e07c1084a0856086908ee08f60969096e0b11324b327b33df33e333f933fb379b379d3863) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq7418 r) rfl
  let h7 := neg h (eq7417 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6761 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h12)
    (cut3_7_8_9s r h5)
    (cut3_6_8_7s r h7)
    (cut3_8_z_6s r 8 h13)
    (cut9_3_z_up r 3 8 h18)
    (cut9_7_z_up r 3 9 h21)
    (cut9_6_z_up r 3 7 h19)
    (cut9_8_z_up r 3 6 h23)
    (cut7_3_9_8p r h17)
    (cut7_9_z_us r 9 3 h14)
    (cut7_6_9_us r 7 h8)
    (cut7_8_9_up r 6 h22)
    (cut6_3_7_8s r h6)
    (cut6_9_7_us r 3 h10)
    (cut6_7_z_9s r 7 h9)
    (cut6_8_7_us r 6 h11)
    (cut8_3_z_us r 6 8 h16)
    (cut8_9_z_up r 6 3 h24)
    (cut8_7_z_9p r 6 h20)
    (cut8_6_z_us r 6 7 h15)

theorem seed27961 (r : Model) : Yes (asgn r) (seeds 27961) :=
  moveClause r 27961 (sparseMask 0x41f04c006ed079e07c108560969097509ca0b11324f32ad33e333e733f933fb37bb37bd38d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7434 r) rfl
  let h7 := neg h (eq7433 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6786 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 9 7 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h12)
    (cut3_7_10_9s r h5)
    (cut3_6_10_7s r h7)
    (cut3_10_z_6s r 10 h13)
    (cut9_3_z_10p r 3)
    (cut9_7_z_up r 3 9 h17)
    (cut9_6_z_up r 3 7 h16)
    (cut9_10_z_up r 3 6)
    (cut7_3_9_10p r h15)
    (cut7_9_z_us r 9 3 h14)
    (cut7_6_9_us r 7 h8)
    (cut7_10_9_up r 6 h18)
    (cut6_3_7_10s r h6)
    (cut6_9_7_us r 3 h11)
    (cut6_7_z_9s r 7 h9)
    (cut6_10_7_us r 6 h10)
    (cut10_3_z_up r 6 10)
    (cut10_9_z_up r 6 3)
    (cut10_7_z_up r 6 9)
    (cut10_6_z_up r 6 7)

theorem seed27962 (r : Model) : Yes (asgn r) (seeds 27962) :=
  moveClause r 27962 (sparseMask 0x4d904ea051b05c605db05ec07c1084a0856086d08ee08f6093d0969096e0b110b413261326b326d328f329132cd32df387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq6811 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6772 r) rfl
  let h9 := neg h (eq6771 r) rfl
  let h10 := neg h (eq6754 r) rfl
  let h11 := neg h (eq6753 r) rfl
  let h12 := neg h (eq6748 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq740 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 7 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_z_us r 4 3 h14)
    (cut3_7_z_9s r 4 h9)
    (cut3_8_z_7s r 4 h12)
    (cut3_4_z_8s r 4 h11)
    (cut9_3_z_up r 3 4 h17)
    (cut9_7_z_up r 3 9 h21)
    (cut9_8_z_up r 3 7 h23)
    (cut9_4_z_up r 3 8 h19)
    (cut7_3_9_us r 4 h8)
    (cut7_9_z_us r 9 3 h13)
    (cut7_8_9_up r 7 h22)
    (cut7_4_9_8p r h18)
    (cut8_3_z_us r 7 4 h16)
    (cut8_9_z_up r 7 3 h24)
    (cut8_7_z_9p r 7 h20)
    (cut8_4_z_us r 7 8 h15)
    (cut4_3_8_us r 4 h10)
    (cut4_9_8_us r 3 h6)
    (cut4_7_8_9s r h5)
    (cut4_8_z_7s r 8 h7)

theorem seed27963 (r : Model) : Yes (asgn r) (seeds 27963) :=
  moveClause r 27963 (sparseMask 0x40104d904ea061506ae06c106d007c1084a0856086d08ee08f60969096e0b113239326f327132913357336f35a535bd3893) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7178 r) rfl
  let h7 := neg h (eq7166 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6756 r) rfl
  let h12 := neg h (eq6755 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq856 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 7 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_5_us r 3 h13)
    (cut3_7_5_9s r h6)
    (cut3_8_5_7s r h7)
    (cut3_5_z_8s r 5 h12)
    (cut9_3_z_up r 3 5 h17)
    (cut9_7_z_up r 3 9 h21)
    (cut9_8_z_up r 3 7 h23)
    (cut9_5_z_up r 3 8 h19)
    (cut7_3_9_us r 5 h10)
    (cut7_9_z_us r 9 3 h14)
    (cut7_8_9_up r 7 h22)
    (cut7_5_9_8p r h18)
    (cut8_3_z_us r 7 5 h16)
    (cut8_9_z_up r 7 3 h24)
    (cut8_7_z_9p r 7 h20)
    (cut8_5_z_us r 7 8 h15)
    (cut5_3_8_us r 5 h11)
    (cut5_9_8_us r 3 h8)
    (cut5_7_8_9s r h5)
    (cut5_8_z_7s r 8 h9)

theorem seed27964 (r : Model) : Yes (asgn r) (seeds 27964) :=
  moveClause r 27964 (sparseMask 0x41f04c004d607c1084a0856086d08ee08f60969096e097d09d00b11327d32ad37bf38d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7575 r) rfl
  let h6 := neg h (eq7435 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq1206 r) rfl
  let h10 := pos h (eq609 r) rfl
  let h11 := pos h (eq620 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1144 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fiveTest r.q 3 9 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h7)
    (cut3_7_10_9s r h5)
    (cut3_8_10_7s r h6)
    (cut3_10_z_8s r 10 h8)
    (cut9_3_z_10p r 3)
    (cut9_7_z_up r 3 9 h13)
    (cut9_8_z_up r 3 7 h15)
    (cut9_10_z_up r 3 8)
    (cut7_3_9_10p r h10)
    (cut7_9_z_us r 9 3 h9)
    (cut7_8_9_up r 7 h14)
    (cut7_10_9_8p r )
    (cut8_3_z_10p r 7 h11)
    (cut8_9_z_up r 7 3 h16)
    (cut8_7_z_9p r 7 h12)
    (cut8_10_z_up r 7 8 h17)
    (cut10_3_z_up r 8 10)
    (cut10_9_z_up r 8 3)
    (cut10_7_z_up r 8 9)
    (cut10_8_z_up r 8 7)

theorem seed27965 (r : Model) : Yes (asgn r) (seeds 27965) :=
  moveClause r 27965 (sparseMask 0x4ea052705c207c10856093d0969097909ca0b110b413265328f3291329b329d32d1330138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 9 7 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_z_us r 4 3 h14)
    (cut3_7_z_9s r 4 h11)
    (cut3_10_z_7s r 4 h12)
    (cut3_4_z_10s r 4 h9)
    (cut9_3_z_up r 3 4 h15)
    (cut9_7_z_up r 3 9 h17)
    (cut9_10_z_up r 3 7)
    (cut9_4_z_10p r 3)
    (cut7_3_9_us r 4 h10)
    (cut7_9_z_us r 9 3 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_4_9_10p r h16)
    (cut10_3_z_up r 7 4)
    (cut10_9_z_up r 7 3)
    (cut10_7_z_up r 7 9)
    (cut10_4_z_up r 7 10)
    (cut4_3_10_us r 4 h8)
    (cut4_9_10_us r 3 h6)
    (cut4_7_10_9s r h5)
    (cut4_10_z_7s r 10 h7)

theorem seed27966 (r : Model) : Yes (asgn r) (seeds 27966) :=
  moveClause r 27966 (sparseMask 0x40104ea062106aa07c108560969097909ca0b1132393291329f32a1335f339b35a935bd38eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7178 r) rfl
  let h7 := neg h (eq7168 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6772 r) rfl
  let h13 := neg h (eq6728 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 9 7 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_5_us r 3 h13)
    (cut3_7_5_9s r h6)
    (cut3_10_5_7s r h7)
    (cut3_5_z_10s r 5 h11)
    (cut9_3_z_up r 3 5 h15)
    (cut9_7_z_up r 3 9 h17)
    (cut9_10_z_up r 3 7)
    (cut9_5_z_10p r 3)
    (cut7_3_9_us r 5 h12)
    (cut7_9_z_us r 9 3 h14)
    (cut7_10_9_up r 7 h18)
    (cut7_5_9_10p r h16)
    (cut10_3_z_up r 7 5)
    (cut10_9_z_up r 7 3)
    (cut10_7_z_up r 7 9)
    (cut10_5_z_up r 7 10)
    (cut5_3_10_us r 5 h10)
    (cut5_9_10_us r 3 h8)
    (cut5_7_10_9s r h5)
    (cut5_10_z_7s r 10 h9)

theorem seed27967 (r : Model) : Yes (asgn r) (seeds 27967) :=
  moveClause r 27967 (sparseMask 0xc9018704ea06ff077c083808560969097909ca0b11324d329132a332a533e7341136a336bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7305 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6772 r) rfl
  let h12 := neg h (eq6738 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 3 9 7 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_6_us r 3 h12)
    (cut3_7_6_9s r h5)
    (cut3_10_6_7s r h6)
    (cut3_6_z_10s r 6 h10)
    (cut9_3_z_up r 3 6 h14)
    (cut9_7_z_up r 3 9 h17)
    (cut9_10_z_up r 3 7)
    (cut9_6_z_10p r 3)
    (cut7_3_9_us r 6 h11)
    (cut7_9_z_us r 9 3 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_6_9_10p r h15)
    (cut10_3_z_up r 7 6)
    (cut10_9_z_up r 7 3)
    (cut10_7_z_up r 7 9)
    (cut10_6_z_up r 7 10)
    (cut6_3_10_us r 6 h9)
    (cut6_9_10_us r 3 h7)
    (cut6_7_10_9p r h16)
    (cut6_10_z_7s r 10 h8)

theorem seed27968 (r : Model) : Yes (asgn r) (seeds 27968) :=
  moveClause r 27968 (sparseMask 0x41304c404d604ea07c1085608790969097909ca09d00b11327b32ab37a13863) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7517 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6785 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq1206 r) rfl
  let h10 := pos h (eq611 r) rfl
  let h11 := pos h (eq620 r) rfl
  let h12 := pos h (eq630 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 3 9 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_8_us r 3 h8)
    (cut3_7_8_9s r h5)
    (cut3_10_8_7s r h6)
    (cut3_8_z_10s r 8 h7)
    (cut9_3_z_up r 3 8 h12)
    (cut9_7_z_up r 3 9 h13)
    (cut9_10_z_up r 3 7)
    (cut9_8_z_10p r 3)
    (cut7_3_9_8p r h10)
    (cut7_9_z_us r 9 3 h9)
    (cut7_10_9_up r 7 h14)
    (cut7_8_9_10p r )
    (cut10_3_z_up r 7 8)
    (cut10_9_z_up r 7 3)
    (cut10_7_z_up r 7 9)
    (cut10_8_z_up r 7 10)
    (cut8_3_10_up r 8 h11)
    (cut8_9_10_up r 3)
    (cut8_7_10_9p r )
    (cut8_10_z_up r 10 7 h15)

theorem seed27969 (r : Model) : Yes (asgn r) (seeds 27969) :=
  moveClause r 27969 (sparseMask 0x5100cd01a301aa01c004c504d804ea0807084a085608ee08f60969096e0b110c0b3171317931b731b93263341f342137af) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq42 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq6972 r) rfl
  let h7 := neg h (eq6971 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6664 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 9 8 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h8)
    (cut3_8_7_9s r h5)
    (cut3_0_7_8s r h6)
    (cut3_7_z_us r 7 0 h14)
    (cut9_3_z_up r 3 7 h19)
    (cut9_8_z_up r 3 9 h23)
    (cut9_0_z_up r 3 8 h17)
    (cut9_7_z_up r 3 0 h21)
    (cut8_3_9_up r 7 h18)
    (cut8_9_z_up r 9 3 h24)
    (cut8_0_9_up r 8 h16)
    (cut8_7_9_up r 0 h20)
    (cut0_3_8_7s r h7)
    (cut0_9_8_us r 3 h9)
    (cut0_8_z_9s r 8 h10)
    (cut0_7_8_us r 0 h12)
    (cut7_3_z_us r 0 7 h15)
    (cut7_9_z_us r 0 3 h13)
    (cut7_8_z_9p r 0 h22)
    (cut7_0_z_8s r 0 h11)

theorem seed27970 (r : Model) : Yes (asgn r) (seeds 27970) :=
  moveClause r 27970 (sparseMask 0xcd01a301f102c202d404c504d804ea0807084a085608ee08f60969096e0a370b1131af31b331bb31ef32633713371537af) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq7350 r) rfl
  let h7 := neg h (eq7349 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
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
  fiveTestAlt r.q 3 9 8 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h8)
    (cut3_8_7_9s r h5)
    (cut3_1_7_8s r h6)
    (cut3_7_z_us r 7 1 h14)
    (cut9_3_z_up r 3 7 h19)
    (cut9_8_z_up r 3 9 h23)
    (cut9_1_z_up r 3 8 h17)
    (cut9_7_z_up r 3 1 h21)
    (cut8_3_9_up r 7 h18)
    (cut8_9_z_up r 9 3 h24)
    (cut8_1_9_up r 8 h16)
    (cut8_7_9_up r 1 h20)
    (cut1_3_8_7s r h7)
    (cut1_9_8_us r 3 h10)
    (cut1_8_z_9s r 8 h9)
    (cut1_7_8_us r 1 h12)
    (cut7_3_z_us r 1 7 h15)
    (cut7_9_z_us r 1 3 h13)
    (cut7_8_z_9p r 1 h22)
    (cut7_1_z_8s r 1 h11)

theorem seed27971 (r : Model) : Yes (asgn r) (seeds 27971) :=
  moveClause r 27971 (sparseMask 0xc501a3030503d003e2049704d804ea066d06c006d008f60957096e0a8b0b1131a131a531bd31f1323933833563356535bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7179 r) rfl
  let h6 := neg h (eq7134 r) rfl
  let h7 := neg h (eq7133 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6728 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq824 r) rfl
  let h16 := neg h (eq589 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 9 8 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_5_us r 3 h9)
    (cut3_8_5_9s r h5)
    (cut3_2_5_8s r h6)
    (cut3_5_z_us r 5 2 h15)
    (cut9_3_z_up r 3 5 h20)
    (cut9_8_z_up r 3 9 h23)
    (cut9_2_z_up r 3 8 h18)
    (cut9_5_z_up r 3 2 h22)
    (cut8_3_9_up r 5 h19)
    (cut8_9_z_up r 9 3 h24)
    (cut8_2_9_up r 8 h17)
    (cut8_5_9_up r 2 h21)
    (cut2_3_8_5s r h7)
    (cut2_9_8_us r 3 h11)
    (cut2_8_z_9s r 8 h10)
    (cut2_5_8_us r 2 h13)
    (cut5_3_z_us r 2 5 h16)
    (cut5_9_z_us r 2 3 h14)
    (cut5_8_z_9s r 2 h8)
    (cut5_2_z_8s r 2 h12)

theorem seed27972 (r : Model) : Yes (asgn r) (seeds 27972) :=
  moveClause r 27972 (sparseMask 0xc901a304af04d804ea051b05da05ec07450790079e08f60961096e0b110b59324d32d732d932df32ef33ff36a536a736bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq7295 r) rfl
  let h7 := neg h (eq7294 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6819 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6808 r) rfl
  let h12 := neg h (eq6807 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 9 8 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h13)
    (cut3_8_6_9s r h5)
    (cut3_4_6_8s r h7)
    (cut3_6_z_us r 6 4 h15)
    (cut9_3_z_up r 3 6 h18)
    (cut9_8_z_up r 3 9 h23)
    (cut9_4_z_up r 3 8 h20)
    (cut9_6_z_up r 3 4 h22)
    (cut8_3_9_up r 6 h17)
    (cut8_9_z_up r 9 3 h24)
    (cut8_4_9_up r 8 h19)
    (cut8_6_9_up r 4 h21)
    (cut4_3_8_6s r h6)
    (cut4_9_8_us r 3 h10)
    (cut4_8_z_9s r 8 h9)
    (cut4_6_8_us r 4 h12)
    (cut6_3_z_us r 4 6 h16)
    (cut6_9_z_us r 4 3 h14)
    (cut6_8_z_9s r 4 h8)
    (cut6_4_z_8s r 4 h11)

theorem seed27973 (r : Model) : Yes (asgn r) (seeds 27973) :=
  moveClause r 27973 (sparseMask 0x40d04c504d804ea051b05da05ec0807084a0856087308ee08f60969096e0b110b63326332db32dd32df32ef3793379537af) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq7414 r) rfl
  let h7 := neg h (eq7413 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6811 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 8 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h12)
    (cut3_8_7_9s r h5)
    (cut3_4_7_8s r h7)
    (cut3_7_z_us r 7 4 h14)
    (cut9_3_z_up r 3 7 h17)
    (cut9_8_z_up r 3 9 h23)
    (cut9_4_z_up r 3 8 h19)
    (cut9_7_z_up r 3 4 h21)
    (cut8_3_9_up r 7 h16)
    (cut8_9_z_up r 9 3 h24)
    (cut8_4_9_up r 8 h18)
    (cut8_7_9_up r 4 h20)
    (cut4_3_8_7s r h6)
    (cut4_9_8_us r 3 h9)
    (cut4_8_z_9s r 8 h8)
    (cut4_7_8_us r 4 h11)
    (cut7_3_z_us r 4 7 h15)
    (cut7_9_z_us r 4 3 h13)
    (cut7_8_z_9p r 4 h22)
    (cut7_4_z_8s r 4 h10)

theorem seed27974 (r : Model) : Yes (asgn r) (seeds 27974) :=
  moveClause r 27974 (sparseMask 0x41f051b05da05ec087308f6096e09a90b110b7532ad32df32e132ef3867386938d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7520 r) rfl
  let h7 := neg h (eq7519 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6786 r) rfl
  let h12 := neg h (eq1238 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 8 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h11)
    (cut3_8_10_9s r h5)
    (cut3_4_10_8s r h7)
    (cut3_10_z_us r 10 4 h12)
    (cut9_3_z_10p r 3)
    (cut9_8_z_up r 3 9 h15)
    (cut9_4_z_up r 3 8 h14)
    (cut9_10_z_up r 3 4)
    (cut8_3_9_10p r )
    (cut8_9_z_up r 9 3 h16)
    (cut8_4_9_up r 8 h13)
    (cut8_10_9_up r 4)
    (cut4_3_8_10s r h6)
    (cut4_9_8_us r 3 h10)
    (cut4_8_z_9s r 8 h8)
    (cut4_10_8_us r 4 h9)
    (cut10_3_z_up r 4 10)
    (cut10_9_z_up r 4 3)
    (cut10_8_z_up r 4 9)
    (cut10_4_z_up r 4 8)

theorem seed27975 (r : Model) : Yes (asgn r) (seeds 27975) :=
  moveClause r 27975 (sparseMask 0x40d04c504d804ea061506c006d007b1084a0856087308ee08f60969096e0b11323532633369336b336f33833797379937af) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq7416 r) rfl
  let h7 := neg h (eq7415 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 8 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h12)
    (cut3_8_7_9s r h5)
    (cut3_5_7_8s r h7)
    (cut3_7_z_5s r 7 h13)
    (cut9_3_z_up r 3 7 h17)
    (cut9_8_z_up r 3 9 h23)
    (cut9_5_z_up r 3 8 h19)
    (cut9_7_z_up r 3 5 h21)
    (cut8_3_9_up r 7 h16)
    (cut8_9_z_up r 9 3 h24)
    (cut8_5_9_up r 8 h18)
    (cut8_7_9_up r 5 h20)
    (cut5_3_8_7s r h6)
    (cut5_9_8_us r 3 h9)
    (cut5_8_z_9s r 8 h8)
    (cut5_7_8_us r 5 h11)
    (cut7_3_z_us r 5 7 h15)
    (cut7_9_z_us r 5 3 h14)
    (cut7_8_z_9p r 5 h22)
    (cut7_5_z_8s r 5 h10)

theorem seed27976 (r : Model) : Yes (asgn r) (seeds 27976) :=
  moveClause r 27976 (sparseMask 0x41f061506c006d0087308f6096e09710b11323b32ad336f33733383386b386d38d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7522 r) rfl
  let h7 := neg h (eq7521 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6786 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := pos h (eq865 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h11)
    (cut3_8_10_9s r h5)
    (cut3_5_10_8s r h7)
    (cut3_10_z_5s r 10 h12)
    (cut9_3_z_10p r 3)
    (cut9_8_z_up r 3 9 h15)
    (cut9_5_z_up r 3 8 h14)
    (cut9_10_z_up r 3 5)
    (cut8_3_9_10p r )
    (cut8_9_z_up r 9 3 h16)
    (cut8_5_9_up r 8 h13)
    (cut8_10_9_up r 5)
    (cut5_3_8_10s r h6)
    (cut5_9_8_us r 3 h10)
    (cut5_8_z_9s r 8 h8)
    (cut5_10_8_us r 5 h9)
    (cut10_3_z_up r 5 10)
    (cut10_9_z_up r 5 3)
    (cut10_8_z_up r 5 9)
    (cut10_5_z_up r 5 8)

theorem seed27977 (r : Model) : Yes (asgn r) (seeds 27977) :=
  moveClause r 27977 (sparseMask 0x40104d804ea060906c006d006f30790079e087308f6096e0b11323932453247327533493363336533f133ff35af35bf3705) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7342 r) rfl
  let h6 := neg h (eq7179 r) rfl
  let h7 := neg h (eq7171 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6758 r) rfl
  let h14 := neg h (eq6735 r) rfl
  let h15 := neg h (eq6734 r) rfl
  let h16 := neg h (eq6728 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 8 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_5_us r 3 h16)
    (cut3_8_5_9s r h6)
    (cut3_6_5_8s r h7)
    (cut3_5_z_6s r 5 h15)
    (cut9_3_z_up r 3 5 h18)
    (cut9_8_z_up r 3 9 h23)
    (cut9_6_z_up r 3 8 h22)
    (cut9_5_z_up r 3 6 h20)
    (cut8_3_9_up r 5 h17)
    (cut8_9_z_up r 9 3 h24)
    (cut8_6_9_up r 8 h21)
    (cut8_5_9_up r 6 h19)
    (cut6_3_8_us r 5 h13)
    (cut6_9_8_us r 3 h9)
    (cut6_8_z_9s r 8 h8)
    (cut6_5_8_us r 6 h10)
    (cut5_3_6_us r 5 h14)
    (cut5_9_6_us r 3 h12)
    (cut5_8_6_9s r h5)
    (cut5_6_z_8s r 6 h11)

theorem seed27978 (r : Model) : Yes (asgn r) (seeds 27978) :=
  moveClause r 27978 (sparseMask 0x40d04c504d804ea06f30790079e07b5084a0856087308ee08f60969096e0b113249326333eb33ed33f133ff379b379d37af) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq7418 r) rfl
  let h7 := neg h (eq7417 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6946 r) rfl
  let h11 := neg h (eq6945 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq6736 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 8 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h12)
    (cut3_8_7_9s r h5)
    (cut3_6_7_8s r h7)
    (cut3_7_z_6s r 7 h13)
    (cut9_3_z_up r 3 7 h17)
    (cut9_8_z_up r 3 9 h23)
    (cut9_6_z_up r 3 8 h19)
    (cut9_7_z_up r 3 6 h21)
    (cut8_3_9_up r 7 h16)
    (cut8_9_z_up r 9 3 h24)
    (cut8_6_9_up r 8 h18)
    (cut8_7_9_up r 6 h20)
    (cut6_3_8_7s r h6)
    (cut6_9_8_us r 3 h9)
    (cut6_8_z_9s r 8 h8)
    (cut6_7_8_us r 6 h11)
    (cut7_3_z_us r 6 7 h15)
    (cut7_9_z_us r 6 3 h14)
    (cut7_8_z_9p r 6 h22)
    (cut7_6_z_8s r 6 h10)

theorem seed27979 (r : Model) : Yes (asgn r) (seeds 27979) :=
  moveClause r 27979 (sparseMask 0x41f06f30790079e087308f6096e09750b11324f32ad33f133f533ff386f387138d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7524 r) rfl
  let h7 := neg h (eq7523 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6786 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 8 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h11)
    (cut3_8_10_9s r h5)
    (cut3_6_10_8s r h7)
    (cut3_10_z_6s r 10 h12)
    (cut9_3_z_10p r 3)
    (cut9_8_z_up r 3 9 h15)
    (cut9_6_z_up r 3 8 h14)
    (cut9_10_z_up r 3 6)
    (cut8_3_9_10p r )
    (cut8_9_z_up r 9 3 h16)
    (cut8_6_9_up r 8 h13)
    (cut8_10_9_up r 6)
    (cut6_3_8_10s r h6)
    (cut6_9_8_us r 3 h10)
    (cut6_8_z_9s r 8 h8)
    (cut6_10_8_us r 6 h9)
    (cut10_3_z_up r 6 10)
    (cut10_9_z_up r 6 3)
    (cut10_8_z_up r 6 9)
    (cut10_6_z_up r 6 8)

theorem seed27980 (r : Model) : Yes (asgn r) (seeds 27980) :=
  moveClause r 27980 (sparseMask 0x4d804ea051505da05ec07bb084a0856087308ee08f6093d0968096e0b110b413255325732773279329332cf32db32dd37d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq652 r) rfl
  let h5 := neg h (eq7447 r) rfl
  let h6 := neg h (eq6810 r) rfl
  let h7 := neg h (eq6809 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := neg h (eq6773 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6759 r) rfl
  let h12 := neg h (eq6743 r) rfl
  let h13 := neg h (eq6742 r) rfl
  let h14 := neg h (eq1184 r) rfl
  let h15 := pos h (eq621 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 8 7 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_z_us r 4 3 h14)
    (cut3_8_z_9s r 4 h9)
    (cut3_7_z_8s r 4 h11)
    (cut3_4_z_7s r 4 h13)
    (cut9_3_z_up r 3 4 h16)
    (cut9_8_z_up r 3 9 h22)
    (cut9_7_z_up r 3 8 h20)
    (cut9_4_z_up r 3 7 h18)
    (cut8_3_9_up r 4 h15)
    (cut8_9_z_up r 9 3 h24)
    (cut8_7_9_up r 8 h19)
    (cut8_4_9_up r 7 h17)
    (cut7_3_8_us r 4 h10)
    (cut7_9_8_up r 3 h23)
    (cut7_8_z_9p r 8 h21)
    (cut7_4_8_us r 7 h6)
    (cut4_3_7_us r 4 h12)
    (cut4_9_7_us r 3 h8)
    (cut4_8_7_9s r h5)
    (cut4_7_z_8s r 7 h7)

theorem seed27981 (r : Model) : Yes (asgn r) (seeds 27981) :=
  moveClause r 27981 (sparseMask 0x40704d804ea06ed0790079e07bb084a0856087308e208ee08f60968096e0b11324d325d325f327933e333eb33ed36ad36bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq7298 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq969 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 8 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_6_us r 3 h13)
    (cut3_8_6_9s r h5)
    (cut3_7_6_8s r h6)
    (cut3_6_z_7s r 6 h12)
    (cut9_3_z_up r 3 6 h15)
    (cut9_8_z_up r 3 9 h22)
    (cut9_7_z_up r 3 8 h19)
    (cut9_6_z_up r 3 7 h17)
    (cut8_3_9_up r 6 h14)
    (cut8_9_z_up r 9 3 h24)
    (cut8_7_9_up r 8 h18)
    (cut8_6_9_up r 7 h16)
    (cut7_3_8_us r 6 h10)
    (cut7_9_8_up r 3 h23)
    (cut7_8_z_9p r 8 h21)
    (cut7_6_8_us r 7 h7)
    (cut6_3_7_us r 6 h11)
    (cut6_9_7_us r 3 h9)
    (cut6_8_7_9p r h20)
    (cut6_7_z_8s r 7 h8)

theorem seed27982 (r : Model) : Yes (asgn r) (seeds 27982) :=
  moveClause r 27982 (sparseMask 0xc901a304d804ea06ed0790079e07bb084a085608e208ee08f60968096e0b11324d325d325f327933e333eb33ed36ad36bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq7298 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6760 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := pos h (eq621 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq969 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 9 8 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_6_us r 3 h13)
    (cut3_8_6_9s r h5)
    (cut3_7_6_8s r h6)
    (cut3_6_z_7s r 6 h12)
    (cut9_3_z_up r 3 6 h15)
    (cut9_8_z_up r 3 9 h22)
    (cut9_7_z_up r 3 8 h19)
    (cut9_6_z_up r 3 7 h17)
    (cut8_3_9_up r 6 h14)
    (cut8_9_z_up r 9 3 h24)
    (cut8_7_9_up r 8 h18)
    (cut8_6_9_up r 7 h16)
    (cut7_3_8_us r 6 h10)
    (cut7_9_8_up r 3 h23)
    (cut7_8_z_9p r 8 h21)
    (cut7_6_8_us r 7 h7)
    (cut6_3_7_us r 6 h11)
    (cut6_9_7_us r 3 h9)
    (cut6_8_7_9p r h20)
    (cut6_7_z_8s r 7 h8)

theorem seed27983 (r : Model) : Yes (asgn r) (seeds 27983) :=
  moveClause r 27983 (sparseMask 0x41f04c207bb084a0856087308ee08f60968096e097909cc0b11326532ad387338d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq529 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7576 r) rfl
  let h6 := neg h (eq7525 r) rfl
  let h7 := neg h (eq6786 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := pos h (eq610 r) rfl
  let h10 := pos h (eq1062 r) rfl
  let h11 := pos h (eq1068 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTest r.q 3 9 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_10_us r 3 h7)
    (cut3_8_10_9s r h5)
    (cut3_7_10_8s r h6)
    (cut3_10_z_7s r 10 h8)
    (cut9_3_z_10p r 3)
    (cut9_8_z_up r 3 9 h13)
    (cut9_7_z_up r 3 8 h11)
    (cut9_10_z_up r 3 7)
    (cut8_3_9_10p r )
    (cut8_9_z_up r 9 3 h15)
    (cut8_7_9_up r 8 h10)
    (cut8_10_9_up r 7)
    (cut7_3_8_10p r h9)
    (cut7_9_8_up r 3 h14)
    (cut7_8_z_9p r 8 h12)
    (cut7_10_8_up r 7 h16)
    (cut10_3_z_up r 7 10)
    (cut10_9_z_up r 7 3)
    (cut10_8_z_up r 7 9)
    (cut10_7_z_up r 7 8)

theorem seed27984 (r : Model) : Yes (asgn r) (seeds 27984) :=
  moveClause r 27984 (sparseMask 0x40104d804ea0621087308f6096e097d0b113239329f32a13373339b35b535bf38ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7179 r) rfl
  let h7 := neg h (eq7174 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 8 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_5_us r 3 h12)
    (cut3_8_5_9s r h6)
    (cut3_10_5_8s r h7)
    (cut3_5_z_10s r 5 h11)
    (cut9_3_z_up r 3 5 h14)
    (cut9_8_z_up r 3 9 h15)
    (cut9_10_z_up r 3 8)
    (cut9_5_z_10p r 3)
    (cut8_3_9_up r 5 h13)
    (cut8_9_z_up r 9 3 h16)
    (cut8_10_9_up r 8)
    (cut8_5_9_10p r )
    (cut10_3_z_up r 8 5)
    (cut10_9_z_up r 8 3)
    (cut10_8_z_up r 8 9)
    (cut10_5_z_up r 8 10)
    (cut5_3_10_us r 5 h10)
    (cut5_9_10_us r 3 h8)
    (cut5_8_10_9s r h5)
    (cut5_10_z_8s r 10 h9)

theorem seed27985 (r : Model) : Yes (asgn r) (seeds 27985) :=
  moveClause r 27985 (sparseMask 0xc501a304d804ea062108f6096e097d0b113239329f32a13373339b35b535bf38ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7179 r) rfl
  let h7 := neg h (eq7174 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6780 r) rfl
  let h11 := neg h (eq6779 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := pos h (eq621 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 9 8 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_5_us r 3 h12)
    (cut3_8_5_9s r h6)
    (cut3_10_5_8s r h7)
    (cut3_5_z_10s r 5 h11)
    (cut9_3_z_up r 3 5 h14)
    (cut9_8_z_up r 3 9 h15)
    (cut9_10_z_up r 3 8)
    (cut9_5_z_10p r 3)
    (cut8_3_9_up r 5 h13)
    (cut8_9_z_up r 9 3 h16)
    (cut8_10_9_up r 8)
    (cut8_5_9_10p r )
    (cut10_3_z_up r 8 5)
    (cut10_9_z_up r 8 3)
    (cut10_8_z_up r 8 9)
    (cut10_5_z_up r 8 10)
    (cut5_3_10_us r 5 h10)
    (cut5_9_10_us r 3 h8)
    (cut5_8_10_9s r h5)
    (cut5_10_z_8s r 10 h9)

theorem seed27986 (r : Model) : Yes (asgn r) (seeds 27986) :=
  moveClause r 27986 (sparseMask 0xc901a304d804ea06ff08de08f6096e097d0b11324d32a332a533f5341136b136bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq7300 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := pos h (eq621 r) rfl
  let h13 := pos h (eq630 r) rfl
  let h14 := pos h (eq1136 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 3 9 8 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_6_us r 3 h11)
    (cut3_8_6_9s r h5)
    (cut3_10_6_8s r h6)
    (cut3_6_z_10s r 6 h10)
    (cut9_3_z_up r 3 6 h13)
    (cut9_8_z_up r 3 9 h15)
    (cut9_10_z_up r 3 8)
    (cut9_6_z_10p r 3)
    (cut8_3_9_up r 6 h12)
    (cut8_9_z_up r 9 3 h16)
    (cut8_10_9_up r 8)
    (cut8_6_9_10p r )
    (cut10_3_z_up r 8 6)
    (cut10_9_z_up r 8 3)
    (cut10_8_z_up r 8 9)
    (cut10_6_z_up r 8 10)
    (cut6_3_10_us r 6 h9)
    (cut6_9_10_us r 3 h7)
    (cut6_8_10_9p r h14)
    (cut6_10_z_8s r 10 h8)

theorem seed27987 (r : Model) : Yes (asgn r) (seeds 27987) :=
  moveClause r 27987 (sparseMask 0x40d04d804ea07c7087308f60966096e097d09cc0b11326332a732a937a137af) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := pos h (eq621 r) rfl
  let h11 := pos h (eq630 r) rfl
  let h12 := pos h (eq1148 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1208 r) rfl
  let h15 := pos h (eq1255 r) rfl
  fiveTest r.q 3 9 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_7_us r 3 h9)
    (cut3_8_7_9s r h5)
    (cut3_10_7_8s r h6)
    (cut3_7_z_10s r 7 h8)
    (cut9_3_z_up r 3 7 h11)
    (cut9_8_z_up r 3 9 h12)
    (cut9_10_z_up r 3 8)
    (cut9_7_z_10p r 3)
    (cut8_3_9_up r 7 h10)
    (cut8_9_z_up r 9 3 h14)
    (cut8_10_9_up r 8)
    (cut8_7_9_10p r )
    (cut10_3_z_up r 8 7)
    (cut10_9_z_up r 8 3)
    (cut10_8_z_up r 8 9)
    (cut10_7_z_up r 8 10)
    (cut7_3_10_us r 7 h7)
    (cut7_9_10_up r 3 h13)
    (cut7_8_10_9p r )
    (cut7_10_z_8p r 10 h15)

theorem seed27988 (r : Model) : Yes (asgn r) (seeds 27988) :=
  moveClause r 27988 (sparseMask 0xcd01a304d804ea07c708f60966096e097d09cc0b11326332a732a937a137af) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq7420 r) rfl
  let h7 := neg h (eq6784 r) rfl
  let h8 := neg h (eq6783 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := pos h (eq621 r) rfl
  let h11 := pos h (eq630 r) rfl
  let h12 := pos h (eq1148 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1208 r) rfl
  let h15 := pos h (eq1255 r) rfl
  fiveTestAlt r.q 3 9 8 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_7_us r 3 h9)
    (cut3_8_7_9s r h5)
    (cut3_10_7_8s r h6)
    (cut3_7_z_10s r 7 h8)
    (cut9_3_z_up r 3 7 h11)
    (cut9_8_z_up r 3 9 h12)
    (cut9_10_z_up r 3 8)
    (cut9_7_z_10p r 3)
    (cut8_3_9_up r 7 h10)
    (cut8_9_z_up r 9 3 h14)
    (cut8_10_9_up r 8)
    (cut8_7_9_10p r )
    (cut10_3_z_up r 8 7)
    (cut10_9_z_up r 8 3)
    (cut10_8_z_up r 8 9)
    (cut10_7_z_up r 8 10)
    (cut7_3_10_us r 7 h7)
    (cut7_9_10_up r 3 h13)
    (cut7_8_10_9p r )
    (cut7_10_z_8p r 10 h15)

theorem seed27989 (r : Model) : Yes (asgn r) (seeds 27989) :=
  moveClause r 27989 (sparseMask 0x40704af04ea05270745079e096109810b110b59324d32f132f732f93301340336bf36c136c3) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7309 r) rfl
  let h6 := neg h (eq7308 r) rfl
  let h7 := neg h (eq7307 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6823 r) rfl
  let h12 := neg h (eq6820 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq932 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 3 9 10 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_6_us r 3 h13)
    (cut3_10_6_9s r h7)
    (cut3_4_6_10s r h6)
    (cut3_6_z_us r 6 4 h15)
    (cut9_3_z_up r 3 6 h17)
    (cut9_10_z_up r 3 9)
    (cut9_4_z_10p r 3)
    (cut9_6_z_up r 3 4 h18)
    (cut10_3_z_up r 9 6)
    (cut10_9_z_up r 9 3)
    (cut10_4_z_up r 9 10)
    (cut10_6_z_up r 9 4)
    (cut4_3_10_6s r h5)
    (cut4_9_10_us r 3 h9)
    (cut4_10_z_9s r 10 h12)
    (cut4_6_10_us r 4 h11)
    (cut6_3_z_us r 4 6 h16)
    (cut6_9_z_us r 4 3 h14)
    (cut6_10_z_9s r 4 h8)
    (cut6_4_z_10s r 4 h10)

theorem seed27990 (r : Model) : Yes (asgn r) (seeds 27990) :=
  moveClause r 27990 (sparseMask 0x40d04c504ea0527080708560969098109ca0b110b63326332f132fb32fd330137b137b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq7428 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 9 10 4 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h12)
    (cut3_10_7_9s r h7)
    (cut3_4_7_10s r h6)
    (cut3_7_z_us r 7 4 h14)
    (cut9_3_z_up r 3 7 h16)
    (cut9_10_z_up r 3 9)
    (cut9_4_z_10p r 3)
    (cut9_7_z_up r 3 4 h17)
    (cut10_3_z_up r 9 7)
    (cut10_9_z_up r 9 3)
    (cut10_4_z_up r 9 10)
    (cut10_7_z_up r 9 4)
    (cut4_3_10_7s r h5)
    (cut4_9_10_us r 3 h8)
    (cut4_10_z_9s r 10 h11)
    (cut4_7_10_us r 4 h10)
    (cut7_3_z_us r 4 7 h15)
    (cut7_9_z_us r 4 3 h13)
    (cut7_10_z_9p r 4 h18)
    (cut7_4_z_10s r 4 h9)

theorem seed27991 (r : Model) : Yes (asgn r) (seeds 27991) :=
  moveClause r 27991 (sparseMask 0x41304d904ea052705d808b308f6096e09810b110b6b327b32f132ff3301386538673869) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7520 r) rfl
  let h6 := neg h (eq7519 r) rfl
  let h7 := neg h (eq7518 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h11)
    (cut3_10_8_9s r h7)
    (cut3_4_8_10s r h6)
    (cut3_8_z_us r 8 4 h12)
    (cut9_3_z_up r 3 8 h14)
    (cut9_10_z_up r 3 9)
    (cut9_4_z_10p r 3)
    (cut9_8_z_up r 3 4 h16)
    (cut10_3_z_up r 9 8)
    (cut10_9_z_up r 9 3)
    (cut10_4_z_up r 9 10)
    (cut10_8_z_up r 9 4)
    (cut4_3_10_8s r h5)
    (cut4_9_10_us r 3 h8)
    (cut4_10_z_9s r 10 h10)
    (cut4_8_10_us r 4 h9)
    (cut8_3_z_us r 4 8 h13)
    (cut8_9_z_up r 4 3 h17)
    (cut8_10_z_9p r 4)
    (cut8_4_z_10p r 4 h15)

theorem seed27992 (r : Model) : Yes (asgn r) (seeds 27992) :=
  moveClause r 27992 (sparseMask 0x40d04c504ea062107b108560969098109ca0b1132353263338733913393339b37b137b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq7428 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6895 r) rfl
  let h12 := neg h (eq6749 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 3 9 10 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_7_us r 3 h12)
    (cut3_10_7_9s r h7)
    (cut3_5_7_10s r h6)
    (cut3_7_z_5s r 7 h13)
    (cut9_3_z_up r 3 7 h16)
    (cut9_10_z_up r 3 9)
    (cut9_5_z_10p r 3)
    (cut9_7_z_up r 3 5 h17)
    (cut10_3_z_up r 9 7)
    (cut10_9_z_up r 9 3)
    (cut10_5_z_up r 9 10)
    (cut10_7_z_up r 9 5)
    (cut5_3_10_7s r h5)
    (cut5_9_10_us r 3 h8)
    (cut5_10_z_9s r 10 h11)
    (cut5_7_10_us r 5 h10)
    (cut7_3_z_us r 5 7 h15)
    (cut7_9_z_us r 5 3 h14)
    (cut7_10_z_9p r 5 h18)
    (cut7_5_z_10s r 5 h9)

theorem seed27993 (r : Model) : Yes (asgn r) (seeds 27993) :=
  moveClause r 27993 (sparseMask 0x41304d904ea062106be086508f6096e09810b113237327b33873397339b3865386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq7518 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq6727 r) rfl
  let h13 := neg h (eq622 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 3 9 10 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h11)
    (cut3_10_8_9s r h7)
    (cut3_5_8_10s r h6)
    (cut3_8_z_5s r 8 h12)
    (cut9_3_z_up r 3 8 h14)
    (cut9_10_z_up r 3 9)
    (cut9_5_z_10p r 3)
    (cut9_8_z_up r 3 5 h16)
    (cut10_3_z_up r 9 8)
    (cut10_9_z_up r 9 3)
    (cut10_5_z_up r 9 10)
    (cut10_8_z_up r 9 5)
    (cut5_3_10_8s r h5)
    (cut5_9_10_us r 3 h8)
    (cut5_10_z_9s r 10 h10)
    (cut5_8_10_us r 5 h9)
    (cut8_3_z_us r 5 8 h13)
    (cut8_9_z_up r 5 3 h17)
    (cut8_10_z_9p r 5)
    (cut8_5_z_10p r 5 h15)

theorem seed27994 (r : Model) : Yes (asgn r) (seeds 27994) :=
  moveClause r 27994 (sparseMask 0x41304c204d904ea07c70848086d08ec08f60966096e098109ca0b113261327b38653873) (by decide +kernel) fun h =>
  let h0 := neg h (eq523 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7525 r) rfl
  let h6 := neg h (eq7518 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq622 r) rfl
  let h10 := pos h (eq610 r) rfl
  let h11 := pos h (eq630 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  fiveTest r.q 3 9 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_9_8_us r 3 h7)
    (cut3_10_8_9s r h6)
    (cut3_7_8_10s r h5)
    (cut3_8_z_7s r 8 h8)
    (cut9_3_z_up r 3 8 h11)
    (cut9_10_z_up r 3 9)
    (cut9_7_z_10p r 3)
    (cut9_8_z_up r 3 7 h14)
    (cut10_3_z_up r 9 8)
    (cut10_9_z_up r 9 3)
    (cut10_7_z_up r 9 10)
    (cut10_8_z_up r 9 7)
    (cut7_3_10_8p r h10)
    (cut7_9_10_up r 3 h15)
    (cut7_10_z_9p r 10 h17)
    (cut7_8_10_up r 7 h13)
    (cut8_3_z_us r 7 8 h9)
    (cut8_9_z_up r 7 3 h16)
    (cut8_10_z_9p r 7)
    (cut8_7_z_10p r 7 h12)

theorem seed27995 (r : Model) : Yes (asgn r) (seeds 27995) :=
  moveClause r 27995 (sparseMask 0x4d604ea051b05d805ec0879093d09810b110b41326b326d329532ab32df32ff3881) (by decide +kernel) fun h =>
  let h0 := neg h (eq1442 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7532 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6785 r) rfl
  let h9 := neg h (eq6774 r) rfl
  let h10 := neg h (eq6754 r) rfl
  let h11 := neg h (eq6753 r) rfl
  let h12 := neg h (eq1184 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq759 r) rfl
  fiveTest r.q 3 9 10 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_z_us r 4 3 h12)
    (cut3_10_z_9s r 4 h9)
    (cut3_8_z_10s r 4 h8)
    (cut3_4_z_8s r 4 h11)
    (cut9_3_z_up r 3 4 h14)
    (cut9_10_z_up r 3 9)
    (cut9_8_z_10p r 3)
    (cut9_4_z_up r 3 8 h16)
    (cut10_3_z_up r 9 4)
    (cut10_9_z_up r 9 3)
    (cut10_8_z_up r 9 10)
    (cut10_4_z_up r 9 8)
    (cut8_3_10_up r 4 h13)
    (cut8_9_10_up r 3)
    (cut8_10_z_9p r 10)
    (cut8_4_10_up r 8 h15)
    (cut4_3_8_us r 4 h10)
    (cut4_9_8_us r 3 h7)
    (cut4_10_8_9s r h5)
    (cut4_8_z_10s r 8 h6)

theorem seed27996 (r : Model) : Yes (asgn r) (seeds 27996) :=
  moveClause r 27996 (sparseMask 0x40104d604ea061506be06d0087909810b113239326f3271336f339735c135cb3895) (by decide +kernel) fun h =>
  let h0 := neg h (eq514 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7185 r) rfl
  let h7 := neg h (eq7180 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6756 r) rfl
  let h11 := neg h (eq6755 r) rfl
  let h12 := neg h (eq6728 r) rfl
  let h13 := pos h (eq620 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq873 r) rfl
  fiveTest r.q 3 9 10 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_5_us r 3 h12)
    (cut3_10_5_9s r h7)
    (cut3_8_5_10s r h6)
    (cut3_5_z_8s r 5 h11)
    (cut9_3_z_up r 3 5 h14)
    (cut9_10_z_up r 3 9)
    (cut9_8_z_10p r 3)
    (cut9_5_z_up r 3 8 h16)
    (cut10_3_z_up r 9 5)
    (cut10_9_z_up r 9 3)
    (cut10_8_z_up r 9 10)
    (cut10_5_z_up r 9 8)
    (cut8_3_10_up r 5 h13)
    (cut8_9_10_up r 3)
    (cut8_10_z_9p r 10)
    (cut8_5_10_up r 8 h15)
    (cut5_3_8_us r 5 h10)
    (cut5_9_8_us r 3 h9)
    (cut5_10_8_9s r h5)
    (cut5_8_z_10s r 8 h8)

theorem seed27997 (r : Model) : Yes (asgn r) (seeds 27997) :=
  moveClause r 27997 (sparseMask 0x40704d604ea06f3078e079e0879098109c20b11324d3273327533f1340d36bf36cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq517 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7313 r) rfl
  let h6 := neg h (eq7307 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6757 r) rfl
  let h11 := neg h (eq6738 r) rfl
  let h12 := pos h (eq620 r) rfl
  let h13 := pos h (eq630 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1250 r) rfl
  fiveTest r.q 3 9 10 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_6_us r 3 h11)
    (cut3_10_6_9s r h6)
    (cut3_8_6_10s r h5)
    (cut3_6_z_8s r 6 h10)
    (cut9_3_z_up r 3 6 h13)
    (cut9_10_z_up r 3 9)
    (cut9_8_z_10p r 3)
    (cut9_6_z_up r 3 8 h15)
    (cut10_3_z_up r 9 6)
    (cut10_9_z_up r 9 3)
    (cut10_8_z_up r 9 10)
    (cut10_6_z_up r 9 8)
    (cut8_3_10_up r 6 h12)
    (cut8_9_10_up r 3)
    (cut8_10_z_9p r 10)
    (cut8_6_10_up r 8 h14)
    (cut6_3_8_us r 6 h9)
    (cut6_9_8_us r 3 h8)
    (cut6_10_8_9p r h16)
    (cut6_8_z_10s r 8 h7)

theorem seed27998 (r : Model) : Yes (asgn r) (seeds 27998) :=
  moveClause r 27998 (sparseMask 0x40d04d604ea07bb08480856087908ec096809810b1132633277327937b137bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq520 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7428 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := pos h (eq620 r) rfl
  let h11 := pos h (eq630 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  fiveTest r.q 3 9 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut3_9_7_us r 3 h9)
    (cut3_10_7_9s r h6)
    (cut3_8_7_10s r h5)
    (cut3_7_z_8s r 7 h8)
    (cut9_3_z_up r 3 7 h11)
    (cut9_10_z_up r 3 9)
    (cut9_8_z_10p r 3)
    (cut9_7_z_up r 3 8 h13)
    (cut10_3_z_up r 9 7)
    (cut10_9_z_up r 9 3)
    (cut10_8_z_up r 9 10)
    (cut10_7_z_up r 9 8)
    (cut8_3_10_up r 7 h10)
    (cut8_9_10_up r 3)
    (cut8_10_z_9p r 10)
    (cut8_7_10_up r 8 h12)
    (cut7_3_8_us r 7 h7)
    (cut7_9_8_up r 3 h15)
    (cut7_10_8_9p r )
    (cut7_8_z_10p r 8 h14)

theorem seed27999 (r : Model) : Yes (asgn r) (seeds 27999) :=
  moveClause r 27999 (sparseMask 0x2500c502810497063d066d0985099109bf09e10a1d0b1530ab30b130cf30d33107310f323b33273329) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq6848 r) rfl
  let h6 := neg h (eq6847 r) rfl
  let h7 := neg h (eq6729 r) rfl
  let h8 := neg h (eq6579 r) rfl
  let h9 := neg h (eq6575 r) rfl
  let h10 := neg h (eq6549 r) rfl
  let h11 := neg h (eq6547 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq824 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq589 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTestAlt r.q 3 10 0 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut3_10_5_us r 3 h7)
    (cut3_0_5_10s r h5)
    (cut3_1_5_us r 0 h10)
    (cut3_5_z_us r 5 1 h17)
    (cut10_3_z_up r 3 5)
    (cut10_0_z_up r 3 10)
    (cut10_1_z_up r 3 0)
    (cut10_5_z_up r 3 1)
    (cut0_3_10_5s r h6)
    (cut0_10_z_us r 10 3 h16)
    (cut0_1_10_us r 0 h13)
    (cut0_5_10_us r 1 h9)
    (cut1_3_z_5s r 0 h11)
    (cut1_10_z_us r 0 3 h15)
    (cut1_0_z_10s r 0 h12)
    (cut1_5_z_us r 0 1 h18)
    (cut5_3_z_us r 1 5 h19)
    (cut5_10_z_us r 1 3 h14)
    (cut5_0_z_10s r 1 h8)
    (cut5_1_z_us r 1 0 h20)

end ElevenFiveSAT
