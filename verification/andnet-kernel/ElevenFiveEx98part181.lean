import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed28960 (r : Model) : Yes (asgn r) (seeds 28960) :=
  moveClause r 28960 (sparseMask 0xc9016904d9077e078e07bb083a084b08ef097909cc09d00b0b324b327932a332a533e7340d36a336ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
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
  fiveTestAdj r.q 6 3 8 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_10_us r 6 h9)
    (cut6_8_10_us r 3 h7)
    (cut6_7_10_8p r h18)
    (cut6_10_z_7s r 10 h8)
    (cut3_6_z_10s r 6 h10)
    (cut3_8_6_us r 3 h12)
    (cut3_7_6_8s r h5)
    (cut3_10_6_7s r h6)
    (cut8_6_z_10p r 3 h17)
    (cut8_3_z_us r 3 6 h15)
    (cut8_7_z_us r 3 8 h14)
    (cut8_10_z_up r 3 7 h20)
    (cut7_6_8_10p r h16)
    (cut7_3_8_us r 6 h11)
    (cut7_8_z_us r 8 3 h13)
    (cut7_10_8_up r 7 h19)
    (cut10_6_z_up r 7 10)
    (cut10_3_z_up r 7 6)
    (cut10_8_z_up r 7 3)
    (cut10_7_z_up r 7 8)

theorem seed28961 (r : Model) : Yes (asgn r) (seeds 28961) :=
  moveClause r 28961 (sparseMask 0xc9015d04d904ea0791079e07c1084a085608ee08f6090909600968096e0b0b324b325d325f329133df33f933fb36af36bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7305 r) rfl
  let h6 := neg h (eq7299 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6737 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq1144 r) rfl
  let h21 := pos h (eq1148 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 6 3 8 9 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h11)
    (cut6_8_7_us r 3 h9)
    (cut6_9_7_8p r h22)
    (cut6_7_z_9s r 7 h8)
    (cut3_6_z_7s r 6 h12)
    (cut3_8_6_us r 3 h13)
    (cut3_9_6_8s r h6)
    (cut3_7_6_9s r h5)
    (cut8_6_z_us r 3 7 h14)
    (cut8_3_z_us r 3 6 h15)
    (cut8_9_z_up r 3 8 h24)
    (cut8_7_z_9p r 3 h18)
    (cut9_6_z_up r 8 7 h17)
    (cut9_3_z_up r 8 6 h16)
    (cut9_8_z_up r 8 3 h21)
    (cut9_7_z_up r 8 9 h19)
    (cut7_6_9_us r 7 h7)
    (cut7_3_9_us r 6 h10)
    (cut7_8_9_up r 3 h20)
    (cut7_9_z_8p r 9 h23)

theorem seed28962 (r : Model) : Yes (asgn r) (seeds 28962) :=
  moveClause r 28962 (sparseMask 0xc9016904d904ea078e08f60909095c096e09810b0b324b32a332a53403340d36af36bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7307 r) rfl
  let h6 := neg h (eq7299 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6737 r) rfl
  let h12 := neg h (eq622 r) rfl
  let h13 := pos h (eq630 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1199 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 6 3 8 9 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_10_us r 6 h9)
    (cut6_8_10_us r 3 h7)
    (cut6_9_10_8p r h16)
    (cut6_10_z_9s r 10 h8)
    (cut3_6_z_10s r 6 h10)
    (cut3_8_6_us r 3 h11)
    (cut3_9_6_8s r h6)
    (cut3_10_6_9s r h5)
    (cut8_6_z_10p r 3 h14)
    (cut8_3_z_us r 3 6 h12)
    (cut8_9_z_up r 3 8 h17)
    (cut8_10_z_9p r 3)
    (cut9_6_z_10p r 8)
    (cut9_3_z_up r 8 6 h13)
    (cut9_8_z_up r 8 3 h15)
    (cut9_10_z_up r 8 9)
    (cut10_6_z_up r 9 10)
    (cut10_3_z_up r 9 6)
    (cut10_8_z_up r 9 3)
    (cut10_9_z_up r 9 8)

theorem seed28963 (r : Model) : Yes (asgn r) (seeds 28963) :=
  moveClause r 28963 (sparseMask 0xc9015d04d9079107c7084808ec097d09c609cc09d00b0b324b325d325f32a933df3407340936b136c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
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
  fiveTestAdj r.q 6 3 8 10 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h11)
    (cut6_8_7_us r 3 h9)
    (cut6_10_7_8p r h18)
    (cut6_7_z_10s r 7 h8)
    (cut3_6_z_7s r 6 h12)
    (cut3_8_6_us r 3 h13)
    (cut3_10_6_8s r h6)
    (cut3_7_6_10s r h5)
    (cut8_6_z_us r 3 7 h14)
    (cut8_3_z_us r 3 6 h15)
    (cut8_10_z_up r 3 8 h20)
    (cut8_7_z_10p r 3 h16)
    (cut10_6_z_up r 8 7)
    (cut10_3_z_up r 8 6)
    (cut10_8_z_up r 8 3)
    (cut10_7_z_up r 8 10)
    (cut7_6_10_us r 7 h7)
    (cut7_3_10_us r 6 h10)
    (cut7_8_10_up r 3 h17)
    (cut7_10_z_8p r 10 h19)

theorem seed28964 (r : Model) : Yes (asgn r) (seeds 28964) :=
  moveClause r 28964 (sparseMask 0xc9016504d90790090f097d09c209d00b0b324b328b328d33ff341136b136cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq7300 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6737 r) rfl
  let h12 := neg h (eq622 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1250 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 6 3 8 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_9_us r 6 h9)
    (cut6_8_9_us r 3 h8)
    (cut6_10_9_8p r h14)
    (cut6_9_z_10s r 9 h7)
    (cut3_6_z_9s r 6 h10)
    (cut3_8_6_us r 3 h11)
    (cut3_10_6_8s r h6)
    (cut3_9_6_10s r h5)
    (cut8_6_z_9p r 3 h13)
    (cut8_3_z_us r 3 6 h12)
    (cut8_10_z_up r 3 8 h15)
    (cut8_9_z_10p r 3)
    (cut10_6_z_up r 8 9)
    (cut10_3_z_up r 8 6)
    (cut10_8_z_up r 8 3)
    (cut10_9_z_up r 8 10)
    (cut9_6_10_up r 9)
    (cut9_3_10_up r 6)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)

theorem seed28965 (r : Model) : Yes (asgn r) (seeds 28965) :=
  moveClause r 28965 (sparseMask 0xc9016104d904ea052105da05ec0791079e08e308f6094b096e0b110b6b324b324d3273327532ef33f136b336b5387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq7302 r) rfl
  let h8 := neg h (eq7301 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6819 r) rfl
  let h11 := neg h (eq6758 r) rfl
  let h12 := neg h (eq6757 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6737 r) rfl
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
  fiveTestAdj r.q 6 3 9 4 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_8_us r 6 h11)
    (cut6_9_8_us r 3 h9)
    (cut6_4_8_9s r h5)
    (cut6_8_z_us r 8 4 h16)
    (cut3_6_z_8s r 6 h12)
    (cut3_9_6_us r 3 h13)
    (cut3_4_6_9s r h8)
    (cut3_8_6_us r 4 h14)
    (cut9_6_z_up r 3 8 h22)
    (cut9_3_z_up r 3 6 h19)
    (cut9_4_z_up r 3 9 h21)
    (cut9_8_z_up r 3 4 h23)
    (cut4_6_9_8s r h6)
    (cut4_3_9_6s r h7)
    (cut4_9_z_us r 9 3 h15)
    (cut4_8_9_us r 4 h10)
    (cut8_6_z_us r 4 8 h17)
    (cut8_3_z_us r 4 6 h18)
    (cut8_9_z_up r 4 3 h24)
    (cut8_4_z_9p r 4 h20)

theorem seed28966 (r : Model) : Yes (asgn r) (seeds 28966) :=
  moveClause r 28966 (sparseMask 0xc9016904ea052105ec094b09c70b110b75324d324f32a332a532f1341136b336b538df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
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
  fiveTestAdj r.q 6 3 9 4 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_10_us r 6 h11)
    (cut6_9_10_us r 3 h9)
    (cut6_4_10_9s r h5)
    (cut6_10_z_us r 10 4 h15)
    (cut3_6_z_10s r 6 h12)
    (cut3_9_6_us r 3 h14)
    (cut3_4_6_9s r h8)
    (cut3_10_6_us r 4 h13)
    (cut9_6_z_10p r 3)
    (cut9_3_z_up r 3 6 h17)
    (cut9_4_z_up r 3 9 h18)
    (cut9_10_z_up r 3 4)
    (cut4_6_9_10s r h6)
    (cut4_3_9_6s r h7)
    (cut4_9_z_us r 9 3 h16)
    (cut4_10_9_us r 4 h10)
    (cut10_6_z_up r 4 10)
    (cut10_3_z_up r 4 6)
    (cut10_9_z_up r 4 3)
    (cut10_4_z_up r 4 9)

theorem seed28967 (r : Model) : Yes (asgn r) (seeds 28967) :=
  moveClause r 28967 (sparseMask 0xc9016904ea061b06d00957097109c70b11324d32a332a533873411359d36b736b938e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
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
  fiveTestAdj r.q 6 3 9 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_10_us r 6 h12)
    (cut6_9_10_us r 3 h10)
    (cut6_5_10_9s r h5)
    (cut6_10_z_us r 10 5 h15)
    (cut3_6_z_10s r 6 h13)
    (cut3_9_6_us r 3 h14)
    (cut3_5_6_9s r h8)
    (cut3_10_6_5s r h9)
    (cut9_6_z_10p r 3)
    (cut9_3_z_up r 3 6 h17)
    (cut9_5_z_up r 3 9 h18)
    (cut9_10_z_up r 3 5)
    (cut5_6_9_10s r h6)
    (cut5_3_9_6s r h7)
    (cut5_9_z_us r 9 3 h16)
    (cut5_10_9_us r 5 h11)
    (cut10_6_z_up r 5 10)
    (cut10_3_z_up r 5 6)
    (cut10_9_z_up r 5 3)
    (cut10_5_z_up r 5 9)

theorem seed28968 (r : Model) : Yes (asgn r) (seeds 28968) :=
  moveClause r 28968 (sparseMask 0xc9016904ea077c07c1083808560969097909ca0b11324d329132a332a533e7341136a336bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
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
  fiveTestAdj r.q 6 3 9 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_10_us r 6 h9)
    (cut6_9_10_us r 3 h7)
    (cut6_7_10_9p r h16)
    (cut6_10_z_7s r 10 h8)
    (cut3_6_z_10s r 6 h10)
    (cut3_9_6_us r 3 h12)
    (cut3_7_6_9s r h5)
    (cut3_10_6_7s r h6)
    (cut9_6_z_10p r 3)
    (cut9_3_z_up r 3 6 h14)
    (cut9_7_z_up r 3 9 h17)
    (cut9_10_z_up r 3 7)
    (cut7_6_9_10p r h15)
    (cut7_3_9_us r 6 h11)
    (cut7_9_z_us r 9 3 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_6_z_up r 7 10)
    (cut10_3_z_up r 7 6)
    (cut10_9_z_up r 7 3)
    (cut10_7_z_up r 7 9)

theorem seed28969 (r : Model) : Yes (asgn r) (seeds 28969) :=
  moveClause r 28969 (sparseMask 0xc9015d04d804ea0790079e07bb084a0856087308e208ee08f60968096e0b11324d325d325f327933e333eb33ed36ad36bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq991 r) rfl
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
  fiveTestAdj r.q 6 3 9 8 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h11)
    (cut6_9_7_us r 3 h9)
    (cut6_8_7_9p r h20)
    (cut6_7_z_8s r 7 h8)
    (cut3_6_z_7s r 6 h12)
    (cut3_9_6_us r 3 h13)
    (cut3_8_6_9s r h5)
    (cut3_7_6_8s r h6)
    (cut9_6_z_up r 3 7 h17)
    (cut9_3_z_up r 3 6 h15)
    (cut9_8_z_up r 3 9 h22)
    (cut9_7_z_up r 3 8 h19)
    (cut8_6_9_up r 7 h16)
    (cut8_3_9_up r 6 h14)
    (cut8_9_z_up r 9 3 h24)
    (cut8_7_9_up r 8 h18)
    (cut7_6_8_us r 7 h7)
    (cut7_3_8_us r 6 h10)
    (cut7_9_8_up r 3 h23)
    (cut7_8_z_9p r 8 h21)

theorem seed28970 (r : Model) : Yes (asgn r) (seeds 28970) :=
  moveClause r 28970 (sparseMask 0xc9016904d804ea087308de08f6096e097d0b11324d32a332a533f5341136b136bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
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
  fiveTestAdj r.q 6 3 9 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_10_us r 6 h9)
    (cut6_9_10_us r 3 h7)
    (cut6_8_10_9p r h14)
    (cut6_10_z_8s r 10 h8)
    (cut3_6_z_10s r 6 h10)
    (cut3_9_6_us r 3 h11)
    (cut3_8_6_9s r h5)
    (cut3_10_6_8s r h6)
    (cut9_6_z_10p r 3)
    (cut9_3_z_up r 3 6 h13)
    (cut9_8_z_up r 3 9 h15)
    (cut9_10_z_up r 3 8)
    (cut8_6_9_10p r )
    (cut8_3_9_up r 6 h12)
    (cut8_9_z_up r 9 3 h16)
    (cut8_10_9_up r 8)
    (cut10_6_z_up r 8 10)
    (cut10_3_z_up r 8 6)
    (cut10_9_z_up r 8 3)
    (cut10_8_z_up r 8 9)

theorem seed28971 (r : Model) : Yes (asgn r) (seeds 28971) :=
  moveClause r 28971 (sparseMask 0xc9015d04ea079e07c70966098109c409ca0b11324d325d325f32a933e33407340936bf36c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq7307 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6784 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1204 r) rfl
  let h17 := pos h (eq1251 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 6 3 9 10 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h11)
    (cut6_9_7_us r 3 h9)
    (cut6_10_7_9p r h17)
    (cut6_7_z_10s r 7 h8)
    (cut3_6_z_7s r 6 h12)
    (cut3_9_6_us r 3 h13)
    (cut3_10_6_9s r h6)
    (cut3_7_6_10s r h5)
    (cut9_6_z_up r 3 7 h15)
    (cut9_3_z_up r 3 6 h14)
    (cut9_10_z_up r 3 9)
    (cut9_7_z_10p r 3)
    (cut10_6_z_up r 9 7)
    (cut10_3_z_up r 9 6)
    (cut10_9_z_up r 9 3)
    (cut10_7_z_up r 9 10)
    (cut7_6_10_us r 7 h7)
    (cut7_3_10_us r 6 h10)
    (cut7_9_10_up r 3 h16)
    (cut7_10_z_9p r 10 h18)

theorem seed28972 (r : Model) : Yes (asgn r) (seeds 28972) :=
  moveClause r 28972 (sparseMask 0xc9015d01fd04c50781083d099109cd0a370b15321b321f3249324f325d325f33e7363d363f374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq256 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7243 r) rfl
  let h8 := neg h (eq7242 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6736 r) rfl
  let h14 := neg h (eq6715 r) rfl
  let h15 := neg h (eq6713 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAdj r.q 6 3 10 1 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_7_us r 6 h10)
    (cut6_10_7_us r 3 h9)
    (cut6_1_7_10s r h5)
    (cut6_7_z_us r 7 1 h18)
    (cut3_6_z_7s r 6 h11)
    (cut3_10_6_us r 3 h12)
    (cut3_1_6_10s r h7)
    (cut3_7_6_us r 1 h13)
    (cut10_6_z_up r 3 7)
    (cut10_3_z_up r 3 6)
    (cut10_1_z_up r 3 10)
    (cut10_7_z_up r 3 1)
    (cut1_6_10_7s r h6)
    (cut1_3_10_6s r h8)
    (cut1_10_z_us r 10 3 h17)
    (cut1_7_10_us r 1 h15)
    (cut7_6_z_us r 1 7 h19)
    (cut7_3_z_us r 1 6 h20)
    (cut7_10_z_us r 1 3 h16)
    (cut7_1_z_10s r 1 h14)

theorem seed28973 (r : Model) : Yes (asgn r) (seeds 28973) :=
  moveClause r 28973 (sparseMask 0xc9016104d9052705d8079108e309b509d00b150b6b324b324f3273327532ff33f536c136c338873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq7309 r) rfl
  let h8 := neg h (eq7308 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6827 r) rfl
  let h11 := neg h (eq6758 r) rfl
  let h12 := neg h (eq6757 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 6 3 10 4 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_8_us r 6 h11)
    (cut6_10_8_us r 3 h9)
    (cut6_4_8_10s r h5)
    (cut6_8_z_us r 8 4 h16)
    (cut3_6_z_8s r 6 h12)
    (cut3_10_6_us r 3 h13)
    (cut3_4_6_10s r h8)
    (cut3_8_6_us r 4 h14)
    (cut10_6_z_up r 3 8)
    (cut10_3_z_up r 3 6)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut4_6_10_8s r h6)
    (cut4_3_10_6s r h7)
    (cut4_10_z_us r 10 3 h15)
    (cut4_8_10_us r 4 h10)
    (cut8_6_z_us r 4 8 h17)
    (cut8_3_z_us r 4 6 h18)
    (cut8_10_z_up r 4 3 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed28974 (r : Model) : Yes (asgn r) (seeds 28974) :=
  moveClause r 28974 (sparseMask 0xc9016504ea0527079e096109b50b150b71324d324f328b328d3301340336c136c338df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7309 r) rfl
  let h8 := neg h (eq7308 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6828 r) rfl
  let h11 := neg h (eq6770 r) rfl
  let h12 := neg h (eq6769 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAdj r.q 6 3 10 4 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_9_us r 6 h11)
    (cut6_10_9_us r 3 h9)
    (cut6_4_9_10s r h5)
    (cut6_9_z_us r 9 4 h16)
    (cut3_6_z_9s r 6 h12)
    (cut3_10_6_us r 3 h13)
    (cut3_4_6_10s r h8)
    (cut3_9_6_us r 4 h14)
    (cut10_6_z_up r 3 9)
    (cut10_3_z_up r 3 6)
    (cut10_4_z_up r 3 10)
    (cut10_9_z_up r 3 4)
    (cut4_6_10_9s r h6)
    (cut4_3_10_6s r h7)
    (cut4_10_z_us r 10 3 h15)
    (cut4_9_10_us r 4 h10)
    (cut9_6_z_up r 4 9 h18)
    (cut9_3_z_up r 4 6 h17)
    (cut9_10_z_up r 4 3)
    (cut9_4_z_10p r 4)

theorem seed28975 (r : Model) : Yes (asgn r) (seeds 28975) :=
  moveClause r 28975 (sparseMask 0xc9016504ea077c079e07c708380905096609cd0b15324f328b328d32a933e3340336a136c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq7292 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1053 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAdj r.q 6 3 10 7 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_9_us r 6 h10)
    (cut6_10_9_us r 3 h7)
    (cut6_7_9_10p r h17)
    (cut6_9_z_7s r 9 h8)
    (cut3_6_z_9s r 6 h11)
    (cut3_10_6_us r 3 h12)
    (cut3_7_6_10s r h5)
    (cut3_9_6_7s r h6)
    (cut10_6_z_up r 3 9)
    (cut10_3_z_up r 3 6)
    (cut10_7_z_up r 3 10)
    (cut10_9_z_up r 3 7)
    (cut7_6_10_9p r h15)
    (cut7_3_10_us r 6 h9)
    (cut7_10_z_us r 10 3 h13)
    (cut7_9_10_up r 7 h18)
    (cut9_6_z_up r 7 9 h16)
    (cut9_3_z_up r 7 6 h14)
    (cut9_10_z_up r 7 3)
    (cut9_7_z_10p r 7)

theorem seed28976 (r : Model) : Yes (asgn r) (seeds 28976) :=
  moveClause r 28976 (sparseMask 0xc9016104d807900873090f095c0b15324f3273327533f533ff36bd36cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq7306 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6757 r) rfl
  let h11 := neg h (eq6739 r) rfl
  let h12 := pos h (eq621 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1199 r) rfl
  fiveTestAdj r.q 6 3 10 9 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_8_us r 6 h9)
    (cut6_10_8_us r 3 h8)
    (cut6_9_8_10p r h14)
    (cut6_8_z_9s r 8 h7)
    (cut3_6_z_8s r 6 h10)
    (cut3_10_6_us r 3 h11)
    (cut3_9_6_10s r h5)
    (cut3_8_6_9s r h6)
    (cut10_6_z_up r 3 8)
    (cut10_3_z_up r 3 6)
    (cut10_9_z_up r 3 10)
    (cut10_8_z_up r 3 9)
    (cut9_6_10_up r 8)
    (cut9_3_10_up r 6)
    (cut9_10_z_up r 10 3)
    (cut9_8_10_up r 9)
    (cut8_6_9_up r 8 h13)
    (cut8_3_9_up r 6 h12)
    (cut8_10_9_up r 3)
    (cut8_9_z_10p r 9)

theorem seed28977 (r : Model) : Yes (asgn r) (seeds 28977) :=
  moveClause r 28977 (sparseMask 0x103016103bd03d105c705db079107f3084b086d08ef0aa10b33311b311f317731a931ad32bd32d732d933df33eb33ed36d3) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7317 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6631 r) rfl
  let h15 := neg h (eq6587 r) rfl
  let h16 := neg h (eq6585 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAdj r.q 6 4 2 7 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_4_8_us r 6 h9)
    (cut6_2_8_us r 4 h12)
    (cut6_7_8_us r 2 h7)
    (cut6_8_z_7s r 8 h8)
    (cut4_6_z_8s r 6 h10)
    (cut4_2_6_us r 4 h15)
    (cut4_7_6_us r 2 h11)
    (cut4_8_6_7s r h5)
    (cut2_6_z_8s r 4 h13)
    (cut2_4_z_6s r 4 h16)
    (cut2_7_z_us r 4 2 h19)
    (cut2_8_z_7s r 4 h14)
    (cut7_6_z_8s r 2 h6)
    (cut7_4_z_us r 2 6 h22)
    (cut7_2_z_us r 2 4 h24)
    (cut7_8_z_us r 2 7 h17)
    (cut8_6_z_us r 7 8 h20)
    (cut8_4_z_us r 7 6 h21)
    (cut8_2_z_us r 7 4 h23)
    (cut8_7_z_us r 7 2 h18)

theorem seed28978 (r : Model) : Yes (asgn r) (seeds 28978) :=
  moveClause r 28978 (sparseMask 0x103016505db0790090f097d09c209d00b6b32bf32e732e933ff341136e136f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq7324 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq751 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1250 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 6 4 8 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_4_9_us r 6 h9)
    (cut6_8_9_us r 4 h8)
    (cut6_10_9_8p r h14)
    (cut6_9_z_10s r 9 h7)
    (cut4_6_z_9s r 6 h10)
    (cut4_8_6_us r 4 h11)
    (cut4_10_6_8s r h6)
    (cut4_9_6_10s r h5)
    (cut8_6_z_9p r 4 h13)
    (cut8_4_z_us r 4 6 h12)
    (cut8_10_z_up r 4 8 h15)
    (cut8_9_z_10p r 4)
    (cut10_6_z_up r 8 9)
    (cut10_4_z_up r 8 6)
    (cut10_8_z_up r 8 4)
    (cut10_9_z_up r 8 10)
    (cut9_6_10_up r 9)
    (cut9_4_10_up r 6)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)

theorem seed28979 (r : Model) : Yes (asgn r) (seeds 28979) :=
  moveClause r 28979 (sparseMask 0x103016905ec077c07c1083808560969097909ca0b7132c132ed32f732f933e7341136d736e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq131 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7327 r) rfl
  let h6 := neg h (eq7319 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6818 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAdj r.q 6 4 9 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_4_10_us r 6 h9)
    (cut6_9_10_us r 4 h7)
    (cut6_7_10_9p r h16)
    (cut6_10_z_7s r 10 h8)
    (cut4_6_z_10s r 6 h10)
    (cut4_9_6_us r 4 h12)
    (cut4_7_6_9s r h5)
    (cut4_10_6_7s r h6)
    (cut9_6_z_10p r 4)
    (cut9_4_z_up r 4 6 h14)
    (cut9_7_z_up r 4 9 h17)
    (cut9_10_z_up r 4 7)
    (cut7_6_9_10p r h15)
    (cut7_4_9_us r 6 h11)
    (cut7_9_z_us r 9 4 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_6_z_up r 7 10)
    (cut10_4_z_up r 7 6)
    (cut10_9_z_up r 7 4)
    (cut10_7_z_up r 7 9)

theorem seed28980 (r : Model) : Yes (asgn r) (seeds 28980) :=
  moveClause r 28980 (sparseMask 0x330131016101ab04d906c1079108b308e30ac10b0b3073307930df30e730f5313b32453247327332753343334533633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6861 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6757 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6504 r) rfl
  let h18 := neg h (eq6501 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAdj r.q 6 5 0 3 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_8_us r 6 h5)
    (cut6_0_8_us r 5 h13)
    (cut6_3_8_us r 0 h9)
    (cut6_8_z_us r 8 3 h19)
    (cut5_6_z_8s r 6 h6)
    (cut5_0_6_us r 5 h15)
    (cut5_3_6_us r 0 h11)
    (cut5_8_6_us r 3 h7)
    (cut0_6_5_8s r h8)
    (cut0_5_z_6s r 5 h16)
    (cut0_3_5_us r 0 h18)
    (cut0_8_5_us r 3 h14)
    (cut3_6_z_8s r 0 h10)
    (cut3_5_z_6s r 0 h12)
    (cut3_0_z_5s r 0 h17)
    (cut3_8_z_us r 0 3 h20)
    (cut8_6_z_us r 3 8 h21)
    (cut8_5_z_us r 3 6 h22)
    (cut8_0_z_us r 3 5 h24)
    (cut8_3_z_us r 3 0 h23)

theorem seed28981 (r : Model) : Yes (asgn r) (seeds 28981) :=
  moveClause r 28981 (sparseMask 0x330131016101ab05db06c1079108c508e30b230b6b30b730b930df30e730f5313b32b932bb32d732d93343334533633365) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6878 r) rfl
  let h6 := neg h (eq6877 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6861 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAdj r.q 6 5 0 4 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_8_us r 6 h5)
    (cut6_0_8_us r 5 h13)
    (cut6_4_8_us r 0 h9)
    (cut6_8_z_us r 8 4 h19)
    (cut5_6_z_8s r 6 h6)
    (cut5_0_6_us r 5 h15)
    (cut5_4_6_us r 0 h11)
    (cut5_8_6_us r 4 h7)
    (cut0_6_5_8s r h8)
    (cut0_5_z_6s r 5 h16)
    (cut0_4_5_us r 0 h18)
    (cut0_8_5_us r 4 h14)
    (cut4_6_z_8s r 0 h10)
    (cut4_5_z_6s r 0 h12)
    (cut4_0_z_5s r 0 h17)
    (cut4_8_z_us r 0 4 h20)
    (cut8_6_z_us r 4 8 h21)
    (cut8_5_z_us r 4 6 h22)
    (cut8_0_z_us r 4 5 h24)
    (cut8_4_z_us r 4 0 h23)

theorem seed28982 (r : Model) : Yes (asgn r) (seeds 28982) :=
  moveClause r 28982 (sparseMask 0x8b015d018f03bd060906af078107cb083d09d10c0b3071307730df30e730ef3123312731293131316f334133513353355b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7129 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6627 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6503 r) rfl
  let h18 := neg h (eq6500 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 6 5 2 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_7_us r 6 h6)
    (cut6_2_7_us r 5 h9)
    (cut6_0_7_us r 2 h10)
    (cut6_7_z_us r 7 0 h19)
    (cut5_6_z_7s r 6 h7)
    (cut5_2_6_us r 5 h12)
    (cut5_0_6_us r 2 h15)
    (cut5_7_6_us r 0 h8)
    (cut2_6_5_7s r h5)
    (cut2_5_z_6s r 5 h13)
    (cut2_0_5_us r 2 h17)
    (cut2_7_5_us r 0 h14)
    (cut0_6_z_7s r 2 h11)
    (cut0_5_z_6s r 2 h16)
    (cut0_2_z_5s r 2 h18)
    (cut0_7_z_us r 2 0 h20)
    (cut7_6_z_us r 0 7 h21)
    (cut7_5_z_us r 0 6 h22)
    (cut7_2_z_us r 0 5 h23)
    (cut7_0_z_us r 0 2 h24)

theorem seed28983 (r : Model) : Yes (asgn r) (seeds 28983) :=
  moveClause r 28983 (sparseMask 0x8b016101ab03d1060906c10791087d08e309d10c4d3071307730df30e730f9312331273133313b31ad334533633365356b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7137 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6658 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6503 r) rfl
  let h18 := neg h (eq6500 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 6 5 2 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_8_us r 6 h6)
    (cut6_2_8_us r 5 h9)
    (cut6_0_8_us r 2 h10)
    (cut6_8_z_us r 8 0 h19)
    (cut5_6_z_8s r 6 h7)
    (cut5_2_6_us r 5 h12)
    (cut5_0_6_us r 2 h15)
    (cut5_8_6_us r 0 h8)
    (cut2_6_5_8s r h5)
    (cut2_5_z_6s r 5 h13)
    (cut2_0_5_us r 2 h17)
    (cut2_8_5_us r 0 h14)
    (cut0_6_z_8s r 2 h11)
    (cut0_5_z_6s r 2 h16)
    (cut0_2_z_5s r 2 h18)
    (cut0_8_z_us r 2 0 h20)
    (cut8_6_z_us r 0 8 h21)
    (cut8_5_z_us r 0 6 h22)
    (cut8_2_z_us r 0 5 h23)
    (cut8_0_z_us r 0 2 h24)

theorem seed28984 (r : Model) : Yes (asgn r) (seeds 28984) :=
  moveClause r 28984 (sparseMask 0x8b015d03bd04c5060906af07810807083d0a6d0b0330d130d530ef31233127316f32453247325d325f334133513353355b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7129 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6746 r) rfl
  let h11 := neg h (eq6735 r) rfl
  let h12 := neg h (eq6734 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6563 r) rfl
  let h17 := neg h (eq6550 r) rfl
  let h18 := neg h (eq6548 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq1029 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 6 5 2 3 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_7_us r 6 h6)
    (cut6_2_7_us r 5 h13)
    (cut6_3_7_us r 2 h9)
    (cut6_7_z_us r 7 3 h19)
    (cut5_6_z_7s r 6 h7)
    (cut5_2_6_us r 5 h14)
    (cut5_3_6_us r 2 h11)
    (cut5_7_6_us r 3 h8)
    (cut2_6_5_7s r h5)
    (cut2_5_z_6s r 5 h15)
    (cut2_3_5_us r 2 h18)
    (cut2_7_5_us r 3 h16)
    (cut3_6_z_7s r 2 h10)
    (cut3_5_z_6s r 2 h12)
    (cut3_2_z_5s r 2 h17)
    (cut3_7_z_us r 2 3 h20)
    (cut7_6_z_us r 3 7 h21)
    (cut7_5_z_us r 3 6 h22)
    (cut7_2_z_us r 3 5 h24)
    (cut7_3_z_us r 3 2 h23)

theorem seed28985 (r : Model) : Yes (asgn r) (seeds 28985) :=
  moveClause r 28985 (sparseMask 0x8b015d03bd05c7060906af0781081b083d0a7d0b6330d930dd30ef31233127316f32b932bb32c932cb334133513353355b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq71 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7129 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6800 r) rfl
  let h11 := neg h (eq6793 r) rfl
  let h12 := neg h (eq6792 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6563 r) rfl
  let h17 := neg h (eq6554 r) rfl
  let h18 := neg h (eq6552 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq1039 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 6 5 2 4 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_7_us r 6 h6)
    (cut6_2_7_us r 5 h13)
    (cut6_4_7_us r 2 h9)
    (cut6_7_z_us r 7 4 h19)
    (cut5_6_z_7s r 6 h7)
    (cut5_2_6_us r 5 h14)
    (cut5_4_6_us r 2 h11)
    (cut5_7_6_us r 4 h8)
    (cut2_6_5_7s r h5)
    (cut2_5_z_6s r 5 h15)
    (cut2_4_5_us r 2 h18)
    (cut2_7_5_us r 4 h16)
    (cut4_6_z_7s r 2 h10)
    (cut4_5_z_6s r 2 h12)
    (cut4_2_z_5s r 2 h17)
    (cut4_7_z_us r 2 4 h20)
    (cut7_6_z_us r 4 7 h21)
    (cut7_5_z_us r 4 6 h22)
    (cut7_2_z_us r 4 5 h24)
    (cut7_4_z_us r 4 2 h23)

theorem seed28986 (r : Model) : Yes (asgn r) (seeds 28986) :=
  moveClause r 28986 (sparseMask 0xc5015d018f04c5060906af078107cb083d09e90c0b3073307930df30e731293131323532453247325f33413351335335a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7165 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6726 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6504 r) rfl
  let h18 := neg h (eq6501 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 6 5 3 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_7_us r 6 h6)
    (cut6_3_7_us r 5 h9)
    (cut6_0_7_us r 3 h13)
    (cut6_7_z_us r 7 0 h19)
    (cut5_6_z_7s r 6 h7)
    (cut5_3_6_us r 5 h10)
    (cut5_0_6_us r 3 h15)
    (cut5_7_6_us r 0 h8)
    (cut3_6_5_7s r h5)
    (cut3_5_z_6s r 5 h11)
    (cut3_0_5_us r 3 h17)
    (cut3_7_5_us r 0 h12)
    (cut0_6_z_7s r 3 h14)
    (cut0_5_z_6s r 3 h16)
    (cut0_3_z_5s r 3 h18)
    (cut0_7_z_us r 3 0 h20)
    (cut7_6_z_us r 0 7 h21)
    (cut7_5_z_us r 0 6 h22)
    (cut7_3_z_us r 0 5 h23)
    (cut7_0_z_us r 0 3 h24)

theorem seed28987 (r : Model) : Yes (asgn r) (seeds 28987) :=
  moveClause r 28987 (sparseMask 0xc5016101ab04d9060906c10791087d08e309e90c4d3073307930df30e73133313b323732453247327533453363336535af) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7171 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6758 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6727 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6504 r) rfl
  let h18 := neg h (eq6501 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 6 5 3 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_8_us r 6 h6)
    (cut6_3_8_us r 5 h9)
    (cut6_0_8_us r 3 h13)
    (cut6_8_z_us r 8 0 h19)
    (cut5_6_z_8s r 6 h7)
    (cut5_3_6_us r 5 h10)
    (cut5_0_6_us r 3 h15)
    (cut5_8_6_us r 0 h8)
    (cut3_6_5_8s r h5)
    (cut3_5_z_6s r 5 h11)
    (cut3_0_5_us r 3 h17)
    (cut3_8_5_us r 0 h12)
    (cut0_6_z_8s r 3 h14)
    (cut0_5_z_6s r 3 h16)
    (cut0_3_z_5s r 3 h18)
    (cut0_8_z_us r 3 0 h20)
    (cut8_6_z_us r 0 8 h21)
    (cut8_5_z_us r 0 6 h22)
    (cut8_3_z_us r 0 5 h23)
    (cut8_0_z_us r 0 3 h24)

theorem seed28988 (r : Model) : Yes (asgn r) (seeds 28988) :=
  moveClause r 28988 (sparseMask 0xc5015d02af04c5060906af078107df083d0a370ac330cf30d3312131253169316d323532453247325f33413351335335a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7165 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6747 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6726 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq6549 r) rfl
  let h18 := neg h (eq6547 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq1009 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 6 5 3 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_7_us r 6 h6)
    (cut6_3_7_us r 5 h9)
    (cut6_1_7_us r 3 h13)
    (cut6_7_z_us r 7 1 h19)
    (cut5_6_z_7s r 6 h7)
    (cut5_3_6_us r 5 h10)
    (cut5_1_6_us r 3 h15)
    (cut5_7_6_us r 1 h8)
    (cut3_6_5_7s r h5)
    (cut3_5_z_6s r 5 h11)
    (cut3_1_5_us r 3 h17)
    (cut3_7_5_us r 1 h12)
    (cut1_6_z_7s r 3 h14)
    (cut1_5_z_6s r 3 h16)
    (cut1_3_z_5s r 3 h18)
    (cut1_7_z_us r 3 1 h20)
    (cut7_6_z_us r 1 7 h21)
    (cut7_5_z_us r 1 6 h22)
    (cut7_3_z_us r 1 5 h23)
    (cut7_1_z_us r 1 3 h24)

theorem seed28989 (r : Model) : Yes (asgn r) (seeds 28989) :=
  moveClause r 28989 (sparseMask 0xc501690609099109c70a4d0ac330cf30d33121312532133217323b3245324732a5334d338b338d35c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq100 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7183 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6711 r) rfl
  let h14 := neg h (eq6709 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq6549 r) rfl
  let h18 := neg h (eq6547 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1226 r) rfl
  fiveTestAlt r.q 6 5 3 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_10_us r 6 h6)
    (cut6_3_10_us r 5 h9)
    (cut6_1_10_us r 3 h13)
    (cut6_10_z_us r 10 1 h19)
    (cut5_6_z_10s r 6 h7)
    (cut5_3_6_us r 5 h10)
    (cut5_1_6_us r 3 h15)
    (cut5_10_6_us r 1 h8)
    (cut3_6_5_10s r h5)
    (cut3_5_z_6s r 5 h11)
    (cut3_1_5_us r 3 h17)
    (cut3_10_5_us r 1 h12)
    (cut1_6_z_10s r 3 h14)
    (cut1_5_z_6s r 3 h16)
    (cut1_3_z_5s r 3 h18)
    (cut1_10_z_us r 3 1 h20)
    (cut10_6_z_up r 1 10)
    (cut10_5_z_up r 1 6)
    (cut10_3_z_up r 1 5)
    (cut10_1_z_up r 1 3)

theorem seed28990 (r : Model) : Yes (asgn r) (seeds 28990) :=
  moveClause r 28990 (sparseMask 0x13101690401099109c70a4d0ac330cf30d33121312532133217323b3245324732a5334d338b338d35c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq154 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7183 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6711 r) rfl
  let h14 := neg h (eq6709 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq6549 r) rfl
  let h18 := neg h (eq6547 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1226 r) rfl
  fiveTestAdj r.q 6 5 3 1 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_10_us r 6 h6)
    (cut6_3_10_us r 5 h9)
    (cut6_1_10_us r 3 h13)
    (cut6_10_z_us r 10 1 h19)
    (cut5_6_z_10s r 6 h7)
    (cut5_3_6_us r 5 h10)
    (cut5_1_6_us r 3 h15)
    (cut5_10_6_us r 1 h8)
    (cut3_6_5_10s r h5)
    (cut3_5_z_6s r 5 h11)
    (cut3_1_5_us r 3 h17)
    (cut3_10_5_us r 1 h12)
    (cut1_6_z_10s r 3 h14)
    (cut1_5_z_6s r 3 h16)
    (cut1_3_z_5s r 3 h18)
    (cut1_10_z_us r 3 1 h20)
    (cut10_6_z_up r 1 10)
    (cut10_5_z_up r 1 6)
    (cut10_3_z_up r 1 5)
    (cut10_1_z_up r 1 3)

theorem seed28991 (r : Model) : Yes (asgn r) (seeds 28991) :=
  moveClause r 28991 (sparseMask 0xff015d018f05c7060906af078107cb083d09fd0c0b30b730b930df30e73129313132b132b932bb32cb33413351335335d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7191 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6592 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq999 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 6 5 4 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_7_us r 6 h6)
    (cut6_4_7_us r 5 h9)
    (cut6_0_7_us r 4 h13)
    (cut6_7_z_us r 7 0 h19)
    (cut5_6_z_7s r 6 h7)
    (cut5_4_6_us r 5 h10)
    (cut5_0_6_us r 4 h15)
    (cut5_7_6_us r 0 h8)
    (cut4_6_5_7s r h5)
    (cut4_5_z_6s r 5 h11)
    (cut4_0_5_us r 4 h17)
    (cut4_7_5_us r 0 h12)
    (cut0_6_z_7s r 4 h14)
    (cut0_5_z_6s r 4 h16)
    (cut0_4_z_5s r 4 h18)
    (cut0_7_z_us r 4 0 h20)
    (cut7_6_z_us r 0 7 h21)
    (cut7_5_z_us r 0 6 h22)
    (cut7_4_z_us r 0 5 h23)
    (cut7_0_z_us r 0 4 h24)

theorem seed28992 (r : Model) : Yes (asgn r) (seeds 28992) :=
  moveClause r 28992 (sparseMask 0xff016101ab05db060906c10791087d08e309fd0c4d30b730b930df30e73133313b32b332b932bb32d933453363336535df) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7195 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6601 r) rfl
  let h14 := neg h (eq6597 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq6536 r) rfl
  let h18 := neg h (eq6535 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 6 5 4 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_8_us r 6 h6)
    (cut6_4_8_us r 5 h9)
    (cut6_0_8_us r 4 h13)
    (cut6_8_z_us r 8 0 h19)
    (cut5_6_z_8s r 6 h7)
    (cut5_4_6_us r 5 h10)
    (cut5_0_6_us r 4 h15)
    (cut5_8_6_us r 0 h8)
    (cut4_6_5_8s r h5)
    (cut4_5_z_6s r 5 h11)
    (cut4_0_5_us r 4 h17)
    (cut4_8_5_us r 0 h12)
    (cut0_6_z_8s r 4 h14)
    (cut0_5_z_6s r 4 h16)
    (cut0_4_z_5s r 4 h18)
    (cut0_8_z_us r 4 0 h20)
    (cut8_6_z_us r 0 8 h21)
    (cut8_5_z_us r 0 6 h22)
    (cut8_4_z_us r 0 5 h23)
    (cut8_0_z_us r 0 4 h24)

theorem seed28993 (r : Model) : Yes (asgn r) (seeds 28993) :=
  moveClause r 28993 (sparseMask 0xff015d02af05c7060906af078107df083d0a370b2530d730db312131253169316d32b132b932bb32cb33413351335335d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7191 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq6553 r) rfl
  let h18 := neg h (eq6551 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq1009 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 6 5 4 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_7_us r 6 h6)
    (cut6_4_7_us r 5 h9)
    (cut6_1_7_us r 4 h13)
    (cut6_7_z_us r 7 1 h19)
    (cut5_6_z_7s r 6 h7)
    (cut5_4_6_us r 5 h10)
    (cut5_1_6_us r 4 h15)
    (cut5_7_6_us r 1 h8)
    (cut4_6_5_7s r h5)
    (cut4_5_z_6s r 5 h11)
    (cut4_1_5_us r 4 h17)
    (cut4_7_5_us r 1 h12)
    (cut1_6_z_7s r 4 h14)
    (cut1_5_z_6s r 4 h16)
    (cut1_4_z_5s r 4 h18)
    (cut1_7_z_us r 4 1 h20)
    (cut7_6_z_us r 1 7 h21)
    (cut7_5_z_us r 1 6 h22)
    (cut7_4_z_us r 1 5 h23)
    (cut7_1_z_us r 1 4 h24)

theorem seed28994 (r : Model) : Yes (asgn r) (seeds 28994) :=
  moveClause r 28994 (sparseMask 0xff016102c305db060906c10791088f08e30a410b2530d730db3121312531a731ab32b332b932bb32d933453363336535df) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7195 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6657 r) rfl
  let h14 := neg h (eq6655 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq6553 r) rfl
  let h18 := neg h (eq6551 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1097 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 6 5 4 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_8_us r 6 h6)
    (cut6_4_8_us r 5 h9)
    (cut6_1_8_us r 4 h13)
    (cut6_8_z_us r 8 1 h19)
    (cut5_6_z_8s r 6 h7)
    (cut5_4_6_us r 5 h10)
    (cut5_1_6_us r 4 h15)
    (cut5_8_6_us r 1 h8)
    (cut4_6_5_8s r h5)
    (cut4_5_z_6s r 5 h11)
    (cut4_1_5_us r 4 h17)
    (cut4_8_5_us r 1 h12)
    (cut1_6_z_8s r 4 h14)
    (cut1_5_z_6s r 4 h16)
    (cut1_4_z_5s r 4 h18)
    (cut1_8_z_us r 4 1 h20)
    (cut8_6_z_us r 1 8 h21)
    (cut8_5_z_us r 1 6 h22)
    (cut8_4_z_us r 1 5 h23)
    (cut8_1_z_us r 1 4 h24)

theorem seed28995 (r : Model) : Yes (asgn r) (seeds 28995) :=
  moveClause r 28995 (sparseMask 0xff016502d405ec060906d0079e092109610a490b2530d730db3121312531df31e332b532b932bb32e933493377337935e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7199 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6685 r) rfl
  let h14 := neg h (eq6683 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq6553 r) rfl
  let h18 := neg h (eq6551 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq1170 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 6 5 4 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_9_us r 6 h6)
    (cut6_4_9_us r 5 h9)
    (cut6_1_9_us r 4 h13)
    (cut6_9_z_us r 9 1 h19)
    (cut5_6_z_9s r 6 h7)
    (cut5_4_6_us r 5 h10)
    (cut5_1_6_us r 4 h15)
    (cut5_9_6_us r 1 h8)
    (cut4_6_5_9s r h5)
    (cut4_5_z_6s r 5 h11)
    (cut4_1_5_us r 4 h17)
    (cut4_9_5_us r 1 h12)
    (cut1_6_z_9s r 4 h14)
    (cut1_5_z_6s r 4 h16)
    (cut1_4_z_5s r 4 h18)
    (cut1_9_z_us r 4 1 h20)
    (cut9_6_z_up r 1 9 h24)
    (cut9_5_z_up r 1 6 h23)
    (cut9_4_z_up r 1 5 h22)
    (cut9_1_z_up r 1 4 h21)

theorem seed28996 (r : Model) : Yes (asgn r) (seeds 28996) :=
  moveClause r 28996 (sparseMask 0xff01690609099109c70a4d0b2530d730db312131253213321732b732b932bb32f9334d338b338d35ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7203 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6711 r) rfl
  let h14 := neg h (eq6709 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq6553 r) rfl
  let h18 := neg h (eq6551 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1226 r) rfl
  fiveTestAlt r.q 6 5 4 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_10_us r 6 h6)
    (cut6_4_10_us r 5 h9)
    (cut6_1_10_us r 4 h13)
    (cut6_10_z_us r 10 1 h19)
    (cut5_6_z_10s r 6 h7)
    (cut5_4_6_us r 5 h10)
    (cut5_1_6_us r 4 h15)
    (cut5_10_6_us r 1 h8)
    (cut4_6_5_10s r h5)
    (cut4_5_z_6s r 5 h11)
    (cut4_1_5_us r 4 h17)
    (cut4_10_5_us r 1 h12)
    (cut1_6_z_10s r 4 h14)
    (cut1_5_z_6s r 4 h16)
    (cut1_4_z_5s r 4 h18)
    (cut1_10_z_us r 4 1 h20)
    (cut10_6_z_up r 1 10)
    (cut10_5_z_up r 1 6)
    (cut10_4_z_up r 1 5)
    (cut10_1_z_up r 1 4)

theorem seed28997 (r : Model) : Yes (asgn r) (seeds 28997) :=
  moveClause r 28997 (sparseMask 0xff015d03bd05c7060906af078107f3083d0aa10b3330d930dd31233127316b316f32b132b932bb32cb33413351335335d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7191 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6860 r) rfl
  let h9 := neg h (eq6801 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6788 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6554 r) rfl
  let h18 := neg h (eq6552 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq1019 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 6 5 4 2 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_7_us r 6 h6)
    (cut6_4_7_us r 5 h9)
    (cut6_2_7_us r 4 h13)
    (cut6_7_z_us r 7 2 h19)
    (cut5_6_z_7s r 6 h7)
    (cut5_4_6_us r 5 h10)
    (cut5_2_6_us r 4 h15)
    (cut5_7_6_us r 2 h8)
    (cut4_6_5_7s r h5)
    (cut4_5_z_6s r 5 h11)
    (cut4_2_5_us r 4 h17)
    (cut4_7_5_us r 2 h12)
    (cut2_6_z_7s r 4 h14)
    (cut2_5_z_6s r 4 h16)
    (cut2_4_z_5s r 4 h18)
    (cut2_7_z_us r 4 2 h20)
    (cut7_6_z_us r 2 7 h21)
    (cut7_5_z_us r 2 6 h22)
    (cut7_4_z_us r 2 5 h23)
    (cut7_2_z_us r 2 4 h24)

theorem seed28998 (r : Model) : Yes (asgn r) (seeds 28998) :=
  moveClause r 28998 (sparseMask 0xff016103d105db060906c1079108a108e30aa90b3330d930dd3123312731a931ad32b332b932bb32d933453363336535df) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7195 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6862 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq6658 r) rfl
  let h14 := neg h (eq6656 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6554 r) rfl
  let h18 := neg h (eq6552 r) rfl
  let h19 := neg h (eq1139 r) rfl
  let h20 := neg h (eq1106 r) rfl
  let h21 := neg h (eq970 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 6 5 4 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_8_us r 6 h6)
    (cut6_4_8_us r 5 h9)
    (cut6_2_8_us r 4 h13)
    (cut6_8_z_us r 8 2 h19)
    (cut5_6_z_8s r 6 h7)
    (cut5_4_6_us r 5 h10)
    (cut5_2_6_us r 4 h15)
    (cut5_8_6_us r 2 h8)
    (cut4_6_5_8s r h5)
    (cut4_5_z_6s r 5 h11)
    (cut4_2_5_us r 4 h17)
    (cut4_8_5_us r 2 h12)
    (cut2_6_z_8s r 4 h14)
    (cut2_5_z_6s r 4 h16)
    (cut2_4_z_5s r 4 h18)
    (cut2_8_z_us r 4 2 h20)
    (cut8_6_z_us r 2 8 h21)
    (cut8_5_z_us r 2 6 h22)
    (cut8_4_z_us r 2 5 h23)
    (cut8_2_z_us r 2 4 h24)

theorem seed28999 (r : Model) : Yes (asgn r) (seeds 28999) :=
  moveClause r 28999 (sparseMask 0xff016503e205ec060906d0079e092f09610aaf0b3330d930dd3123312731e131e532b532b932bb32e933493377337935e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7199 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6686 r) rfl
  let h14 := neg h (eq6684 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6554 r) rfl
  let h18 := neg h (eq6552 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 6 5 4 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_9_us r 6 h6)
    (cut6_4_9_us r 5 h9)
    (cut6_2_9_us r 4 h13)
    (cut6_9_z_us r 9 2 h19)
    (cut5_6_z_9s r 6 h7)
    (cut5_4_6_us r 5 h10)
    (cut5_2_6_us r 4 h15)
    (cut5_9_6_us r 2 h8)
    (cut4_6_5_9s r h5)
    (cut4_5_z_6s r 5 h11)
    (cut4_2_5_us r 4 h17)
    (cut4_9_5_us r 2 h12)
    (cut2_6_z_9s r 4 h14)
    (cut2_5_z_6s r 4 h16)
    (cut2_4_z_5s r 4 h18)
    (cut2_9_z_us r 4 2 h20)
    (cut9_6_z_up r 2 9 h24)
    (cut9_5_z_up r 2 6 h23)
    (cut9_4_z_up r 2 5 h22)
    (cut9_2_z_up r 2 4 h21)

theorem seed29000 (r : Model) : Yes (asgn r) (seeds 29000) :=
  moveClause r 29000 (sparseMask 0xff01690609099d09c70ab30b3330d930dd312331273215321932b732b932bb32f9334d338b338d35ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7203 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6866 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6712 r) rfl
  let h14 := neg h (eq6710 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq6554 r) rfl
  let h18 := neg h (eq6552 r) rfl
  let h19 := neg h (eq1253 r) rfl
  let h20 := neg h (eq1232 r) rfl
  fiveTestAlt r.q 6 5 4 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_10_us r 6 h6)
    (cut6_4_10_us r 5 h9)
    (cut6_2_10_us r 4 h13)
    (cut6_10_z_us r 10 2 h19)
    (cut5_6_z_10s r 6 h7)
    (cut5_4_6_us r 5 h10)
    (cut5_2_6_us r 4 h15)
    (cut5_10_6_us r 2 h8)
    (cut4_6_5_10s r h5)
    (cut4_5_z_6s r 5 h11)
    (cut4_2_5_us r 4 h17)
    (cut4_10_5_us r 2 h12)
    (cut2_6_z_10s r 4 h14)
    (cut2_5_z_6s r 4 h16)
    (cut2_4_z_5s r 4 h18)
    (cut2_10_z_us r 4 2 h20)
    (cut10_6_z_up r 2 10)
    (cut10_5_z_up r 2 6)
    (cut10_4_z_up r 2 5)
    (cut10_2_z_up r 2 4)

theorem seed29001 (r : Model) : Yes (asgn r) (seeds 29001) :=
  moveClause r 29001 (sparseMask 0xff016504ea05ec060906d0079e093d09610b110b41322f323132453247328b328d32b532b932bb32e933493377337935e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7199 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6864 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6770 r) rfl
  let h14 := neg h (eq6769 r) rfl
  let h15 := neg h (eq6735 r) rfl
  let h16 := neg h (eq6734 r) rfl
  let h17 := neg h (eq6724 r) rfl
  let h18 := neg h (eq6723 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 6 5 4 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_9_us r 6 h6)
    (cut6_4_9_us r 5 h9)
    (cut6_3_9_us r 4 h13)
    (cut6_9_z_us r 9 3 h19)
    (cut5_6_z_9s r 6 h7)
    (cut5_4_6_us r 5 h10)
    (cut5_3_6_us r 4 h15)
    (cut5_9_6_us r 3 h8)
    (cut4_6_5_9s r h5)
    (cut4_5_z_6s r 5 h11)
    (cut4_3_5_us r 4 h17)
    (cut4_9_5_us r 3 h12)
    (cut3_6_z_9s r 4 h14)
    (cut3_5_z_6s r 4 h16)
    (cut3_4_z_5s r 4 h18)
    (cut3_9_z_us r 4 3 h20)
    (cut9_6_z_up r 3 9 h24)
    (cut9_5_z_up r 3 6 h23)
    (cut9_4_z_up r 3 5 h22)
    (cut9_3_z_up r 3 4 h21)

theorem seed29002 (r : Model) : Yes (asgn r) (seeds 29002) :=
  moveClause r 29002 (sparseMask 0xff016505c705ec060906af06d0079e0856090509690b6332b132b932bb32e933413377337933e333f933fb35db35e736f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7336 r) rfl
  let h6 := neg h (eq7199 r) rfl
  let h7 := neg h (eq7193 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6888 r) rfl
  let h12 := neg h (eq6887 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6816 r) rfl
  let h15 := neg h (eq6793 r) rfl
  let h16 := neg h (eq6792 r) rfl
  let h17 := neg h (eq6788 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 5 4 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_9_us r 6 h11)
    (cut6_4_9_us r 5 h14)
    (cut6_7_9_us r 4 h9)
    (cut6_9_z_7s r 9 h10)
    (cut5_6_z_9s r 6 h12)
    (cut5_4_6_us r 5 h15)
    (cut5_7_6_us r 4 h13)
    (cut5_9_6_7s r h5)
    (cut4_6_5_9s r h6)
    (cut4_5_z_6s r 5 h16)
    (cut4_7_5_us r 4 h17)
    (cut4_9_5_7s r h7)
    (cut7_6_z_9s r 4 h8)
    (cut7_5_z_us r 4 6 h19)
    (cut7_4_z_us r 4 5 h20)
    (cut7_9_z_us r 4 7 h18)
    (cut9_6_z_up r 7 9 h23)
    (cut9_5_z_up r 7 6 h22)
    (cut9_4_z_up r 7 5 h21)
    (cut9_7_z_up r 7 4 h24)

theorem seed29003 (r : Model) : Yes (asgn r) (seeds 29003) :=
  moveClause r 29003 (sparseMask 0xff016905c7060906af097909cd0b6332b132b932bb32f93341338b338d33e73407340935dd35ef36fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7337 r) rfl
  let h6 := neg h (eq7203 r) rfl
  let h7 := neg h (eq7194 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6898 r) rfl
  let h12 := neg h (eq6897 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6824 r) rfl
  let h15 := neg h (eq6793 r) rfl
  let h16 := neg h (eq6792 r) rfl
  let h17 := neg h (eq6788 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTestAlt r.q 6 5 4 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_10_us r 6 h11)
    (cut6_4_10_us r 5 h14)
    (cut6_7_10_us r 4 h9)
    (cut6_10_z_7s r 10 h10)
    (cut5_6_z_10s r 6 h12)
    (cut5_4_6_us r 5 h15)
    (cut5_7_6_us r 4 h13)
    (cut5_10_6_7s r h5)
    (cut4_6_5_10s r h6)
    (cut4_5_z_6s r 5 h16)
    (cut4_7_5_us r 4 h17)
    (cut4_10_5_7s r h7)
    (cut7_6_z_10s r 4 h8)
    (cut7_5_z_us r 4 6 h19)
    (cut7_4_z_us r 4 5 h20)
    (cut7_10_z_us r 4 7 h18)
    (cut10_6_z_up r 7 10)
    (cut10_5_z_up r 7 6)
    (cut10_4_z_up r 7 5)
    (cut10_7_z_up r 7 4)

theorem seed29004 (r : Model) : Yes (asgn r) (seeds 29004) :=
  moveClause r 29004 (sparseMask 0xff015d05db060906c1079107bb084b08ef0b6b32b332b932bb32cb32dd334533513353336b33df33eb33ed35d735e136fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq7196 r) rfl
  let h7 := neg h (eq7191 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6939 r) rfl
  let h11 := neg h (eq6881 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6862 r) rfl
  let h15 := neg h (eq6810 r) rfl
  let h16 := neg h (eq6801 r) rfl
  let h17 := neg h (eq6793 r) rfl
  let h18 := neg h (eq6792 r) rfl
  let h19 := neg h (eq6789 r) rfl
  let h20 := neg h (eq1145 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq866 r) rfl
  let h24 := neg h (eq751 r) rfl
  fiveTestAlt r.q 6 5 4 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_5_7_us r 6 h12)
    (cut6_4_7_us r 5 h16)
    (cut6_8_7_us r 4 h10)
    (cut6_7_z_8s r 7 h9)
    (cut5_6_z_7s r 6 h13)
    (cut5_4_6_us r 5 h17)
    (cut5_8_6_us r 4 h14)
    (cut5_7_6_8s r h5)
    (cut4_6_5_7s r h7)
    (cut4_5_z_6s r 5 h18)
    (cut4_8_5_us r 4 h19)
    (cut4_7_5_8s r h6)
    (cut8_6_z_us r 4 7 h22)
    (cut8_5_z_us r 4 6 h23)
    (cut8_4_z_us r 4 5 h24)
    (cut8_7_z_us r 4 8 h21)
    (cut7_6_8_us r 7 h8)
    (cut7_5_8_us r 6 h11)
    (cut7_4_8_us r 5 h15)
    (cut7_8_z_us r 8 4 h20)

theorem seed29005 (r : Model) : Yes (asgn r) (seeds 29005) :=
  moveClause r 29005 (sparseMask 0xff016905db060906c1078e097d09d00b6b32b332b932bb32f93345338b338d33f5340d35e535ef3701) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7340 r) rfl
  let h6 := neg h (eq7203 r) rfl
  let h7 := neg h (eq7198 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6824 r) rfl
  let h14 := neg h (eq6793 r) rfl
  let h15 := neg h (eq6792 r) rfl
  let h16 := neg h (eq6789 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 5 4 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_10_us r 6 h10)
    (cut6_4_10_us r 5 h13)
    (cut6_8_10_us r 4 h8)
    (cut6_10_z_8s r 10 h9)
    (cut5_6_z_10s r 6 h11)
    (cut5_4_6_us r 5 h14)
    (cut5_8_6_us r 4 h12)
    (cut5_10_6_8s r h5)
    (cut4_6_5_10s r h6)
    (cut4_5_z_6s r 5 h15)
    (cut4_8_5_us r 4 h16)
    (cut4_10_5_8s r h7)
    (cut8_6_z_10p r 4 h19)
    (cut8_5_z_us r 4 6 h17)
    (cut8_4_z_us r 4 5 h18)
    (cut8_10_z_up r 4 8 h20)
    (cut10_6_z_up r 8 10)
    (cut10_5_z_up r 8 6)
    (cut10_4_z_up r 8 5)
    (cut10_8_z_up r 8 4)

theorem seed29006 (r : Model) : Yes (asgn r) (seeds 29006) :=
  moveClause r 29006 (sparseMask 0xff015d05ec060906d0079e07c1085609690b7132b532b932bb32cb32ed334933513353337f33e333f933fb35d735e93703) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7341 r) rfl
  let h6 := neg h (eq7200 r) rfl
  let h7 := neg h (eq7191 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6891 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6864 r) rfl
  let h15 := neg h (eq6818 r) rfl
  let h16 := neg h (eq6801 r) rfl
  let h17 := neg h (eq6793 r) rfl
  let h18 := neg h (eq6792 r) rfl
  let h19 := neg h (eq6790 r) rfl
  let h20 := neg h (eq1206 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 5 4 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_5_7_us r 6 h12)
    (cut6_4_7_us r 5 h16)
    (cut6_9_7_us r 4 h10)
    (cut6_7_z_9s r 7 h9)
    (cut5_6_z_7s r 6 h13)
    (cut5_4_6_us r 5 h17)
    (cut5_9_6_us r 4 h14)
    (cut5_7_6_9s r h5)
    (cut4_6_5_7s r h7)
    (cut4_5_z_6s r 5 h18)
    (cut4_9_5_us r 4 h19)
    (cut4_7_5_9s r h6)
    (cut9_6_z_up r 4 7 h23)
    (cut9_5_z_up r 4 6 h22)
    (cut9_4_z_up r 4 5 h21)
    (cut9_7_z_up r 4 9 h24)
    (cut7_6_9_us r 7 h8)
    (cut7_5_9_us r 6 h11)
    (cut7_4_9_us r 5 h15)
    (cut7_9_z_us r 9 4 h20)

theorem seed29007 (r : Model) : Yes (asgn r) (seeds 29007) :=
  moveClause r 29007 (sparseMask 0xff016105da05ec060906c006d00790079e087308f6096e0b7132b532b932bb32d933493363336533f133ff35df35eb3705) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7342 r) rfl
  let h6 := neg h (eq7201 r) rfl
  let h7 := neg h (eq7195 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6808 r) rfl
  let h14 := neg h (eq6793 r) rfl
  let h15 := neg h (eq6792 r) rfl
  let h16 := neg h (eq6790 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 6 5 4 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_5_8_us r 6 h10)
    (cut6_4_8_us r 5 h13)
    (cut6_9_8_us r 4 h9)
    (cut6_8_z_9s r 8 h8)
    (cut5_6_z_8s r 6 h11)
    (cut5_4_6_us r 5 h14)
    (cut5_9_6_us r 4 h12)
    (cut5_8_6_9s r h5)
    (cut4_6_5_8s r h7)
    (cut4_5_z_6s r 5 h15)
    (cut4_9_5_us r 4 h16)
    (cut4_8_5_9s r h6)
    (cut9_6_z_up r 4 8 h22)
    (cut9_5_z_up r 4 6 h20)
    (cut9_4_z_up r 4 5 h18)
    (cut9_8_z_up r 4 9 h23)
    (cut8_6_9_up r 8 h21)
    (cut8_5_9_up r 6 h19)
    (cut8_4_9_up r 5 h17)
    (cut8_9_z_up r 9 4 h24)

theorem seed29008 (r : Model) : Yes (asgn r) (seeds 29008) :=
  moveClause r 29008 (sparseMask 0xff016905ec060906d009810b7132b532b932bb32f93349338b338d3403341135ed35ef3707) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7343 r) rfl
  let h6 := neg h (eq7203 r) rfl
  let h7 := neg h (eq7202 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6824 r) rfl
  let h14 := neg h (eq6793 r) rfl
  let h15 := neg h (eq6792 r) rfl
  let h16 := neg h (eq6790 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 6 5 4 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_5_10_us r 6 h10)
    (cut6_4_10_us r 5 h13)
    (cut6_9_10_us r 4 h8)
    (cut6_10_z_9s r 10 h9)
    (cut5_6_z_10s r 6 h11)
    (cut5_4_6_us r 5 h14)
    (cut5_9_6_us r 4 h12)
    (cut5_10_6_9s r h5)
    (cut4_6_5_10s r h6)
    (cut4_5_z_6s r 5 h15)
    (cut4_9_5_us r 4 h16)
    (cut4_10_5_9s r h7)
    (cut9_6_z_10p r 4)
    (cut9_5_z_up r 4 6 h18)
    (cut9_4_z_up r 4 5 h17)
    (cut9_10_z_up r 4 9)
    (cut10_6_z_up r 9 10)
    (cut10_5_z_up r 9 6)
    (cut10_4_z_up r 9 5)
    (cut10_9_z_up r 9 4)

theorem seed29009 (r : Model) : Yes (asgn r) (seeds 29009) :=
  moveClause r 29009 (sparseMask 0xff015d060907c709cd0b7532b732b932bb32cb32fd334d33513353339333e73407340935d735f13709) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7344 r) rfl
  let h6 := neg h (eq7204 r) rfl
  let h7 := neg h (eq7191 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6901 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6866 r) rfl
  let h15 := neg h (eq6826 r) rfl
  let h16 := neg h (eq6801 r) rfl
  let h17 := neg h (eq6793 r) rfl
  let h18 := neg h (eq6792 r) rfl
  let h19 := neg h (eq6791 r) rfl
  let h20 := neg h (eq1256 r) rfl
  fiveTestAlt r.q 6 5 4 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_5_7_us r 6 h12)
    (cut6_4_7_us r 5 h16)
    (cut6_10_7_us r 4 h10)
    (cut6_7_z_10s r 7 h9)
    (cut5_6_z_7s r 6 h13)
    (cut5_4_6_us r 5 h17)
    (cut5_10_6_us r 4 h14)
    (cut5_7_6_10s r h5)
    (cut4_6_5_7s r h7)
    (cut4_5_z_6s r 5 h18)
    (cut4_10_5_us r 4 h19)
    (cut4_7_5_10s r h6)
    (cut10_6_z_up r 4 7)
    (cut10_5_z_up r 4 6)
    (cut10_4_z_up r 4 5)
    (cut10_7_z_up r 4 10)
    (cut7_6_10_us r 7 h8)
    (cut7_5_10_us r 6 h11)
    (cut7_4_10_us r 5 h15)
    (cut7_10_z_us r 10 4 h20)

theorem seed29010 (r : Model) : Yes (asgn r) (seeds 29010) :=
  moveClause r 29010 (sparseMask 0xff01650609090f0b7532b732b932bb32e9334d337733793403341135e735f5370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq774 r) rfl
  let h2 := neg h (eq129 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7206 r) rfl
  let h7 := neg h (eq7199 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6816 r) rfl
  let h14 := neg h (eq6793 r) rfl
  let h15 := neg h (eq6792 r) rfl
  let h16 := neg h (eq6791 r) rfl
  fiveTestAlt r.q 6 5 4 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_5_9_us r 6 h10)
    (cut6_4_9_us r 5 h13)
    (cut6_10_9_us r 4 h9)
    (cut6_9_z_10s r 9 h8)
    (cut5_6_z_9s r 6 h11)
    (cut5_4_6_us r 5 h14)
    (cut5_10_6_us r 4 h12)
    (cut5_9_6_10s r h5)
    (cut4_6_5_9s r h7)
    (cut4_5_z_6s r 5 h15)
    (cut4_10_5_us r 4 h16)
    (cut4_9_5_10s r h6)
    (cut10_6_z_up r 4 9)
    (cut10_5_z_up r 4 6)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut9_6_10_up r 9)
    (cut9_5_10_up r 6)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)

theorem seed29011 (r : Model) : Yes (asgn r) (seeds 29011) :=
  moveClause r 29011 (sparseMask 0x41016502af02d404c504ea079e07b50856093d0961096909f90b11312d31513155317f3249328b328d33f933fb37373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq6614 r) rfl
  let h14 := neg h (eq6612 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 7 1 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_7_9_us r 6 h8)
    (cut6_1_9_7s r h5)
    (cut6_3_9_us r 1 h9)
    (cut6_9_z_us r 9 3 h17)
    (cut7_6_z_9s r 6 h7)
    (cut7_1_z_us r 6 7 h20)
    (cut7_3_z_us r 6 1 h19)
    (cut7_9_z_us r 6 3 h16)
    (cut1_6_7_9s r h6)
    (cut1_7_z_6s r 7 h15)
    (cut1_3_7_us r 1 h14)
    (cut1_9_7_us r 3 h12)
    (cut3_6_z_9s r 1 h10)
    (cut3_7_z_6s r 1 h11)
    (cut3_1_z_7s r 1 h13)
    (cut3_9_z_us r 1 3 h18)
    (cut9_6_z_up r 3 9 h23)
    (cut9_7_z_up r 3 6 h24)
    (cut9_1_z_up r 3 7 h21)
    (cut9_3_z_up r 3 1 h22)

theorem seed29012 (r : Model) : Yes (asgn r) (seeds 29012) :=
  moveClause r 29012 (sparseMask 0x41016502af02d405c705ec079e07b50856094b096109690a0d0b71312d3159315d317f32bd32e732e933f933fb37373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq6618 r) rfl
  let h14 := neg h (eq6616 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 7 1 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_7_9_us r 6 h8)
    (cut6_1_9_7s r h5)
    (cut6_4_9_us r 1 h9)
    (cut6_9_z_us r 9 4 h17)
    (cut7_6_z_9s r 6 h7)
    (cut7_1_z_us r 6 7 h20)
    (cut7_4_z_us r 6 1 h19)
    (cut7_9_z_us r 6 4 h16)
    (cut1_6_7_9s r h6)
    (cut1_7_z_6s r 7 h15)
    (cut1_4_7_us r 1 h14)
    (cut1_9_7_us r 4 h12)
    (cut4_6_z_9s r 1 h10)
    (cut4_7_z_6s r 1 h11)
    (cut4_1_z_7s r 1 h13)
    (cut4_9_z_us r 1 4 h18)
    (cut9_6_z_up r 4 9 h23)
    (cut9_7_z_up r 4 6 h24)
    (cut9_1_z_up r 4 7 h21)
    (cut9_4_z_up r 4 1 h22)

theorem seed29013 (r : Model) : Yes (asgn r) (seeds 29013) :=
  moveClause r 29013 (sparseMask 0x41016902af06af07b5097109bf09c709cd0a1d312d316131653341338b338d340734093505374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7086 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6622 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 6 7 1 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_7_10_us r 6 h9)
    (cut6_1_10_7s r h5)
    (cut6_5_10_us r 1 h10)
    (cut6_10_z_us r 10 5 h17)
    (cut7_6_z_10s r 6 h8)
    (cut7_1_z_us r 6 7 h20)
    (cut7_5_z_us r 6 1 h19)
    (cut7_10_z_us r 6 5 h16)
    (cut1_6_7_10s r h6)
    (cut1_7_z_6s r 7 h15)
    (cut1_5_7_us r 1 h14)
    (cut1_10_7_5s r h7)
    (cut5_6_z_10s r 1 h11)
    (cut5_7_z_6s r 1 h12)
    (cut5_1_z_7s r 1 h13)
    (cut5_10_z_us r 1 5 h18)
    (cut10_6_z_up r 5 10)
    (cut10_7_z_up r 5 6)
    (cut10_1_z_up r 5 7)
    (cut10_5_z_up r 5 1)

theorem seed29014 (r : Model) : Yes (asgn r) (seeds 29014) :=
  moveClause r 29014 (sparseMask 0x930161018f01ab03bd03d1079107b5084b087d08e308ef09d10c4d3089308f312b312f3133313b317733eb33ed37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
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
  fiveTestAlt r.q 6 7 2 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_7_8_us r 6 h8)
    (cut6_2_8_7s r h5)
    (cut6_0_8_us r 2 h10)
    (cut6_8_z_us r 8 0 h17)
    (cut7_6_z_8s r 6 h7)
    (cut7_2_z_us r 6 7 h22)
    (cut7_0_z_us r 6 2 h24)
    (cut7_8_z_us r 6 0 h16)
    (cut2_6_7_8s r h6)
    (cut2_7_z_6s r 7 h12)
    (cut2_0_7_us r 2 h14)
    (cut2_8_7_us r 0 h9)
    (cut0_6_z_8s r 2 h11)
    (cut0_7_z_6s r 2 h13)
    (cut0_2_z_7s r 2 h15)
    (cut0_8_z_us r 2 0 h18)
    (cut8_6_z_us r 0 8 h20)
    (cut8_7_z_us r 0 6 h19)
    (cut8_2_z_us r 0 7 h21)
    (cut8_0_z_us r 0 2 h23)

theorem seed29015 (r : Model) : Yes (asgn r) (seeds 29015) :=
  moveClause r 29015 (sparseMask 0x930165018f01c003bd03e2079e07b5085609130961096909d10c8d3089308f312b312f313d3145318133f933fb37773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6636 r) rfl
  let h10 := neg h (eq6606 r) rfl
  let h11 := neg h (eq6602 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 7 2 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_7_9_us r 6 h8)
    (cut6_2_9_7s r h5)
    (cut6_0_9_us r 2 h10)
    (cut6_9_z_us r 9 0 h17)
    (cut7_6_z_9s r 6 h7)
    (cut7_2_z_us r 6 7 h19)
    (cut7_0_z_us r 6 2 h20)
    (cut7_9_z_us r 6 0 h16)
    (cut2_6_7_9s r h6)
    (cut2_7_z_6s r 7 h12)
    (cut2_0_7_us r 2 h14)
    (cut2_9_7_us r 0 h9)
    (cut0_6_z_9s r 2 h11)
    (cut0_7_z_6s r 2 h13)
    (cut0_2_z_7s r 2 h15)
    (cut0_9_z_us r 2 0 h18)
    (cut9_6_z_up r 0 9 h23)
    (cut9_7_z_up r 0 6 h24)
    (cut9_2_z_up r 0 7 h22)
    (cut9_0_z_up r 0 2 h21)

theorem seed29016 (r : Model) : Yes (asgn r) (seeds 29016) :=
  moveClause r 29016 (sparseMask 0x930169018f03bd07b5098509c709cd09d10ccb3089308f312b312f3147314f318b34073409378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6641 r) rfl
  let h10 := neg h (eq6611 r) rfl
  let h11 := neg h (eq6607 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6593 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTestAlt r.q 6 7 2 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_7_10_us r 6 h8)
    (cut6_2_10_7s r h5)
    (cut6_0_10_us r 2 h10)
    (cut6_10_z_us r 10 0 h17)
    (cut7_6_z_10s r 6 h7)
    (cut7_2_z_us r 6 7 h19)
    (cut7_0_z_us r 6 2 h20)
    (cut7_10_z_us r 6 0 h16)
    (cut2_6_7_10s r h6)
    (cut2_7_z_6s r 7 h12)
    (cut2_0_7_us r 2 h14)
    (cut2_10_7_us r 0 h9)
    (cut0_6_z_10s r 2 h11)
    (cut0_7_z_6s r 2 h13)
    (cut0_2_z_7s r 2 h15)
    (cut0_10_z_us r 2 0 h18)
    (cut10_6_z_up r 0 10)
    (cut10_7_z_up r 0 6)
    (cut10_2_z_up r 0 7)
    (cut10_0_z_up r 0 2)

theorem seed29017 (r : Model) : Yes (asgn r) (seeds 29017) :=
  moveClause r 29017 (sparseMask 0x93016502af02d403bd03e2079e07b508560921096109690a490a5f312d312f318131df31e33251325333f933fb37773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6741 r) rfl
  let h10 := neg h (eq6740 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 7 2 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_7_9_us r 6 h8)
    (cut6_2_9_7s r h5)
    (cut6_1_9_us r 2 h11)
    (cut6_9_z_us r 9 1 h17)
    (cut7_6_z_9s r 6 h7)
    (cut7_2_z_us r 6 7 h19)
    (cut7_1_z_us r 6 2 h20)
    (cut7_9_z_us r 6 1 h16)
    (cut2_6_7_9s r h6)
    (cut2_7_z_6s r 7 h14)
    (cut2_1_7_us r 2 h9)
    (cut2_9_7_us r 1 h13)
    (cut1_6_z_9s r 2 h12)
    (cut1_7_z_6s r 2 h15)
    (cut1_2_z_7s r 2 h10)
    (cut1_9_z_us r 2 1 h18)
    (cut9_6_z_up r 1 9 h23)
    (cut9_7_z_up r 1 6 h24)
    (cut9_2_z_up r 1 7 h22)
    (cut9_1_z_up r 1 2 h21)

theorem seed29018 (r : Model) : Yes (asgn r) (seeds 29018) :=
  moveClause r 29018 (sparseMask 0x93016902af03bd07b5099109c709cd0a4d0a5f312d312f318b321332173251325334073409378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6741 r) rfl
  let h10 := neg h (eq6740 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6595 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 6 7 2 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_7_10_us r 6 h8)
    (cut6_2_10_7s r h5)
    (cut6_1_10_us r 2 h11)
    (cut6_10_z_us r 10 1 h17)
    (cut7_6_z_10s r 6 h7)
    (cut7_2_z_us r 6 7 h19)
    (cut7_1_z_us r 6 2 h20)
    (cut7_10_z_us r 6 1 h16)
    (cut2_6_7_10s r h6)
    (cut2_7_z_6s r 7 h14)
    (cut2_1_7_us r 2 h9)
    (cut2_10_7_us r 1 h13)
    (cut1_6_z_10s r 2 h12)
    (cut1_7_z_6s r 2 h15)
    (cut1_2_z_7s r 2 h10)
    (cut1_10_z_us r 2 1 h18)
    (cut10_6_z_up r 1 10)
    (cut10_7_z_up r 1 6)
    (cut10_2_z_up r 1 7)
    (cut10_1_z_up r 1 2)

theorem seed29019 (r : Model) : Yes (asgn r) (seeds 29019) :=
  moveClause r 29019 (sparseMask 0x93016503bd03e205c705ec079e07b50856094b096109690a7d0b71312f315b315f318132bd32e732e933f933fb37773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6794 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6619 r) rfl
  let h14 := neg h (eq6617 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1191 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 7 2 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_7_9_us r 6 h8)
    (cut6_2_9_7s r h5)
    (cut6_4_9_us r 2 h9)
    (cut6_9_z_us r 9 4 h17)
    (cut7_6_z_9s r 6 h7)
    (cut7_2_z_us r 6 7 h20)
    (cut7_4_z_us r 6 2 h19)
    (cut7_9_z_us r 6 4 h16)
    (cut2_6_7_9s r h6)
    (cut2_7_z_6s r 7 h15)
    (cut2_4_7_us r 2 h14)
    (cut2_9_7_us r 4 h12)
    (cut4_6_z_9s r 2 h10)
    (cut4_7_z_6s r 2 h11)
    (cut4_2_z_7s r 2 h13)
    (cut4_9_z_us r 2 4 h18)
    (cut9_6_z_up r 4 9 h23)
    (cut9_7_z_up r 4 6 h24)
    (cut9_2_z_up r 4 7 h21)
    (cut9_4_z_up r 4 2 h22)

theorem seed29020 (r : Model) : Yes (asgn r) (seeds 29020) :=
  moveClause r 29020 (sparseMask 0x93016103bd03d106af06c1079107b5084b086508d508e308ef0a8b312f3163316733413363336533eb33ed355d37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq7130 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 6 7 2 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_7_8_us r 6 h9)
    (cut6_2_8_7s r h5)
    (cut6_5_8_us r 2 h10)
    (cut6_8_z_us r 8 5 h17)
    (cut7_6_z_8s r 6 h8)
    (cut7_2_z_us r 6 7 h24)
    (cut7_5_z_us r 6 2 h22)
    (cut7_8_z_us r 6 5 h16)
    (cut2_6_7_8s r h6)
    (cut2_7_z_6s r 7 h15)
    (cut2_5_7_us r 2 h14)
    (cut2_8_7_5s r h7)
    (cut5_6_z_8s r 2 h11)
    (cut5_7_z_6s r 2 h12)
    (cut5_2_z_7s r 2 h13)
    (cut5_8_z_us r 2 5 h18)
    (cut8_6_z_us r 5 8 h20)
    (cut8_7_z_us r 5 6 h19)
    (cut8_2_z_us r 5 7 h23)
    (cut8_5_z_us r 5 2 h21)

theorem seed29021 (r : Model) : Yes (asgn r) (seeds 29021) :=
  moveClause r 29021 (sparseMask 0x93016503bd03e206af06d0079e07b5085608fd0957096109690a8b312f3163316733413377337933f933fb355f37773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq7131 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6623 r) rfl
  let h14 := neg h (eq6621 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 7 2 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_7_9_us r 6 h9)
    (cut6_2_9_7s r h5)
    (cut6_5_9_us r 2 h10)
    (cut6_9_z_us r 9 5 h17)
    (cut7_6_z_9s r 6 h8)
    (cut7_2_z_us r 6 7 h20)
    (cut7_5_z_us r 6 2 h19)
    (cut7_9_z_us r 6 5 h16)
    (cut2_6_7_9s r h6)
    (cut2_7_z_6s r 7 h15)
    (cut2_5_7_us r 2 h14)
    (cut2_9_7_5s r h7)
    (cut5_6_z_9s r 2 h11)
    (cut5_7_z_6s r 2 h12)
    (cut5_2_z_7s r 2 h13)
    (cut5_9_z_us r 2 5 h18)
    (cut9_6_z_up r 5 9 h23)
    (cut9_7_z_up r 5 6 h24)
    (cut9_2_z_up r 5 7 h21)
    (cut9_5_z_up r 5 2 h22)

theorem seed29022 (r : Model) : Yes (asgn r) (seeds 29022) :=
  moveClause r 29022 (sparseMask 0x93016103bd03d003e20790079e07b5084a0856087308ee08f60969096e0aaf312f318133eb33ed33f133ff37633765377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq7390 r) rfl
  let h7 := neg h (eq7389 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6946 r) rfl
  let h11 := neg h (eq6945 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6595 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 6 7 2 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_7_8_us r 6 h11)
    (cut6_2_8_7s r h6)
    (cut6_9_8_us r 2 h9)
    (cut6_8_z_9s r 8 h8)
    (cut7_6_z_8s r 6 h10)
    (cut7_2_z_us r 6 7 h15)
    (cut7_9_z_us r 6 2 h14)
    (cut7_8_z_9p r 6 h22)
    (cut2_6_7_8s r h7)
    (cut2_7_z_6s r 7 h13)
    (cut2_9_7_us r 2 h12)
    (cut2_8_7_9s r h5)
    (cut9_6_z_up r 2 8 h19)
    (cut9_7_z_up r 2 6 h21)
    (cut9_2_z_up r 2 7 h17)
    (cut9_8_z_up r 2 9 h23)
    (cut8_6_9_up r 8 h18)
    (cut8_7_9_up r 6 h20)
    (cut8_2_9_up r 7 h16)
    (cut8_9_z_up r 9 2 h24)

theorem seed29023 (r : Model) : Yes (asgn r) (seeds 29023) :=
  moveClause r 29023 (sparseMask 0x93016503bd07b5090f096609cd0ab3312f318b33f933fb34033411377737793791) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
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
  fiveTestAlt r.q 6 7 2 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_7_9_us r 6 h11)
    (cut6_2_9_7s r h6)
    (cut6_10_9_us r 2 h9)
    (cut6_9_z_10s r 9 h8)
    (cut7_6_z_9s r 6 h10)
    (cut7_2_z_us r 6 7 h15)
    (cut7_10_z_us r 6 2 h14)
    (cut7_9_z_10p r 6 h16)
    (cut2_6_7_9s r h7)
    (cut2_7_z_6s r 7 h13)
    (cut2_10_7_us r 2 h12)
    (cut2_9_7_10s r h5)
    (cut10_6_z_up r 2 9)
    (cut10_7_z_up r 2 6)
    (cut10_2_z_up r 2 7)
    (cut10_9_z_up r 2 10)
    (cut9_6_10_up r 9)
    (cut9_7_10_up r 6)
    (cut9_2_10_up r 7)
    (cut9_10_z_up r 10 2)

theorem seed29024 (r : Model) : Yes (asgn r) (seeds 29024) :=
  moveClause r 29024 (sparseMask 0xcd0161018f01ab04c504d9079107b5084b087d08e308ef09e90c4d308b3091312b3133313b3249326133eb33ed379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1576 r) rfl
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
  fiveTestAlt r.q 6 7 3 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_7_8_us r 6 h8)
    (cut6_3_8_7s r h5)
    (cut6_0_8_us r 3 h11)
    (cut6_8_z_us r 8 0 h17)
    (cut7_6_z_8s r 6 h7)
    (cut7_3_z_us r 6 7 h22)
    (cut7_0_z_us r 6 3 h24)
    (cut7_8_z_us r 6 0 h16)
    (cut3_6_7_8s r h6)
    (cut3_7_z_6s r 7 h10)
    (cut3_0_7_us r 3 h14)
    (cut3_8_7_us r 0 h9)
    (cut0_6_z_8s r 3 h12)
    (cut0_7_z_6s r 3 h13)
    (cut0_3_z_7s r 3 h15)
    (cut0_8_z_us r 3 0 h18)
    (cut8_6_z_us r 0 8 h20)
    (cut8_7_z_us r 0 6 h19)
    (cut8_3_z_us r 0 7 h21)
    (cut8_0_z_us r 0 3 h23)

theorem seed29025 (r : Model) : Yes (asgn r) (seeds 29025) :=
  moveClause r 29025 (sparseMask 0x6ff078e07b5084b0856086d08e008ef08f60909095c0968096e098109ca340334073409) (by decide +kernel) fun h =>
  let h0 := neg h (eq897 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6960 r) rfl
  let h6 := neg h (eq6959 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq1145 r) rfl
  let h9 := neg h (eq1063 r) rfl
  let h10 := pos h (eq968 r) rfl
  let h11 := pos h (eq1068 r) rfl
  let h12 := pos h (eq1137 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1199 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  fiveTest r.q 6 7 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_7_10_us r 6 h6)
    (cut6_8_10_7p r h12)
    (cut6_9_10_8p r h14)
    (cut6_10_z_9s r 10 h7)
    (cut7_6_z_10s r 6 h5)
    (cut7_8_z_us r 6 7 h8)
    (cut7_9_z_8p r 6 h15)
    (cut7_10_z_9p r 6 h17)
    (cut8_6_z_10p r 7 h10)
    (cut8_7_z_us r 7 6 h9)
    (cut8_9_z_up r 7 8 h16)
    (cut8_10_z_9p r 7)
    (cut9_6_z_10p r 8)
    (cut9_7_z_up r 8 6 h11)
    (cut9_8_z_up r 8 7 h13)
    (cut9_10_z_up r 8 9)
    (cut10_6_z_up r 9 10)
    (cut10_7_z_up r 9 6)
    (cut10_8_z_up r 9 7)
    (cut10_9_z_up r 9 8)

theorem seed29026 (r : Model) : Yes (asgn r) (seeds 29026) :=
  moveClause r 29026 (sparseMask 0x6f9079007b5084b086d08e208ef090f0966097d09c209cc09d033f933fb3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq894 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq1145 r) rfl
  let h9 := neg h (eq1063 r) rfl
  let h10 := pos h (eq969 r) rfl
  let h11 := pos h (eq1138 r) rfl
  let h12 := pos h (eq1204 r) rfl
  let h13 := pos h (eq1250 r) rfl
  let h14 := pos h (eq1255 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 6 7 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_7_9_us r 6 h7)
    (cut6_8_9_7p r h11)
    (cut6_10_9_8p r h13)
    (cut6_9_z_10s r 9 h5)
    (cut7_6_z_9s r 6 h6)
    (cut7_8_z_us r 6 7 h8)
    (cut7_10_z_8p r 6 h14)
    (cut7_9_z_10p r 6 h12)
    (cut8_6_z_9p r 7 h10)
    (cut8_7_z_us r 7 6 h9)
    (cut8_10_z_up r 7 8 h15)
    (cut8_9_z_10p r 7)
    (cut10_6_z_up r 8 9)
    (cut10_7_z_up r 8 6)
    (cut10_8_z_up r 8 7)
    (cut10_9_z_up r 8 10)
    (cut9_6_10_up r 9)
    (cut9_7_10_up r 6)
    (cut9_8_10_up r 7)
    (cut9_10_z_up r 10 8)

theorem seed29027 (r : Model) : Yes (asgn r) (seeds 29027) :=
  moveClause r 29027 (sparseMask 0x6f9079e07b508480856087908de08ec09090968097909c409cd09d033f133f933fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq894 r) rfl
  let h1 := neg h (eq988 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6953 r) rfl
  let h6 := neg h (eq6952 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq1256 r) rfl
  let h9 := pos h (eq976 r) rfl
  let h10 := pos h (eq1061 r) rfl
  let h11 := pos h (eq1068 r) rfl
  let h12 := pos h (eq1136 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1251 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 6 7 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_7_9_us r 6 h6)
    (cut6_10_9_7p r h15)
    (cut6_8_9_10p r h12)
    (cut6_9_z_8s r 9 h7)
    (cut7_6_z_9s r 6 h5)
    (cut7_10_z_us r 6 7 h8)
    (cut7_8_z_10p r 6 h13)
    (cut7_9_z_8p r 6 h14)
    (cut10_6_z_up r 7 9)
    (cut10_7_z_up r 7 6)
    (cut10_8_z_up r 7 10)
    (cut10_9_z_up r 7 8)
    (cut8_6_10_9p r )
    (cut8_7_10_up r 6 h10)
    (cut8_10_z_up r 10 7 h16)
    (cut8_9_10_up r 8)
    (cut9_6_z_up r 8 9 h9)
    (cut9_7_z_up r 8 6 h11)
    (cut9_10_z_up r 8 7)
    (cut9_8_z_10p r 8)

theorem seed29028 (r : Model) : Yes (asgn r) (seeds 29028) :=
  moveClause r 29028 (sparseMask 0x19015d01ab04c504d9078107910807083d084b086908ef0ac10b033097309d313531713179324b325d325f33df34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6632 r) rfl
  let h12 := neg h (eq6628 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6522 r) rfl
  let h15 := neg h (eq6519 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 6 8 0 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_7_us r 6 h7)
    (cut6_0_7_8s r h5)
    (cut6_3_7_us r 0 h8)
    (cut6_7_z_us r 7 3 h18)
    (cut8_6_z_us r 6 7 h20)
    (cut8_0_z_us r 6 8 h24)
    (cut8_3_z_us r 6 0 h22)
    (cut8_7_z_us r 6 3 h17)
    (cut0_6_8_7s r h6)
    (cut0_8_z_6s r 8 h13)
    (cut0_3_8_us r 0 h15)
    (cut0_7_8_us r 3 h12)
    (cut3_6_z_7s r 0 h9)
    (cut3_8_z_6s r 0 h10)
    (cut3_0_z_8s r 0 h14)
    (cut3_7_z_us r 0 3 h19)
    (cut7_6_z_us r 3 7 h21)
    (cut7_8_z_us r 3 6 h16)
    (cut7_0_z_8s r 3 h11)
    (cut7_3_z_us r 3 0 h23)

theorem seed29029 (r : Model) : Yes (asgn r) (seeds 29029) :=
  moveClause r 29029 (sparseMask 0x19015d01ab06af06c10781079107b1082d083d084b086908ef0b8130f330fb31353179334533513353335533df34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6870 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6632 r) rfl
  let h13 := neg h (eq6598 r) rfl
  let h14 := neg h (eq6569 r) rfl
  let h15 := neg h (eq6565 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq857 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 6 8 0 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_7_us r 6 h7)
    (cut6_0_7_8s r h5)
    (cut6_5_7_us r 0 h9)
    (cut6_7_z_us r 7 5 h18)
    (cut8_6_z_us r 6 7 h20)
    (cut8_0_z_us r 6 8 h24)
    (cut8_5_z_us r 6 0 h22)
    (cut8_7_z_us r 6 5 h17)
    (cut0_6_8_7s r h6)
    (cut0_8_z_6s r 8 h13)
    (cut0_5_8_us r 0 h15)
    (cut0_7_8_5s r h8)
    (cut5_6_z_7s r 0 h10)
    (cut5_8_z_6s r 0 h11)
    (cut5_0_z_8s r 0 h14)
    (cut5_7_z_us r 0 5 h19)
    (cut7_6_z_us r 5 7 h21)
    (cut7_8_z_us r 5 6 h16)
    (cut7_0_z_8s r 5 h12)
    (cut7_5_z_us r 5 0 h23)

theorem seed29030 (r : Model) : Yes (asgn r) (seeds 29030) :=
  moveClause r 29030 (sparseMask 0x4b015d018f01ab02c30781079107cb083d084b086908ef0a4f0c0b30933099312931313135313731af31b333df371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6599 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6520 r) rfl
  let h15 := neg h (eq6517 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 6 8 1 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_7_us r 6 h7)
    (cut6_1_7_8s r h5)
    (cut6_0_7_us r 1 h12)
    (cut6_7_z_us r 7 0 h18)
    (cut8_6_z_us r 6 7 h20)
    (cut8_1_z_us r 6 8 h22)
    (cut8_0_z_us r 6 1 h23)
    (cut8_7_z_us r 6 0 h17)
    (cut1_6_8_7s r h6)
    (cut1_8_z_6s r 8 h10)
    (cut1_0_8_us r 1 h14)
    (cut1_7_8_us r 0 h9)
    (cut0_6_z_7s r 1 h13)
    (cut0_8_z_6s r 1 h11)
    (cut0_1_z_8s r 1 h15)
    (cut0_7_z_us r 1 0 h19)
    (cut7_6_z_us r 0 7 h21)
    (cut7_8_z_us r 0 6 h16)
    (cut7_1_z_8s r 0 h8)
    (cut7_0_z_us r 0 1 h24)

theorem seed29031 (r : Model) : Yes (asgn r) (seeds 29031) :=
  moveClause r 29031 (sparseMask 0x4b015d02c303bd03d10781079107f3083d084b086908ef09e30aa131373139316b316f31af31b33267326933df371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq6599 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 6 8 1 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_7_us r 6 h7)
    (cut6_1_7_8s r h5)
    (cut6_2_7_us r 1 h12)
    (cut6_7_z_us r 7 2 h18)
    (cut8_6_z_us r 6 7 h20)
    (cut8_1_z_us r 6 8 h24)
    (cut8_2_z_us r 6 1 h22)
    (cut8_7_z_us r 6 2 h17)
    (cut1_6_8_7s r h6)
    (cut1_8_z_6s r 8 h15)
    (cut1_2_8_us r 1 h9)
    (cut1_7_8_us r 2 h11)
    (cut2_6_z_7s r 1 h13)
    (cut2_8_z_6s r 1 h14)
    (cut2_1_z_8s r 1 h8)
    (cut2_7_z_us r 1 2 h19)
    (cut7_6_z_us r 2 7 h21)
    (cut7_8_z_us r 2 6 h16)
    (cut7_1_z_8s r 2 h10)
    (cut7_2_z_us r 2 1 h23)

theorem seed29032 (r : Model) : Yes (asgn r) (seeds 29032) :=
  moveClause r 29032 (sparseMask 0x4b015d02c304c504d9078107910807083d084b086908ef09f90b033137318f319331af31b3324b325d325f33df371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1411 r) rfl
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
  fiveTestAlt r.q 6 8 1 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_7_us r 6 h7)
    (cut6_1_7_8s r h5)
    (cut6_3_7_us r 1 h8)
    (cut6_7_z_us r 7 3 h18)
    (cut8_6_z_us r 6 7 h20)
    (cut8_1_z_us r 6 8 h24)
    (cut8_3_z_us r 6 1 h22)
    (cut8_7_z_us r 6 3 h17)
    (cut1_6_8_7s r h6)
    (cut1_8_z_6s r 8 h15)
    (cut1_3_8_us r 1 h14)
    (cut1_7_8_us r 3 h12)
    (cut3_6_z_7s r 1 h9)
    (cut3_8_z_6s r 1 h10)
    (cut3_1_z_8s r 1 h13)
    (cut3_7_z_us r 1 3 h19)
    (cut7_6_z_us r 3 7 h21)
    (cut7_8_z_us r 3 6 h16)
    (cut7_1_z_8s r 3 h11)
    (cut7_3_z_us r 3 1 h23)

theorem seed29033 (r : Model) : Yes (asgn r) (seeds 29033) :=
  moveClause r 29033 (sparseMask 0x4b016502c302d404d904ea0790079e086908f6093d0961096e09f90b113137318f319331bb324b328b328d33ff380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7476 r) rfl
  let h6 := neg h (eq7475 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 6 8 1 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_9_us r 6 h7)
    (cut6_1_9_8s r h5)
    (cut6_3_9_us r 1 h8)
    (cut6_9_z_us r 9 3 h15)
    (cut8_6_z_9p r 6 h21)
    (cut8_1_z_us r 6 8 h18)
    (cut8_3_z_us r 6 1 h17)
    (cut8_9_z_up r 6 3 h24)
    (cut1_6_8_9s r h6)
    (cut1_8_z_6s r 8 h14)
    (cut1_3_8_us r 1 h13)
    (cut1_9_8_us r 3 h11)
    (cut3_6_z_9s r 1 h9)
    (cut3_8_z_6s r 1 h10)
    (cut3_1_z_8s r 1 h12)
    (cut3_9_z_us r 1 3 h16)
    (cut9_6_z_up r 3 9 h22)
    (cut9_8_z_up r 3 6 h23)
    (cut9_1_z_up r 3 8 h19)
    (cut9_3_z_up r 3 1 h20)

theorem seed29034 (r : Model) : Yes (asgn r) (seeds 29034) :=
  moveClause r 29034 (sparseMask 0x4b016902c304d9078e086909a909c709d009f90b153137318f319331c3324b32a332a5340d38273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6645 r) rfl
  let h13 := neg h (eq6643 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 8 1 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_10_us r 6 h7)
    (cut6_1_10_8s r h5)
    (cut6_3_10_us r 1 h8)
    (cut6_10_z_us r 10 3 h15)
    (cut8_6_z_10p r 6 h19)
    (cut8_1_z_us r 6 8 h18)
    (cut8_3_z_us r 6 1 h17)
    (cut8_10_z_up r 6 3 h20)
    (cut1_6_8_10s r h6)
    (cut1_8_z_6s r 8 h14)
    (cut1_3_8_us r 1 h13)
    (cut1_10_8_us r 3 h11)
    (cut3_6_z_10s r 1 h9)
    (cut3_8_z_6s r 1 h10)
    (cut3_1_z_8s r 1 h12)
    (cut3_10_z_us r 1 3 h16)
    (cut10_6_z_up r 3 10)
    (cut10_8_z_up r 3 6)
    (cut10_1_z_up r 3 8)
    (cut10_3_z_up r 3 1)

theorem seed29035 (r : Model) : Yes (asgn r) (seeds 29035) :=
  moveClause r 29035 (sparseMask 0x4b015d02c305c705db07810791081b083d084b086908ef0a0d0b6331373197319b31af31b332bf32c932cb33df371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq6649 r) rfl
  let h14 := neg h (eq6647 r) rfl
  let h15 := neg h (eq6599 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 6 8 1 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_7_us r 6 h7)
    (cut6_1_7_8s r h5)
    (cut6_4_7_us r 1 h8)
    (cut6_7_z_us r 7 4 h18)
    (cut8_6_z_us r 6 7 h20)
    (cut8_1_z_us r 6 8 h24)
    (cut8_4_z_us r 6 1 h22)
    (cut8_7_z_us r 6 4 h17)
    (cut1_6_8_7s r h6)
    (cut1_8_z_6s r 8 h15)
    (cut1_4_8_us r 1 h14)
    (cut1_7_8_us r 4 h12)
    (cut4_6_z_7s r 1 h9)
    (cut4_8_z_6s r 1 h10)
    (cut4_1_z_8s r 1 h13)
    (cut4_7_z_us r 1 4 h19)
    (cut7_6_z_us r 4 7 h21)
    (cut7_8_z_us r 4 6 h16)
    (cut7_1_z_8s r 4 h11)
    (cut7_4_z_us r 4 1 h23)

theorem seed29036 (r : Model) : Yes (asgn r) (seeds 29036) :=
  moveClause r 29036 (sparseMask 0x4b016502c302d405db05ec0790079e086908f6094b0961096e0a0d0b7131373197319b31bb32bf32e732e933ff380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7476 r) rfl
  let h6 := neg h (eq7475 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq6649 r) rfl
  let h13 := neg h (eq6647 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 6 8 1 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_9_us r 6 h7)
    (cut6_1_9_8s r h5)
    (cut6_4_9_us r 1 h8)
    (cut6_9_z_us r 9 4 h15)
    (cut8_6_z_9p r 6 h21)
    (cut8_1_z_us r 6 8 h18)
    (cut8_4_z_us r 6 1 h17)
    (cut8_9_z_up r 6 4 h24)
    (cut1_6_8_9s r h6)
    (cut1_8_z_6s r 8 h14)
    (cut1_4_8_us r 1 h13)
    (cut1_9_8_us r 4 h11)
    (cut4_6_z_9s r 1 h9)
    (cut4_8_z_6s r 1 h10)
    (cut4_1_z_8s r 1 h12)
    (cut4_9_z_us r 1 4 h16)
    (cut9_6_z_up r 4 9 h22)
    (cut9_8_z_up r 4 6 h23)
    (cut9_1_z_up r 4 8 h19)
    (cut9_4_z_up r 4 1 h20)

theorem seed29037 (r : Model) : Yes (asgn r) (seeds 29037) :=
  moveClause r 29037 (sparseMask 0x4b015d02c306af06c10781079107b1082d083d084b086908ef0a1d3137319f31a331b333453351335333df3515371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7094 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6653 r) rfl
  let h14 := neg h (eq6651 r) rfl
  let h15 := neg h (eq6599 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq857 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 6 8 1 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_7_us r 6 h8)
    (cut6_1_7_8s r h5)
    (cut6_5_7_us r 1 h9)
    (cut6_7_z_us r 7 5 h18)
    (cut8_6_z_us r 6 7 h20)
    (cut8_1_z_us r 6 8 h24)
    (cut8_5_z_us r 6 1 h22)
    (cut8_7_z_us r 6 5 h17)
    (cut1_6_8_7s r h6)
    (cut1_8_z_6s r 8 h15)
    (cut1_5_8_us r 1 h14)
    (cut1_7_8_5s r h7)
    (cut5_6_z_7s r 1 h10)
    (cut5_8_z_6s r 1 h11)
    (cut5_1_z_8s r 1 h13)
    (cut5_7_z_us r 1 5 h19)
    (cut7_6_z_us r 5 7 h21)
    (cut7_8_z_us r 5 6 h16)
    (cut7_1_z_8s r 5 h12)
    (cut7_5_z_us r 5 1 h23)

theorem seed29038 (r : Model) : Yes (asgn r) (seeds 29038) :=
  moveClause r 29038 (sparseMask 0x4b016902c3078e084b086908ef097909cd09d00a37313731af31b333e734073409340d372538273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7358 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6943 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 8 1 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_10_us r 6 h8)
    (cut6_1_10_8s r h5)
    (cut6_7_10_us r 1 h10)
    (cut6_10_z_7s r 10 h11)
    (cut8_6_z_10p r 6 h19)
    (cut8_1_z_us r 6 8 h18)
    (cut8_7_z_us r 6 1 h17)
    (cut8_10_z_up r 6 7 h20)
    (cut1_6_8_10s r h6)
    (cut1_8_z_6s r 8 h14)
    (cut1_7_8_us r 1 h13)
    (cut1_10_8_7s r h7)
    (cut7_6_z_10s r 1 h9)
    (cut7_8_z_us r 1 6 h16)
    (cut7_1_z_8s r 1 h12)
    (cut7_10_z_us r 1 7 h15)
    (cut10_6_z_up r 7 10)
    (cut10_8_z_up r 7 6)
    (cut10_1_z_up r 7 8)
    (cut10_7_z_up r 7 1)

theorem seed29039 (r : Model) : Yes (asgn r) (seeds 29039) :=
  moveClause r 29039 (sparseMask 0x4b015d02ae02c302d40791079e07c1084a0856086908ee08f60969096e0a49313731bb33df33e333f933fb371f37213813) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7356 r) rfl
  let h7 := neg h (eq7355 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq6599 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 6 8 1 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_8_7_us r 6 h11)
    (cut6_1_7_8s r h6)
    (cut6_9_7_us r 1 h10)
    (cut6_7_z_9s r 7 h9)
    (cut8_6_z_us r 6 7 h15)
    (cut8_1_z_us r 6 8 h16)
    (cut8_9_z_up r 6 1 h24)
    (cut8_7_z_9p r 6 h20)
    (cut1_6_8_7s r h7)
    (cut1_8_z_6s r 8 h13)
    (cut1_9_8_us r 1 h12)
    (cut1_7_8_9s r h5)
    (cut9_6_z_up r 1 7 h19)
    (cut9_8_z_up r 1 6 h23)
    (cut9_1_z_up r 1 8 h18)
    (cut9_7_z_up r 1 9 h21)
    (cut7_6_9_us r 7 h8)
    (cut7_8_9_up r 6 h22)
    (cut7_1_9_8p r h17)
    (cut7_9_z_us r 9 1 h14)

theorem seed29040 (r : Model) : Yes (asgn r) (seeds 29040) :=
  moveClause r 29040 (sparseMask 0x4b015d02ac02c3079107c70848086908ec09cd09d00a4d313731c333df33e734073409371f3721382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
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
  fiveTestAlt r.q 6 8 1 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_8_7_us r 6 h11)
    (cut6_1_7_8s r h6)
    (cut6_10_7_us r 1 h10)
    (cut6_7_z_10s r 7 h9)
    (cut8_6_z_us r 6 7 h15)
    (cut8_1_z_us r 6 8 h16)
    (cut8_10_z_up r 6 1 h20)
    (cut8_7_z_10p r 6 h18)
    (cut1_6_8_7s r h7)
    (cut1_8_z_6s r 8 h13)
    (cut1_10_8_us r 1 h12)
    (cut1_7_8_10s r h5)
    (cut10_6_z_up r 1 7)
    (cut10_8_z_up r 1 6)
    (cut10_1_z_up r 1 8)
    (cut10_7_z_up r 1 10)
    (cut7_6_10_us r 7 h8)
    (cut7_8_10_up r 6 h19)
    (cut7_1_10_8p r h17)
    (cut7_10_z_us r 10 1 h14)

theorem seed29041 (r : Model) : Yes (asgn r) (seeds 29041) :=
  moveClause r 29041 (sparseMask 0x97015d018f01ab03d10781079107cb083d084b086908ef09d10c0b3095309b312931313135313931b131b533df37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6600 r) rfl
  let h11 := neg h (eq6598 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6521 r) rfl
  let h15 := neg h (eq6518 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 6 8 2 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_7_us r 6 h7)
    (cut6_2_7_8s r h5)
    (cut6_0_7_us r 2 h12)
    (cut6_7_z_us r 7 0 h18)
    (cut8_6_z_us r 6 7 h20)
    (cut8_2_z_us r 6 8 h22)
    (cut8_0_z_us r 6 2 h23)
    (cut8_7_z_us r 6 0 h17)
    (cut2_6_8_7s r h6)
    (cut2_8_z_6s r 8 h10)
    (cut2_0_8_us r 2 h14)
    (cut2_7_8_us r 0 h9)
    (cut0_6_z_7s r 2 h13)
    (cut0_8_z_6s r 2 h11)
    (cut0_2_z_8s r 2 h15)
    (cut0_7_z_us r 2 0 h19)
    (cut7_6_z_us r 0 7 h21)
    (cut7_8_z_us r 0 6 h16)
    (cut7_2_z_8s r 0 h8)
    (cut7_0_z_us r 0 2 h24)

theorem seed29042 (r : Model) : Yes (asgn r) (seeds 29042) :=
  moveClause r 29042 (sparseMask 0x97016901ab03d1078e0869098509c709d009d10ccb3095309b313531393147314f31c5340d384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6611 r) rfl
  let h10 := neg h (eq6607 r) rfl
  let h11 := neg h (eq6600 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6521 r) rfl
  let h14 := neg h (eq6518 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 8 2 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_10_us r 6 h7)
    (cut6_2_10_8s r h5)
    (cut6_0_10_us r 2 h9)
    (cut6_10_z_us r 10 0 h15)
    (cut8_6_z_10p r 6 h19)
    (cut8_2_z_us r 6 8 h17)
    (cut8_0_z_us r 6 2 h18)
    (cut8_10_z_up r 6 0 h20)
    (cut2_6_8_10s r h6)
    (cut2_8_z_6s r 8 h11)
    (cut2_0_8_us r 2 h13)
    (cut2_10_8_us r 0 h8)
    (cut0_6_z_10s r 2 h10)
    (cut0_8_z_6s r 2 h12)
    (cut0_2_z_8s r 2 h14)
    (cut0_10_z_us r 2 0 h16)
    (cut10_6_z_up r 0 10)
    (cut10_8_z_up r 0 6)
    (cut10_2_z_up r 0 8)
    (cut10_0_z_up r 0 2)

theorem seed29043 (r : Model) : Yes (asgn r) (seeds 29043) :=
  moveClause r 29043 (sparseMask 0x97015d02af02c303d10781079107df083d084b086908ef0a370a5f313731393169316d31b131b53267326933df37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq6599 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAlt r.q 6 8 2 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_7_us r 6 h7)
    (cut6_2_7_8s r h5)
    (cut6_1_7_us r 2 h12)
    (cut6_7_z_us r 7 1 h18)
    (cut8_6_z_us r 6 7 h20)
    (cut8_2_z_us r 6 8 h22)
    (cut8_1_z_us r 6 2 h23)
    (cut8_7_z_us r 6 1 h17)
    (cut2_6_8_7s r h6)
    (cut2_8_z_6s r 8 h14)
    (cut2_1_8_us r 2 h8)
    (cut2_7_8_us r 1 h11)
    (cut1_6_z_7s r 2 h13)
    (cut1_8_z_6s r 2 h15)
    (cut1_2_z_8s r 2 h9)
    (cut1_7_z_us r 2 1 h19)
    (cut7_6_z_us r 1 7 h21)
    (cut7_8_z_us r 1 6 h16)
    (cut7_2_z_8s r 1 h10)
    (cut7_1_z_us r 1 2 h24)

theorem seed29044 (r : Model) : Yes (asgn r) (seeds 29044) :=
  moveClause r 29044 (sparseMask 0x97015d03d105c705db07810791081b083d084b086908ef0a7d0b6331393199319d31b131b532bf32c932cb33df37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6650 r) rfl
  let h14 := neg h (eq6648 r) rfl
  let h15 := neg h (eq6600 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 6 8 2 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_7_us r 6 h7)
    (cut6_2_7_8s r h5)
    (cut6_4_7_us r 2 h8)
    (cut6_7_z_us r 7 4 h18)
    (cut8_6_z_us r 6 7 h20)
    (cut8_2_z_us r 6 8 h24)
    (cut8_4_z_us r 6 2 h22)
    (cut8_7_z_us r 6 4 h17)
    (cut2_6_8_7s r h6)
    (cut2_8_z_6s r 8 h15)
    (cut2_4_8_us r 2 h14)
    (cut2_7_8_us r 4 h12)
    (cut4_6_z_7s r 2 h9)
    (cut4_8_z_6s r 2 h10)
    (cut4_2_z_8s r 2 h13)
    (cut4_7_z_us r 2 4 h19)
    (cut7_6_z_us r 4 7 h21)
    (cut7_8_z_us r 4 6 h16)
    (cut7_2_z_8s r 4 h11)
    (cut7_4_z_us r 4 2 h23)

theorem seed29045 (r : Model) : Yes (asgn r) (seeds 29045) :=
  moveClause r 29045 (sparseMask 0x97015d03d106af06c10781079107b1082d083d084b086908ef0a8b313931a131a531b533453351335333df356d37633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq7138 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6662 r) rfl
  let h13 := neg h (eq6654 r) rfl
  let h14 := neg h (eq6652 r) rfl
  let h15 := neg h (eq6600 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq857 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 6 8 2 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_7_us r 6 h8)
    (cut6_2_7_8s r h5)
    (cut6_5_7_us r 2 h9)
    (cut6_7_z_us r 7 5 h18)
    (cut8_6_z_us r 6 7 h20)
    (cut8_2_z_us r 6 8 h24)
    (cut8_5_z_us r 6 2 h22)
    (cut8_7_z_us r 6 5 h17)
    (cut2_6_8_7s r h6)
    (cut2_8_z_6s r 8 h15)
    (cut2_5_8_us r 2 h14)
    (cut2_7_8_5s r h7)
    (cut5_6_z_7s r 2 h10)
    (cut5_8_z_6s r 2 h11)
    (cut5_2_z_8s r 2 h13)
    (cut5_7_z_us r 2 5 h19)
    (cut7_6_z_us r 5 7 h21)
    (cut7_8_z_us r 5 6 h16)
    (cut7_2_z_8s r 5 h12)
    (cut7_5_z_us r 5 2 h23)

theorem seed29046 (r : Model) : Yes (asgn r) (seeds 29046) :=
  moveClause r 29046 (sparseMask 0x97016503d103e206c106d00790079e086908f608fd09570961096e0a8b313931a131a533453377337933ff356f383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq7139 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 6 8 2 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_9_us r 6 h8)
    (cut6_2_9_8s r h5)
    (cut6_5_9_us r 2 h9)
    (cut6_9_z_us r 9 5 h15)
    (cut8_6_z_9p r 6 h21)
    (cut8_2_z_us r 6 8 h18)
    (cut8_5_z_us r 6 2 h17)
    (cut8_9_z_up r 6 5 h24)
    (cut2_6_8_9s r h6)
    (cut2_8_z_6s r 8 h14)
    (cut2_5_8_us r 2 h13)
    (cut2_9_8_5s r h7)
    (cut5_6_z_9s r 2 h10)
    (cut5_8_z_6s r 2 h11)
    (cut5_2_z_8s r 2 h12)
    (cut5_9_z_us r 2 5 h16)
    (cut9_6_z_up r 5 9 h22)
    (cut9_8_z_up r 5 6 h23)
    (cut9_2_z_up r 5 8 h19)
    (cut9_5_z_up r 5 2 h20)

theorem seed29047 (r : Model) : Yes (asgn r) (seeds 29047) :=
  moveClause r 29047 (sparseMask 0x97016903d106c1078e0869097109bf09c709d00a8b313931a131a53345338b338d340d3571384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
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
  fiveTestAlt r.q 6 8 2 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_10_us r 6 h8)
    (cut6_2_10_8s r h5)
    (cut6_5_10_us r 2 h9)
    (cut6_10_z_us r 10 5 h15)
    (cut8_6_z_10p r 6 h19)
    (cut8_2_z_us r 6 8 h18)
    (cut8_5_z_us r 6 2 h17)
    (cut8_10_z_up r 6 5 h20)
    (cut2_6_8_10s r h6)
    (cut2_8_z_6s r 8 h14)
    (cut2_5_8_us r 2 h13)
    (cut2_10_8_5s r h7)
    (cut5_6_z_10s r 2 h10)
    (cut5_8_z_6s r 2 h11)
    (cut5_2_z_8s r 2 h12)
    (cut5_10_z_us r 2 5 h16)
    (cut10_6_z_up r 5 10)
    (cut10_8_z_up r 5 6)
    (cut10_2_z_up r 5 8)
    (cut10_5_z_up r 5 2)

theorem seed29048 (r : Model) : Yes (asgn r) (seeds 29048) :=
  moveClause r 29048 (sparseMask 0x97015d03bc03d103e20791079e07c1084a0856086908ee08f60969096e0aaf313931bd33df33e333f933fb37633765383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq7390 r) rfl
  let h7 := neg h (eq7389 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 6 8 2 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_8_7_us r 6 h11)
    (cut6_2_7_8s r h6)
    (cut6_9_7_us r 2 h10)
    (cut6_7_z_9s r 7 h9)
    (cut8_6_z_us r 6 7 h15)
    (cut8_2_z_us r 6 8 h16)
    (cut8_9_z_up r 6 2 h24)
    (cut8_7_z_9p r 6 h20)
    (cut2_6_8_7s r h7)
    (cut2_8_z_6s r 8 h13)
    (cut2_9_8_us r 2 h12)
    (cut2_7_8_9s r h5)
    (cut9_6_z_up r 2 7 h19)
    (cut9_8_z_up r 2 6 h23)
    (cut9_2_z_up r 2 8 h18)
    (cut9_7_z_up r 2 9 h21)
    (cut7_6_9_us r 7 h8)
    (cut7_8_9_up r 6 h22)
    (cut7_2_9_8p r h17)
    (cut7_9_z_us r 9 2 h14)

theorem seed29049 (r : Model) : Yes (asgn r) (seeds 29049) :=
  moveClause r 29049 (sparseMask 0x97015d03ba03d1079107c70848086908ec09cd09d00ab3313931c533df33e734073409376337653853) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7509 r) rfl
  let h6 := neg h (eq7390 r) rfl
  let h7 := neg h (eq7389 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6670 r) rfl
  let h13 := neg h (eq6600 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 8 2 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_8_7_us r 6 h11)
    (cut6_2_7_8s r h6)
    (cut6_10_7_us r 2 h10)
    (cut6_7_z_10s r 7 h9)
    (cut8_6_z_us r 6 7 h15)
    (cut8_2_z_us r 6 8 h16)
    (cut8_10_z_up r 6 2 h20)
    (cut8_7_z_10p r 6 h18)
    (cut2_6_8_7s r h7)
    (cut2_8_z_6s r 8 h13)
    (cut2_10_8_us r 2 h12)
    (cut2_7_8_10s r h5)
    (cut10_6_z_up r 2 7)
    (cut10_8_z_up r 2 6)
    (cut10_2_z_up r 2 8)
    (cut10_7_z_up r 2 10)
    (cut7_6_10_us r 7 h8)
    (cut7_8_10_up r 6 h19)
    (cut7_2_10_8p r h17)
    (cut7_10_z_us r 10 2 h14)

theorem seed29050 (r : Model) : Yes (asgn r) (seeds 29050) :=
  moveClause r 29050 (sparseMask 0x1690183040d04d9077e078e083a084b086908ef09c709cc09d00b15326532773279340d369f37bb37bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq520 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7434 r) rfl
  let h6 := neg h (eq7433 r) rfl
  let h7 := neg h (eq7291 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6750 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 8 7 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_10_us r 6 h8)
    (cut6_7_10_8p r h18)
    (cut6_3_10_7s r h5)
    (cut6_10_z_us r 10 3 h12)
    (cut8_6_z_10p r 6 h17)
    (cut8_7_z_us r 6 8 h14)
    (cut8_3_z_us r 6 7 h15)
    (cut8_10_z_up r 6 3 h20)
    (cut7_6_8_10p r h16)
    (cut7_8_z_us r 8 6 h13)
    (cut7_3_8_us r 7 h9)
    (cut7_10_8_up r 3 h19)
    (cut3_6_7_10s r h6)
    (cut3_8_7_6s r h7)
    (cut3_7_z_8s r 7 h10)
    (cut3_10_7_us r 3 h11)
    (cut10_6_z_up r 3 10)
    (cut10_8_z_up r 3 6)
    (cut10_7_z_up r 3 8)
    (cut10_3_z_up r 3 7)

theorem seed29051 (r : Model) : Yes (asgn r) (seeds 29051) :=
  moveClause r 29051 (sparseMask 0x1690183060f06c1077e078e083a084b086908ef097109c709cc09d0335f3369336b340d36f737f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7335 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6875 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 8 7 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_10_us r 6 h8)
    (cut6_7_10_8p r h18)
    (cut6_5_10_7s r h5)
    (cut6_10_z_us r 10 5 h12)
    (cut8_6_z_10p r 6 h17)
    (cut8_7_z_us r 6 8 h14)
    (cut8_5_z_us r 6 7 h15)
    (cut8_10_z_up r 6 5 h20)
    (cut7_6_8_10p r h16)
    (cut7_8_z_us r 8 6 h13)
    (cut7_5_8_us r 7 h9)
    (cut7_10_8_up r 5 h19)
    (cut5_6_7_10s r h6)
    (cut5_8_7_6s r h7)
    (cut5_7_z_8s r 7 h10)
    (cut5_10_7_us r 5 h11)
    (cut10_6_z_up r 5 10)
    (cut10_8_z_up r 5 6)
    (cut10_7_z_up r 5 8)
    (cut10_5_z_up r 5 7)

theorem seed29052 (r : Model) : Yes (asgn r) (seeds 29052) :=
  moveClause r 29052 (sparseMask 0x6ff077e078e07bb083a084b0856086908ef08f60905095e0968096e09813403340d) (by decide +kernel) fun h =>
  let h0 := neg h (eq897 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq6962 r) rfl
  let h6 := neg h (eq6957 r) rfl
  let h7 := neg h (eq1145 r) rfl
  let h8 := neg h (eq1063 r) rfl
  let h9 := pos h (eq960 r) rfl
  let h10 := pos h (eq968 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1200 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 6 8 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_10_us r 6 h5)
    (cut6_7_10_8p r h11)
    (cut6_9_10_7p r h14)
    (cut6_10_z_9s r 10 h6)
    (cut8_6_z_10p r 6 h10)
    (cut8_7_z_us r 6 8 h8)
    (cut8_9_z_up r 6 7 h16)
    (cut8_10_z_9p r 6)
    (cut7_6_8_10p r h9)
    (cut7_8_z_us r 8 6 h7)
    (cut7_9_8_up r 7 h15)
    (cut7_10_8_9p r )
    (cut9_6_z_10p r 7)
    (cut9_8_z_up r 7 6 h13)
    (cut9_7_z_up r 7 8 h12)
    (cut9_10_z_up r 7 9)
    (cut10_6_z_up r 9 10)
    (cut10_8_z_up r 9 6)
    (cut10_7_z_up r 9 8)
    (cut10_9_z_up r 9 7)

theorem seed29053 (r : Model) : Yes (asgn r) (seeds 29053) :=
  moveClause r 29053 (sparseMask 0x6f90780079007bb083c084b086908ef090f097909c409cc09d033ff3411) (by decide +kernel) fun h =>
  let h0 := neg h (eq894 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq1145 r) rfl
  let h8 := neg h (eq1063 r) rfl
  let h9 := pos h (eq961 r) rfl
  let h10 := pos h (eq969 r) rfl
  let h11 := pos h (eq1055 r) rfl
  let h12 := pos h (eq1251 r) rfl
  let h13 := pos h (eq1255 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTest r.q 6 8 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_8_9_us r 6 h6)
    (cut6_7_9_8p r h11)
    (cut6_10_9_7p r h12)
    (cut6_9_z_10s r 9 h5)
    (cut8_6_z_9p r 6 h10)
    (cut8_7_z_us r 6 8 h8)
    (cut8_10_z_up r 6 7 h14)
    (cut8_9_z_10p r 6)
    (cut7_6_8_9p r h9)
    (cut7_8_z_us r 8 6 h7)
    (cut7_10_8_up r 7 h13)
    (cut7_9_8_10p r )
    (cut10_6_z_up r 7 9)
    (cut10_8_z_up r 7 6)
    (cut10_7_z_up r 7 8)
    (cut10_9_z_up r 7 10)
    (cut9_6_10_up r 9)
    (cut9_8_10_up r 6)
    (cut9_7_10_up r 8)
    (cut9_10_z_up r 10 7)

theorem seed29054 (r : Model) : Yes (asgn r) (seeds 29054) :=
  moveClause r 29054 (sparseMask 0x6ed0791079e07c70848086908ec08f609090960096e098109c409ca33df34073409) (by decide +kernel) fun h =>
  let h0 := neg h (eq888 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6960 r) rfl
  let h6 := neg h (eq6959 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq970 r) rfl
  let h9 := pos h (eq976 r) rfl
  let h10 := pos h (eq1061 r) rfl
  let h11 := pos h (eq1143 r) rfl
  let h12 := pos h (eq1148 r) rfl
  let h13 := pos h (eq1201 r) rfl
  let h14 := pos h (eq1208 r) rfl
  let h15 := pos h (eq1251 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 6 8 9 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_8_7_us r 6 h7)
    (cut6_9_7_8p r h13)
    (cut6_10_7_9p r h15)
    (cut6_7_z_10s r 7 h6)
    (cut8_6_z_us r 6 7 h8)
    (cut8_9_z_up r 6 8 h14)
    (cut8_10_z_9p r 6)
    (cut8_7_z_10p r 6 h10)
    (cut9_6_z_up r 8 7 h9)
    (cut9_8_z_up r 8 6 h12)
    (cut9_10_z_up r 8 9)
    (cut9_7_z_10p r 8)
    (cut10_6_z_up r 9 7)
    (cut10_8_z_up r 9 6)
    (cut10_9_z_up r 9 8)
    (cut10_7_z_up r 9 10)
    (cut7_6_10_us r 7 h5)
    (cut7_8_10_up r 6 h11)
    (cut7_9_10_8p r )
    (cut7_10_z_9p r 10 h16)

theorem seed29055 (r : Model) : Yes (asgn r) (seeds 29055) :=
  moveClause r 29055 (sparseMask 0x6f9077c0790079e07c708380848086908ec08f609050966096e097d09c209cc09d033e333ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq894 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6955 r) rfl
  let h6 := neg h (eq6941 r) rfl
  let h7 := pos h (eq959 r) rfl
  let h8 := pos h (eq969 r) rfl
  let h9 := pos h (eq976 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1061 r) rfl
  let h12 := pos h (eq1143 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1204 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1250 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 6 8 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_8_9_us r 6 h5)
    (cut6_10_9_8p r h16)
    (cut6_7_9_10p r h10)
    (cut6_9_z_7s r 9 h6)
    (cut8_6_z_9p r 6 h8)
    (cut8_10_z_up r 6 8 h18)
    (cut8_7_z_10p r 6 h11)
    (cut8_9_z_up r 6 7 h15)
    (cut10_6_z_up r 8 9)
    (cut10_8_z_up r 8 6)
    (cut10_7_z_up r 8 10)
    (cut10_9_z_up r 8 7)
    (cut7_6_10_9p r h7)
    (cut7_8_10_up r 6 h12)
    (cut7_10_z_8p r 10 h17)
    (cut7_9_10_up r 7 h14)
    (cut9_6_z_up r 7 9 h9)
    (cut9_8_z_up r 7 6 h13)
    (cut9_10_z_up r 7 8)
    (cut9_7_z_10p r 7)

theorem seed29056 (r : Model) : Yes (asgn r) (seeds 29056) :=
  moveClause r 29056 (sparseMask 0x6ed079107c1084a086908ee090f095e0966097d09c609d033df33f933fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq888 r) rfl
  let h1 := neg h (eq1078 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6953 r) rfl
  let h6 := neg h (eq6952 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq970 r) rfl
  let h9 := pos h (eq1062 r) rfl
  let h10 := pos h (eq1144 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1204 r) rfl
  let h13 := pos h (eq1252 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTest r.q 6 8 10 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_8_7_us r 6 h7)
    (cut6_10_7_8p r h13)
    (cut6_9_7_10p r h11)
    (cut6_7_z_9s r 7 h6)
    (cut8_6_z_us r 6 7 h8)
    (cut8_10_z_up r 6 8 h14)
    (cut8_9_z_10p r 6)
    (cut8_7_z_9p r 6 h9)
    (cut10_6_z_up r 8 7)
    (cut10_8_z_up r 8 6)
    (cut10_9_z_up r 8 10)
    (cut10_7_z_up r 8 9)
    (cut9_6_10_up r 7)
    (cut9_8_10_up r 6)
    (cut9_10_z_up r 10 8)
    (cut9_7_10_up r 9)
    (cut7_6_9_us r 7 h5)
    (cut7_8_9_up r 6 h10)
    (cut7_10_9_8p r )
    (cut7_9_z_10p r 9 h12)

theorem seed29057 (r : Model) : Yes (asgn r) (seeds 29057) :=
  moveClause r 29057 (sparseMask 0x1f015d01c004c504ea0781079e0807083d0856090109690ac10b0330a330a9313f317b3183324d325d325f33e334473449) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6992 r) rfl
  let h6 := neg h (eq6991 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6637 r) rfl
  let h12 := neg h (eq6633 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq6528 r) rfl
  let h15 := neg h (eq6525 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 9 0 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_7_us r 6 h7)
    (cut6_0_7_9s r h5)
    (cut6_3_7_us r 0 h8)
    (cut6_7_z_us r 7 3 h17)
    (cut9_6_z_up r 6 7 h23)
    (cut9_0_z_up r 6 9 h21)
    (cut9_3_z_up r 6 0 h22)
    (cut9_7_z_up r 6 3 h24)
    (cut0_6_9_7s r h6)
    (cut0_9_z_6s r 9 h13)
    (cut0_3_9_us r 0 h15)
    (cut0_7_9_us r 3 h12)
    (cut3_6_z_7s r 0 h9)
    (cut3_9_z_6s r 0 h10)
    (cut3_0_z_9s r 0 h14)
    (cut3_7_z_us r 0 3 h18)
    (cut7_6_z_us r 3 7 h19)
    (cut7_9_z_us r 3 6 h16)
    (cut7_0_z_9s r 3 h11)
    (cut7_3_z_us r 3 0 h20)

theorem seed29058 (r : Model) : Yes (asgn r) (seeds 29058) :=
  moveClause r 29058 (sparseMask 0x1f016101aa01c004d904ea0791079e08b308e308f60901096e0ac10b0b30a330a9313f31b7324d3273327533f1347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6528 r) rfl
  let h14 := neg h (eq6525 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 6 9 0 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_8_us r 6 h7)
    (cut6_0_8_9s r h5)
    (cut6_3_8_us r 0 h8)
    (cut6_8_z_us r 8 3 h15)
    (cut9_6_z_up r 6 8 h22)
    (cut9_0_z_up r 6 9 h20)
    (cut9_3_z_up r 6 0 h21)
    (cut9_8_z_up r 6 3 h23)
    (cut0_6_9_8s r h6)
    (cut0_9_z_6s r 9 h12)
    (cut0_3_9_us r 0 h14)
    (cut0_8_9_us r 3 h11)
    (cut3_6_z_8s r 0 h9)
    (cut3_9_z_6s r 0 h10)
    (cut3_0_z_9s r 0 h13)
    (cut3_8_z_us r 0 3 h16)
    (cut8_6_z_us r 3 8 h17)
    (cut8_9_z_up r 3 6 h24)
    (cut8_0_z_9p r 3 h19)
    (cut8_3_z_us r 3 0 h18)

theorem seed29059 (r : Model) : Yes (asgn r) (seeds 29059) :=
  moveClause r 29059 (sparseMask 0x1f016101aa01c005db05ec0791079e08c508e308f60901096e0b230b6b30c730c9313f31b732c132d732d933f1347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6603 r) rfl
  let h13 := neg h (eq6544 r) rfl
  let h14 := neg h (eq6543 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 6 9 0 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_8_us r 6 h7)
    (cut6_0_8_9s r h5)
    (cut6_4_8_us r 0 h8)
    (cut6_8_z_us r 8 4 h15)
    (cut9_6_z_up r 6 8 h22)
    (cut9_0_z_up r 6 9 h20)
    (cut9_4_z_up r 6 0 h21)
    (cut9_8_z_up r 6 4 h23)
    (cut0_6_9_8s r h6)
    (cut0_9_z_6s r 9 h12)
    (cut0_4_9_us r 0 h14)
    (cut0_8_9_us r 4 h11)
    (cut4_6_z_8s r 0 h9)
    (cut4_9_z_6s r 0 h10)
    (cut4_0_z_9s r 0 h13)
    (cut4_8_z_us r 0 4 h16)
    (cut8_6_z_us r 4 8 h17)
    (cut8_9_z_up r 4 6 h24)
    (cut8_0_z_9p r 4 h19)
    (cut8_4_z_us r 4 0 h18)

theorem seed29060 (r : Model) : Yes (asgn r) (seeds 29060) :=
  moveClause r 29060 (sparseMask 0x1f015d018e01aa01c00791079e07bb084b085608ef08f609010968096e0c4d313f31b733df33e333eb33ed344734493483) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6992 r) rfl
  let h7 := neg h (eq6991 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6663 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq1145 r) rfl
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
  fiveTestAlt r.q 6 9 0 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_9_7_us r 6 h10)
    (cut6_0_7_9s r h6)
    (cut6_8_7_us r 0 h11)
    (cut6_7_z_8s r 7 h9)
    (cut9_6_z_up r 6 7 h20)
    (cut9_0_z_up r 6 9 h19)
    (cut9_8_z_up r 6 0 h22)
    (cut9_7_z_up r 6 8 h21)
    (cut0_6_9_7s r h7)
    (cut0_9_z_6s r 9 h13)
    (cut0_8_9_us r 0 h12)
    (cut0_7_9_8s r h5)
    (cut8_6_z_us r 0 7 h16)
    (cut8_9_z_up r 0 6 h24)
    (cut8_0_z_9p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut7_6_8_us r 7 h8)
    (cut7_9_8_up r 6 h23)
    (cut7_0_8_9p r h17)
    (cut7_8_z_us r 8 0 h14)

theorem seed29061 (r : Model) : Yes (asgn r) (seeds 29061) :=
  moveClause r 29061 (sparseMask 0x55015d018f01c002d40781079e07cb083d0856090109690a4f0c0b309f30a531293131313f314131e731eb33e337373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6604 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6526 r) rfl
  let h15 := neg h (eq6523 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 9 1 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_7_us r 6 h7)
    (cut6_1_7_9s r h5)
    (cut6_0_7_us r 1 h12)
    (cut6_7_z_us r 7 0 h17)
    (cut9_6_z_up r 6 7 h23)
    (cut9_1_z_up r 6 9 h22)
    (cut9_0_z_up r 6 1 h21)
    (cut9_7_z_up r 6 0 h24)
    (cut1_6_9_7s r h6)
    (cut1_9_z_6s r 9 h10)
    (cut1_0_9_us r 1 h14)
    (cut1_7_9_us r 0 h9)
    (cut0_6_z_7s r 1 h13)
    (cut0_9_z_6s r 1 h11)
    (cut0_1_z_9s r 1 h15)
    (cut0_7_z_us r 1 0 h18)
    (cut7_6_z_us r 0 7 h19)
    (cut7_9_z_us r 0 6 h16)
    (cut7_1_z_9s r 0 h8)
    (cut7_0_z_us r 0 1 h20)

theorem seed29062 (r : Model) : Yes (asgn r) (seeds 29062) :=
  moveClause r 29062 (sparseMask 0x55015d02d403bd03e20781079e07f3083d08560901096909e30aa131413143316b316f31e731eb327f328133e337373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq6604 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 9 1 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_7_us r 6 h7)
    (cut6_1_7_9s r h5)
    (cut6_2_7_us r 1 h12)
    (cut6_7_z_us r 7 2 h17)
    (cut9_6_z_up r 6 7 h23)
    (cut9_1_z_up r 6 9 h21)
    (cut9_2_z_up r 6 1 h22)
    (cut9_7_z_up r 6 2 h24)
    (cut1_6_9_7s r h6)
    (cut1_9_z_6s r 9 h15)
    (cut1_2_9_us r 1 h9)
    (cut1_7_9_us r 2 h11)
    (cut2_6_z_7s r 1 h13)
    (cut2_9_z_6s r 1 h14)
    (cut2_1_z_9s r 1 h8)
    (cut2_7_z_us r 1 2 h18)
    (cut7_6_z_us r 2 7 h19)
    (cut7_9_z_us r 2 6 h16)
    (cut7_1_z_9s r 2 h10)
    (cut7_2_z_us r 2 1 h20)

theorem seed29063 (r : Model) : Yes (asgn r) (seeds 29063) :=
  moveClause r 29063 (sparseMask 0x55016902d403e20901099d09c709e30ab33141314331f732153219327f3281341138af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1371 r) rfl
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
  fiveTestAlt r.q 6 9 1 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_10_us r 6 h7)
    (cut6_1_10_9s r h5)
    (cut6_2_10_us r 1 h10)
    (cut6_10_z_us r 10 2 h15)
    (cut9_6_z_10p r 6)
    (cut9_1_z_up r 6 9 h17)
    (cut9_2_z_up r 6 1 h18)
    (cut9_10_z_up r 6 2)
    (cut1_6_9_10s r h6)
    (cut1_9_z_6s r 9 h14)
    (cut1_2_9_us r 1 h9)
    (cut1_10_9_us r 2 h12)
    (cut2_6_z_10s r 1 h11)
    (cut2_9_z_6s r 1 h13)
    (cut2_1_z_9s r 1 h8)
    (cut2_10_z_us r 1 2 h16)
    (cut10_6_z_up r 2 10)
    (cut10_9_z_up r 2 6)
    (cut10_1_z_up r 2 9)
    (cut10_2_z_up r 2 1)

theorem seed29064 (r : Model) : Yes (asgn r) (seeds 29064) :=
  moveClause r 29064 (sparseMask 0x55015d02d404c504ea0781079e0807083d08560901096909f90b03314131c731cb31e731eb324d325d325f33e337373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6738 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6673 r) rfl
  let h14 := neg h (eq6671 r) rfl
  let h15 := neg h (eq6604 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 9 1 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_7_us r 6 h7)
    (cut6_1_7_9s r h5)
    (cut6_3_7_us r 1 h8)
    (cut6_7_z_us r 7 3 h17)
    (cut9_6_z_up r 6 7 h23)
    (cut9_1_z_up r 6 9 h21)
    (cut9_3_z_up r 6 1 h22)
    (cut9_7_z_up r 6 3 h24)
    (cut1_6_9_7s r h6)
    (cut1_9_z_6s r 9 h15)
    (cut1_3_9_us r 1 h14)
    (cut1_7_9_us r 3 h12)
    (cut3_6_z_7s r 1 h9)
    (cut3_9_z_6s r 1 h10)
    (cut3_1_z_9s r 1 h13)
    (cut3_7_z_us r 1 3 h18)
    (cut7_6_z_us r 3 7 h19)
    (cut7_9_z_us r 3 6 h16)
    (cut7_1_z_9s r 3 h11)
    (cut7_3_z_us r 3 1 h20)

theorem seed29065 (r : Model) : Yes (asgn r) (seeds 29065) :=
  moveClause r 29065 (sparseMask 0x55016902d406d00901097109bf09c70a1d314131d731db3349338b338d3411352d38af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq7106 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 6 9 1 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_10_us r 6 h8)
    (cut6_1_10_9s r h5)
    (cut6_5_10_us r 1 h9)
    (cut6_10_z_us r 10 5 h15)
    (cut9_6_z_10p r 6)
    (cut9_1_z_up r 6 9 h17)
    (cut9_5_z_up r 6 1 h18)
    (cut9_10_z_up r 6 5)
    (cut1_6_9_10s r h6)
    (cut1_9_z_6s r 9 h14)
    (cut1_5_9_us r 1 h13)
    (cut1_10_9_5s r h7)
    (cut5_6_z_10s r 1 h10)
    (cut5_9_z_6s r 1 h11)
    (cut5_1_z_9s r 1 h12)
    (cut5_10_z_us r 1 5 h16)
    (cut10_6_z_up r 5 10)
    (cut10_9_z_up r 5 6)
    (cut10_1_z_up r 5 9)
    (cut10_5_z_up r 5 1)

theorem seed29066 (r : Model) : Yes (asgn r) (seeds 29066) :=
  moveClause r 29066 (sparseMask 0x55016902d4085609010969097909cd0a37314131e731eb33e7340734093411373d38af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq7370 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6943 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 9 1 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_10_us r 6 h8)
    (cut6_1_10_9s r h5)
    (cut6_7_10_us r 1 h10)
    (cut6_10_z_7s r 10 h11)
    (cut9_6_z_10p r 6)
    (cut9_1_z_up r 6 9 h17)
    (cut9_7_z_up r 6 1 h18)
    (cut9_10_z_up r 6 7)
    (cut1_6_9_10s r h6)
    (cut1_9_z_6s r 9 h14)
    (cut1_7_9_us r 1 h13)
    (cut1_10_9_7s r h7)
    (cut7_6_z_10s r 1 h9)
    (cut7_9_z_us r 1 6 h16)
    (cut7_1_z_9s r 1 h12)
    (cut7_10_z_us r 1 7 h15)
    (cut10_6_z_up r 7 10)
    (cut10_9_z_up r 7 6)
    (cut10_1_z_up r 7 9)
    (cut10_7_z_up r 7 1)

theorem seed29067 (r : Model) : Yes (asgn r) (seeds 29067) :=
  moveClause r 29067 (sparseMask 0x55015d02ae02c202d40791079e07bb084b085608ef08f609010968096e0a41314131ef33df33e333eb33ed373737393813) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7368 r) rfl
  let h7 := neg h (eq7367 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6691 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 6 9 1 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_9_7_us r 6 h10)
    (cut6_1_7_9s r h6)
    (cut6_8_7_us r 1 h11)
    (cut6_7_z_8s r 7 h9)
    (cut9_6_z_up r 6 7 h20)
    (cut9_1_z_up r 6 9 h19)
    (cut9_8_z_up r 6 1 h22)
    (cut9_7_z_up r 6 8 h21)
    (cut1_6_9_7s r h7)
    (cut1_9_z_6s r 9 h13)
    (cut1_8_9_us r 1 h12)
    (cut1_7_9_8s r h5)
    (cut8_6_z_us r 1 7 h16)
    (cut8_9_z_up r 1 6 h24)
    (cut8_1_z_9p r 1 h18)
    (cut8_7_z_us r 1 8 h15)
    (cut7_6_8_us r 7 h8)
    (cut7_9_8_up r 6 h23)
    (cut7_1_8_9p r h17)
    (cut7_8_z_us r 8 1 h14)

theorem seed29068 (r : Model) : Yes (asgn r) (seeds 29068) :=
  moveClause r 29068 (sparseMask 0x55016902c202d4078e08f60901096e097d09d00a41314131ef33f5340d3411381538af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq7478 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6950 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq6604 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq968 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 9 1 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_10_us r 6 h8)
    (cut6_1_10_9s r h5)
    (cut6_8_10_us r 1 h9)
    (cut6_10_z_8s r 10 h10)
    (cut9_6_z_10p r 6)
    (cut9_1_z_up r 6 9 h14)
    (cut9_8_z_up r 6 1 h16)
    (cut9_10_z_up r 6 8)
    (cut1_6_9_10s r h6)
    (cut1_9_z_6s r 9 h12)
    (cut1_8_9_us r 1 h11)
    (cut1_10_9_8s r h7)
    (cut8_6_z_10p r 1 h15)
    (cut8_9_z_up r 1 6 h17)
    (cut8_1_z_9p r 1 h13)
    (cut8_10_z_up r 1 8 h18)
    (cut10_6_z_up r 8 10)
    (cut10_9_z_up r 8 6)
    (cut10_1_z_up r 8 9)
    (cut10_8_z_up r 8 1)

theorem seed29069 (r : Model) : Yes (asgn r) (seeds 29069) :=
  moveClause r 29069 (sparseMask 0x55015d02aa02d4079e07c70901096609cd0a4d314131f733e333e7340734093737373938b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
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
  fiveTestAlt r.q 6 9 1 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_9_7_us r 6 h11)
    (cut6_1_7_9s r h6)
    (cut6_10_7_us r 1 h10)
    (cut6_7_z_10s r 7 h9)
    (cut9_6_z_up r 6 7 h17)
    (cut9_1_z_up r 6 9 h16)
    (cut9_10_z_up r 6 1)
    (cut9_7_z_10p r 6)
    (cut1_6_9_7s r h7)
    (cut1_9_z_6s r 9 h13)
    (cut1_10_9_us r 1 h12)
    (cut1_7_9_10s r h5)
    (cut10_6_z_up r 1 7)
    (cut10_9_z_up r 1 6)
    (cut10_1_z_up r 1 9)
    (cut10_7_z_up r 1 10)
    (cut7_6_10_us r 7 h8)
    (cut7_9_10_up r 6 h18)
    (cut7_1_10_9p r h15)
    (cut7_10_z_us r 10 1 h14)

theorem seed29070 (r : Model) : Yes (asgn r) (seeds 29070) :=
  moveClause r 29070 (sparseMask 0x55016102d4078e079e0879090109d00a4d314131f733f133f5340d380f381138b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7476 r) rfl
  let h7 := neg h (eq7475 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6604 r) rfl
  let h13 := pos h (eq363 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 9 1 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_9_8_us r 6 h10)
    (cut6_1_8_9s r h6)
    (cut6_10_8_us r 1 h9)
    (cut6_8_z_10s r 8 h8)
    (cut9_6_z_up r 6 8 h15)
    (cut9_1_z_up r 6 9 h13)
    (cut9_10_z_up r 6 1)
    (cut9_8_z_10p r 6)
    (cut1_6_9_8s r h7)
    (cut1_9_z_6s r 9 h12)
    (cut1_10_9_us r 1 h11)
    (cut1_8_9_10s r h5)
    (cut10_6_z_up r 1 8)
    (cut10_9_z_up r 1 6)
    (cut10_1_z_up r 1 9)
    (cut10_8_z_up r 1 10)
    (cut8_6_10_up r 8 h14)
    (cut8_9_10_up r 6)
    (cut8_1_10_9p r )
    (cut8_10_z_up r 10 1 h16)

theorem seed29071 (r : Model) : Yes (asgn r) (seeds 29071) :=
  moveClause r 29071 (sparseMask 0x9b015d018f01c003e20781079e07cb083d08560901096909d10c0b30a130a731293131313f314331e931ed33e337773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6605 r) rfl
  let h11 := neg h (eq6603 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6527 r) rfl
  let h15 := neg h (eq6524 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 9 2 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_7_us r 6 h7)
    (cut6_2_7_9s r h5)
    (cut6_0_7_us r 2 h12)
    (cut6_7_z_us r 7 0 h17)
    (cut9_6_z_up r 6 7 h23)
    (cut9_2_z_up r 6 9 h22)
    (cut9_0_z_up r 6 2 h21)
    (cut9_7_z_up r 6 0 h24)
    (cut2_6_9_7s r h6)
    (cut2_9_z_6s r 9 h10)
    (cut2_0_9_us r 2 h14)
    (cut2_7_9_us r 0 h9)
    (cut0_6_z_7s r 2 h13)
    (cut0_9_z_6s r 2 h11)
    (cut0_2_z_9s r 2 h15)
    (cut0_7_z_us r 2 0 h18)
    (cut7_6_z_us r 0 7 h19)
    (cut7_9_z_us r 0 6 h16)
    (cut7_2_z_9s r 0 h8)
    (cut7_0_z_us r 0 2 h20)

theorem seed29072 (r : Model) : Yes (asgn r) (seeds 29072) :=
  moveClause r 29072 (sparseMask 0x9b016101ab01c003d003e20791079e087d08e308f60901096e09d10c4d30a130a73133313b313f314331f133f1383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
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
  fiveTestAlt r.q 6 9 2 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_8_us r 6 h7)
    (cut6_2_8_9s r h5)
    (cut6_0_8_us r 2 h11)
    (cut6_8_z_us r 8 0 h15)
    (cut9_6_z_up r 6 8 h22)
    (cut9_2_z_up r 6 9 h21)
    (cut9_0_z_up r 6 2 h19)
    (cut9_8_z_up r 6 0 h23)
    (cut2_6_9_8s r h6)
    (cut2_9_z_6s r 9 h9)
    (cut2_0_9_us r 2 h13)
    (cut2_8_9_us r 0 h8)
    (cut0_6_z_8s r 2 h12)
    (cut0_9_z_6s r 2 h10)
    (cut0_2_z_9s r 2 h14)
    (cut0_8_z_us r 2 0 h16)
    (cut8_6_z_us r 0 8 h17)
    (cut8_9_z_up r 0 6 h24)
    (cut8_2_z_9p r 0 h20)
    (cut8_0_z_us r 0 2 h18)

theorem seed29073 (r : Model) : Yes (asgn r) (seeds 29073) :=
  moveClause r 29073 (sparseMask 0x9b015d03e206af06d00781079e07b1082d083d0856090109690a8b314331d931dd31ed33493351335333e3357d37773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq7146 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6682 r) rfl
  let h14 := neg h (eq6680 r) rfl
  let h15 := neg h (eq6605 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 9 2 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_7_us r 6 h8)
    (cut6_2_7_9s r h5)
    (cut6_5_7_us r 2 h9)
    (cut6_7_z_us r 7 5 h17)
    (cut9_6_z_up r 6 7 h23)
    (cut9_2_z_up r 6 9 h21)
    (cut9_5_z_up r 6 2 h22)
    (cut9_7_z_up r 6 5 h24)
    (cut2_6_9_7s r h6)
    (cut2_9_z_6s r 9 h15)
    (cut2_5_9_us r 2 h14)
    (cut2_7_9_5s r h7)
    (cut5_6_z_7s r 2 h10)
    (cut5_9_z_6s r 2 h11)
    (cut5_2_z_9s r 2 h13)
    (cut5_7_z_us r 2 5 h18)
    (cut7_6_z_us r 5 7 h19)
    (cut7_9_z_us r 5 6 h16)
    (cut7_2_z_9s r 5 h12)
    (cut7_5_z_us r 5 2 h20)

theorem seed29074 (r : Model) : Yes (asgn r) (seeds 29074) :=
  moveClause r 29074 (sparseMask 0x9b016903e206d00901097109bf09c70a8b314331d931dd3349338b338d3411358138c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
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
  fiveTestAlt r.q 6 9 2 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_10_us r 6 h8)
    (cut6_2_10_9s r h5)
    (cut6_5_10_us r 2 h9)
    (cut6_10_z_us r 10 5 h15)
    (cut9_6_z_10p r 6)
    (cut9_2_z_up r 6 9 h17)
    (cut9_5_z_up r 6 2 h18)
    (cut9_10_z_up r 6 5)
    (cut2_6_9_10s r h6)
    (cut2_9_z_6s r 9 h14)
    (cut2_5_9_us r 2 h13)
    (cut2_10_9_5s r h7)
    (cut5_6_z_10s r 2 h10)
    (cut5_9_z_6s r 2 h11)
    (cut5_2_z_9s r 2 h12)
    (cut5_10_z_us r 2 5 h16)
    (cut10_6_z_up r 5 10)
    (cut10_9_z_up r 5 6)
    (cut10_2_z_up r 5 9)
    (cut10_5_z_up r 5 2)

theorem seed29075 (r : Model) : Yes (asgn r) (seeds 29075) :=
  moveClause r 29075 (sparseMask 0x9b016903e2085609010969097909cd0aa1314331e931ed33e7340734093411377d38c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1214 r) rfl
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
  fiveTestAlt r.q 6 9 2 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_10_us r 6 h8)
    (cut6_2_10_9s r h5)
    (cut6_7_10_us r 2 h10)
    (cut6_10_z_7s r 10 h11)
    (cut9_6_z_10p r 6)
    (cut9_2_z_up r 6 9 h17)
    (cut9_7_z_up r 6 2 h18)
    (cut9_10_z_up r 6 7)
    (cut2_6_9_10s r h6)
    (cut2_9_z_6s r 9 h14)
    (cut2_7_9_us r 2 h13)
    (cut2_10_9_7s r h7)
    (cut7_6_z_10s r 2 h9)
    (cut7_9_z_us r 2 6 h16)
    (cut7_2_z_9s r 2 h12)
    (cut7_10_z_us r 2 7 h15)
    (cut10_6_z_up r 7 10)
    (cut10_9_z_up r 7 6)
    (cut10_2_z_up r 7 9)
    (cut10_7_z_up r 7 2)

theorem seed29076 (r : Model) : Yes (asgn r) (seeds 29076) :=
  moveClause r 29076 (sparseMask 0x6ff077c078e07c10838084a0856086d08e008ee08f609010969096e097d09d033f53411) (by decide +kernel) fun h =>
  let h0 := neg h (eq897 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq1206 r) rfl
  let h8 := pos h (eq959 r) rfl
  let h9 := pos h (eq968 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1137 r) rfl
  let h14 := pos h (eq1144 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fiveTest r.q 6 9 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_10_us r 6 h5)
    (cut6_7_10_9p r h10)
    (cut6_8_10_7p r h13)
    (cut6_10_z_8s r 10 h6)
    (cut9_6_z_10p r 6)
    (cut9_7_z_up r 6 9 h12)
    (cut9_8_z_up r 6 7 h15)
    (cut9_10_z_up r 6 8)
    (cut7_6_9_10p r h8)
    (cut7_9_z_us r 9 6 h7)
    (cut7_8_9_up r 7 h14)
    (cut7_10_9_8p r )
    (cut8_6_z_10p r 7 h9)
    (cut8_9_z_up r 7 6 h16)
    (cut8_7_z_9p r 7 h11)
    (cut8_10_z_up r 7 8 h17)
    (cut10_6_z_up r 8 10)
    (cut10_9_z_up r 8 6)
    (cut10_7_z_up r 8 9)
    (cut10_8_z_up r 8 7)

theorem seed29077 (r : Model) : Yes (asgn r) (seeds 29077) :=
  moveClause r 29077 (sparseMask 0x6f30780078e079e07c1083c0856087909010969097909c609ca09d033f1340d) (by decide +kernel) fun h =>
  let h0 := neg h (eq891 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq6962 r) rfl
  let h6 := neg h (eq6948 r) rfl
  let h7 := neg h (eq1206 r) rfl
  let h8 := pos h (eq961 r) rfl
  let h9 := pos h (eq968 r) rfl
  let h10 := pos h (eq976 r) rfl
  let h11 := pos h (eq1055 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1252 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 6 9 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_9_8_us r 6 h6)
    (cut6_7_8_9p r h11)
    (cut6_10_8_7p r h13)
    (cut6_8_z_10s r 8 h5)
    (cut9_6_z_up r 6 8 h10)
    (cut9_7_z_up r 6 9 h12)
    (cut9_10_z_up r 6 7)
    (cut9_8_z_10p r 6)
    (cut7_6_9_8p r h8)
    (cut7_9_z_us r 9 6 h7)
    (cut7_10_9_up r 7 h14)
    (cut7_8_9_10p r )
    (cut10_6_z_up r 7 8)
    (cut10_9_z_up r 7 6)
    (cut10_7_z_up r 7 9)
    (cut10_8_z_up r 7 10)
    (cut8_6_10_up r 8 h9)
    (cut8_9_10_up r 6)
    (cut8_7_10_9p r )
    (cut8_10_z_up r 10 7 h15)

theorem seed29078 (r : Model) : Yes (asgn r) (seeds 29078) :=
  moveClause r 29078 (sparseMask 0x51015d01a301aa01c007810790079e083d084a085608e208ee08f609010969096e0c0b3171317931b733e333fd34433445) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq42 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq6990 r) rfl
  let h6 := neg h (eq6989 r) rfl
  let h7 := neg h (eq6954 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6663 r) rfl
  let h10 := neg h (eq6632 r) rfl
  let h11 := neg h (eq6628 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq214 r) rfl
  let h16 := pos h (eq225 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1138 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 6 9 8 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_7_us r 6 h8)
    (cut6_8_7_9p r h21)
    (cut6_0_7_8s r h5)
    (cut6_7_z_us r 7 0 h13)
    (cut9_6_z_up r 6 7 h18)
    (cut9_8_z_up r 6 9 h23)
    (cut9_0_z_up r 6 8 h16)
    (cut9_7_z_up r 6 0 h20)
    (cut8_6_9_up r 7 h17)
    (cut8_9_z_up r 9 6 h24)
    (cut8_0_9_up r 8 h15)
    (cut8_7_9_up r 0 h19)
    (cut0_6_8_7s r h6)
    (cut0_9_8_6s r h7)
    (cut0_8_z_9s r 8 h9)
    (cut0_7_8_us r 0 h11)
    (cut7_6_z_us r 0 7 h14)
    (cut7_9_z_us r 0 6 h12)
    (cut7_8_z_9p r 0 h22)
    (cut7_0_z_8s r 0 h10)

theorem seed29079 (r : Model) : Yes (asgn r) (seeds 29079) :=
  moveClause r 29079 (sparseMask 0x6ff077e07bb083a084a0856087308de08ee08f609010968096e097909cc33e73411) (by decide +kernel) fun h =>
  let h0 := neg h (eq897 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq6964 r) rfl
  let h6 := neg h (eq6943 r) rfl
  let h7 := pos h (eq960 r) rfl
  let h8 := pos h (eq1054 r) rfl
  let h9 := pos h (eq1062 r) rfl
  let h10 := pos h (eq1068 r) rfl
  let h11 := pos h (eq1136 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTest r.q 6 9 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_10_us r 6 h5)
    (cut6_8_10_9p r h11)
    (cut6_7_10_8p r h8)
    (cut6_10_z_7s r 10 h6)
    (cut9_6_z_10p r 6)
    (cut9_8_z_up r 6 9 h13)
    (cut9_7_z_up r 6 8 h10)
    (cut9_10_z_up r 6 7)
    (cut8_6_9_10p r )
    (cut8_9_z_up r 9 6 h15)
    (cut8_7_9_up r 8 h9)
    (cut8_10_9_up r 7)
    (cut7_6_8_10p r h7)
    (cut7_9_8_up r 6 h14)
    (cut7_8_z_9p r 8 h12)
    (cut7_10_8_up r 7 h16)
    (cut10_6_z_up r 7 10)
    (cut10_9_z_up r 7 6)
    (cut10_8_z_up r 7 9)
    (cut10_7_z_up r 7 8)

theorem seed29080 (r : Model) : Yes (asgn r) (seeds 29080) :=
  moveClause r 29080 (sparseMask 0x6ed0790079e07c7087308e208f609010966096e097d09c609cc33e334073409) (by decide +kernel) fun h =>
  let h0 := neg h (eq888 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq6960 r) rfl
  let h6 := neg h (eq6959 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := pos h (eq969 r) rfl
  let h9 := pos h (eq976 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq1148 r) rfl
  let h12 := pos h (eq1204 r) rfl
  let h13 := pos h (eq1208 r) rfl
  let h14 := pos h (eq1252 r) rfl
  let h15 := pos h (eq1255 r) rfl
  fiveTest r.q 6 9 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_9_7_us r 6 h7)
    (cut6_8_7_9p r h10)
    (cut6_10_7_8p r h14)
    (cut6_7_z_10s r 7 h6)
    (cut9_6_z_up r 6 7 h9)
    (cut9_8_z_up r 6 9 h11)
    (cut9_10_z_up r 6 8)
    (cut9_7_z_10p r 6)
    (cut8_6_9_up r 7 h8)
    (cut8_9_z_up r 9 6 h13)
    (cut8_10_9_up r 8)
    (cut8_7_9_10p r )
    (cut10_6_z_up r 8 7)
    (cut10_9_z_up r 8 6)
    (cut10_8_z_up r 8 9)
    (cut10_7_z_up r 8 10)
    (cut7_6_10_us r 7 h5)
    (cut7_9_10_up r 6 h12)
    (cut7_8_10_9p r )
    (cut7_10_z_8p r 10 h15)

theorem seed29081 (r : Model) : Yes (asgn r) (seeds 29081) :=
  moveClause r 29081 (sparseMask 0x6f3077e0791079e07c7083a0848086d08ec08f609010966096e098109c209ca33df33f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq891 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq6948 r) rfl
  let h6 := neg h (eq6939 r) rfl
  let h7 := neg h (eq970 r) rfl
  let h8 := pos h (eq960 r) rfl
  let h9 := pos h (eq976 r) rfl
  let h10 := pos h (eq1054 r) rfl
  let h11 := pos h (eq1061 r) rfl
  let h12 := pos h (eq1143 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1204 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1250 r) rfl
  let h17 := pos h (eq1254 r) rfl
  fiveTest r.q 6 9 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_9_8_us r 6 h5)
    (cut6_10_8_9p r h16)
    (cut6_7_8_10p r h10)
    (cut6_8_z_7s r 8 h6)
    (cut9_6_z_up r 6 8 h9)
    (cut9_10_z_up r 6 9)
    (cut9_7_z_10p r 6)
    (cut9_8_z_up r 6 7 h13)
    (cut10_6_z_up r 9 8)
    (cut10_9_z_up r 9 6)
    (cut10_7_z_up r 9 10)
    (cut10_8_z_up r 9 7)
    (cut7_6_10_8p r h8)
    (cut7_9_10_up r 6 h14)
    (cut7_10_z_9p r 10 h17)
    (cut7_8_10_up r 7 h12)
    (cut8_6_z_us r 7 8 h7)
    (cut8_9_z_up r 7 6 h15)
    (cut8_10_z_9p r 7)
    (cut8_7_z_10p r 7 h11)

theorem seed29082 (r : Model) : Yes (asgn r) (seeds 29082) :=
  moveClause r 29082 (sparseMask 0x6ed078e079e07bb08480856087908e008ec09010968098109c433e333eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq888 r) rfl
  let h1 := neg h (eq1154 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := pos h (eq968 r) rfl
  let h9 := pos h (eq976 r) rfl
  let h10 := pos h (eq1061 r) rfl
  let h11 := pos h (eq1068 r) rfl
  let h12 := pos h (eq1137 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1251 r) rfl
  fiveTest r.q 6 9 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_9_7_us r 6 h7)
    (cut6_10_7_9p r h15)
    (cut6_8_7_10p r h12)
    (cut6_7_z_8s r 7 h6)
    (cut9_6_z_up r 6 7 h9)
    (cut9_10_z_up r 6 9)
    (cut9_8_z_10p r 6)
    (cut9_7_z_up r 6 8 h11)
    (cut10_6_z_up r 9 7)
    (cut10_9_z_up r 9 6)
    (cut10_8_z_up r 9 10)
    (cut10_7_z_up r 9 8)
    (cut8_6_10_up r 7 h8)
    (cut8_9_10_up r 6)
    (cut8_10_z_9p r 10)
    (cut8_7_10_up r 8 h10)
    (cut7_6_8_us r 7 h5)
    (cut7_9_8_up r 6 h14)
    (cut7_10_8_9p r )
    (cut7_8_z_10p r 8 h13)

theorem seed29083 (r : Model) : Yes (asgn r) (seeds 29083) :=
  moveClause r 29083 (sparseMask 0x25015d02af078107df083d097509cd09e10a3730ab30b13149314b3169316d3185318d33e7344b344d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq6994 r) rfl
  let h6 := neg h (eq6993 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6626 r) rfl
  let h11 := neg h (eq6624 r) rfl
  let h12 := neg h (eq6609 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq6532 r) rfl
  let h15 := neg h (eq6529 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 6 10 0 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_7_us r 6 h7)
    (cut6_0_7_10s r h5)
    (cut6_1_7_us r 0 h10)
    (cut6_7_z_us r 7 1 h17)
    (cut10_6_z_up r 6 7)
    (cut10_0_z_up r 6 10)
    (cut10_1_z_up r 6 0)
    (cut10_7_z_up r 6 1)
    (cut0_6_10_7s r h6)
    (cut0_10_z_6s r 10 h13)
    (cut0_1_10_us r 0 h15)
    (cut0_7_10_us r 1 h9)
    (cut1_6_z_7s r 0 h11)
    (cut1_10_z_6s r 0 h12)
    (cut1_0_z_10s r 0 h14)
    (cut1_7_z_us r 0 1 h18)
    (cut7_6_z_us r 1 7 h19)
    (cut7_10_z_us r 1 6 h16)
    (cut7_0_z_10s r 1 h8)
    (cut7_1_z_us r 1 0 h20)

theorem seed29084 (r : Model) : Yes (asgn r) (seeds 29084) :=
  moveClause r 29084 (sparseMask 0x25016101a602c30791088f08e3097509d009e10a4130ab30b13149314b31a731ab31bf33f5347f3481) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7020 r) rfl
  let h6 := neg h (eq7019 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6657 r) rfl
  let h10 := neg h (eq6655 r) rfl
  let h11 := neg h (eq6609 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6532 r) rfl
  let h14 := neg h (eq6529 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 10 0 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_8_us r 6 h7)
    (cut6_0_8_10s r h5)
    (cut6_1_8_us r 0 h9)
    (cut6_8_z_us r 8 1 h15)
    (cut10_6_z_up r 6 8)
    (cut10_0_z_up r 6 10)
    (cut10_1_z_up r 6 0)
    (cut10_8_z_up r 6 1)
    (cut0_6_10_8s r h6)
    (cut0_10_z_6s r 10 h12)
    (cut0_1_10_us r 0 h14)
    (cut0_8_10_us r 1 h8)
    (cut1_6_z_8s r 0 h10)
    (cut1_10_z_6s r 0 h11)
    (cut1_0_z_10s r 0 h13)
    (cut1_8_z_us r 0 1 h16)
    (cut8_6_z_us r 1 8 h17)
    (cut8_10_z_up r 1 6 h20)
    (cut8_0_z_10p r 1 h19)
    (cut8_1_z_us r 1 0 h18)

theorem seed29085 (r : Model) : Yes (asgn r) (seeds 29085) :=
  moveClause r 29085 (sparseMask 0x25015d03bd078107f3083d097509cd0a5d0aa130ad30b33149314d316b316f3185318d33e7344b344d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq6994 r) rfl
  let h6 := neg h (eq6993 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6610 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq6533 r) rfl
  let h15 := neg h (eq6530 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 6 10 0 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_7_us r 6 h7)
    (cut6_0_7_10s r h5)
    (cut6_2_7_us r 0 h10)
    (cut6_7_z_us r 7 2 h17)
    (cut10_6_z_up r 6 7)
    (cut10_0_z_up r 6 10)
    (cut10_2_z_up r 6 0)
    (cut10_7_z_up r 6 2)
    (cut0_6_10_7s r h6)
    (cut0_10_z_6s r 10 h13)
    (cut0_2_10_us r 0 h15)
    (cut0_7_10_us r 2 h9)
    (cut2_6_z_7s r 0 h11)
    (cut2_10_z_6s r 0 h12)
    (cut2_0_z_10s r 0 h14)
    (cut2_7_z_us r 0 2 h18)
    (cut7_6_z_us r 2 7 h19)
    (cut7_10_z_us r 2 6 h16)
    (cut7_0_z_10s r 2 h8)
    (cut7_2_z_us r 2 0 h20)

theorem seed29086 (r : Model) : Yes (asgn r) (seeds 29086) :=
  moveClause r 29086 (sparseMask 0x25016503e2079e092f096109750a5d0aaf30ad30b33149314d31e131e531f33403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6686 r) rfl
  let h10 := neg h (eq6684 r) rfl
  let h11 := neg h (eq6610 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6533 r) rfl
  let h14 := neg h (eq6530 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 6 10 0 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_9_us r 6 h7)
    (cut6_0_9_10s r h5)
    (cut6_2_9_us r 0 h9)
    (cut6_9_z_us r 9 2 h15)
    (cut10_6_z_up r 6 9)
    (cut10_0_z_up r 6 10)
    (cut10_2_z_up r 6 0)
    (cut10_9_z_up r 6 2)
    (cut0_6_10_9s r h6)
    (cut0_10_z_6s r 10 h12)
    (cut0_2_10_us r 0 h14)
    (cut0_9_10_us r 2 h8)
    (cut2_6_z_9s r 0 h10)
    (cut2_10_z_6s r 0 h11)
    (cut2_0_z_10s r 0 h13)
    (cut2_9_z_us r 0 2 h16)
    (cut9_6_z_up r 2 9 h18)
    (cut9_10_z_up r 2 6)
    (cut9_0_z_10p r 2)
    (cut9_2_z_up r 2 0 h17)

theorem seed29087 (r : Model) : Yes (asgn r) (seeds 29087) :=
  moveClause r 29087 (sparseMask 0x25015d04c507810807083d097509cd0ac10b0330af30b531493185318d324f325d325f33e7344b344d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6994 r) rfl
  let h6 := neg h (eq6993 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq6534 r) rfl
  let h15 := neg h (eq6531 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 6 10 0 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_7_us r 6 h7)
    (cut6_0_7_10s r h5)
    (cut6_3_7_us r 0 h8)
    (cut6_7_z_us r 7 3 h17)
    (cut10_6_z_up r 6 7)
    (cut10_0_z_up r 6 10)
    (cut10_3_z_up r 6 0)
    (cut10_7_z_up r 6 3)
    (cut0_6_10_7s r h6)
    (cut0_10_z_6s r 10 h13)
    (cut0_3_10_us r 0 h15)
    (cut0_7_10_us r 3 h12)
    (cut3_6_z_7s r 0 h9)
    (cut3_10_z_6s r 0 h10)
    (cut3_0_z_10s r 0 h14)
    (cut3_7_z_us r 0 3 h18)
    (cut7_6_z_us r 3 7 h19)
    (cut7_10_z_us r 3 6 h16)
    (cut7_0_z_10s r 3 h11)
    (cut7_3_z_us r 3 0 h20)

theorem seed29088 (r : Model) : Yes (asgn r) (seeds 29088) :=
  moveClause r 29088 (sparseMask 0x25016101a604d9079108b308e3097509d00ac10b0b30af30b5314931bf324f3273327533f5347f3481) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7020 r) rfl
  let h6 := neg h (eq7019 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6534 r) rfl
  let h14 := neg h (eq6531 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 10 0 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_8_us r 6 h7)
    (cut6_0_8_10s r h5)
    (cut6_3_8_us r 0 h8)
    (cut6_8_z_us r 8 3 h15)
    (cut10_6_z_up r 6 8)
    (cut10_0_z_up r 6 10)
    (cut10_3_z_up r 6 0)
    (cut10_8_z_up r 6 3)
    (cut0_6_10_8s r h6)
    (cut0_10_z_6s r 10 h12)
    (cut0_3_10_us r 0 h14)
    (cut0_8_10_us r 3 h11)
    (cut3_6_z_8s r 0 h9)
    (cut3_10_z_6s r 0 h10)
    (cut3_0_z_10s r 0 h13)
    (cut3_8_z_us r 0 3 h16)
    (cut8_6_z_us r 3 8 h17)
    (cut8_10_z_up r 3 6 h20)
    (cut8_0_z_10p r 3 h19)
    (cut8_3_z_us r 3 0 h18)

theorem seed29089 (r : Model) : Yes (asgn r) (seeds 29089) :=
  moveClause r 29089 (sparseMask 0x25016504ea079e093d096109750ac10b1130af30b5314931f3324f328b328d3403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6534 r) rfl
  let h14 := neg h (eq6531 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 6 10 0 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_9_us r 6 h7)
    (cut6_0_9_10s r h5)
    (cut6_3_9_us r 0 h8)
    (cut6_9_z_us r 9 3 h15)
    (cut10_6_z_up r 6 9)
    (cut10_0_z_up r 6 10)
    (cut10_3_z_up r 6 0)
    (cut10_9_z_up r 6 3)
    (cut0_6_10_9s r h6)
    (cut0_10_z_6s r 10 h12)
    (cut0_3_10_us r 0 h14)
    (cut0_9_10_us r 3 h11)
    (cut3_6_z_9s r 0 h9)
    (cut3_10_z_6s r 0 h10)
    (cut3_0_z_10s r 0 h13)
    (cut3_9_z_us r 0 3 h16)
    (cut9_6_z_up r 3 9 h18)
    (cut9_10_z_up r 3 6)
    (cut9_0_z_10p r 3)
    (cut9_3_z_up r 3 0 h17)

theorem seed29090 (r : Model) : Yes (asgn r) (seeds 29090) :=
  moveClause r 29090 (sparseMask 0x25015d05c70781081b083d097509cd0b230b6330cb30cd31493185318d32c332c932cb33e7344b344d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6994 r) rfl
  let h6 := neg h (eq6993 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq6546 r) rfl
  let h15 := neg h (eq6545 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTestAlt r.q 6 10 0 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_7_us r 6 h7)
    (cut6_0_7_10s r h5)
    (cut6_4_7_us r 0 h8)
    (cut6_7_z_us r 7 4 h17)
    (cut10_6_z_up r 6 7)
    (cut10_0_z_up r 6 10)
    (cut10_4_z_up r 6 0)
    (cut10_7_z_up r 6 4)
    (cut0_6_10_7s r h6)
    (cut0_10_z_6s r 10 h13)
    (cut0_4_10_us r 0 h15)
    (cut0_7_10_us r 4 h12)
    (cut4_6_z_7s r 0 h9)
    (cut4_10_z_6s r 0 h10)
    (cut4_0_z_10s r 0 h14)
    (cut4_7_z_us r 0 4 h18)
    (cut7_6_z_us r 4 7 h19)
    (cut7_10_z_us r 4 6 h16)
    (cut7_0_z_10s r 4 h11)
    (cut7_4_z_us r 4 0 h20)

theorem seed29091 (r : Model) : Yes (asgn r) (seeds 29091) :=
  moveClause r 29091 (sparseMask 0x25016101a605db079108c508e3097509d00b230b6b30cb30cd314931bf32c332d732d933f5347f3481) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7020 r) rfl
  let h6 := neg h (eq7019 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6667 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6546 r) rfl
  let h14 := neg h (eq6545 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 10 0 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_8_us r 6 h7)
    (cut6_0_8_10s r h5)
    (cut6_4_8_us r 0 h8)
    (cut6_8_z_us r 8 4 h15)
    (cut10_6_z_up r 6 8)
    (cut10_0_z_up r 6 10)
    (cut10_4_z_up r 6 0)
    (cut10_8_z_up r 6 4)
    (cut0_6_10_8s r h6)
    (cut0_10_z_6s r 10 h12)
    (cut0_4_10_us r 0 h14)
    (cut0_8_10_us r 4 h11)
    (cut4_6_z_8s r 0 h9)
    (cut4_10_z_6s r 0 h10)
    (cut4_0_z_10s r 0 h13)
    (cut4_8_z_us r 0 4 h16)
    (cut8_6_z_us r 4 8 h17)
    (cut8_10_z_up r 4 6 h20)
    (cut8_0_z_10p r 4 h19)
    (cut8_4_z_us r 4 0 h18)

theorem seed29092 (r : Model) : Yes (asgn r) (seeds 29092) :=
  moveClause r 29092 (sparseMask 0x25016505ec079e094b096109750b230b7130cb30cd314931f332c332e732e93403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6546 r) rfl
  let h14 := neg h (eq6545 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 6 10 0 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_9_us r 6 h7)
    (cut6_0_9_10s r h5)
    (cut6_4_9_us r 0 h8)
    (cut6_9_z_us r 9 4 h15)
    (cut10_6_z_up r 6 9)
    (cut10_0_z_up r 6 10)
    (cut10_4_z_up r 6 0)
    (cut10_9_z_up r 6 4)
    (cut0_6_10_9s r h6)
    (cut0_10_z_6s r 10 h12)
    (cut0_4_10_us r 0 h14)
    (cut0_9_10_us r 4 h11)
    (cut4_6_z_9s r 0 h9)
    (cut4_10_z_6s r 0 h10)
    (cut4_0_z_10s r 0 h13)
    (cut4_9_z_us r 0 4 h16)
    (cut9_6_z_up r 4 9 h18)
    (cut9_10_z_up r 4 6)
    (cut9_0_z_10p r 4)
    (cut9_4_z_up r 4 0 h17)

theorem seed29093 (r : Model) : Yes (asgn r) (seeds 29093) :=
  moveClause r 29093 (sparseMask 0x25015d06af078107b1082d083d097509cd0b813107310f3149318d334d33513353335d33e7344b344d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq6994 r) rfl
  let h6 := neg h (eq6993 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6874 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq6579 r) rfl
  let h15 := neg h (eq6575 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTestAlt r.q 6 10 0 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_7_us r 6 h7)
    (cut6_0_7_10s r h5)
    (cut6_5_7_us r 0 h9)
    (cut6_7_z_us r 7 5 h17)
    (cut10_6_z_up r 6 7)
    (cut10_0_z_up r 6 10)
    (cut10_5_z_up r 6 0)
    (cut10_7_z_up r 6 5)
    (cut0_6_10_7s r h6)
    (cut0_10_z_6s r 10 h13)
    (cut0_5_10_us r 0 h15)
    (cut0_7_10_5s r h8)
    (cut5_6_z_7s r 0 h10)
    (cut5_10_z_6s r 0 h11)
    (cut5_0_z_10s r 0 h14)
    (cut5_7_z_us r 0 5 h18)
    (cut7_6_z_us r 5 7 h19)
    (cut7_10_z_us r 5 6 h16)
    (cut7_0_z_10s r 5 h12)
    (cut7_5_z_us r 5 0 h20)

theorem seed29094 (r : Model) : Yes (asgn r) (seeds 29094) :=
  moveClause r 29094 (sparseMask 0x25016101a606c10791086508d508e3097509d00b813107310f3149334d33633365337133f5347f3481) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7020 r) rfl
  let h6 := neg h (eq7019 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6884 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6579 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 10 0 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_8_us r 6 h7)
    (cut6_0_8_10s r h5)
    (cut6_5_8_us r 0 h9)
    (cut6_8_z_us r 8 5 h15)
    (cut10_6_z_up r 6 8)
    (cut10_0_z_up r 6 10)
    (cut10_5_z_up r 6 0)
    (cut10_8_z_up r 6 5)
    (cut0_6_10_8s r h6)
    (cut0_10_z_6s r 10 h12)
    (cut0_5_10_us r 0 h14)
    (cut0_8_10_5s r h8)
    (cut5_6_z_8s r 0 h10)
    (cut5_10_z_6s r 0 h11)
    (cut5_0_z_10s r 0 h13)
    (cut5_8_z_us r 0 5 h16)
    (cut8_6_z_us r 5 8 h17)
    (cut8_10_z_up r 5 6 h20)
    (cut8_0_z_10p r 5 h19)
    (cut8_5_z_us r 5 0 h18)

theorem seed29095 (r : Model) : Yes (asgn r) (seeds 29095) :=
  moveClause r 29095 (sparseMask 0x25016506d0079e08fd0957096109750b813107310f3149334d3377337933853403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6894 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6579 r) rfl
  let h14 := neg h (eq6575 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 6 10 0 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_9_us r 6 h7)
    (cut6_0_9_10s r h5)
    (cut6_5_9_us r 0 h9)
    (cut6_9_z_us r 9 5 h15)
    (cut10_6_z_up r 6 9)
    (cut10_0_z_up r 6 10)
    (cut10_5_z_up r 6 0)
    (cut10_9_z_up r 6 5)
    (cut0_6_10_9s r h6)
    (cut0_10_z_6s r 10 h12)
    (cut0_5_10_us r 0 h14)
    (cut0_9_10_5s r h8)
    (cut5_6_z_9s r 0 h10)
    (cut5_10_z_6s r 0 h11)
    (cut5_0_z_10s r 0 h13)
    (cut5_9_z_us r 0 5 h16)
    (cut9_6_z_up r 5 9 h18)
    (cut9_10_z_up r 5 6)
    (cut9_0_z_10p r 5)
    (cut9_5_z_up r 5 0 h17)

theorem seed29096 (r : Model) : Yes (asgn r) (seeds 29096) :=
  moveClause r 29096 (sparseMask 0x25016101a60791084b086d08ef097509cd09d00c0b31493185318d33df33eb33ed33f53451347f3481) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7020 r) rfl
  let h6 := neg h (eq7019 r) rfl
  let h7 := neg h (eq6996 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6608 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 10 0 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_8_us r 6 h8)
    (cut6_0_8_10s r h5)
    (cut6_7_8_us r 0 h10)
    (cut6_8_z_7s r 8 h11)
    (cut10_6_z_up r 6 8)
    (cut10_0_z_up r 6 10)
    (cut10_7_z_up r 6 0)
    (cut10_8_z_up r 6 7)
    (cut0_6_10_8s r h6)
    (cut0_10_z_6s r 10 h14)
    (cut0_7_10_us r 0 h13)
    (cut0_8_10_7s r h7)
    (cut7_6_z_8s r 0 h9)
    (cut7_10_z_us r 0 6 h15)
    (cut7_0_z_10s r 0 h12)
    (cut7_8_z_us r 0 7 h16)
    (cut8_6_z_us r 7 8 h18)
    (cut8_10_z_up r 7 6 h20)
    (cut8_0_z_10p r 7 h19)
    (cut8_7_z_us r 7 0 h17)

theorem seed29097 (r : Model) : Yes (asgn r) (seeds 29097) :=
  moveClause r 29097 (sparseMask 0x250165079e085609050969097509cd0c0b31493185318d33e333f933fb34033455349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6998 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6608 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 6 10 0 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_9_us r 6 h8)
    (cut6_0_9_10s r h5)
    (cut6_7_9_us r 0 h10)
    (cut6_9_z_7s r 9 h11)
    (cut10_6_z_up r 6 9)
    (cut10_0_z_up r 6 10)
    (cut10_7_z_up r 6 0)
    (cut10_9_z_up r 6 7)
    (cut0_6_10_9s r h6)
    (cut0_10_z_6s r 10 h14)
    (cut0_7_10_us r 0 h13)
    (cut0_9_10_7s r h7)
    (cut7_6_z_9s r 0 h9)
    (cut7_10_z_us r 0 6 h15)
    (cut7_0_z_10s r 0 h12)
    (cut7_9_z_us r 0 7 h16)
    (cut9_6_z_up r 7 9 h17)
    (cut9_10_z_up r 7 6)
    (cut9_0_z_10p r 7)
    (cut9_7_z_up r 7 0 h18)

theorem seed29098 (r : Model) : Yes (asgn r) (seeds 29098) :=
  moveClause r 29098 (sparseMask 0x25015d018a01a6079107bb084b08ef097509cc09d00c4d314931bf33df33e733eb33ed344b344d3485) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq991 r) rfl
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
  fiveTestAlt r.q 6 10 0 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_10_7_us r 6 h10)
    (cut6_0_7_10s r h6)
    (cut6_8_7_us r 0 h11)
    (cut6_7_z_8s r 7 h9)
    (cut10_6_z_up r 6 7)
    (cut10_0_z_up r 6 10)
    (cut10_8_z_up r 6 0)
    (cut10_7_z_up r 6 8)
    (cut0_6_10_7s r h7)
    (cut0_10_z_6s r 10 h13)
    (cut0_8_10_us r 0 h12)
    (cut0_7_10_8s r h5)
    (cut8_6_z_us r 0 7 h16)
    (cut8_10_z_up r 0 6 h20)
    (cut8_0_z_10p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut7_6_8_us r 7 h8)
    (cut7_10_8_up r 6 h19)
    (cut7_0_8_10p r h17)
    (cut7_8_z_us r 8 0 h14)

theorem seed29099 (r : Model) : Yes (asgn r) (seeds 29099) :=
  moveClause r 29099 (sparseMask 0x25016501a60790079e08f60909096e097509d00c4d314931bf33f133ff34033487349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1158 r) rfl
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
  fiveTestAlt r.q 6 10 0 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_9_us r 6 h8)
    (cut6_0_9_10s r h5)
    (cut6_8_9_us r 0 h9)
    (cut6_9_z_8s r 9 h10)
    (cut10_6_z_up r 6 9)
    (cut10_0_z_up r 6 10)
    (cut10_8_z_up r 6 0)
    (cut10_9_z_up r 6 8)
    (cut0_6_10_9s r h6)
    (cut0_10_z_6s r 10 h12)
    (cut0_8_10_us r 0 h11)
    (cut0_9_10_8s r h7)
    (cut8_6_z_9p r 0 h14)
    (cut8_10_z_up r 0 6 h18)
    (cut8_0_z_10p r 0 h13)
    (cut8_9_z_up r 0 8 h17)
    (cut9_6_z_up r 8 9 h15)
    (cut9_10_z_up r 8 6)
    (cut9_0_z_10p r 8)
    (cut9_8_z_up r 8 0 h16)

theorem seed29100 (r : Model) : Yes (asgn r) (seeds 29100) :=
  moveClause r 29100 (sparseMask 0x25015d0186079e07c108560969097509ca0c8d314931f333e333e733f933fb344b344d349f) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7035 r) rfl
  let h6 := neg h (eq6994 r) rfl
  let h7 := neg h (eq6993 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6693 r) rfl
  let h13 := neg h (eq6608 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq196 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 6 10 0 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_10_7_us r 6 h10)
    (cut6_0_7_10s r h6)
    (cut6_9_7_us r 0 h11)
    (cut6_7_z_9s r 7 h9)
    (cut10_6_z_up r 6 7)
    (cut10_0_z_up r 6 10)
    (cut10_9_z_up r 6 0)
    (cut10_7_z_up r 6 9)
    (cut0_6_10_7s r h7)
    (cut0_10_z_6s r 10 h13)
    (cut0_9_10_us r 0 h12)
    (cut0_7_10_9s r h5)
    (cut9_6_z_up r 0 7 h16)
    (cut9_10_z_up r 0 6)
    (cut9_0_z_10p r 0)
    (cut9_7_z_up r 0 9 h17)
    (cut7_6_9_us r 7 h8)
    (cut7_10_9_up r 6 h18)
    (cut7_0_9_10p r h15)
    (cut7_9_z_us r 9 0 h14)

theorem seed29101 (r : Model) : Yes (asgn r) (seeds 29101) :=
  moveClause r 29101 (sparseMask 0x2501610790079e087308f6096e09750c8d314931f333f133f533ff347f348134a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7020 r) rfl
  let h7 := neg h (eq7019 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 6 10 0 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_10_8_us r 6 h9)
    (cut6_0_8_10s r h6)
    (cut6_9_8_us r 0 h10)
    (cut6_8_z_9s r 8 h8)
    (cut10_6_z_up r 6 8)
    (cut10_0_z_up r 6 10)
    (cut10_9_z_up r 6 0)
    (cut10_8_z_up r 6 9)
    (cut0_6_10_8s r h7)
    (cut0_10_z_6s r 10 h12)
    (cut0_9_10_us r 0 h11)
    (cut0_8_10_9s r h5)
    (cut9_6_z_up r 0 8 h14)
    (cut9_10_z_up r 0 6)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h15)
    (cut8_6_9_up r 8 h13)
    (cut8_10_9_up r 6)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h16)

theorem seed29102 (r : Model) : Yes (asgn r) (seeds 29102) :=
  moveClause r 29102 (sparseMask 0x5f015d018f078107cb083d097509cd0a4f0c0b30ab30b1312931313149314b321b321f33e7374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6609 r) rfl
  let h11 := neg h (eq6608 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6532 r) rfl
  let h15 := neg h (eq6529 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTestAlt r.q 6 10 1 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_7_us r 6 h7)
    (cut6_1_7_10s r h5)
    (cut6_0_7_us r 1 h12)
    (cut6_7_z_us r 7 0 h17)
    (cut10_6_z_up r 6 7)
    (cut10_1_z_up r 6 10)
    (cut10_0_z_up r 6 1)
    (cut10_7_z_up r 6 0)
    (cut1_6_10_7s r h6)
    (cut1_10_z_6s r 10 h10)
    (cut1_0_10_us r 1 h14)
    (cut1_7_10_us r 0 h9)
    (cut0_6_z_7s r 1 h13)
    (cut0_10_z_6s r 1 h11)
    (cut0_1_z_10s r 1 h15)
    (cut0_7_z_us r 1 0 h18)
    (cut7_6_z_us r 0 7 h19)
    (cut7_10_z_us r 0 6 h16)
    (cut7_1_z_10s r 0 h8)
    (cut7_0_z_us r 0 1 h20)

theorem seed29103 (r : Model) : Yes (asgn r) (seeds 29103) :=
  moveClause r 29103 (sparseMask 0x5f016101ab02c00791087d08e3097509d00a4f0c4d30ab30b13133313b3149314b322333f538273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6609 r) rfl
  let h10 := neg h (eq6608 r) rfl
  let h11 := neg h (eq6601 r) rfl
  let h12 := neg h (eq6597 r) rfl
  let h13 := neg h (eq6532 r) rfl
  let h14 := neg h (eq6529 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 10 1 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_8_us r 6 h7)
    (cut6_1_8_10s r h5)
    (cut6_0_8_us r 1 h11)
    (cut6_8_z_us r 8 0 h15)
    (cut10_6_z_up r 6 8)
    (cut10_1_z_up r 6 10)
    (cut10_0_z_up r 6 1)
    (cut10_8_z_up r 6 0)
    (cut1_6_10_8s r h6)
    (cut1_10_z_6s r 10 h9)
    (cut1_0_10_us r 1 h13)
    (cut1_8_10_us r 0 h8)
    (cut0_6_z_8s r 1 h12)
    (cut0_10_z_6s r 1 h10)
    (cut0_1_z_10s r 1 h14)
    (cut0_8_z_us r 1 0 h16)
    (cut8_6_z_us r 0 8 h17)
    (cut8_10_z_up r 0 6 h20)
    (cut8_1_z_10p r 0 h19)
    (cut8_0_z_us r 0 1 h18)

theorem seed29104 (r : Model) : Yes (asgn r) (seeds 29104) :=
  moveClause r 29104 (sparseMask 0x5f015d05c70781081b083d097509cd0a0d0b63314b32033207321b321f32c332c932cb33e7374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6703 r) rfl
  let h14 := neg h (eq6701 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTestAlt r.q 6 10 1 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_7_us r 6 h7)
    (cut6_1_7_10s r h5)
    (cut6_4_7_us r 1 h8)
    (cut6_7_z_us r 7 4 h17)
    (cut10_6_z_up r 6 7)
    (cut10_1_z_up r 6 10)
    (cut10_4_z_up r 6 1)
    (cut10_7_z_up r 6 4)
    (cut1_6_10_7s r h6)
    (cut1_10_z_6s r 10 h15)
    (cut1_4_10_us r 1 h14)
    (cut1_7_10_us r 4 h12)
    (cut4_6_z_7s r 1 h9)
    (cut4_10_z_6s r 1 h10)
    (cut4_1_z_10s r 1 h13)
    (cut4_7_z_us r 1 4 h18)
    (cut7_6_z_us r 4 7 h19)
    (cut7_10_z_us r 4 6 h16)
    (cut7_1_z_10s r 4 h11)
    (cut7_4_z_us r 4 1 h20)

theorem seed29105 (r : Model) : Yes (asgn r) (seeds 29105) :=
  moveClause r 29105 (sparseMask 0x5f016102c005db079108c508e3097509d00a0d0b6b314b32033207322332c332d732d933f538273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6808 r) rfl
  let h9 := neg h (eq6807 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 10 1 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_8_us r 6 h7)
    (cut6_1_8_10s r h5)
    (cut6_4_8_us r 1 h8)
    (cut6_8_z_us r 8 4 h15)
    (cut10_6_z_up r 6 8)
    (cut10_1_z_up r 6 10)
    (cut10_4_z_up r 6 1)
    (cut10_8_z_up r 6 4)
    (cut1_6_10_8s r h6)
    (cut1_10_z_6s r 10 h14)
    (cut1_4_10_us r 1 h13)
    (cut1_8_10_us r 4 h11)
    (cut4_6_z_8s r 1 h9)
    (cut4_10_z_6s r 1 h10)
    (cut4_1_z_10s r 1 h12)
    (cut4_8_z_us r 1 4 h16)
    (cut8_6_z_us r 4 8 h17)
    (cut8_10_z_up r 4 6 h20)
    (cut8_1_z_10p r 4 h19)
    (cut8_4_z_us r 4 1 h18)

theorem seed29106 (r : Model) : Yes (asgn r) (seeds 29106) :=
  moveClause r 29106 (sparseMask 0x5f016505ec079e094b096109750a0d0b71314b32033207322732c332e732e9340338af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1288 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6816 r) rfl
  let h9 := neg h (eq6815 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 6 10 1 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_9_us r 6 h7)
    (cut6_1_9_10s r h5)
    (cut6_4_9_us r 1 h8)
    (cut6_9_z_us r 9 4 h15)
    (cut10_6_z_up r 6 9)
    (cut10_1_z_up r 6 10)
    (cut10_4_z_up r 6 1)
    (cut10_9_z_up r 6 4)
    (cut1_6_10_9s r h6)
    (cut1_10_z_6s r 10 h14)
    (cut1_4_10_us r 1 h13)
    (cut1_9_10_us r 4 h11)
    (cut4_6_z_9s r 1 h9)
    (cut4_10_z_6s r 1 h10)
    (cut4_1_z_10s r 1 h12)
    (cut4_9_z_us r 1 4 h16)
    (cut9_6_z_up r 4 9 h18)
    (cut9_10_z_up r 4 6)
    (cut9_1_z_10p r 4)
    (cut9_4_z_up r 4 1 h17)

theorem seed29107 (r : Model) : Yes (asgn r) (seeds 29107) :=
  moveClause r 29107 (sparseMask 0x5f015d06af078107b1082d083d097509cd0a1d314b320b320f321f334d3351335333e7353d374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7114 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6707 r) rfl
  let h14 := neg h (eq6705 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTestAlt r.q 6 10 1 5 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_7_us r 6 h8)
    (cut6_1_7_10s r h5)
    (cut6_5_7_us r 1 h9)
    (cut6_7_z_us r 7 5 h17)
    (cut10_6_z_up r 6 7)
    (cut10_1_z_up r 6 10)
    (cut10_5_z_up r 6 1)
    (cut10_7_z_up r 6 5)
    (cut1_6_10_7s r h6)
    (cut1_10_z_6s r 10 h15)
    (cut1_5_10_us r 1 h14)
    (cut1_7_10_5s r h7)
    (cut5_6_z_7s r 1 h10)
    (cut5_10_z_6s r 1 h11)
    (cut5_1_z_10s r 1 h13)
    (cut5_7_z_us r 1 5 h18)
    (cut7_6_z_us r 5 7 h19)
    (cut7_10_z_us r 5 6 h16)
    (cut7_1_z_10s r 5 h12)
    (cut7_5_z_us r 5 1 h20)

theorem seed29108 (r : Model) : Yes (asgn r) (seeds 29108) :=
  moveClause r 29108 (sparseMask 0x5f015d02ac02c0079107bb084b08ef097509cc09d00a41314b322333df33e733eb33ed374f3751382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7380 r) rfl
  let h7 := neg h (eq7379 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6717 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 6 10 1 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_10_7_us r 6 h10)
    (cut6_1_7_10s r h6)
    (cut6_8_7_us r 1 h11)
    (cut6_7_z_8s r 7 h9)
    (cut10_6_z_up r 6 7)
    (cut10_1_z_up r 6 10)
    (cut10_8_z_up r 6 1)
    (cut10_7_z_up r 6 8)
    (cut1_6_10_7s r h7)
    (cut1_10_z_6s r 10 h13)
    (cut1_8_10_us r 1 h12)
    (cut1_7_10_8s r h5)
    (cut8_6_z_us r 1 7 h16)
    (cut8_10_z_up r 1 6 h20)
    (cut8_1_z_10p r 1 h18)
    (cut8_7_z_us r 1 8 h15)
    (cut7_6_8_us r 7 h8)
    (cut7_10_8_up r 6 h19)
    (cut7_1_8_10p r h17)
    (cut7_8_z_us r 8 1 h14)

theorem seed29109 (r : Model) : Yes (asgn r) (seeds 29109) :=
  moveClause r 29109 (sparseMask 0x9f015d02af078107df083d097509cd0a370a5f314b314d3169316d321d32213297329933e7378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 6 10 2 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_7_us r 6 h7)
    (cut6_2_7_10s r h5)
    (cut6_1_7_us r 2 h12)
    (cut6_7_z_us r 7 1 h17)
    (cut10_6_z_up r 6 7)
    (cut10_2_z_up r 6 10)
    (cut10_1_z_up r 6 2)
    (cut10_7_z_up r 6 1)
    (cut2_6_10_7s r h6)
    (cut2_10_z_6s r 10 h14)
    (cut2_1_10_us r 2 h8)
    (cut2_7_10_us r 1 h11)
    (cut1_6_z_7s r 2 h13)
    (cut1_10_z_6s r 2 h15)
    (cut1_2_z_10s r 2 h9)
    (cut1_7_z_us r 2 1 h18)
    (cut7_6_z_us r 1 7 h19)
    (cut7_10_z_us r 1 6 h16)
    (cut7_2_z_10s r 1 h10)
    (cut7_1_z_us r 1 2 h20)

theorem seed29110 (r : Model) : Yes (asgn r) (seeds 29110) :=
  moveClause r 29110 (sparseMask 0x165018b051505ec077c079e083809610966097509cd0b7132cf32fb32fd340336d737d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq7319 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1202 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1053 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 6 10 7 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_9_us r 6 h8)
    (cut6_7_9_10p r h17)
    (cut6_4_9_7s r h5)
    (cut6_9_z_us r 9 4 h13)
    (cut10_6_z_up r 6 9)
    (cut10_7_z_up r 6 10)
    (cut10_4_z_up r 6 7)
    (cut10_9_z_up r 6 4)
    (cut7_6_10_9p r h15)
    (cut7_10_z_us r 10 6 h12)
    (cut7_4_10_us r 7 h9)
    (cut7_9_10_up r 4 h18)
    (cut4_6_7_9s r h6)
    (cut4_10_7_6s r h7)
    (cut4_7_z_10s r 7 h10)
    (cut4_9_7_us r 4 h11)
    (cut9_6_z_up r 4 9 h16)
    (cut9_10_z_up r 4 6)
    (cut9_7_z_10p r 4)
    (cut9_4_z_up r 4 7 h14)

theorem seed29111 (r : Model) : Yes (asgn r) (seeds 29111) :=
  moveClause r 29111 (sparseMask 0x6f9077c0790079e07c708380848086d08e208ec08f60909096e097509cd09d033f13403) (by decide +kernel) fun h =>
  let h0 := neg h (eq894 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq6957 r) rfl
  let h6 := neg h (eq6948 r) rfl
  let h7 := neg h (eq1256 r) rfl
  let h8 := pos h (eq959 r) rfl
  let h9 := pos h (eq969 r) rfl
  let h10 := pos h (eq976 r) rfl
  let h11 := pos h (eq1053 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1138 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fiveTest r.q 6 10 7 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_9_us r 6 h5)
    (cut6_7_9_10p r h11)
    (cut6_8_9_7p r h13)
    (cut6_9_z_8s r 9 h6)
    (cut10_6_z_up r 6 9)
    (cut10_7_z_up r 6 10)
    (cut10_8_z_up r 6 7)
    (cut10_9_z_up r 6 8)
    (cut7_6_10_9p r h8)
    (cut7_10_z_us r 10 6 h7)
    (cut7_8_10_up r 7 h14)
    (cut7_9_10_8p r )
    (cut8_6_z_9p r 7 h9)
    (cut8_10_z_up r 7 6 h17)
    (cut8_7_z_10p r 7 h12)
    (cut8_9_z_up r 7 8 h16)
    (cut9_6_z_up r 8 9 h10)
    (cut9_10_z_up r 8 6)
    (cut9_7_z_10p r 8)
    (cut9_8_z_up r 8 7 h15)

theorem seed29112 (r : Model) : Yes (asgn r) (seeds 29112) :=
  moveClause r 29112 (sparseMask 0x6f3077e0790079e07c7083a087308f6090509600966096e097509cd33f533ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq891 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq6955 r) rfl
  let h6 := neg h (eq6950 r) rfl
  let h7 := neg h (eq1256 r) rfl
  let h8 := pos h (eq960 r) rfl
  let h9 := pos h (eq969 r) rfl
  let h10 := pos h (eq976 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1148 r) rfl
  let h13 := pos h (eq1201 r) rfl
  let h14 := pos h (eq1204 r) rfl
  let h15 := pos h (eq1208 r) rfl
  fiveTest r.q 6 10 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_10_8_us r 6 h6)
    (cut6_7_8_10p r h11)
    (cut6_9_8_7p r h13)
    (cut6_8_z_9s r 8 h5)
    (cut10_6_z_up r 6 8)
    (cut10_7_z_up r 6 10)
    (cut10_9_z_up r 6 7)
    (cut10_8_z_up r 6 9)
    (cut7_6_10_8p r h8)
    (cut7_10_z_us r 10 6 h7)
    (cut7_9_10_up r 7 h14)
    (cut7_8_10_9p r )
    (cut9_6_z_up r 7 8 h10)
    (cut9_10_z_up r 7 6)
    (cut9_7_z_10p r 7)
    (cut9_8_z_up r 7 9 h12)
    (cut8_6_9_up r 8 h9)
    (cut8_10_9_up r 6)
    (cut8_7_9_10p r )
    (cut8_9_z_up r 9 7 h15)

theorem seed29113 (r : Model) : Yes (asgn r) (seeds 29113) :=
  moveClause r 29113 (sparseMask 0x15d01a7030503ce0781078e083d084808e008ec097509cd09d00aa131b131b5322533e7367137633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq213 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1362 r) rfl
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
  fiveTestAlt r.q 6 10 8 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_7_us r 6 h8)
    (cut6_8_7_10p r h18)
    (cut6_2_7_8s r h5)
    (cut6_7_z_us r 7 2 h13)
    (cut10_6_z_up r 6 7)
    (cut10_8_z_up r 6 10)
    (cut10_2_z_up r 6 8)
    (cut10_7_z_up r 6 2)
    (cut8_6_10_up r 7 h16)
    (cut8_10_z_up r 10 6 h20)
    (cut8_2_10_up r 8 h15)
    (cut8_7_10_up r 2 h17)
    (cut2_6_8_7s r h6)
    (cut2_10_8_6s r h7)
    (cut2_8_z_10s r 8 h9)
    (cut2_7_8_us r 2 h11)
    (cut7_6_z_us r 2 7 h14)
    (cut7_10_z_us r 2 6 h12)
    (cut7_8_z_10p r 2 h19)
    (cut7_2_z_8s r 2 h10)

theorem seed29114 (r : Model) : Yes (asgn r) (seeds 29114) :=
  moveClause r 29114 (sparseMask 0x6f90780079e07bb083c08480856087908de08ec09050968097509cc09d033e33403) (by decide +kernel) fun h =>
  let h0 := neg h (eq894 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq6957 r) rfl
  let h6 := neg h (eq6941 r) rfl
  let h7 := pos h (eq961 r) rfl
  let h8 := pos h (eq976 r) rfl
  let h9 := pos h (eq1055 r) rfl
  let h10 := pos h (eq1061 r) rfl
  let h11 := pos h (eq1068 r) rfl
  let h12 := pos h (eq1136 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1255 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 6 10 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_9_us r 6 h5)
    (cut6_8_9_10p r h12)
    (cut6_7_9_8p r h9)
    (cut6_9_z_7s r 9 h6)
    (cut10_6_z_up r 6 9)
    (cut10_8_z_up r 6 10)
    (cut10_7_z_up r 6 8)
    (cut10_9_z_up r 6 7)
    (cut8_6_10_9p r )
    (cut8_10_z_up r 10 6 h16)
    (cut8_7_10_up r 8 h10)
    (cut8_9_10_up r 7)
    (cut7_6_8_9p r h7)
    (cut7_10_8_up r 6 h15)
    (cut7_8_z_10p r 8 h13)
    (cut7_9_8_up r 7 h14)
    (cut9_6_z_up r 7 9 h8)
    (cut9_10_z_up r 7 6)
    (cut9_8_z_10p r 7)
    (cut9_7_z_up r 7 8 h11)

theorem seed29115 (r : Model) : Yes (asgn r) (seeds 29115) :=
  moveClause r 29115 (sparseMask 0x6ed078e079e07c10856087908e0090909600968097509ca09d033e733f933fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq888 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq6953 r) rfl
  let h6 := neg h (eq6952 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := pos h (eq968 r) rfl
  let h9 := pos h (eq976 r) rfl
  let h10 := pos h (eq1068 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq1205 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 6 10 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_10_7_us r 6 h7)
    (cut6_8_7_10p r h11)
    (cut6_9_7_8p r h12)
    (cut6_7_z_9s r 7 h6)
    (cut10_6_z_up r 6 7)
    (cut10_8_z_up r 6 10)
    (cut10_9_z_up r 6 8)
    (cut10_7_z_up r 6 9)
    (cut8_6_10_up r 7 h8)
    (cut8_10_z_up r 10 6 h15)
    (cut8_9_10_up r 8)
    (cut8_7_10_9p r )
    (cut9_6_z_up r 8 7 h9)
    (cut9_10_z_up r 8 6)
    (cut9_8_z_10p r 8)
    (cut9_7_z_up r 8 9 h10)
    (cut7_6_9_us r 7 h5)
    (cut7_10_9_up r 6 h14)
    (cut7_8_9_10p r )
    (cut7_9_z_8p r 9 h13)

theorem seed29116 (r : Model) : Yes (asgn r) (seeds 29116) :=
  moveClause r 29116 (sparseMask 0x15d01bd05210781083d095e0966097509cd0b6332eb32ed330133e736eb37d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq7329 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6817 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq1200 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 6 10 9 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_7_us r 6 h8)
    (cut6_9_7_10p r h15)
    (cut6_4_7_9s r h5)
    (cut6_7_z_us r 7 4 h13)
    (cut10_6_z_up r 6 7)
    (cut10_9_z_up r 6 10)
    (cut10_4_z_up r 6 9)
    (cut10_7_z_up r 6 4)
    (cut9_6_10_up r 7)
    (cut9_10_z_up r 10 6)
    (cut9_4_10_up r 9)
    (cut9_7_10_up r 4)
    (cut4_6_9_7s r h6)
    (cut4_10_9_6s r h7)
    (cut4_9_z_10s r 9 h9)
    (cut4_7_9_us r 4 h11)
    (cut7_6_z_us r 4 7 h14)
    (cut7_10_z_us r 4 6 h12)
    (cut7_9_z_10p r 4 h16)
    (cut7_4_z_9s r 4 h10)

theorem seed29117 (r : Model) : Yes (asgn r) (seeds 29117) :=
  moveClause r 29117 (sparseMask 0x6f30780079107c1083c084a086d08ee090f095c0966097509ca09d033df33f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq891 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq6950 r) rfl
  let h6 := neg h (eq6939 r) rfl
  let h7 := neg h (eq970 r) rfl
  let h8 := pos h (eq961 r) rfl
  let h9 := pos h (eq1055 r) rfl
  let h10 := pos h (eq1062 r) rfl
  let h11 := pos h (eq1144 r) rfl
  let h12 := pos h (eq1199 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 6 10 9 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_10_8_us r 6 h5)
    (cut6_9_8_10p r h12)
    (cut6_7_8_9p r h9)
    (cut6_8_z_7s r 8 h6)
    (cut10_6_z_up r 6 8)
    (cut10_9_z_up r 6 10)
    (cut10_7_z_up r 6 9)
    (cut10_8_z_up r 6 7)
    (cut9_6_10_up r 8)
    (cut9_10_z_up r 10 6)
    (cut9_7_10_up r 9)
    (cut9_8_10_up r 7)
    (cut7_6_9_8p r h8)
    (cut7_10_9_up r 6 h14)
    (cut7_9_z_10p r 9 h13)
    (cut7_8_9_up r 7 h11)
    (cut8_6_z_us r 7 8 h7)
    (cut8_10_z_up r 7 6 h15)
    (cut8_9_z_10p r 7)
    (cut8_7_z_9p r 7 h10)

theorem seed29118 (r : Model) : Yes (asgn r) (seeds 29118) :=
  moveClause r 29118 (sparseMask 0x6ed079007bb084a087308e208ee090f095e097509cc33e733eb33ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq888 r) rfl
  let h1 := neg h (eq1212 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq6946 r) rfl
  let h6 := neg h (eq6945 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := pos h (eq969 r) rfl
  let h9 := pos h (eq1062 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq1144 r) rfl
  let h12 := pos h (eq1200 r) rfl
  let h13 := pos h (eq1255 r) rfl
  fiveTest r.q 6 10 9 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_10_7_us r 6 h7)
    (cut6_9_7_10p r h12)
    (cut6_8_7_9p r h10)
    (cut6_7_z_8s r 7 h6)
    (cut10_6_z_up r 6 7)
    (cut10_9_z_up r 6 10)
    (cut10_8_z_up r 6 9)
    (cut10_7_z_up r 6 8)
    (cut9_6_10_up r 7)
    (cut9_10_z_up r 10 6)
    (cut9_8_10_up r 9)
    (cut9_7_10_up r 8)
    (cut8_6_9_up r 7 h8)
    (cut8_10_9_up r 6)
    (cut8_9_z_10p r 9)
    (cut8_7_9_up r 8 h9)
    (cut7_6_8_us r 7 h5)
    (cut7_10_8_up r 6 h13)
    (cut7_9_8_10p r )
    (cut7_8_z_9p r 8 h11)

theorem seed29119 (r : Model) : Yes (asgn r) (seeds 29119) :=
  moveClause r 29119 (sparseMask 0x410117018301ab02c3052b05db084b087d08c508ef0a4f0b230b6b3087308d3159315d31713175317931af31b332db32dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq34 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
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
  fiveTestAdj r.q 7 1 0 4 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut7_1_8_us r 7 h7)
    (cut7_0_8_us r 1 h9)
    (cut7_4_8_us r 0 h5)
    (cut7_8_z_us r 8 4 h16)
    (cut1_7_z_8s r 7 h8)
    (cut1_0_7_us r 1 h14)
    (cut1_4_7_us r 0 h13)
    (cut1_8_7_us r 4 h10)
    (cut0_7_z_8s r 1 h11)
    (cut0_1_z_7s r 1 h15)
    (cut0_4_z_us r 1 0 h21)
    (cut0_8_z_us r 1 4 h18)
    (cut4_7_z_8s r 0 h6)
    (cut4_1_z_7s r 0 h12)
    (cut4_0_z_us r 0 1 h24)
    (cut4_8_z_us r 0 4 h17)
    (cut8_7_z_us r 4 8 h19)
    (cut8_1_z_us r 4 7 h22)
    (cut8_0_z_us r 4 1 h23)
    (cut8_4_z_us r 4 0 h20)

end ElevenFiveSAT
