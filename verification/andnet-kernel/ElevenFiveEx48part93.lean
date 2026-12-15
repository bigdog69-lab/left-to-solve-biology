import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed14880 (r : Model) : Yes (asgn r) (seeds 14880) :=
  moveClause r 14880 (sparseMask 0x9f03a003a206f907260728072a079e09260928092a092c095c095e0960097509940998099a099c09c209c40aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq916 r) rfl
  let h9 := pos h (eq917 r) rfl
  let h10 := pos h (eq918 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1229 r) rfl
  let h13 := pos h (eq1230 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq465 r) rfl
  let h17 := pos h (eq466 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1251 r) rfl
  fourTest r.q 2 9 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_10_up r 2 h4 h5 h6 h7)
    (cut2_6_10_9p r h8 h9 h10)
    (cut2_10_z_6p r 10 h11 h12 h13 h14)
    (cut9_2_z_10p r 2)
    (cut9_6_z_up r 2 9 h15)
    (cut9_10_z_up r 2 6)
    (cut6_2_9_10p r h16 h17)
    (cut6_9_z_up r 9 2 h18 h19 h20)
    (cut6_10_9_up r 6 h21 h22)
    (cut10_2_z_up r 6 10)
    (cut10_9_z_up r 6 2)
    (cut10_6_z_up r 6 9)

theorem seed14881 (r : Model) : Yes (asgn r) (seeds 14881) :=
  moveClause r 14881 (sparseMask 0x8b0386038a038c038e03b803bc03e2060f064c06500652065406aa06ae06d007c107ec07ee07f208260828082c08560928092a092c092e095009540956096609680aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq1173 r) rfl
  let h5 := pos h (eq1174 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq1015 r) rfl
  let h9 := pos h (eq1016 r) rfl
  let h10 := pos h (eq1018 r) rfl
  let h11 := pos h (eq807 r) rfl
  let h12 := pos h (eq809 r) rfl
  let h13 := pos h (eq810 r) rfl
  let h14 := pos h (eq811 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq477 r) rfl
  let h19 := pos h (eq479 r) rfl
  let h20 := pos h (eq1204 r) rfl
  let h21 := pos h (eq1205 r) rfl
  let h22 := pos h (eq854 r) rfl
  let h23 := pos h (eq856 r) rfl
  let h24 := pos h (eq452 r) rfl
  let h25 := pos h (eq454 r) rfl
  let h26 := pos h (eq455 r) rfl
  let h27 := pos h (eq456 r) rfl
  let h28 := pos h (eq1193 r) rfl
  let h29 := pos h (eq1195 r) rfl
  let h30 := pos h (eq1196 r) rfl
  let h31 := pos h (eq1044 r) rfl
  let h32 := pos h (eq1045 r) rfl
  let h33 := pos h (eq1047 r) rfl
  fourTest r.q 2 9 7 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_9_5_up r 2 h4 h5 h6 h7)
    (cut2_7_5_9p r h8 h9 h10)
    (cut2_5_z_7p r 5 h11 h12 h13 h14)
    (cut9_2_z_up r 2 5 h15)
    (cut9_7_z_up r 2 9 h16)
    (cut9_5_z_up r 2 7 h17)
    (cut7_2_9_up r 5 h18 h19)
    (cut7_9_z_up r 9 2 h20 h21)
    (cut7_5_9_up r 7 h22 h23)
    (cut5_2_7_up r 5 h24 h25 h26 h27)
    (cut5_9_7_up r 2 h28 h29 h30)
    (cut5_7_z_9p r 7 h31 h32 h33)

theorem seed14882 (r : Model) : Yes (asgn r) (seeds 14882) :=
  moveClause r 14882 (sparseMask 0x8f03a203a403a603b803bc03e206ed0726072a072c072e077c0780079e07c107ea07ee07f20838083c08560926092a092c092e095e0960096609680aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1174 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1016 r) rfl
  let h10 := pos h (eq1018 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq918 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq477 r) rfl
  let h19 := pos h (eq479 r) rfl
  let h20 := pos h (eq1204 r) rfl
  let h21 := pos h (eq1205 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq961 r) rfl
  let h24 := pos h (eq466 r) rfl
  let h25 := pos h (eq467 r) rfl
  let h26 := pos h (eq468 r) rfl
  let h27 := pos h (eq1200 r) rfl
  let h28 := pos h (eq1201 r) rfl
  let h29 := pos h (eq1053 r) rfl
  let h30 := pos h (eq1055 r) rfl
  fourTest r.q 2 9 7 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_9_6_up r 2 h4 h5 h6 h7)
    (cut2_7_6_9p r h8 h9 h10)
    (cut2_6_z_7p r 6 h11 h12 h13 h14)
    (cut9_2_z_up r 2 6 h15)
    (cut9_7_z_up r 2 9 h16)
    (cut9_6_z_up r 2 7 h17)
    (cut7_2_9_up r 6 h18 h19)
    (cut7_9_z_up r 9 2 h20 h21)
    (cut7_6_9_up r 7 h22 h23)
    (cut6_2_7_up r 6 h24 h25 h26)
    (cut6_9_7_up r 2 h27 h28)
    (cut6_7_z_9p r 7 h29 h30)

theorem seed14883 (r : Model) : Yes (asgn r) (seeds 14883) :=
  moveClause r 14883 (sparseMask 0x9703bc03ce03d003e207c107ea07ec07f2084a0856086d0898089a089e08a008ee08f609260928092a092e09660968096e0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1015 r) rfl
  let h10 := pos h (eq1018 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1102 r) rfl
  let h13 := pos h (eq1104 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq1148 r) rfl
  let h18 := pos h (eq479 r) rfl
  let h19 := pos h (eq1204 r) rfl
  let h20 := pos h (eq1205 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq488 r) rfl
  let h23 := pos h (eq489 r) rfl
  let h24 := pos h (eq1208 r) rfl
  let h25 := pos h (eq1062 r) rfl
  fourTest r.q 2 9 7 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_8_up r 2 h4 h5 h6 h7)
    (cut2_7_8_9p r h8 h9 h10)
    (cut2_8_z_7p r 8 h11 h12 h13 h14)
    (cut9_2_z_up r 2 8 h15)
    (cut9_7_z_up r 2 9 h16)
    (cut9_8_z_up r 2 7 h17)
    (cut7_2_9_8p r h18)
    (cut7_9_z_up r 9 2 h19 h20)
    (cut7_8_9_up r 7 h21)
    (cut8_2_z_up r 7 8 h22 h23)
    (cut8_9_z_up r 7 2 h24)
    (cut8_7_z_9p r 7 h25)

theorem seed14884 (r : Model) : Yes (asgn r) (seeds 14884) :=
  moveClause r 14884 (sparseMask 0x9f03b807c107ea07ec07ee085609260928092a092c09660968097909940996099a099c09ca0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1015 r) rfl
  let h10 := pos h (eq1016 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1228 r) rfl
  let h13 := pos h (eq1230 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq1068 r) rfl
  let h16 := pos h (eq477 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1205 r) rfl
  let h19 := pos h (eq1254 r) rfl
  fourTest r.q 2 9 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_10_up r 2 h4 h5 h6 h7)
    (cut2_7_10_9p r h8 h9 h10)
    (cut2_10_z_7p r 10 h11 h12 h13 h14)
    (cut9_2_z_10p r 2)
    (cut9_7_z_up r 2 9 h15)
    (cut9_10_z_up r 2 7)
    (cut7_2_9_10p r h16)
    (cut7_9_z_up r 9 2 h17 h18)
    (cut7_10_9_up r 7 h19)
    (cut10_2_z_up r 7 10)
    (cut10_9_z_up r 7 2)
    (cut10_7_z_up r 7 9)

theorem seed14885 (r : Model) : Yes (asgn r) (seeds 14885) :=
  moveClause r 14885 (sparseMask 0x8b03860388038c038e03d003e20615064c064e0652065406c006d00873089a089c08a008ce08d008d408f60928092a092c092e095009520956096e0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq1173 r) rfl
  let h5 := pos h (eq1174 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1105 r) rfl
  let h11 := pos h (eq807 r) rfl
  let h12 := pos h (eq808 r) rfl
  let h13 := pos h (eq810 r) rfl
  let h14 := pos h (eq811 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq1208 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq453 r) rfl
  let h23 := pos h (eq455 r) rfl
  let h24 := pos h (eq456 r) rfl
  let h25 := pos h (eq1193 r) rfl
  let h26 := pos h (eq1194 r) rfl
  let h27 := pos h (eq1196 r) rfl
  let h28 := pos h (eq1128 r) rfl
  let h29 := pos h (eq1129 r) rfl
  let h30 := pos h (eq1131 r) rfl
  fourTest r.q 2 9 8 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_9_5_up r 2 h4 h5 h6 h7)
    (cut2_8_5_9p r h8 h9 h10)
    (cut2_5_z_8p r 5 h11 h12 h13 h14)
    (cut9_2_z_up r 2 5 h15)
    (cut9_8_z_up r 2 9 h16)
    (cut9_5_z_up r 2 8 h17)
    (cut8_2_9_up r 5 h18)
    (cut8_9_z_up r 9 2 h19)
    (cut8_5_9_up r 8 h20)
    (cut5_2_8_up r 5 h21 h22 h23 h24)
    (cut5_9_8_up r 2 h25 h26 h27)
    (cut5_8_z_9p r 8 h28 h29 h30)

theorem seed14886 (r : Model) : Yes (asgn r) (seeds 14886) :=
  moveClause r 14886 (sparseMask 0x8f03a003a403a603d003e206f307260728072c072e0790079e08730898089c08a008de08e208f60926092a092c092e095c0960096e0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1174 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq1101 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1105 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq1208 r) rfl
  let h20 := pos h (eq969 r) rfl
  let h21 := pos h (eq465 r) rfl
  let h22 := pos h (eq467 r) rfl
  let h23 := pos h (eq468 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1201 r) rfl
  let h26 := pos h (eq1136 r) rfl
  let h27 := pos h (eq1138 r) rfl
  fourTest r.q 2 9 8 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_9_6_up r 2 h4 h5 h6 h7)
    (cut2_8_6_9p r h8 h9 h10)
    (cut2_6_z_8p r 6 h11 h12 h13 h14)
    (cut9_2_z_up r 2 6 h15)
    (cut9_8_z_up r 2 9 h16)
    (cut9_6_z_up r 2 8 h17)
    (cut8_2_9_up r 6 h18)
    (cut8_9_z_up r 9 2 h19)
    (cut8_6_9_up r 8 h20)
    (cut6_2_8_up r 6 h21 h22 h23)
    (cut6_9_8_up r 2 h24 h25)
    (cut6_8_z_9p r 8 h26 h27)

theorem seed14887 (r : Model) : Yes (asgn r) (seeds 14887) :=
  moveClause r 14887 (sparseMask 0x9303ba03bc03d003e207bb07ea07ec07f007f2084a085608730898089a08a008ee08f609260928092c092e0968096e0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq1101 r) rfl
  let h9 := pos h (eq1102 r) rfl
  let h10 := pos h (eq1105 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1015 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq1208 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq478 r) rfl
  let h22 := pos h (eq479 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1144 r) rfl
  fourTest r.q 2 9 8 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_9_7_up r 2 h4 h5 h6 h7)
    (cut2_8_7_9p r h8 h9 h10)
    (cut2_7_z_8p r 7 h11 h12 h13 h14)
    (cut9_2_z_up r 2 7 h15)
    (cut9_8_z_up r 2 9 h16)
    (cut9_7_z_up r 2 8 h17)
    (cut8_2_9_up r 7 h18)
    (cut8_9_z_up r 9 2 h19)
    (cut8_7_9_up r 8 h20)
    (cut7_2_8_up r 7 h21 h22)
    (cut7_9_8_up r 2 h23)
    (cut7_8_z_9p r 8 h24)

theorem seed14888 (r : Model) : Yes (asgn r) (seeds 14888) :=
  moveClause r 14888 (sparseMask 0x9f08730898089a089c08f609260928092a092c096e097d099409960998099c0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq1101 r) rfl
  let h9 := pos h (eq1102 r) rfl
  let h10 := pos h (eq1103 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1228 r) rfl
  let h13 := pos h (eq1229 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fourTest r.q 2 9 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_10_up r 2 h4 h5 h6 h7)
    (cut2_8_10_9p r h8 h9 h10)
    (cut2_10_z_8p r 10 h11 h12 h13 h14)
    (cut9_2_z_10p r 2)
    (cut9_8_z_up r 2 9 h15)
    (cut9_10_z_up r 2 8)
    (cut8_2_9_10p r )
    (cut8_9_z_up r 9 2 h16)
    (cut8_10_9_up r 8)
    (cut10_2_z_up r 8 10)
    (cut10_9_z_up r 8 2)
    (cut10_8_z_up r 8 9)

theorem seed14889 (r : Model) : Yes (asgn r) (seeds 14889) :=
  moveClause r 14889 (sparseMask 0x8b03860388038a038c03e20621064c064e065006520928092a092c092e095009520954098109960998099a09b809ba09bc0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq1173 r) rfl
  let h5 := pos h (eq1174 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq1228 r) rfl
  let h9 := pos h (eq1229 r) rfl
  let h10 := pos h (eq1230 r) rfl
  let h11 := pos h (eq807 r) rfl
  let h12 := pos h (eq808 r) rfl
  let h13 := pos h (eq809 r) rfl
  let h14 := pos h (eq810 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq452 r) rfl
  let h17 := pos h (eq453 r) rfl
  let h18 := pos h (eq454 r) rfl
  let h19 := pos h (eq455 r) rfl
  let h20 := pos h (eq1193 r) rfl
  let h21 := pos h (eq1194 r) rfl
  let h22 := pos h (eq1195 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1247 r) rfl
  fourTest r.q 2 9 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_9_5_up r 2 h4 h5 h6 h7)
    (cut2_10_5_9p r h8 h9 h10)
    (cut2_5_z_10p r 5 h11 h12 h13 h14)
    (cut9_2_z_up r 2 5 h15)
    (cut9_10_z_up r 2 9)
    (cut9_5_z_10p r 2)
    (cut10_2_z_up r 9 5)
    (cut10_9_z_up r 9 2)
    (cut10_5_z_up r 9 10)
    (cut5_2_10_up r 5 h16 h17 h18 h19)
    (cut5_9_10_up r 2 h20 h21 h22)
    (cut5_10_z_9p r 10 h23 h24 h25)

theorem seed14890 (r : Model) : Yes (asgn r) (seeds 14890) :=
  moveClause r 14890 (sparseMask 0x8f03a003a203a403e206ff07260728072a072c0926092a092c092e095c095e098109940998099a09c209c40aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1174 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq1227 r) rfl
  let h9 := pos h (eq1229 r) rfl
  let h10 := pos h (eq1230 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq918 r) rfl
  let h14 := pos h (eq919 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq465 r) rfl
  let h17 := pos h (eq466 r) rfl
  let h18 := pos h (eq467 r) rfl
  let h19 := pos h (eq1199 r) rfl
  let h20 := pos h (eq1200 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1251 r) rfl
  fourTest r.q 2 9 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_9_6_up r 2 h4 h5 h6 h7)
    (cut2_10_6_9p r h8 h9 h10)
    (cut2_6_z_10p r 6 h11 h12 h13 h14)
    (cut9_2_z_up r 2 6 h15)
    (cut9_10_z_up r 2 9)
    (cut9_6_z_10p r 2)
    (cut10_2_z_up r 9 6)
    (cut10_9_z_up r 9 2)
    (cut10_6_z_up r 9 10)
    (cut6_2_10_up r 6 h16 h17 h18)
    (cut6_9_10_up r 2 h19 h20)
    (cut6_10_z_9p r 10 h21 h22)

theorem seed14891 (r : Model) : Yes (asgn r) (seeds 14891) :=
  moveClause r 14891 (sparseMask 0x9303b803ba03e207c707ea07ec07ee07f009260928092c092e0966098109940996099a09ca0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq1227 r) rfl
  let h9 := pos h (eq1228 r) rfl
  let h10 := pos h (eq1230 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1015 r) rfl
  let h13 := pos h (eq1016 r) rfl
  let h14 := pos h (eq1017 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq477 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq1204 r) rfl
  let h19 := pos h (eq1254 r) rfl
  fourTest r.q 2 9 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_9_7_up r 2 h4 h5 h6 h7)
    (cut2_10_7_9p r h8 h9 h10)
    (cut2_7_z_10p r 7 h11 h12 h13 h14)
    (cut9_2_z_up r 2 7 h15)
    (cut9_10_z_up r 2 9)
    (cut9_7_z_10p r 2)
    (cut10_2_z_up r 9 7)
    (cut10_9_z_up r 9 2)
    (cut10_7_z_up r 9 10)
    (cut7_2_10_up r 7 h16 h17)
    (cut7_9_10_up r 2 h18)
    (cut7_10_z_9p r 10 h19)

theorem seed14892 (r : Model) : Yes (asgn r) (seeds 14892) :=
  moveClause r 14892 (sparseMask 0x9703ce03e208790898089a089c089e09260928092a092e09810994099609980aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq1227 r) rfl
  let h9 := pos h (eq1228 r) rfl
  let h10 := pos h (eq1229 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1102 r) rfl
  let h13 := pos h (eq1103 r) rfl
  let h14 := pos h (eq1104 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq488 r) rfl
  fourTest r.q 2 9 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_9_8_up r 2 h4 h5 h6 h7)
    (cut2_10_8_9p r h8 h9 h10)
    (cut2_8_z_10p r 8 h11 h12 h13 h14)
    (cut9_2_z_up r 2 8 h15)
    (cut9_10_z_up r 2 9)
    (cut9_8_z_10p r 2)
    (cut10_2_z_up r 9 8)
    (cut10_9_z_up r 9 2)
    (cut10_8_z_up r 9 10)
    (cut8_2_10_up r 8 h16)
    (cut8_9_10_up r 2)
    (cut8_10_z_9p r 10)

theorem seed14893 (r : Model) : Yes (asgn r) (seeds 14893) :=
  moveClause r 14893 (sparseMask 0x65008e00920093009a009e0186018a02f602fc0308030e03b803ba03bc07b407b807be07c407ea07ec07ee07f007f209740978097c0980098409940996099a099c09ca09cc0ab30c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq78 r) rfl
  let h11 := pos h (eq80 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq1211 r) rfl
  let h22 := pos h (eq1213 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1217 r) rfl
  let h25 := pos h (eq1219 r) rfl
  let h26 := pos h (eq987 r) rfl
  let h27 := pos h (eq989 r) rfl
  let h28 := pos h (eq992 r) rfl
  let h29 := pos h (eq995 r) rfl
  let h30 := pos h (eq477 r) rfl
  let h31 := pos h (eq478 r) rfl
  let h32 := pos h (eq479 r) rfl
  let h33 := pos h (eq1254 r) rfl
  let h34 := pos h (eq1255 r) rfl
  let h35 := pos h (eq196 r) rfl
  let h36 := pos h (eq198 r) rfl
  fourTest r.q 2 10 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_7_up r 2 h4 h5 h6 h7)
    (cut2_0_7_10p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 7)
    (cut10_0_z_up r 2 10)
    (cut10_7_z_up r 2 0)
    (cut0_2_10_7p r h17 h18 h19 h20)
    (cut0_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut0_7_10_up r 0 h26 h27 h28 h29)
    (cut7_2_z_up r 0 7 h30 h31 h32)
    (cut7_10_z_up r 0 2 h33 h34)
    (cut7_0_z_10p r 0 h35 h36)

theorem seed14894 (r : Model) : Yes (asgn r) (seeds 14894) :=
  moveClause r 14894 (sparseMask 0x65008e009200960097009e01a602f602fc0302030e03ce03d00868086c087008760898089a089c089e08a009740978097c09800984099409960998099c09d00ab30c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq76 r) rfl
  let h11 := pos h (eq80 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq1211 r) rfl
  let h22 := pos h (eq1213 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1217 r) rfl
  let h25 := pos h (eq1219 r) rfl
  let h26 := pos h (eq1077 r) rfl
  let h27 := pos h (eq1079 r) rfl
  let h28 := pos h (eq1081 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq488 r) rfl
  let h31 := pos h (eq489 r) rfl
  let h32 := pos h (eq1257 r) rfl
  let h33 := pos h (eq212 r) rfl
  fourTest r.q 2 10 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_8_up r 2 h4 h5 h6 h7)
    (cut2_0_8_10p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 0 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 8)
    (cut10_0_z_up r 2 10)
    (cut10_8_z_up r 2 0)
    (cut0_2_10_8p r h17 h18 h19 h20)
    (cut0_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut0_8_10_up r 0 h26 h27 h28 h29)
    (cut8_2_z_up r 0 8 h30 h31)
    (cut8_10_z_up r 0 2 h32)
    (cut8_0_z_10p r 0 h33)

theorem seed14895 (r : Model) : Yes (asgn r) (seeds 14895) :=
  moveClause r 14895 (sparseMask 0x65008e00920096009a009b02f602fc0302030803e2090009040908090c09260928092a092c092e09740978097c09800984099409960998099a0ab30c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1230 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq76 r) rfl
  let h11 := pos h (eq78 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq389 r) rfl
  let h21 := pos h (eq1211 r) rfl
  let h22 := pos h (eq1213 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1217 r) rfl
  let h25 := pos h (eq1219 r) rfl
  let h26 := pos h (eq1153 r) rfl
  let h27 := pos h (eq1155 r) rfl
  let h28 := pos h (eq1157 r) rfl
  let h29 := pos h (eq1159 r) rfl
  let h30 := pos h (eq498 r) rfl
  fourTest r.q 2 10 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_9_up r 2 h4 h5 h6 h7)
    (cut2_0_9_10p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 9)
    (cut10_0_z_up r 2 10)
    (cut10_9_z_up r 2 0)
    (cut0_2_10_9p r h17 h18 h19 h20)
    (cut0_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut0_9_10_up r 0 h26 h27 h28 h29)
    (cut9_2_z_up r 0 9 h30)
    (cut9_10_z_up r 0 2)
    (cut9_0_z_10p r 0)

theorem seed14896 (r : Model) : Yes (asgn r) (seeds 14896) :=
  moveClause r 14896 (sparseMask 0x8b01fd021a021c021e02200278027a027c027e0328032a032c032e03860388038a038c038e063406360638063a064c064e0650065206540988098a098c098e099009960998099a099c09b809ba09bc09be0a1d0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq1228 r) rfl
  let h5 := pos h (eq1229 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq270 r) rfl
  let h9 := pos h (eq271 r) rfl
  let h10 := pos h (eq272 r) rfl
  let h11 := pos h (eq273 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq405 r) rfl
  let h18 := pos h (eq406 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq1221 r) rfl
  let h22 := pos h (eq1222 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1224 r) rfl
  let h25 := pos h (eq1225 r) rfl
  let h26 := pos h (eq795 r) rfl
  let h27 := pos h (eq796 r) rfl
  let h28 := pos h (eq797 r) rfl
  let h29 := pos h (eq798 r) rfl
  let h30 := pos h (eq452 r) rfl
  let h31 := pos h (eq453 r) rfl
  let h32 := pos h (eq454 r) rfl
  let h33 := pos h (eq455 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq1245 r) rfl
  let h36 := pos h (eq1246 r) rfl
  let h37 := pos h (eq1247 r) rfl
  let h38 := pos h (eq1248 r) rfl
  let h39 := pos h (eq317 r) rfl
  let h40 := pos h (eq318 r) rfl
  let h41 := pos h (eq319 r) rfl
  let h42 := pos h (eq320 r) rfl
  fourTest r.q 2 10 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_5_up r 2 h4 h5 h6 h7)
    (cut2_1_5_10p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 1 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 5)
    (cut10_1_z_up r 2 10)
    (cut10_5_z_up r 2 1)
    (cut1_2_10_5p r h17 h18 h19 h20)
    (cut1_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut1_5_10_up r 1 h26 h27 h28 h29)
    (cut5_2_z_up r 1 5 h30 h31 h32 h33 h34)
    (cut5_10_z_up r 1 2 h35 h36 h37 h38)
    (cut5_1_z_10p r 1 h39 h40 h41 h42)

theorem seed14897 (r : Model) : Yes (asgn r) (seeds 14897) :=
  moveClause r 14897 (sparseMask 0x8f01fd0218021c021e02200292029402960326032a032c032e03a003a203a403a6071007120714071607260728072a072c072e0988098a098c098e099009940998099a099c09c209c409c60a2b0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1229 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq271 r) rfl
  let h10 := pos h (eq272 r) rfl
  let h11 := pos h (eq273 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq406 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq1221 r) rfl
  let h22 := pos h (eq1222 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1224 r) rfl
  let h25 := pos h (eq1225 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq465 r) rfl
  let h31 := pos h (eq466 r) rfl
  let h32 := pos h (eq467 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq1250 r) rfl
  let h35 := pos h (eq1251 r) rfl
  let h36 := pos h (eq1252 r) rfl
  let h37 := pos h (eq330 r) rfl
  let h38 := pos h (eq331 r) rfl
  let h39 := pos h (eq332 r) rfl
  fourTest r.q 2 10 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_6_up r 2 h4 h5 h6 h7)
    (cut2_1_6_10p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 1 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 6)
    (cut10_1_z_up r 2 10)
    (cut10_6_z_up r 2 1)
    (cut1_2_10_6p r h17 h18 h19 h20)
    (cut1_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut1_6_10_up r 1 h26 h27 h28 h29)
    (cut6_2_z_up r 1 6 h30 h31 h32 h33)
    (cut6_10_z_up r 1 2 h34 h35 h36)
    (cut6_1_z_10p r 1 h37 h38 h39)

theorem seed14898 (r : Model) : Yes (asgn r) (seeds 14898) :=
  moveClause r 14898 (sparseMask 0x9301fd0218021a021e022002aa02ac03260328032c032e03b803ba03bc07d607d807da07dc07ea07ec07ee07f007f20988098a098c098e099009940996099a099c09ca09cc0a370ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq270 r) rfl
  let h10 := pos h (eq272 r) rfl
  let h11 := pos h (eq273 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq1221 r) rfl
  let h22 := pos h (eq1222 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1224 r) rfl
  let h25 := pos h (eq1225 r) rfl
  let h26 := pos h (eq1004 r) rfl
  let h27 := pos h (eq1005 r) rfl
  let h28 := pos h (eq1006 r) rfl
  let h29 := pos h (eq1007 r) rfl
  let h30 := pos h (eq477 r) rfl
  let h31 := pos h (eq478 r) rfl
  let h32 := pos h (eq479 r) rfl
  let h33 := pos h (eq1254 r) rfl
  let h34 := pos h (eq1255 r) rfl
  let h35 := pos h (eq342 r) rfl
  let h36 := pos h (eq343 r) rfl
  fourTest r.q 2 10 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_7_up r 2 h4 h5 h6 h7)
    (cut2_1_7_10p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 1 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 7)
    (cut10_1_z_up r 2 10)
    (cut10_7_z_up r 2 1)
    (cut1_2_10_7p r h17 h18 h19 h20)
    (cut1_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut1_7_10_up r 1 h26 h27 h28 h29)
    (cut7_2_z_up r 1 7 h30 h31 h32)
    (cut7_10_z_up r 1 2 h33 h34)
    (cut7_1_z_10p r 1 h35 h36)

theorem seed14899 (r : Model) : Yes (asgn r) (seeds 14899) :=
  moveClause r 14899 (sparseMask 0x9701fd0218021a021c022002c003260328032a032e03ce03d008860888088a088c0898089a089c089e08a00988098a098c098e0990099409960998099c09d00a410ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq270 r) rfl
  let h10 := pos h (eq271 r) rfl
  let h11 := pos h (eq273 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq1221 r) rfl
  let h22 := pos h (eq1222 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1224 r) rfl
  let h25 := pos h (eq1225 r) rfl
  let h26 := pos h (eq1092 r) rfl
  let h27 := pos h (eq1093 r) rfl
  let h28 := pos h (eq1094 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq488 r) rfl
  let h31 := pos h (eq489 r) rfl
  let h32 := pos h (eq1257 r) rfl
  let h33 := pos h (eq353 r) rfl
  fourTest r.q 2 10 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_8_up r 2 h4 h5 h6 h7)
    (cut2_1_8_10p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 1 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 8)
    (cut10_1_z_up r 2 10)
    (cut10_8_z_up r 2 1)
    (cut1_2_10_8p r h17 h18 h19 h20)
    (cut1_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut1_8_10_up r 1 h26 h27 h28 h29)
    (cut8_2_z_up r 1 8 h30 h31)
    (cut8_10_z_up r 1 2 h32)
    (cut8_1_z_10p r 1 h33)

theorem seed14900 (r : Model) : Yes (asgn r) (seeds 14900) :=
  moveClause r 14900 (sparseMask 0x8b034a034c034e035003860388038a038c038e041f0452045404560458048e049004920494064c064e065006520654066406660668066a09960998099a099c09a009a209a409a609a809b809ba09bc09be0ab30aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq1228 r) rfl
  let h5 := pos h (eq1229 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq554 r) rfl
  let h9 := pos h (eq555 r) rfl
  let h10 := pos h (eq556 r) rfl
  let h11 := pos h (eq557 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq422 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq819 r) rfl
  let h27 := pos h (eq820 r) rfl
  let h28 := pos h (eq821 r) rfl
  let h29 := pos h (eq822 r) rfl
  let h30 := pos h (eq452 r) rfl
  let h31 := pos h (eq453 r) rfl
  let h32 := pos h (eq454 r) rfl
  let h33 := pos h (eq455 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq1245 r) rfl
  let h36 := pos h (eq1246 r) rfl
  let h37 := pos h (eq1247 r) rfl
  let h38 := pos h (eq1248 r) rfl
  let h39 := pos h (eq584 r) rfl
  let h40 := pos h (eq585 r) rfl
  let h41 := pos h (eq586 r) rfl
  let h42 := pos h (eq587 r) rfl
  fourTest r.q 2 10 3 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_5_up r 2 h4 h5 h6 h7)
    (cut2_3_5_10p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 3 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 5)
    (cut10_3_z_up r 2 10)
    (cut10_5_z_up r 2 3)
    (cut3_2_10_5p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut3_5_10_up r 3 h26 h27 h28 h29)
    (cut5_2_z_up r 3 5 h30 h31 h32 h33 h34)
    (cut5_10_z_up r 3 2 h35 h36 h37 h38)
    (cut5_3_z_10p r 3 h39 h40 h41 h42)

theorem seed14901 (r : Model) : Yes (asgn r) (seeds 14901) :=
  moveClause r 14901 (sparseMask 0x8f0348034c034e035003a003a203a403a6041f045004540456045804a804aa04ac07260728072a072c072e073c073e0740074209940998099a099c09a009a209a409a609a809c209c409c60ab30af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1229 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq555 r) rfl
  let h10 := pos h (eq556 r) rfl
  let h11 := pos h (eq557 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq930 r) rfl
  let h30 := pos h (eq465 r) rfl
  let h31 := pos h (eq466 r) rfl
  let h32 := pos h (eq467 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq1250 r) rfl
  let h35 := pos h (eq1251 r) rfl
  let h36 := pos h (eq1252 r) rfl
  let h37 := pos h (eq597 r) rfl
  let h38 := pos h (eq598 r) rfl
  let h39 := pos h (eq599 r) rfl
  fourTest r.q 2 10 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_6_up r 2 h4 h5 h6 h7)
    (cut2_3_6_10p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 3 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 6)
    (cut10_3_z_up r 2 10)
    (cut10_6_z_up r 2 3)
    (cut3_2_10_6p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut3_6_10_up r 3 h26 h27 h28 h29)
    (cut6_2_z_up r 3 6 h30 h31 h32 h33)
    (cut6_10_z_up r 3 2 h34 h35 h36)
    (cut6_3_z_10p r 3 h37 h38 h39)

theorem seed14902 (r : Model) : Yes (asgn r) (seeds 14902) :=
  moveClause r 14902 (sparseMask 0x930348034a034e035003b803ba03bc041f045004520456045804c004c207ea07ec07ee07f007f207fe08000802080409940996099a099c09a009a209a409a609a809ca09cc0ab30b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq554 r) rfl
  let h10 := pos h (eq556 r) rfl
  let h11 := pos h (eq557 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq1024 r) rfl
  let h27 := pos h (eq1025 r) rfl
  let h28 := pos h (eq1026 r) rfl
  let h29 := pos h (eq1027 r) rfl
  let h30 := pos h (eq477 r) rfl
  let h31 := pos h (eq478 r) rfl
  let h32 := pos h (eq479 r) rfl
  let h33 := pos h (eq1254 r) rfl
  let h34 := pos h (eq1255 r) rfl
  let h35 := pos h (eq609 r) rfl
  let h36 := pos h (eq610 r) rfl
  fourTest r.q 2 10 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_7_up r 2 h4 h5 h6 h7)
    (cut2_3_7_10p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 3 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 7)
    (cut10_3_z_up r 2 10)
    (cut10_7_z_up r 2 3)
    (cut3_2_10_7p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut3_7_10_up r 3 h26 h27 h28 h29)
    (cut7_2_z_up r 3 7 h30 h31 h32)
    (cut7_10_z_up r 3 2 h33 h34)
    (cut7_3_z_10p r 3 h35 h36)

theorem seed14903 (r : Model) : Yes (asgn r) (seeds 14903) :=
  moveClause r 14903 (sparseMask 0x970348034a034c035003ce03d0041f045004520454045804d60898089a089c089e08a008aa08ac08ae08b0099409960998099c09a009a209a409a609a809d00ab30b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq554 r) rfl
  let h10 := pos h (eq555 r) rfl
  let h11 := pos h (eq557 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq1110 r) rfl
  let h27 := pos h (eq1111 r) rfl
  let h28 := pos h (eq1112 r) rfl
  let h29 := pos h (eq1113 r) rfl
  let h30 := pos h (eq488 r) rfl
  let h31 := pos h (eq489 r) rfl
  let h32 := pos h (eq1257 r) rfl
  let h33 := pos h (eq620 r) rfl
  fourTest r.q 2 10 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_8_up r 2 h4 h5 h6 h7)
    (cut2_3_8_10p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 8)
    (cut10_3_z_up r 2 10)
    (cut10_8_z_up r 2 3)
    (cut3_2_10_8p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut3_8_10_up r 3 h26 h27 h28 h29)
    (cut8_2_z_up r 3 8 h30 h31)
    (cut8_10_z_up r 3 2 h32)
    (cut8_3_z_10p r 3 h33)

theorem seed14904 (r : Model) : Yes (asgn r) (seeds 14904) :=
  moveClause r 14904 (sparseMask 0x9b0348034a034c034e03e2041f045004520454045609260928092a092c092e093409360938093a099409960998099a09a009a209a409a609a80ab30b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1230 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq554 r) rfl
  let h10 := pos h (eq555 r) rfl
  let h11 := pos h (eq556 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq424 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq1179 r) rfl
  let h27 := pos h (eq1180 r) rfl
  let h28 := pos h (eq1181 r) rfl
  let h29 := pos h (eq1182 r) rfl
  let h30 := pos h (eq498 r) rfl
  fourTest r.q 2 10 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_9_up r 2 h4 h5 h6 h7)
    (cut2_3_9_10p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 9)
    (cut10_3_z_up r 2 10)
    (cut10_9_z_up r 2 3)
    (cut3_2_10_9p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut3_9_10_up r 3 h26 h27 h28 h29)
    (cut9_2_z_up r 3 9 h30)
    (cut9_10_z_up r 3 2)
    (cut9_3_z_10p r 3)

theorem seed14905 (r : Model) : Yes (asgn r) (seeds 14905) :=
  moveClause r 14905 (sparseMask 0x8b036c036e0370037203860388038a038c038e0527055a055c055e05600590059205940596064c064e065006520654067c067e0680068209960998099a099c09ac09ae09b009b209b409b809ba09bc09be0ab30b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq1228 r) rfl
  let h5 := pos h (eq1229 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq686 r) rfl
  let h9 := pos h (eq687 r) rfl
  let h10 := pos h (eq688 r) rfl
  let h11 := pos h (eq689 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq439 r) rfl
  let h18 := pos h (eq440 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq1239 r) rfl
  let h22 := pos h (eq1240 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq831 r) rfl
  let h27 := pos h (eq832 r) rfl
  let h28 := pos h (eq833 r) rfl
  let h29 := pos h (eq834 r) rfl
  let h30 := pos h (eq452 r) rfl
  let h31 := pos h (eq453 r) rfl
  let h32 := pos h (eq454 r) rfl
  let h33 := pos h (eq455 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq1245 r) rfl
  let h36 := pos h (eq1246 r) rfl
  let h37 := pos h (eq1247 r) rfl
  let h38 := pos h (eq1248 r) rfl
  let h39 := pos h (eq713 r) rfl
  let h40 := pos h (eq714 r) rfl
  let h41 := pos h (eq715 r) rfl
  let h42 := pos h (eq716 r) rfl
  fourTest r.q 2 10 4 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_5_up r 2 h4 h5 h6 h7)
    (cut2_4_5_10p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 4 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 5)
    (cut10_4_z_up r 2 10)
    (cut10_5_z_up r 2 4)
    (cut4_2_10_5p r h17 h18 h19 h20)
    (cut4_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut4_5_10_up r 4 h26 h27 h28 h29)
    (cut5_2_z_up r 4 5 h30 h31 h32 h33 h34)
    (cut5_10_z_up r 4 2 h35 h36 h37 h38)
    (cut5_4_z_10p r 4 h39 h40 h41 h42)

theorem seed14906 (r : Model) : Yes (asgn r) (seeds 14906) :=
  moveClause r 14906 (sparseMask 0x8f036a036e0370037203a003a203a403a605270558055c055e056005aa05ac05ae07260728072a072c072e075207540756075809940998099a099c09ac09ae09b009b209b409c209c409c60ab30b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1229 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq687 r) rfl
  let h10 := pos h (eq688 r) rfl
  let h11 := pos h (eq689 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq440 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq1239 r) rfl
  let h22 := pos h (eq1240 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq465 r) rfl
  let h31 := pos h (eq466 r) rfl
  let h32 := pos h (eq467 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq1250 r) rfl
  let h35 := pos h (eq1251 r) rfl
  let h36 := pos h (eq1252 r) rfl
  let h37 := pos h (eq726 r) rfl
  let h38 := pos h (eq727 r) rfl
  let h39 := pos h (eq728 r) rfl
  fourTest r.q 2 10 4 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_6_up r 2 h4 h5 h6 h7)
    (cut2_4_6_10p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 4 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 6)
    (cut10_4_z_up r 2 10)
    (cut10_6_z_up r 2 4)
    (cut4_2_10_6p r h17 h18 h19 h20)
    (cut4_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut4_6_10_up r 4 h26 h27 h28 h29)
    (cut6_2_z_up r 4 6 h30 h31 h32 h33)
    (cut6_10_z_up r 4 2 h34 h35 h36)
    (cut6_4_z_10p r 4 h37 h38 h39)

theorem seed14907 (r : Model) : Yes (asgn r) (seeds 14907) :=
  moveClause r 14907 (sparseMask 0x93036a036c0370037203b803ba03bc05270558055a055e056005c205c407ea07ec07ee07f007f2081208140816081809940996099a099c09ac09ae09b009b209b409ca09cc0ab30b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq688 r) rfl
  let h11 := pos h (eq689 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq1239 r) rfl
  let h22 := pos h (eq1240 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq1034 r) rfl
  let h27 := pos h (eq1035 r) rfl
  let h28 := pos h (eq1036 r) rfl
  let h29 := pos h (eq1037 r) rfl
  let h30 := pos h (eq477 r) rfl
  let h31 := pos h (eq478 r) rfl
  let h32 := pos h (eq479 r) rfl
  let h33 := pos h (eq1254 r) rfl
  let h34 := pos h (eq1255 r) rfl
  let h35 := pos h (eq738 r) rfl
  let h36 := pos h (eq739 r) rfl
  fourTest r.q 2 10 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_7_up r 2 h4 h5 h6 h7)
    (cut2_4_7_10p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 4 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 7)
    (cut10_4_z_up r 2 10)
    (cut10_7_z_up r 2 4)
    (cut4_2_10_7p r h17 h18 h19 h20)
    (cut4_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut4_7_10_up r 4 h26 h27 h28 h29)
    (cut7_2_z_up r 4 7 h30 h31 h32)
    (cut7_10_z_up r 4 2 h33 h34)
    (cut7_4_z_10p r 4 h35 h36)

theorem seed14908 (r : Model) : Yes (asgn r) (seeds 14908) :=
  moveClause r 14908 (sparseMask 0x97036a036c036e037203ce03d005270558055a055c056005d80898089a089c089e08a008bc08be08c008c2099409960998099c09ac09ae09b009b209b409d00ab30b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq687 r) rfl
  let h11 := pos h (eq689 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq440 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq1239 r) rfl
  let h22 := pos h (eq1240 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq1119 r) rfl
  let h27 := pos h (eq1120 r) rfl
  let h28 := pos h (eq1121 r) rfl
  let h29 := pos h (eq1122 r) rfl
  let h30 := pos h (eq488 r) rfl
  let h31 := pos h (eq489 r) rfl
  let h32 := pos h (eq1257 r) rfl
  let h33 := pos h (eq749 r) rfl
  fourTest r.q 2 10 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_8_up r 2 h4 h5 h6 h7)
    (cut2_4_8_10p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 8)
    (cut10_4_z_up r 2 10)
    (cut10_8_z_up r 2 4)
    (cut4_2_10_8p r h17 h18 h19 h20)
    (cut4_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut4_8_10_up r 4 h26 h27 h28 h29)
    (cut8_2_z_up r 4 8 h30 h31)
    (cut8_10_z_up r 4 2 h32)
    (cut8_4_z_10p r 4 h33)

theorem seed14909 (r : Model) : Yes (asgn r) (seeds 14909) :=
  moveClause r 14909 (sparseMask 0x9b036a036c036e037003e205270558055a055c055e09260928092a092c092e0942094409460948099409960998099a09ac09ae09b009b209b40ab30b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1230 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq687 r) rfl
  let h11 := pos h (eq688 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq440 r) rfl
  let h20 := pos h (eq441 r) rfl
  let h21 := pos h (eq1239 r) rfl
  let h22 := pos h (eq1240 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq1186 r) rfl
  let h27 := pos h (eq1187 r) rfl
  let h28 := pos h (eq1188 r) rfl
  let h29 := pos h (eq1189 r) rfl
  let h30 := pos h (eq498 r) rfl
  fourTest r.q 2 10 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_9_up r 2 h4 h5 h6 h7)
    (cut2_4_9_10p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut10_2_z_up r 2 9)
    (cut10_4_z_up r 2 10)
    (cut10_9_z_up r 2 4)
    (cut4_2_10_9p r h17 h18 h19 h20)
    (cut4_10_z_up r 10 2 h21 h22 h23 h24 h25)
    (cut4_9_10_up r 4 h26 h27 h28 h29)
    (cut9_2_z_up r 4 9 h30)
    (cut9_10_z_up r 4 2)
    (cut9_4_z_10p r 4)

theorem seed14910 (r : Model) : Yes (asgn r) (seeds 14910) :=
  moveClause r 14910 (sparseMask 0x8f0388038a038c03a003a203a403a60621064e0650065206940696069806e70728072a072c072e0768076a076c09940998099a099c09b809ba09bc09be09c209c409c60ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1229 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq808 r) rfl
  let h9 := pos h (eq809 r) rfl
  let h10 := pos h (eq810 r) rfl
  let h11 := pos h (eq917 r) rfl
  let h12 := pos h (eq918 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq453 r) rfl
  let h16 := pos h (eq454 r) rfl
  let h17 := pos h (eq455 r) rfl
  let h18 := pos h (eq1245 r) rfl
  let h19 := pos h (eq1246 r) rfl
  let h20 := pos h (eq1247 r) rfl
  let h21 := pos h (eq1248 r) rfl
  let h22 := pos h (eq949 r) rfl
  let h23 := pos h (eq950 r) rfl
  let h24 := pos h (eq951 r) rfl
  let h25 := pos h (eq465 r) rfl
  let h26 := pos h (eq466 r) rfl
  let h27 := pos h (eq467 r) rfl
  let h28 := pos h (eq468 r) rfl
  let h29 := pos h (eq1250 r) rfl
  let h30 := pos h (eq1251 r) rfl
  let h31 := pos h (eq1252 r) rfl
  let h32 := pos h (eq843 r) rfl
  let h33 := pos h (eq844 r) rfl
  let h34 := pos h (eq845 r) rfl
  fourTest r.q 2 10 5 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_6_up r 2 h4 h5 h6 h7)
    (cut2_5_6_10p r h8 h9 h10)
    (cut2_6_z_5p r 6 h11 h12 h13 h14)
    (cut10_2_z_up r 2 6)
    (cut10_5_z_up r 2 10)
    (cut10_6_z_up r 2 5)
    (cut5_2_10_6p r h15 h16 h17)
    (cut5_10_z_up r 10 2 h18 h19 h20 h21)
    (cut5_6_10_up r 5 h22 h23 h24)
    (cut6_2_z_up r 5 6 h25 h26 h27 h28)
    (cut6_10_z_up r 5 2 h29 h30 h31)
    (cut6_5_z_10p r 5 h32 h33 h34)

theorem seed14911 (r : Model) : Yes (asgn r) (seeds 14911) :=
  moveClause r 14911 (sparseMask 0x930386038a038c03b803ba03bc0621064c0650065206aa06ac07b107ec07ee07f007f208260828082a09940996099a099c09b809ba09bc09be09ca09cc0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq807 r) rfl
  let h9 := pos h (eq809 r) rfl
  let h10 := pos h (eq810 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq454 r) rfl
  let h17 := pos h (eq455 r) rfl
  let h18 := pos h (eq1245 r) rfl
  let h19 := pos h (eq1246 r) rfl
  let h20 := pos h (eq1247 r) rfl
  let h21 := pos h (eq1248 r) rfl
  let h22 := pos h (eq1044 r) rfl
  let h23 := pos h (eq1045 r) rfl
  let h24 := pos h (eq1046 r) rfl
  let h25 := pos h (eq477 r) rfl
  let h26 := pos h (eq478 r) rfl
  let h27 := pos h (eq479 r) rfl
  let h28 := pos h (eq1254 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq854 r) rfl
  let h31 := pos h (eq855 r) rfl
  fourTest r.q 2 10 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_7_up r 2 h4 h5 h6 h7)
    (cut2_5_7_10p r h8 h9 h10)
    (cut2_7_z_5p r 7 h11 h12 h13 h14)
    (cut10_2_z_up r 2 7)
    (cut10_5_z_up r 2 10)
    (cut10_7_z_up r 2 5)
    (cut5_2_10_7p r h15 h16 h17)
    (cut5_10_z_up r 10 2 h18 h19 h20 h21)
    (cut5_7_10_up r 5 h22 h23 h24)
    (cut7_2_z_up r 5 7 h25 h26 h27)
    (cut7_10_z_up r 5 2 h28 h29)
    (cut7_5_z_10p r 5 h30 h31)

theorem seed14912 (r : Model) : Yes (asgn r) (seeds 14912) :=
  moveClause r 14912 (sparseMask 0x9703860388038c03ce03d00621064c064e065206be0865089a089c089e08a008ce08d008d2099409960998099c09b809ba09bc09be09d00ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq807 r) rfl
  let h9 := pos h (eq808 r) rfl
  let h10 := pos h (eq810 r) rfl
  let h11 := pos h (eq1102 r) rfl
  let h12 := pos h (eq1103 r) rfl
  let h13 := pos h (eq1104 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq455 r) rfl
  let h18 := pos h (eq1245 r) rfl
  let h19 := pos h (eq1246 r) rfl
  let h20 := pos h (eq1247 r) rfl
  let h21 := pos h (eq1248 r) rfl
  let h22 := pos h (eq1128 r) rfl
  let h23 := pos h (eq1129 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq488 r) rfl
  let h26 := pos h (eq489 r) rfl
  let h27 := pos h (eq1257 r) rfl
  let h28 := pos h (eq864 r) rfl
  fourTest r.q 2 10 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_8_up r 2 h4 h5 h6 h7)
    (cut2_5_8_10p r h8 h9 h10)
    (cut2_8_z_5p r 8 h11 h12 h13 h14)
    (cut10_2_z_up r 2 8)
    (cut10_5_z_up r 2 10)
    (cut10_8_z_up r 2 5)
    (cut5_2_10_8p r h15 h16 h17)
    (cut5_10_z_up r 10 2 h18 h19 h20 h21)
    (cut5_8_10_up r 5 h22 h23 h24)
    (cut8_2_z_up r 5 8 h25 h26)
    (cut8_10_z_up r 5 2 h27)
    (cut8_5_z_10p r 5 h28)

theorem seed14913 (r : Model) : Yes (asgn r) (seeds 14913) :=
  moveClause r 14913 (sparseMask 0x9b03860388038a03e20621064c064e065008fd0928092a092c092e095009520954099409960998099a09b809ba09bc09be0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1230 r) rfl
  let h8 := pos h (eq807 r) rfl
  let h9 := pos h (eq808 r) rfl
  let h10 := pos h (eq809 r) rfl
  let h11 := pos h (eq1173 r) rfl
  let h12 := pos h (eq1174 r) rfl
  let h13 := pos h (eq1175 r) rfl
  let h14 := pos h (eq1176 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq454 r) rfl
  let h18 := pos h (eq1245 r) rfl
  let h19 := pos h (eq1246 r) rfl
  let h20 := pos h (eq1247 r) rfl
  let h21 := pos h (eq1248 r) rfl
  let h22 := pos h (eq1193 r) rfl
  let h23 := pos h (eq1194 r) rfl
  let h24 := pos h (eq1195 r) rfl
  let h25 := pos h (eq498 r) rfl
  fourTest r.q 2 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_9_up r 2 h4 h5 h6 h7)
    (cut2_5_9_10p r h8 h9 h10)
    (cut2_9_z_5p r 9 h11 h12 h13 h14)
    (cut10_2_z_up r 2 9)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut5_2_10_9p r h15 h16 h17)
    (cut5_10_z_up r 10 2 h18 h19 h20 h21)
    (cut5_9_10_up r 5 h22 h23 h24)
    (cut9_2_z_up r 5 9 h25)
    (cut9_10_z_up r 5 2)
    (cut9_5_z_10p r 5)

theorem seed14914 (r : Model) : Yes (asgn r) (seeds 14914) :=
  moveClause r 14914 (sparseMask 0x9303a203a403b803ba03bc06ff0726072a072c077c077e07b507ea07ee07f007f20838083a09940996099a099c09c209c409c609ca09cc0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq916 r) rfl
  let h9 := pos h (eq918 r) rfl
  let h10 := pos h (eq919 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq466 r) rfl
  let h16 := pos h (eq467 r) rfl
  let h17 := pos h (eq1250 r) rfl
  let h18 := pos h (eq1251 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1053 r) rfl
  let h21 := pos h (eq1054 r) rfl
  let h22 := pos h (eq477 r) rfl
  let h23 := pos h (eq478 r) rfl
  let h24 := pos h (eq479 r) rfl
  let h25 := pos h (eq1254 r) rfl
  let h26 := pos h (eq1255 r) rfl
  let h27 := pos h (eq959 r) rfl
  let h28 := pos h (eq960 r) rfl
  fourTest r.q 2 10 6 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_7_up r 2 h4 h5 h6 h7)
    (cut2_6_7_10p r h8 h9 h10)
    (cut2_7_z_6p r 7 h11 h12 h13 h14)
    (cut10_2_z_up r 2 7)
    (cut10_6_z_up r 2 10)
    (cut10_7_z_up r 2 6)
    (cut6_2_10_7p r h15 h16)
    (cut6_10_z_up r 10 2 h17 h18 h19)
    (cut6_7_10_up r 6 h20 h21)
    (cut7_2_z_up r 6 7 h22 h23 h24)
    (cut7_10_z_up r 6 2 h25 h26)
    (cut7_6_z_10p r 6 h27 h28)

theorem seed14915 (r : Model) : Yes (asgn r) (seeds 14915) :=
  moveClause r 14915 (sparseMask 0x9703a003a403ce03d006ff07260728072c078e08690898089c089e08a008de08e0099409960998099c09c209c409c609d00ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq916 r) rfl
  let h9 := pos h (eq917 r) rfl
  let h10 := pos h (eq919 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1103 r) rfl
  let h13 := pos h (eq1104 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq467 r) rfl
  let h17 := pos h (eq1250 r) rfl
  let h18 := pos h (eq1251 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1136 r) rfl
  let h21 := pos h (eq1137 r) rfl
  let h22 := pos h (eq488 r) rfl
  let h23 := pos h (eq489 r) rfl
  let h24 := pos h (eq1257 r) rfl
  let h25 := pos h (eq968 r) rfl
  fourTest r.q 2 10 6 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_8_up r 2 h4 h5 h6 h7)
    (cut2_6_8_10p r h8 h9 h10)
    (cut2_8_z_6p r 8 h11 h12 h13 h14)
    (cut10_2_z_up r 2 8)
    (cut10_6_z_up r 2 10)
    (cut10_8_z_up r 2 6)
    (cut6_2_10_8p r h15 h16)
    (cut6_10_z_up r 10 2 h17 h18 h19)
    (cut6_8_10_up r 6 h20 h21)
    (cut8_2_z_up r 6 8 h22 h23)
    (cut8_10_z_up r 6 2 h24)
    (cut8_6_z_10p r 6 h25)

theorem seed14916 (r : Model) : Yes (asgn r) (seeds 14916) :=
  moveClause r 14916 (sparseMask 0x9b03a003a203e206ff07260728072a09010926092a092c092e095c095e099409960998099a09c209c409c60ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1230 r) rfl
  let h8 := pos h (eq916 r) rfl
  let h9 := pos h (eq917 r) rfl
  let h10 := pos h (eq918 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1174 r) rfl
  let h13 := pos h (eq1175 r) rfl
  let h14 := pos h (eq1176 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq466 r) rfl
  let h17 := pos h (eq1250 r) rfl
  let h18 := pos h (eq1251 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1199 r) rfl
  let h21 := pos h (eq1200 r) rfl
  let h22 := pos h (eq498 r) rfl
  fourTest r.q 2 10 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_9_up r 2 h4 h5 h6 h7)
    (cut2_6_9_10p r h8 h9 h10)
    (cut2_9_z_6p r 9 h11 h12 h13 h14)
    (cut10_2_z_up r 2 9)
    (cut10_6_z_up r 2 10)
    (cut10_9_z_up r 2 6)
    (cut6_2_10_9p r h15 h16)
    (cut6_10_z_up r 10 2 h17 h18 h19)
    (cut6_9_10_up r 6 h20 h21)
    (cut9_2_z_up r 6 9 h22)
    (cut9_10_z_up r 6 2)
    (cut9_6_z_10p r 6)

theorem seed14917 (r : Model) : Yes (asgn r) (seeds 14917) :=
  moveClause r 14917 (sparseMask 0x8b0386038a038c038e03b803ba060f064c06500652065406aa06ac07c707ec07ee07f008260828082a09960998099a099c09b809bc09be09ca09cc0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq1228 r) rfl
  let h5 := pos h (eq1229 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq1015 r) rfl
  let h9 := pos h (eq1016 r) rfl
  let h10 := pos h (eq1017 r) rfl
  let h11 := pos h (eq807 r) rfl
  let h12 := pos h (eq809 r) rfl
  let h13 := pos h (eq810 r) rfl
  let h14 := pos h (eq811 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq478 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq854 r) rfl
  let h20 := pos h (eq855 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq454 r) rfl
  let h23 := pos h (eq455 r) rfl
  let h24 := pos h (eq456 r) rfl
  let h25 := pos h (eq1245 r) rfl
  let h26 := pos h (eq1247 r) rfl
  let h27 := pos h (eq1248 r) rfl
  let h28 := pos h (eq1044 r) rfl
  let h29 := pos h (eq1045 r) rfl
  let h30 := pos h (eq1046 r) rfl
  fourTest r.q 2 10 7 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_10_5_up r 2 h4 h5 h6 h7)
    (cut2_7_5_10p r h8 h9 h10)
    (cut2_5_z_7p r 5 h11 h12 h13 h14)
    (cut10_2_z_up r 2 5)
    (cut10_7_z_up r 2 10)
    (cut10_5_z_up r 2 7)
    (cut7_2_10_up r 5 h15 h16)
    (cut7_10_z_up r 10 2 h17 h18)
    (cut7_5_10_up r 7 h19 h20)
    (cut5_2_7_up r 5 h21 h22 h23 h24)
    (cut5_10_7_up r 2 h25 h26 h27)
    (cut5_7_z_10p r 7 h28 h29 h30)

theorem seed14918 (r : Model) : Yes (asgn r) (seeds 14918) :=
  moveClause r 14918 (sparseMask 0x8f03a203a403a603b803ba06ed0726072a072c072e077c077e07c707ea07ee07f00838083a09940998099a099c09c409c609ca09cc0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1229 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1016 r) rfl
  let h10 := pos h (eq1017 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq918 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq478 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq959 r) rfl
  let h20 := pos h (eq960 r) rfl
  let h21 := pos h (eq466 r) rfl
  let h22 := pos h (eq467 r) rfl
  let h23 := pos h (eq468 r) rfl
  let h24 := pos h (eq1251 r) rfl
  let h25 := pos h (eq1252 r) rfl
  let h26 := pos h (eq1053 r) rfl
  let h27 := pos h (eq1054 r) rfl
  fourTest r.q 2 10 7 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_10_6_up r 2 h4 h5 h6 h7)
    (cut2_7_6_10p r h8 h9 h10)
    (cut2_6_z_7p r 6 h11 h12 h13 h14)
    (cut10_2_z_up r 2 6)
    (cut10_7_z_up r 2 10)
    (cut10_6_z_up r 2 7)
    (cut7_2_10_up r 6 h15 h16)
    (cut7_10_z_up r 10 2 h17 h18)
    (cut7_6_10_up r 7 h19 h20)
    (cut6_2_7_up r 6 h21 h22 h23)
    (cut6_10_7_up r 2 h24 h25)
    (cut6_7_z_10p r 7 h26 h27)

theorem seed14919 (r : Model) : Yes (asgn r) (seeds 14919) :=
  moveClause r 14919 (sparseMask 0x9703ba03ce03d007c707ea07ec07f00848086d0898089a089e08a008ec099409960998099c09ca09cc09d00ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1015 r) rfl
  let h10 := pos h (eq1017 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1102 r) rfl
  let h13 := pos h (eq1104 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq478 r) rfl
  let h16 := pos h (eq1254 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq1257 r) rfl
  let h22 := pos h (eq1061 r) rfl
  fourTest r.q 2 10 7 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_8_up r 2 h4 h5 h6 h7)
    (cut2_7_8_10p r h8 h9 h10)
    (cut2_8_z_7p r 8 h11 h12 h13 h14)
    (cut10_2_z_up r 2 8)
    (cut10_7_z_up r 2 10)
    (cut10_8_z_up r 2 7)
    (cut7_2_10_8p r h15)
    (cut7_10_z_up r 10 2 h16 h17)
    (cut7_8_10_up r 7 h18)
    (cut8_2_z_up r 7 8 h19 h20)
    (cut8_10_z_up r 7 2 h21)
    (cut8_7_z_10p r 7 h22)

theorem seed14920 (r : Model) : Yes (asgn r) (seeds 14920) :=
  moveClause r 14920 (sparseMask 0x9b03b803e207c707ea07ec07ee090509260928092c092e0966099409960998099a09ca09cc0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1230 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1015 r) rfl
  let h10 := pos h (eq1016 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1173 r) rfl
  let h13 := pos h (eq1175 r) rfl
  let h14 := pos h (eq1176 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq1254 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq1204 r) rfl
  let h19 := pos h (eq498 r) rfl
  fourTest r.q 2 10 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_9_up r 2 h4 h5 h6 h7)
    (cut2_7_9_10p r h8 h9 h10)
    (cut2_9_z_7p r 9 h11 h12 h13 h14)
    (cut10_2_z_up r 2 9)
    (cut10_7_z_up r 2 10)
    (cut10_9_z_up r 2 7)
    (cut7_2_10_9p r h15)
    (cut7_10_z_up r 10 2 h16 h17)
    (cut7_9_10_up r 7 h18)
    (cut9_2_z_up r 7 9 h19)
    (cut9_10_z_up r 7 2)
    (cut9_7_z_10p r 7)

theorem seed14921 (r : Model) : Yes (asgn r) (seeds 14921) :=
  moveClause r 14921 (sparseMask 0x8b03860388038c038e03ce0615064c064e0652065406be0879089a089c089e08ce08d008d209960998099a099c09b809ba09be09d00ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq1228 r) rfl
  let h5 := pos h (eq1229 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1104 r) rfl
  let h11 := pos h (eq807 r) rfl
  let h12 := pos h (eq808 r) rfl
  let h13 := pos h (eq810 r) rfl
  let h14 := pos h (eq811 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq1257 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq452 r) rfl
  let h19 := pos h (eq453 r) rfl
  let h20 := pos h (eq455 r) rfl
  let h21 := pos h (eq456 r) rfl
  let h22 := pos h (eq1245 r) rfl
  let h23 := pos h (eq1246 r) rfl
  let h24 := pos h (eq1248 r) rfl
  let h25 := pos h (eq1128 r) rfl
  let h26 := pos h (eq1129 r) rfl
  let h27 := pos h (eq1130 r) rfl
  fourTest r.q 2 10 8 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_10_5_up r 2 h4 h5 h6 h7)
    (cut2_8_5_10p r h8 h9 h10)
    (cut2_5_z_8p r 5 h11 h12 h13 h14)
    (cut10_2_z_up r 2 5)
    (cut10_8_z_up r 2 10)
    (cut10_5_z_up r 2 8)
    (cut8_2_10_up r 5 h15)
    (cut8_10_z_up r 10 2 h16)
    (cut8_5_10_up r 8 h17)
    (cut5_2_8_up r 5 h18 h19 h20 h21)
    (cut5_10_8_up r 2 h22 h23 h24)
    (cut5_8_z_10p r 8 h25 h26 h27)

theorem seed14922 (r : Model) : Yes (asgn r) (seeds 14922) :=
  moveClause r 14922 (sparseMask 0x8f03a003a403a603ce06f307260728072c072e078e08790898089c089e08de08e009940998099a099c09c209c609d00ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1229 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq1101 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1104 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq1257 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq465 r) rfl
  let h19 := pos h (eq467 r) rfl
  let h20 := pos h (eq468 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1252 r) rfl
  let h23 := pos h (eq1136 r) rfl
  let h24 := pos h (eq1137 r) rfl
  fourTest r.q 2 10 8 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_10_6_up r 2 h4 h5 h6 h7)
    (cut2_8_6_10p r h8 h9 h10)
    (cut2_6_z_8p r 6 h11 h12 h13 h14)
    (cut10_2_z_up r 2 6)
    (cut10_8_z_up r 2 10)
    (cut10_6_z_up r 2 8)
    (cut8_2_10_up r 6 h15)
    (cut8_10_z_up r 10 2 h16)
    (cut8_6_10_up r 8 h17)
    (cut6_2_8_up r 6 h18 h19 h20)
    (cut6_10_8_up r 2 h21 h22)
    (cut6_8_z_10p r 8 h23 h24)

theorem seed14923 (r : Model) : Yes (asgn r) (seeds 14923) :=
  moveClause r 14923 (sparseMask 0x9303ba03bc03ce07bb07ea07ec07f007f2084808790898089a089e08ec09940996099a099c09cc09d00ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq1101 r) rfl
  let h9 := pos h (eq1102 r) rfl
  let h10 := pos h (eq1104 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1015 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq1257 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq478 r) rfl
  let h19 := pos h (eq479 r) rfl
  let h20 := pos h (eq1255 r) rfl
  let h21 := pos h (eq1143 r) rfl
  fourTest r.q 2 10 8 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_10_7_up r 2 h4 h5 h6 h7)
    (cut2_8_7_10p r h8 h9 h10)
    (cut2_7_z_8p r 7 h11 h12 h13 h14)
    (cut10_2_z_up r 2 7)
    (cut10_8_z_up r 2 10)
    (cut10_7_z_up r 2 8)
    (cut8_2_10_up r 7 h15)
    (cut8_10_z_up r 10 2 h16)
    (cut8_7_10_up r 8 h17)
    (cut7_2_8_up r 7 h18 h19)
    (cut7_10_8_up r 2 h20)
    (cut7_8_z_10p r 8 h21)

theorem seed14924 (r : Model) : Yes (asgn r) (seeds 14924) :=
  moveClause r 14924 (sparseMask 0x9b03e208790898089a089c090909260928092a092e099409960998099a09d00ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1230 r) rfl
  let h8 := pos h (eq1101 r) rfl
  let h9 := pos h (eq1102 r) rfl
  let h10 := pos h (eq1103 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1173 r) rfl
  let h13 := pos h (eq1174 r) rfl
  let h14 := pos h (eq1176 r) rfl
  let h15 := pos h (eq1257 r) rfl
  let h16 := pos h (eq498 r) rfl
  fourTest r.q 2 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_10_9_up r 2 h4 h5 h6 h7)
    (cut2_8_9_10p r h8 h9 h10)
    (cut2_9_z_8p r 9 h11 h12 h13 h14)
    (cut10_2_z_up r 2 9)
    (cut10_8_z_up r 2 10)
    (cut10_9_z_up r 2 8)
    (cut8_2_10_9p r )
    (cut8_10_z_up r 10 2 h15)
    (cut8_9_10_up r 8)
    (cut9_2_z_up r 8 9 h16)
    (cut9_10_z_up r 8 2)
    (cut9_8_z_10p r 8)

theorem seed14925 (r : Model) : Yes (asgn r) (seeds 14925) :=
  moveClause r 14925 (sparseMask 0x8f03a003a203a606f907260728072a072e090f0926092a092c095c095e09940998099a099c09c209c40ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1229 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq1172 r) rfl
  let h9 := pos h (eq1174 r) rfl
  let h10 := pos h (eq1175 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq918 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq466 r) rfl
  let h17 := pos h (eq468 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1199 r) rfl
  let h21 := pos h (eq1200 r) rfl
  fourTest r.q 2 10 9 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_10_6_up r 2 h4 h5 h6 h7)
    (cut2_9_6_10p r h8 h9 h10)
    (cut2_6_z_9p r 6 h11 h12 h13 h14)
    (cut10_2_z_up r 2 6)
    (cut10_9_z_up r 2 10)
    (cut10_6_z_up r 2 9)
    (cut9_2_10_up r 6)
    (cut9_10_z_up r 10 2)
    (cut9_6_10_up r 9)
    (cut6_2_9_up r 6 h15 h16 h17)
    (cut6_10_9_up r 2 h18 h19)
    (cut6_9_z_10p r 9 h20 h21)

theorem seed14926 (r : Model) : Yes (asgn r) (seeds 14926) :=
  moveClause r 14926 (sparseMask 0x9303b803bc07c107ea07ec07ee07f2090f09260928092c096609940996099a099c09ca0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1230 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq1172 r) rfl
  let h9 := pos h (eq1173 r) rfl
  let h10 := pos h (eq1175 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1015 r) rfl
  let h13 := pos h (eq1016 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq479 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fourTest r.q 2 10 9 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_10_7_up r 2 h4 h5 h6 h7)
    (cut2_9_7_10p r h8 h9 h10)
    (cut2_7_z_9p r 7 h11 h12 h13 h14)
    (cut10_2_z_up r 2 7)
    (cut10_9_z_up r 2 10)
    (cut10_7_z_up r 2 9)
    (cut9_2_10_up r 7)
    (cut9_10_z_up r 10 2)
    (cut9_7_10_up r 9)
    (cut7_2_9_up r 7 h15 h16)
    (cut7_10_9_up r 2 h17)
    (cut7_9_z_10p r 9 h18)

theorem seed14927 (r : Model) : Yes (asgn r) (seeds 14927) :=
  moveClause r 14927 (sparseMask 0x9703d008730898089a089c08a0090f09260928092a099409960998099c0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1371 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq1227 r) rfl
  let h5 := pos h (eq1228 r) rfl
  let h6 := pos h (eq1229 r) rfl
  let h7 := pos h (eq1231 r) rfl
  let h8 := pos h (eq1172 r) rfl
  let h9 := pos h (eq1173 r) rfl
  let h10 := pos h (eq1174 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1102 r) rfl
  let h13 := pos h (eq1103 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq489 r) rfl
  fourTest r.q 2 10 9 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_10_8_up r 2 h4 h5 h6 h7)
    (cut2_9_8_10p r h8 h9 h10)
    (cut2_8_z_9p r 8 h11 h12 h13 h14)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut10_8_z_up r 2 9)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)
    (cut9_8_10_up r 9)
    (cut8_2_9_up r 8 h15)
    (cut8_10_9_up r 2)
    (cut8_9_z_10p r 9)

theorem seed14928 (r : Model) : Yes (asgn r) (seeds 14928) :=
  moveClause r 14928 (sparseMask 0x360040004a0054005e006800c500cc00d000d400d800dc01340138013c0140014401e201e801ee01f401fa0200023c023e0240024202440278027a027c027e0280040a04100416041c042204360438043a043c043e048e0490049204940496060c06120618061e0624063406360638063a063c066406660668066a066c09e109e90a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq103 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq287 r) rfl
  let h10 := pos h (eq288 r) rfl
  let h11 := pos h (eq289 r) rfl
  let h12 := pos h (eq290 r) rfl
  let h13 := pos h (eq291 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq822 r) rfl
  let h18 := pos h (eq823 r) rfl
  let h19 := pos h (eq518 r) rfl
  let h20 := pos h (eq521 r) rfl
  let h21 := pos h (eq524 r) rfl
  let h22 := pos h (eq527 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq242 r) rfl
  let h25 := pos h (eq245 r) rfl
  let h26 := pos h (eq248 r) rfl
  let h27 := pos h (eq251 r) rfl
  let h28 := pos h (eq254 r) rfl
  let h29 := pos h (eq257 r) rfl
  let h30 := pos h (eq775 r) rfl
  let h31 := pos h (eq778 r) rfl
  let h32 := pos h (eq781 r) rfl
  let h33 := pos h (eq784 r) rfl
  let h34 := pos h (eq787 r) rfl
  let h35 := pos h (eq540 r) rfl
  let h36 := pos h (eq541 r) rfl
  let h37 := pos h (eq542 r) rfl
  let h38 := pos h (eq543 r) rfl
  let h39 := pos h (eq544 r) rfl
  let h40 := pos h (eq28 r) rfl
  let h41 := pos h (eq33 r) rfl
  let h42 := pos h (eq38 r) rfl
  let h43 := pos h (eq43 r) rfl
  let h44 := pos h (eq48 r) rfl
  let h45 := pos h (eq53 r) rfl
  let h46 := pos h (eq795 r) rfl
  let h47 := pos h (eq796 r) rfl
  let h48 := pos h (eq797 r) rfl
  let h49 := pos h (eq798 r) rfl
  let h50 := pos h (eq799 r) rfl
  let h51 := pos h (eq584 r) rfl
  let h52 := pos h (eq585 r) rfl
  let h53 := pos h (eq586 r) rfl
  let h54 := pos h (eq587 r) rfl
  let h55 := pos h (eq588 r) rfl
  let h56 := pos h (eq155 r) rfl
  let h57 := pos h (eq157 r) rfl
  let h58 := pos h (eq159 r) rfl
  let h59 := pos h (eq161 r) rfl
  let h60 := pos h (eq163 r) rfl
  let h61 := pos h (eq317 r) rfl
  let h62 := pos h (eq318 r) rfl
  let h63 := pos h (eq319 r) rfl
  let h64 := pos h (eq320 r) rfl
  let h65 := pos h (eq321 r) rfl
  fourTest r.q 3 0 1 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_5_up r 0 h9 h10 h11 h12 h13)
    (cut3_5_z_up r 5 1 h14 h15 h16 h17 h18)
    (cut0_3_z_5p r 3 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_5_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_5p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut1_5_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut5_3_z_up r 1 5 h51 h52 h53 h54 h55)
    (cut5_0_z_up r 1 3 h56 h57 h58 h59 h60)
    (cut5_1_z_up r 1 0 h61 h62 h63 h64 h65)

theorem seed14929 (r : Model) : Yes (asgn r) (seeds 14929) :=
  moveClause r 14929 (sparseMask 0x360040004a0054005e006800c800c900d000d400d800dc016001640168016c01e201e801ee01f401fa0200023a023e0240024202440292029402960298040404100416041c042204340438043a043c043e04a804aa04ac04ae06ea06f006f606fc070207100712071407160718073c073e07400742074409e109e90a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq286 r) rfl
  let h10 := pos h (eq288 r) rfl
  let h11 := pos h (eq289 r) rfl
  let h12 := pos h (eq290 r) rfl
  let h13 := pos h (eq291 r) rfl
  let h14 := pos h (eq927 r) rfl
  let h15 := pos h (eq928 r) rfl
  let h16 := pos h (eq929 r) rfl
  let h17 := pos h (eq930 r) rfl
  let h18 := pos h (eq931 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq521 r) rfl
  let h21 := pos h (eq524 r) rfl
  let h22 := pos h (eq527 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq242 r) rfl
  let h25 := pos h (eq245 r) rfl
  let h26 := pos h (eq248 r) rfl
  let h27 := pos h (eq251 r) rfl
  let h28 := pos h (eq254 r) rfl
  let h29 := pos h (eq257 r) rfl
  let h30 := pos h (eq886 r) rfl
  let h31 := pos h (eq889 r) rfl
  let h32 := pos h (eq892 r) rfl
  let h33 := pos h (eq895 r) rfl
  let h34 := pos h (eq898 r) rfl
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq541 r) rfl
  let h37 := pos h (eq542 r) rfl
  let h38 := pos h (eq543 r) rfl
  let h39 := pos h (eq544 r) rfl
  let h40 := pos h (eq28 r) rfl
  let h41 := pos h (eq33 r) rfl
  let h42 := pos h (eq38 r) rfl
  let h43 := pos h (eq43 r) rfl
  let h44 := pos h (eq48 r) rfl
  let h45 := pos h (eq53 r) rfl
  let h46 := pos h (eq905 r) rfl
  let h47 := pos h (eq906 r) rfl
  let h48 := pos h (eq907 r) rfl
  let h49 := pos h (eq908 r) rfl
  let h50 := pos h (eq909 r) rfl
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  let h55 := pos h (eq177 r) rfl
  let h56 := pos h (eq179 r) rfl
  let h57 := pos h (eq181 r) rfl
  let h58 := pos h (eq183 r) rfl
  let h59 := pos h (eq330 r) rfl
  let h60 := pos h (eq331 r) rfl
  let h61 := pos h (eq332 r) rfl
  let h62 := pos h (eq333 r) rfl
  fourTest r.q 3 0 1 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_6_up r 0 h9 h10 h11 h12 h13)
    (cut3_6_z_up r 6 1 h14 h15 h16 h17 h18)
    (cut0_3_z_6p r 3 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_6_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_6p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut1_6_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut6_3_z_up r 1 6 h51 h52 h53 h54)
    (cut6_0_z_up r 1 3 h55 h56 h57 h58)
    (cut6_1_z_up r 1 0 h59 h60 h61 h62)

theorem seed14930 (r : Model) : Yes (asgn r) (seeds 14930) :=
  moveClause r 14930 (sparseMask 0x360040004a0054005e006800c800cc00cd00d400d800dc0186018a018e01e201e801ee01f401fa0200023a023c02400242024402aa02ac02ae0404040a0416041c042204340436043a043c043e04c004c204c407b407b807be07c407ca07d607d807da07dc07de07fe080008020804080609e109e90a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq286 r) rfl
  let h10 := pos h (eq287 r) rfl
  let h11 := pos h (eq289 r) rfl
  let h12 := pos h (eq290 r) rfl
  let h13 := pos h (eq291 r) rfl
  let h14 := pos h (eq1024 r) rfl
  let h15 := pos h (eq1025 r) rfl
  let h16 := pos h (eq1026 r) rfl
  let h17 := pos h (eq1027 r) rfl
  let h18 := pos h (eq1028 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq524 r) rfl
  let h22 := pos h (eq527 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq242 r) rfl
  let h25 := pos h (eq245 r) rfl
  let h26 := pos h (eq248 r) rfl
  let h27 := pos h (eq251 r) rfl
  let h28 := pos h (eq254 r) rfl
  let h29 := pos h (eq257 r) rfl
  let h30 := pos h (eq987 r) rfl
  let h31 := pos h (eq989 r) rfl
  let h32 := pos h (eq992 r) rfl
  let h33 := pos h (eq995 r) rfl
  let h34 := pos h (eq998 r) rfl
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq540 r) rfl
  let h37 := pos h (eq542 r) rfl
  let h38 := pos h (eq543 r) rfl
  let h39 := pos h (eq544 r) rfl
  let h40 := pos h (eq28 r) rfl
  let h41 := pos h (eq33 r) rfl
  let h42 := pos h (eq38 r) rfl
  let h43 := pos h (eq43 r) rfl
  let h44 := pos h (eq48 r) rfl
  let h45 := pos h (eq53 r) rfl
  let h46 := pos h (eq1004 r) rfl
  let h47 := pos h (eq1005 r) rfl
  let h48 := pos h (eq1006 r) rfl
  let h49 := pos h (eq1007 r) rfl
  let h50 := pos h (eq1008 r) rfl
  let h51 := pos h (eq609 r) rfl
  let h52 := pos h (eq610 r) rfl
  let h53 := pos h (eq611 r) rfl
  let h54 := pos h (eq196 r) rfl
  let h55 := pos h (eq198 r) rfl
  let h56 := pos h (eq200 r) rfl
  let h57 := pos h (eq342 r) rfl
  let h58 := pos h (eq343 r) rfl
  let h59 := pos h (eq344 r) rfl
  fourTest r.q 3 0 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_7_up r 0 h9 h10 h11 h12 h13)
    (cut3_7_z_up r 7 1 h14 h15 h16 h17 h18)
    (cut0_3_z_7p r 3 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_7_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_7p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut1_7_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut7_3_z_up r 1 7 h51 h52 h53)
    (cut7_0_z_up r 1 3 h54 h55 h56)
    (cut7_1_z_up r 1 0 h57 h58 h59)

theorem seed14931 (r : Model) : Yes (asgn r) (seeds 14931) :=
  moveClause r 14931 (sparseMask 0x360040004a0054005e006800c800cc00d000d100d800dc01a601aa01e201e801ee01f401fa0200023a023c023e0242024402c002c20404040a0410041c0422043404360438043c043e04d604d80868086c08700876087c08860888088a088c088e08aa08ac08ae08b008b209e109e90a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq286 r) rfl
  let h10 := pos h (eq287 r) rfl
  let h11 := pos h (eq288 r) rfl
  let h12 := pos h (eq290 r) rfl
  let h13 := pos h (eq291 r) rfl
  let h14 := pos h (eq1110 r) rfl
  let h15 := pos h (eq1111 r) rfl
  let h16 := pos h (eq1112 r) rfl
  let h17 := pos h (eq1113 r) rfl
  let h18 := pos h (eq1114 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq527 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq242 r) rfl
  let h25 := pos h (eq245 r) rfl
  let h26 := pos h (eq248 r) rfl
  let h27 := pos h (eq251 r) rfl
  let h28 := pos h (eq254 r) rfl
  let h29 := pos h (eq257 r) rfl
  let h30 := pos h (eq1077 r) rfl
  let h31 := pos h (eq1079 r) rfl
  let h32 := pos h (eq1081 r) rfl
  let h33 := pos h (eq1084 r) rfl
  let h34 := pos h (eq1087 r) rfl
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq540 r) rfl
  let h37 := pos h (eq541 r) rfl
  let h38 := pos h (eq543 r) rfl
  let h39 := pos h (eq544 r) rfl
  let h40 := pos h (eq28 r) rfl
  let h41 := pos h (eq33 r) rfl
  let h42 := pos h (eq38 r) rfl
  let h43 := pos h (eq43 r) rfl
  let h44 := pos h (eq48 r) rfl
  let h45 := pos h (eq53 r) rfl
  let h46 := pos h (eq1092 r) rfl
  let h47 := pos h (eq1093 r) rfl
  let h48 := pos h (eq1094 r) rfl
  let h49 := pos h (eq1095 r) rfl
  let h50 := pos h (eq1096 r) rfl
  let h51 := pos h (eq620 r) rfl
  let h52 := pos h (eq621 r) rfl
  let h53 := pos h (eq212 r) rfl
  let h54 := pos h (eq214 r) rfl
  let h55 := pos h (eq353 r) rfl
  let h56 := pos h (eq354 r) rfl
  fourTest r.q 3 0 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_8_up r 0 h9 h10 h11 h12 h13)
    (cut3_8_z_up r 8 1 h14 h15 h16 h17 h18)
    (cut0_3_z_8p r 3 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_8_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_8p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut1_8_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut8_3_z_up r 1 8 h51 h52)
    (cut8_0_z_up r 1 3 h53 h54)
    (cut8_1_z_up r 1 0 h55 h56)

theorem seed14932 (r : Model) : Yes (asgn r) (seeds 14932) :=
  moveClause r 14932 (sparseMask 0x360040004a0054005e006800c800cc00d000d400d500dc01c001e201e801ee01f401fa0200023a023c023e0240024402d40404040a041004160422043404360438043a043e04ea090009040908090c09120918091a091c091e0920093409360938093a093c09e109e90a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq286 r) rfl
  let h10 := pos h (eq287 r) rfl
  let h11 := pos h (eq288 r) rfl
  let h12 := pos h (eq289 r) rfl
  let h13 := pos h (eq291 r) rfl
  let h14 := pos h (eq1179 r) rfl
  let h15 := pos h (eq1180 r) rfl
  let h16 := pos h (eq1181 r) rfl
  let h17 := pos h (eq1182 r) rfl
  let h18 := pos h (eq1183 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq524 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq242 r) rfl
  let h25 := pos h (eq245 r) rfl
  let h26 := pos h (eq248 r) rfl
  let h27 := pos h (eq251 r) rfl
  let h28 := pos h (eq254 r) rfl
  let h29 := pos h (eq257 r) rfl
  let h30 := pos h (eq1153 r) rfl
  let h31 := pos h (eq1155 r) rfl
  let h32 := pos h (eq1157 r) rfl
  let h33 := pos h (eq1159 r) rfl
  let h34 := pos h (eq1162 r) rfl
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq540 r) rfl
  let h37 := pos h (eq541 r) rfl
  let h38 := pos h (eq542 r) rfl
  let h39 := pos h (eq544 r) rfl
  let h40 := pos h (eq28 r) rfl
  let h41 := pos h (eq33 r) rfl
  let h42 := pos h (eq38 r) rfl
  let h43 := pos h (eq43 r) rfl
  let h44 := pos h (eq48 r) rfl
  let h45 := pos h (eq53 r) rfl
  let h46 := pos h (eq1165 r) rfl
  let h47 := pos h (eq1166 r) rfl
  let h48 := pos h (eq1167 r) rfl
  let h49 := pos h (eq1168 r) rfl
  let h50 := pos h (eq1169 r) rfl
  let h51 := pos h (eq630 r) rfl
  let h52 := pos h (eq225 r) rfl
  let h53 := pos h (eq363 r) rfl
  fourTest r.q 3 0 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_9_up r 0 h9 h10 h11 h12 h13)
    (cut3_9_z_up r 9 1 h14 h15 h16 h17 h18)
    (cut0_3_z_9p r 3 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_9_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_9p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut1_9_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut9_3_z_up r 1 9 h51)
    (cut9_0_z_up r 1 3 h52)
    (cut9_1_z_up r 1 0 h53)

theorem seed14933 (r : Model) : Yes (asgn r) (seeds 14933) :=
  moveClause r 14933 (sparseMask 0x360040004a0054005e006800c800cc00d000d400d800d901e201e801ee01f401fa0200023a023c023e024002420404040a04100416041c043404360438043a043c09740978097c098009840988098a098c098e099009a009a209a409a609a809e109e90a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq109 r) rfl
  let h9 := pos h (eq286 r) rfl
  let h10 := pos h (eq287 r) rfl
  let h11 := pos h (eq288 r) rfl
  let h12 := pos h (eq289 r) rfl
  let h13 := pos h (eq290 r) rfl
  let h14 := pos h (eq1233 r) rfl
  let h15 := pos h (eq1234 r) rfl
  let h16 := pos h (eq1235 r) rfl
  let h17 := pos h (eq1236 r) rfl
  let h18 := pos h (eq1237 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq524 r) rfl
  let h23 := pos h (eq527 r) rfl
  let h24 := pos h (eq242 r) rfl
  let h25 := pos h (eq245 r) rfl
  let h26 := pos h (eq248 r) rfl
  let h27 := pos h (eq251 r) rfl
  let h28 := pos h (eq254 r) rfl
  let h29 := pos h (eq257 r) rfl
  let h30 := pos h (eq1211 r) rfl
  let h31 := pos h (eq1213 r) rfl
  let h32 := pos h (eq1215 r) rfl
  let h33 := pos h (eq1217 r) rfl
  let h34 := pos h (eq1219 r) rfl
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq540 r) rfl
  let h37 := pos h (eq541 r) rfl
  let h38 := pos h (eq542 r) rfl
  let h39 := pos h (eq543 r) rfl
  let h40 := pos h (eq28 r) rfl
  let h41 := pos h (eq33 r) rfl
  let h42 := pos h (eq38 r) rfl
  let h43 := pos h (eq43 r) rfl
  let h44 := pos h (eq48 r) rfl
  let h45 := pos h (eq53 r) rfl
  let h46 := pos h (eq1221 r) rfl
  let h47 := pos h (eq1222 r) rfl
  let h48 := pos h (eq1223 r) rfl
  let h49 := pos h (eq1224 r) rfl
  let h50 := pos h (eq1225 r) rfl
  fourTest r.q 3 0 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_10_up r 0 h9 h10 h11 h12 h13)
    (cut3_10_z_up r 10 1 h14 h15 h16 h17 h18)
    (cut0_3_z_10p r 3 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_10_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_10p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut1_10_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut10_3_z_up r 1 10)
    (cut10_0_z_up r 1 3)
    (cut10_1_z_up r 1 0)

theorem seed14934 (r : Model) : Yes (asgn r) (seeds 14934) :=
  moveClause r 14934 (sparseMask 0x8e00920096009a009e00a200c500cc00d000d400d800dc01340138013c0140014402f602fc03020308030e0314034a034c034e0350035203860388038a038c038e040a04100416041c04220452045404560458045a048e0490049204940496060c06120618061e0624064c064e065006520654066406660668066a066c09e90a5d0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq103 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq422 r) rfl
  let h10 := pos h (eq423 r) rfl
  let h11 := pos h (eq424 r) rfl
  let h12 := pos h (eq425 r) rfl
  let h13 := pos h (eq426 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq822 r) rfl
  let h18 := pos h (eq823 r) rfl
  let h19 := pos h (eq518 r) rfl
  let h20 := pos h (eq521 r) rfl
  let h21 := pos h (eq524 r) rfl
  let h22 := pos h (eq527 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq386 r) rfl
  let h27 := pos h (eq389 r) rfl
  let h28 := pos h (eq392 r) rfl
  let h29 := pos h (eq395 r) rfl
  let h30 := pos h (eq775 r) rfl
  let h31 := pos h (eq778 r) rfl
  let h32 := pos h (eq781 r) rfl
  let h33 := pos h (eq784 r) rfl
  let h34 := pos h (eq787 r) rfl
  let h35 := pos h (eq554 r) rfl
  let h36 := pos h (eq555 r) rfl
  let h37 := pos h (eq556 r) rfl
  let h38 := pos h (eq557 r) rfl
  let h39 := pos h (eq558 r) rfl
  let h40 := pos h (eq72 r) rfl
  let h41 := pos h (eq74 r) rfl
  let h42 := pos h (eq76 r) rfl
  let h43 := pos h (eq78 r) rfl
  let h44 := pos h (eq80 r) rfl
  let h45 := pos h (eq82 r) rfl
  let h46 := pos h (eq807 r) rfl
  let h47 := pos h (eq808 r) rfl
  let h48 := pos h (eq809 r) rfl
  let h49 := pos h (eq810 r) rfl
  let h50 := pos h (eq811 r) rfl
  let h51 := pos h (eq584 r) rfl
  let h52 := pos h (eq585 r) rfl
  let h53 := pos h (eq586 r) rfl
  let h54 := pos h (eq587 r) rfl
  let h55 := pos h (eq588 r) rfl
  let h56 := pos h (eq155 r) rfl
  let h57 := pos h (eq157 r) rfl
  let h58 := pos h (eq159 r) rfl
  let h59 := pos h (eq161 r) rfl
  let h60 := pos h (eq163 r) rfl
  let h61 := pos h (eq452 r) rfl
  let h62 := pos h (eq453 r) rfl
  let h63 := pos h (eq454 r) rfl
  let h64 := pos h (eq455 r) rfl
  let h65 := pos h (eq456 r) rfl
  fourTest r.q 3 0 2 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_5_up r 0 h9 h10 h11 h12 h13)
    (cut3_5_z_up r 5 2 h14 h15 h16 h17 h18)
    (cut0_3_z_5p r 3 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_5_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_5p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut2_5_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut5_3_z_up r 2 5 h51 h52 h53 h54 h55)
    (cut5_0_z_up r 2 3 h56 h57 h58 h59 h60)
    (cut5_2_z_up r 2 0 h61 h62 h63 h64 h65)

theorem seed14935 (r : Model) : Yes (asgn r) (seeds 14935) :=
  moveClause r 14935 (sparseMask 0x8e00920096009a009e00a200c800c900d000d400d800dc016001640168016c02f602fc03020308030e03140348034c034e0350035203a003a203a403a6040404100416041c04220450045404560458045a04a804aa04ac04ae06ea06f006f606fc070207260728072a072c072e073c073e07400742074409e90a5d0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq421 r) rfl
  let h10 := pos h (eq423 r) rfl
  let h11 := pos h (eq424 r) rfl
  let h12 := pos h (eq425 r) rfl
  let h13 := pos h (eq426 r) rfl
  let h14 := pos h (eq927 r) rfl
  let h15 := pos h (eq928 r) rfl
  let h16 := pos h (eq929 r) rfl
  let h17 := pos h (eq930 r) rfl
  let h18 := pos h (eq931 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq521 r) rfl
  let h21 := pos h (eq524 r) rfl
  let h22 := pos h (eq527 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq386 r) rfl
  let h27 := pos h (eq389 r) rfl
  let h28 := pos h (eq392 r) rfl
  let h29 := pos h (eq395 r) rfl
  let h30 := pos h (eq886 r) rfl
  let h31 := pos h (eq889 r) rfl
  let h32 := pos h (eq892 r) rfl
  let h33 := pos h (eq895 r) rfl
  let h34 := pos h (eq898 r) rfl
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq555 r) rfl
  let h37 := pos h (eq556 r) rfl
  let h38 := pos h (eq557 r) rfl
  let h39 := pos h (eq558 r) rfl
  let h40 := pos h (eq72 r) rfl
  let h41 := pos h (eq74 r) rfl
  let h42 := pos h (eq76 r) rfl
  let h43 := pos h (eq78 r) rfl
  let h44 := pos h (eq80 r) rfl
  let h45 := pos h (eq82 r) rfl
  let h46 := pos h (eq916 r) rfl
  let h47 := pos h (eq917 r) rfl
  let h48 := pos h (eq918 r) rfl
  let h49 := pos h (eq919 r) rfl
  let h50 := pos h (eq920 r) rfl
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  let h55 := pos h (eq177 r) rfl
  let h56 := pos h (eq179 r) rfl
  let h57 := pos h (eq181 r) rfl
  let h58 := pos h (eq183 r) rfl
  let h59 := pos h (eq465 r) rfl
  let h60 := pos h (eq466 r) rfl
  let h61 := pos h (eq467 r) rfl
  let h62 := pos h (eq468 r) rfl
  fourTest r.q 3 0 2 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_6_up r 0 h9 h10 h11 h12 h13)
    (cut3_6_z_up r 6 2 h14 h15 h16 h17 h18)
    (cut0_3_z_6p r 3 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_6_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_6p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut2_6_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut6_3_z_up r 2 6 h51 h52 h53 h54)
    (cut6_0_z_up r 2 3 h55 h56 h57 h58)
    (cut6_2_z_up r 2 0 h59 h60 h61 h62)

theorem seed14936 (r : Model) : Yes (asgn r) (seeds 14936) :=
  moveClause r 14936 (sparseMask 0x8e00920096009a009e00a200c800cc00cd00d400d800dc0186018a018e02f602fc03020308030e03140348034a034e0350035203b803ba03bc0404040a0416041c04220450045204560458045a04c004c204c407b407b807be07c407ca07ea07ec07ee07f007f207fe080008020804080609e90a5d0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq421 r) rfl
  let h10 := pos h (eq422 r) rfl
  let h11 := pos h (eq424 r) rfl
  let h12 := pos h (eq425 r) rfl
  let h13 := pos h (eq426 r) rfl
  let h14 := pos h (eq1024 r) rfl
  let h15 := pos h (eq1025 r) rfl
  let h16 := pos h (eq1026 r) rfl
  let h17 := pos h (eq1027 r) rfl
  let h18 := pos h (eq1028 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq524 r) rfl
  let h22 := pos h (eq527 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq386 r) rfl
  let h27 := pos h (eq389 r) rfl
  let h28 := pos h (eq392 r) rfl
  let h29 := pos h (eq395 r) rfl
  let h30 := pos h (eq987 r) rfl
  let h31 := pos h (eq989 r) rfl
  let h32 := pos h (eq992 r) rfl
  let h33 := pos h (eq995 r) rfl
  let h34 := pos h (eq998 r) rfl
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq554 r) rfl
  let h37 := pos h (eq556 r) rfl
  let h38 := pos h (eq557 r) rfl
  let h39 := pos h (eq558 r) rfl
  let h40 := pos h (eq72 r) rfl
  let h41 := pos h (eq74 r) rfl
  let h42 := pos h (eq76 r) rfl
  let h43 := pos h (eq78 r) rfl
  let h44 := pos h (eq80 r) rfl
  let h45 := pos h (eq82 r) rfl
  let h46 := pos h (eq1014 r) rfl
  let h47 := pos h (eq1015 r) rfl
  let h48 := pos h (eq1016 r) rfl
  let h49 := pos h (eq1017 r) rfl
  let h50 := pos h (eq1018 r) rfl
  let h51 := pos h (eq609 r) rfl
  let h52 := pos h (eq610 r) rfl
  let h53 := pos h (eq611 r) rfl
  let h54 := pos h (eq196 r) rfl
  let h55 := pos h (eq198 r) rfl
  let h56 := pos h (eq200 r) rfl
  let h57 := pos h (eq477 r) rfl
  let h58 := pos h (eq478 r) rfl
  let h59 := pos h (eq479 r) rfl
  fourTest r.q 3 0 2 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_7_up r 0 h9 h10 h11 h12 h13)
    (cut3_7_z_up r 7 2 h14 h15 h16 h17 h18)
    (cut0_3_z_7p r 3 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_7_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_7p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut2_7_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut7_3_z_up r 2 7 h51 h52 h53)
    (cut7_0_z_up r 2 3 h54 h55 h56)
    (cut7_2_z_up r 2 0 h57 h58 h59)

theorem seed14937 (r : Model) : Yes (asgn r) (seeds 14937) :=
  moveClause r 14937 (sparseMask 0x8e00920096009a009e00a200c800cc00d000d100d800dc01a601aa02f602fc03020308030e03140348034a034c0350035203ce03d00404040a0410041c04220450045204540458045a04d604d80868086c08700876087c0898089a089c089e08a008aa08ac08ae08b008b209e90a5d0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq421 r) rfl
  let h10 := pos h (eq422 r) rfl
  let h11 := pos h (eq423 r) rfl
  let h12 := pos h (eq425 r) rfl
  let h13 := pos h (eq426 r) rfl
  let h14 := pos h (eq1110 r) rfl
  let h15 := pos h (eq1111 r) rfl
  let h16 := pos h (eq1112 r) rfl
  let h17 := pos h (eq1113 r) rfl
  let h18 := pos h (eq1114 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq527 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq386 r) rfl
  let h27 := pos h (eq389 r) rfl
  let h28 := pos h (eq392 r) rfl
  let h29 := pos h (eq395 r) rfl
  let h30 := pos h (eq1077 r) rfl
  let h31 := pos h (eq1079 r) rfl
  let h32 := pos h (eq1081 r) rfl
  let h33 := pos h (eq1084 r) rfl
  let h34 := pos h (eq1087 r) rfl
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq554 r) rfl
  let h37 := pos h (eq555 r) rfl
  let h38 := pos h (eq557 r) rfl
  let h39 := pos h (eq558 r) rfl
  let h40 := pos h (eq72 r) rfl
  let h41 := pos h (eq74 r) rfl
  let h42 := pos h (eq76 r) rfl
  let h43 := pos h (eq78 r) rfl
  let h44 := pos h (eq80 r) rfl
  let h45 := pos h (eq82 r) rfl
  let h46 := pos h (eq1101 r) rfl
  let h47 := pos h (eq1102 r) rfl
  let h48 := pos h (eq1103 r) rfl
  let h49 := pos h (eq1104 r) rfl
  let h50 := pos h (eq1105 r) rfl
  let h51 := pos h (eq620 r) rfl
  let h52 := pos h (eq621 r) rfl
  let h53 := pos h (eq212 r) rfl
  let h54 := pos h (eq214 r) rfl
  let h55 := pos h (eq488 r) rfl
  let h56 := pos h (eq489 r) rfl
  fourTest r.q 3 0 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_8_up r 0 h9 h10 h11 h12 h13)
    (cut3_8_z_up r 8 2 h14 h15 h16 h17 h18)
    (cut0_3_z_8p r 3 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_8_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_8p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut2_8_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut8_3_z_up r 2 8 h51 h52)
    (cut8_0_z_up r 2 3 h53 h54)
    (cut8_2_z_up r 2 0 h55 h56)

theorem seed14938 (r : Model) : Yes (asgn r) (seeds 14938) :=
  moveClause r 14938 (sparseMask 0x8e00920096009a009e00a200c800cc00d000d400d500dc01c002f602fc03020308030e03140348034a034c034e035203e20404040a0410041604220450045204540456045a04ea090009040908090c091209260928092a092c092e093409360938093a093c09e90a5d0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq421 r) rfl
  let h10 := pos h (eq422 r) rfl
  let h11 := pos h (eq423 r) rfl
  let h12 := pos h (eq424 r) rfl
  let h13 := pos h (eq426 r) rfl
  let h14 := pos h (eq1179 r) rfl
  let h15 := pos h (eq1180 r) rfl
  let h16 := pos h (eq1181 r) rfl
  let h17 := pos h (eq1182 r) rfl
  let h18 := pos h (eq1183 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq524 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq386 r) rfl
  let h27 := pos h (eq389 r) rfl
  let h28 := pos h (eq392 r) rfl
  let h29 := pos h (eq395 r) rfl
  let h30 := pos h (eq1153 r) rfl
  let h31 := pos h (eq1155 r) rfl
  let h32 := pos h (eq1157 r) rfl
  let h33 := pos h (eq1159 r) rfl
  let h34 := pos h (eq1162 r) rfl
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq554 r) rfl
  let h37 := pos h (eq555 r) rfl
  let h38 := pos h (eq556 r) rfl
  let h39 := pos h (eq558 r) rfl
  let h40 := pos h (eq72 r) rfl
  let h41 := pos h (eq74 r) rfl
  let h42 := pos h (eq76 r) rfl
  let h43 := pos h (eq78 r) rfl
  let h44 := pos h (eq80 r) rfl
  let h45 := pos h (eq82 r) rfl
  let h46 := pos h (eq1172 r) rfl
  let h47 := pos h (eq1173 r) rfl
  let h48 := pos h (eq1174 r) rfl
  let h49 := pos h (eq1175 r) rfl
  let h50 := pos h (eq1176 r) rfl
  let h51 := pos h (eq630 r) rfl
  let h52 := pos h (eq225 r) rfl
  let h53 := pos h (eq498 r) rfl
  fourTest r.q 3 0 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_9_up r 0 h9 h10 h11 h12 h13)
    (cut3_9_z_up r 9 2 h14 h15 h16 h17 h18)
    (cut0_3_z_9p r 3 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_9_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_9p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut2_9_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut9_3_z_up r 2 9 h51)
    (cut9_0_z_up r 2 3 h52)
    (cut9_2_z_up r 2 0 h53)

theorem seed14939 (r : Model) : Yes (asgn r) (seeds 14939) :=
  moveClause r 14939 (sparseMask 0x8e00920096009a009e00a200c800cc00d000d400d800d902f602fc03020308030e03140348034a034c034e03500404040a04100416041c0450045204540456045809740978097c09800984099409960998099a099c09a009a209a409a609a809e90a5d0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq109 r) rfl
  let h9 := pos h (eq421 r) rfl
  let h10 := pos h (eq422 r) rfl
  let h11 := pos h (eq423 r) rfl
  let h12 := pos h (eq424 r) rfl
  let h13 := pos h (eq425 r) rfl
  let h14 := pos h (eq1233 r) rfl
  let h15 := pos h (eq1234 r) rfl
  let h16 := pos h (eq1235 r) rfl
  let h17 := pos h (eq1236 r) rfl
  let h18 := pos h (eq1237 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq524 r) rfl
  let h23 := pos h (eq527 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq386 r) rfl
  let h27 := pos h (eq389 r) rfl
  let h28 := pos h (eq392 r) rfl
  let h29 := pos h (eq395 r) rfl
  let h30 := pos h (eq1211 r) rfl
  let h31 := pos h (eq1213 r) rfl
  let h32 := pos h (eq1215 r) rfl
  let h33 := pos h (eq1217 r) rfl
  let h34 := pos h (eq1219 r) rfl
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq554 r) rfl
  let h37 := pos h (eq555 r) rfl
  let h38 := pos h (eq556 r) rfl
  let h39 := pos h (eq557 r) rfl
  let h40 := pos h (eq72 r) rfl
  let h41 := pos h (eq74 r) rfl
  let h42 := pos h (eq76 r) rfl
  let h43 := pos h (eq78 r) rfl
  let h44 := pos h (eq80 r) rfl
  let h45 := pos h (eq82 r) rfl
  let h46 := pos h (eq1227 r) rfl
  let h47 := pos h (eq1228 r) rfl
  let h48 := pos h (eq1229 r) rfl
  let h49 := pos h (eq1230 r) rfl
  let h50 := pos h (eq1231 r) rfl
  fourTest r.q 3 0 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_10_up r 0 h9 h10 h11 h12 h13)
    (cut3_10_z_up r 10 2 h14 h15 h16 h17 h18)
    (cut0_3_z_10p r 3 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_10_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_10p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut2_10_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut10_3_z_up r 2 10)
    (cut10_0_z_up r 2 3)
    (cut10_2_z_up r 2 0)

theorem seed14940 (r : Model) : Yes (asgn r) (seeds 14940) :=
  moveClause r 14940 (sparseMask 0xc500cc00d000d400d800dc01020106010a010e0112011601340138013c01400144040a04100416041c0422047404760478047a047c048e0490049204940496050c05120518051e0524052a05760578057a057c057e05900592059405960598060c06120618061e0624066406660668066a066c067c067e06800682068409e90b230b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq103 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq700 r) rfl
  let h10 := pos h (eq701 r) rfl
  let h11 := pos h (eq702 r) rfl
  let h12 := pos h (eq703 r) rfl
  let h13 := pos h (eq704 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq822 r) rfl
  let h18 := pos h (eq823 r) rfl
  let h19 := pos h (eq518 r) rfl
  let h20 := pos h (eq521 r) rfl
  let h21 := pos h (eq524 r) rfl
  let h22 := pos h (eq527 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq647 r) rfl
  let h25 := pos h (eq650 r) rfl
  let h26 := pos h (eq653 r) rfl
  let h27 := pos h (eq656 r) rfl
  let h28 := pos h (eq659 r) rfl
  let h29 := pos h (eq662 r) rfl
  let h30 := pos h (eq775 r) rfl
  let h31 := pos h (eq778 r) rfl
  let h32 := pos h (eq781 r) rfl
  let h33 := pos h (eq784 r) rfl
  let h34 := pos h (eq787 r) rfl
  let h35 := pos h (eq571 r) rfl
  let h36 := pos h (eq572 r) rfl
  let h37 := pos h (eq573 r) rfl
  let h38 := pos h (eq574 r) rfl
  let h39 := pos h (eq575 r) rfl
  let h40 := pos h (eq130 r) rfl
  let h41 := pos h (eq132 r) rfl
  let h42 := pos h (eq134 r) rfl
  let h43 := pos h (eq136 r) rfl
  let h44 := pos h (eq138 r) rfl
  let h45 := pos h (eq140 r) rfl
  let h46 := pos h (eq831 r) rfl
  let h47 := pos h (eq832 r) rfl
  let h48 := pos h (eq833 r) rfl
  let h49 := pos h (eq834 r) rfl
  let h50 := pos h (eq835 r) rfl
  let h51 := pos h (eq584 r) rfl
  let h52 := pos h (eq585 r) rfl
  let h53 := pos h (eq586 r) rfl
  let h54 := pos h (eq587 r) rfl
  let h55 := pos h (eq588 r) rfl
  let h56 := pos h (eq155 r) rfl
  let h57 := pos h (eq157 r) rfl
  let h58 := pos h (eq159 r) rfl
  let h59 := pos h (eq161 r) rfl
  let h60 := pos h (eq163 r) rfl
  let h61 := pos h (eq713 r) rfl
  let h62 := pos h (eq714 r) rfl
  let h63 := pos h (eq715 r) rfl
  let h64 := pos h (eq716 r) rfl
  let h65 := pos h (eq717 r) rfl
  fourTest r.q 3 0 4 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_5_up r 0 h9 h10 h11 h12 h13)
    (cut3_5_z_up r 5 4 h14 h15 h16 h17 h18)
    (cut0_3_z_5p r 3 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_5_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_5p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut4_5_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut5_3_z_up r 4 5 h51 h52 h53 h54 h55)
    (cut5_0_z_up r 4 3 h56 h57 h58 h59 h60)
    (cut5_4_z_up r 4 0 h61 h62 h63 h64 h65)

theorem seed14941 (r : Model) : Yes (asgn r) (seeds 14941) :=
  moveClause r 14941 (sparseMask 0xc800c900d000d400d800dc01020106010a010e01120116016001640168016c040404100416041c0422047204760478047a047c04a804aa04ac04ae050c05120518051e0524052a05740578057a057c057e05aa05ac05ae05b006ea06f006f606fc0702073c073e0740074207440752075407560758075a09e90b230b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq701 r) rfl
  let h11 := pos h (eq702 r) rfl
  let h12 := pos h (eq703 r) rfl
  let h13 := pos h (eq704 r) rfl
  let h14 := pos h (eq927 r) rfl
  let h15 := pos h (eq928 r) rfl
  let h16 := pos h (eq929 r) rfl
  let h17 := pos h (eq930 r) rfl
  let h18 := pos h (eq931 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq521 r) rfl
  let h21 := pos h (eq524 r) rfl
  let h22 := pos h (eq527 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq647 r) rfl
  let h25 := pos h (eq650 r) rfl
  let h26 := pos h (eq653 r) rfl
  let h27 := pos h (eq656 r) rfl
  let h28 := pos h (eq659 r) rfl
  let h29 := pos h (eq662 r) rfl
  let h30 := pos h (eq886 r) rfl
  let h31 := pos h (eq889 r) rfl
  let h32 := pos h (eq892 r) rfl
  let h33 := pos h (eq895 r) rfl
  let h34 := pos h (eq898 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq572 r) rfl
  let h37 := pos h (eq573 r) rfl
  let h38 := pos h (eq574 r) rfl
  let h39 := pos h (eq575 r) rfl
  let h40 := pos h (eq130 r) rfl
  let h41 := pos h (eq132 r) rfl
  let h42 := pos h (eq134 r) rfl
  let h43 := pos h (eq136 r) rfl
  let h44 := pos h (eq138 r) rfl
  let h45 := pos h (eq140 r) rfl
  let h46 := pos h (eq938 r) rfl
  let h47 := pos h (eq939 r) rfl
  let h48 := pos h (eq940 r) rfl
  let h49 := pos h (eq941 r) rfl
  let h50 := pos h (eq942 r) rfl
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  let h55 := pos h (eq177 r) rfl
  let h56 := pos h (eq179 r) rfl
  let h57 := pos h (eq181 r) rfl
  let h58 := pos h (eq183 r) rfl
  let h59 := pos h (eq726 r) rfl
  let h60 := pos h (eq727 r) rfl
  let h61 := pos h (eq728 r) rfl
  let h62 := pos h (eq729 r) rfl
  fourTest r.q 3 0 4 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_6_up r 0 h9 h10 h11 h12 h13)
    (cut3_6_z_up r 6 4 h14 h15 h16 h17 h18)
    (cut0_3_z_6p r 3 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_6_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_6p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut4_6_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut6_3_z_up r 4 6 h51 h52 h53 h54)
    (cut6_0_z_up r 4 3 h55 h56 h57 h58)
    (cut6_4_z_up r 4 0 h59 h60 h61 h62)

theorem seed14942 (r : Model) : Yes (asgn r) (seeds 14942) :=
  moveClause r 14942 (sparseMask 0xc800cc00cd00d400d800dc01020106010a010e011201160186018a018e0404040a0416041c0422047204740478047a047c04c004c204c4050c05120518051e0524052a05740576057a057c057e05c205c405c607b407b807be07c407ca07fe08000802080408060812081408160818081a09e90b230b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq700 r) rfl
  let h11 := pos h (eq702 r) rfl
  let h12 := pos h (eq703 r) rfl
  let h13 := pos h (eq704 r) rfl
  let h14 := pos h (eq1024 r) rfl
  let h15 := pos h (eq1025 r) rfl
  let h16 := pos h (eq1026 r) rfl
  let h17 := pos h (eq1027 r) rfl
  let h18 := pos h (eq1028 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq524 r) rfl
  let h22 := pos h (eq527 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq647 r) rfl
  let h25 := pos h (eq650 r) rfl
  let h26 := pos h (eq653 r) rfl
  let h27 := pos h (eq656 r) rfl
  let h28 := pos h (eq659 r) rfl
  let h29 := pos h (eq662 r) rfl
  let h30 := pos h (eq987 r) rfl
  let h31 := pos h (eq989 r) rfl
  let h32 := pos h (eq992 r) rfl
  let h33 := pos h (eq995 r) rfl
  let h34 := pos h (eq998 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq571 r) rfl
  let h37 := pos h (eq573 r) rfl
  let h38 := pos h (eq574 r) rfl
  let h39 := pos h (eq575 r) rfl
  let h40 := pos h (eq130 r) rfl
  let h41 := pos h (eq132 r) rfl
  let h42 := pos h (eq134 r) rfl
  let h43 := pos h (eq136 r) rfl
  let h44 := pos h (eq138 r) rfl
  let h45 := pos h (eq140 r) rfl
  let h46 := pos h (eq1034 r) rfl
  let h47 := pos h (eq1035 r) rfl
  let h48 := pos h (eq1036 r) rfl
  let h49 := pos h (eq1037 r) rfl
  let h50 := pos h (eq1038 r) rfl
  let h51 := pos h (eq609 r) rfl
  let h52 := pos h (eq610 r) rfl
  let h53 := pos h (eq611 r) rfl
  let h54 := pos h (eq196 r) rfl
  let h55 := pos h (eq198 r) rfl
  let h56 := pos h (eq200 r) rfl
  let h57 := pos h (eq738 r) rfl
  let h58 := pos h (eq739 r) rfl
  let h59 := pos h (eq740 r) rfl
  fourTest r.q 3 0 4 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_7_up r 0 h9 h10 h11 h12 h13)
    (cut3_7_z_up r 7 4 h14 h15 h16 h17 h18)
    (cut0_3_z_7p r 3 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_7_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_7p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut4_7_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut7_3_z_up r 4 7 h51 h52 h53)
    (cut7_0_z_up r 4 3 h54 h55 h56)
    (cut7_4_z_up r 4 0 h57 h58 h59)

theorem seed14943 (r : Model) : Yes (asgn r) (seeds 14943) :=
  moveClause r 14943 (sparseMask 0xc800cc00d000d100d800dc01020106010a010e0112011601a601aa0404040a0410041c0422047204740476047a047c04d604d8050c05120518051e0524052a057405760578057c057e05d805da0868086c08700876087c08aa08ac08ae08b008b208bc08be08c008c208c409e90b230b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq700 r) rfl
  let h11 := pos h (eq701 r) rfl
  let h12 := pos h (eq703 r) rfl
  let h13 := pos h (eq704 r) rfl
  let h14 := pos h (eq1110 r) rfl
  let h15 := pos h (eq1111 r) rfl
  let h16 := pos h (eq1112 r) rfl
  let h17 := pos h (eq1113 r) rfl
  let h18 := pos h (eq1114 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq527 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq647 r) rfl
  let h25 := pos h (eq650 r) rfl
  let h26 := pos h (eq653 r) rfl
  let h27 := pos h (eq656 r) rfl
  let h28 := pos h (eq659 r) rfl
  let h29 := pos h (eq662 r) rfl
  let h30 := pos h (eq1077 r) rfl
  let h31 := pos h (eq1079 r) rfl
  let h32 := pos h (eq1081 r) rfl
  let h33 := pos h (eq1084 r) rfl
  let h34 := pos h (eq1087 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq571 r) rfl
  let h37 := pos h (eq572 r) rfl
  let h38 := pos h (eq574 r) rfl
  let h39 := pos h (eq575 r) rfl
  let h40 := pos h (eq130 r) rfl
  let h41 := pos h (eq132 r) rfl
  let h42 := pos h (eq134 r) rfl
  let h43 := pos h (eq136 r) rfl
  let h44 := pos h (eq138 r) rfl
  let h45 := pos h (eq140 r) rfl
  let h46 := pos h (eq1119 r) rfl
  let h47 := pos h (eq1120 r) rfl
  let h48 := pos h (eq1121 r) rfl
  let h49 := pos h (eq1122 r) rfl
  let h50 := pos h (eq1123 r) rfl
  let h51 := pos h (eq620 r) rfl
  let h52 := pos h (eq621 r) rfl
  let h53 := pos h (eq212 r) rfl
  let h54 := pos h (eq214 r) rfl
  let h55 := pos h (eq749 r) rfl
  let h56 := pos h (eq750 r) rfl
  fourTest r.q 3 0 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_8_up r 0 h9 h10 h11 h12 h13)
    (cut3_8_z_up r 8 4 h14 h15 h16 h17 h18)
    (cut0_3_z_8p r 3 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_8_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_8p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut4_8_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut8_3_z_up r 4 8 h51 h52)
    (cut8_0_z_up r 4 3 h53 h54)
    (cut8_4_z_up r 4 0 h55 h56)

theorem seed14944 (r : Model) : Yes (asgn r) (seeds 14944) :=
  moveClause r 14944 (sparseMask 0xc800cc00d000d400d500dc01020106010a010e0112011601c00404040a0410041604220472047404760478047c04ea050c05120518051e0524052a057405760578057a057e05ec090009040908090c0912093409360938093a093c0942094409460948094a09e90b230b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq700 r) rfl
  let h11 := pos h (eq701 r) rfl
  let h12 := pos h (eq702 r) rfl
  let h13 := pos h (eq704 r) rfl
  let h14 := pos h (eq1179 r) rfl
  let h15 := pos h (eq1180 r) rfl
  let h16 := pos h (eq1181 r) rfl
  let h17 := pos h (eq1182 r) rfl
  let h18 := pos h (eq1183 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq524 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq647 r) rfl
  let h25 := pos h (eq650 r) rfl
  let h26 := pos h (eq653 r) rfl
  let h27 := pos h (eq656 r) rfl
  let h28 := pos h (eq659 r) rfl
  let h29 := pos h (eq662 r) rfl
  let h30 := pos h (eq1153 r) rfl
  let h31 := pos h (eq1155 r) rfl
  let h32 := pos h (eq1157 r) rfl
  let h33 := pos h (eq1159 r) rfl
  let h34 := pos h (eq1162 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq571 r) rfl
  let h37 := pos h (eq572 r) rfl
  let h38 := pos h (eq573 r) rfl
  let h39 := pos h (eq575 r) rfl
  let h40 := pos h (eq130 r) rfl
  let h41 := pos h (eq132 r) rfl
  let h42 := pos h (eq134 r) rfl
  let h43 := pos h (eq136 r) rfl
  let h44 := pos h (eq138 r) rfl
  let h45 := pos h (eq140 r) rfl
  let h46 := pos h (eq1186 r) rfl
  let h47 := pos h (eq1187 r) rfl
  let h48 := pos h (eq1188 r) rfl
  let h49 := pos h (eq1189 r) rfl
  let h50 := pos h (eq1190 r) rfl
  let h51 := pos h (eq630 r) rfl
  let h52 := pos h (eq225 r) rfl
  let h53 := pos h (eq759 r) rfl
  fourTest r.q 3 0 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_9_up r 0 h9 h10 h11 h12 h13)
    (cut3_9_z_up r 9 4 h14 h15 h16 h17 h18)
    (cut0_3_z_9p r 3 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_9_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_9p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut4_9_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut9_3_z_up r 4 9 h51)
    (cut9_0_z_up r 4 3 h52)
    (cut9_4_z_up r 4 0 h53)

theorem seed14945 (r : Model) : Yes (asgn r) (seeds 14945) :=
  moveClause r 14945 (sparseMask 0xc800cc00d000d400d800d901020106010a010e011201160404040a04100416041c0472047404760478047a050c05120518051e0524052a057405760578057a057c09740978097c0980098409a009a209a409a609a809ac09ae09b009b209b409e90b230b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq109 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq700 r) rfl
  let h11 := pos h (eq701 r) rfl
  let h12 := pos h (eq702 r) rfl
  let h13 := pos h (eq703 r) rfl
  let h14 := pos h (eq1233 r) rfl
  let h15 := pos h (eq1234 r) rfl
  let h16 := pos h (eq1235 r) rfl
  let h17 := pos h (eq1236 r) rfl
  let h18 := pos h (eq1237 r) rfl
  let h19 := pos h (eq515 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq524 r) rfl
  let h23 := pos h (eq527 r) rfl
  let h24 := pos h (eq647 r) rfl
  let h25 := pos h (eq650 r) rfl
  let h26 := pos h (eq653 r) rfl
  let h27 := pos h (eq656 r) rfl
  let h28 := pos h (eq659 r) rfl
  let h29 := pos h (eq662 r) rfl
  let h30 := pos h (eq1211 r) rfl
  let h31 := pos h (eq1213 r) rfl
  let h32 := pos h (eq1215 r) rfl
  let h33 := pos h (eq1217 r) rfl
  let h34 := pos h (eq1219 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq571 r) rfl
  let h37 := pos h (eq572 r) rfl
  let h38 := pos h (eq573 r) rfl
  let h39 := pos h (eq574 r) rfl
  let h40 := pos h (eq130 r) rfl
  let h41 := pos h (eq132 r) rfl
  let h42 := pos h (eq134 r) rfl
  let h43 := pos h (eq136 r) rfl
  let h44 := pos h (eq138 r) rfl
  let h45 := pos h (eq140 r) rfl
  let h46 := pos h (eq1239 r) rfl
  let h47 := pos h (eq1240 r) rfl
  let h48 := pos h (eq1241 r) rfl
  let h49 := pos h (eq1242 r) rfl
  let h50 := pos h (eq1243 r) rfl
  fourTest r.q 3 0 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_10_up r 0 h9 h10 h11 h12 h13)
    (cut3_10_z_up r 10 4 h14 h15 h16 h17 h18)
    (cut0_3_z_10p r 3 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 3 0 h24 h25 h26 h27 h28 h29)
    (cut0_10_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_10p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 3 h40 h41 h42 h43 h44 h45)
    (cut4_10_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut10_3_z_up r 4 10)
    (cut10_0_z_up r 4 3)
    (cut10_4_z_up r 4 0)

theorem seed14946 (r : Model) : Yes (asgn r) (seeds 14946) :=
  moveClause r 14946 (sparseMask 0xc800c900d000d400d800dc01340138013c01400144016001640168016c040404100416041c0422049004920494049604a804aa04ac04ae060c06120618061e062406660668066a066c069406960698069a06e706f006f606fc0702073e0740074207440768076a076c076e09e90b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq820 r) rfl
  let h10 := pos h (eq821 r) rfl
  let h11 := pos h (eq822 r) rfl
  let h12 := pos h (eq823 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq585 r) rfl
  let h32 := pos h (eq586 r) rfl
  let h33 := pos h (eq587 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq949 r) rfl
  let h41 := pos h (eq950 r) rfl
  let h42 := pos h (eq951 r) rfl
  let h43 := pos h (eq952 r) rfl
  let h44 := pos h (eq597 r) rfl
  let h45 := pos h (eq598 r) rfl
  let h46 := pos h (eq599 r) rfl
  let h47 := pos h (eq600 r) rfl
  let h48 := pos h (eq177 r) rfl
  let h49 := pos h (eq179 r) rfl
  let h50 := pos h (eq181 r) rfl
  let h51 := pos h (eq183 r) rfl
  let h52 := pos h (eq843 r) rfl
  let h53 := pos h (eq844 r) rfl
  let h54 := pos h (eq845 r) rfl
  let h55 := pos h (eq846 r) rfl
  fourTest r.q 3 0 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_6_up r 0 h9 h10 h11 h12)
    (cut3_6_z_5p r 6 h13 h14 h15 h16)
    (cut0_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_6_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_6p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 3 h35 h36 h37 h38 h39)
    (cut5_6_z_up r 0 5 h40 h41 h42 h43)
    (cut6_3_z_up r 5 6 h44 h45 h46 h47)
    (cut6_0_z_up r 5 3 h48 h49 h50 h51)
    (cut6_5_z_up r 5 0 h52 h53 h54 h55)

theorem seed14947 (r : Model) : Yes (asgn r) (seeds 14947) :=
  moveClause r 14947 (sparseMask 0xc800cc00cd00d400d800dc01340138013c014001440186018a018e0404040a0416041c0422048e04920494049604c004c204c4060c06120618061e062406640668066a066c06aa06ac06ae07b107b807be07c407ca080008020804080608260828082a082c09e90b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq819 r) rfl
  let h10 := pos h (eq821 r) rfl
  let h11 := pos h (eq822 r) rfl
  let h12 := pos h (eq823 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq989 r) rfl
  let h28 := pos h (eq992 r) rfl
  let h29 := pos h (eq995 r) rfl
  let h30 := pos h (eq998 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq586 r) rfl
  let h33 := pos h (eq587 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq1044 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  let h44 := pos h (eq609 r) rfl
  let h45 := pos h (eq610 r) rfl
  let h46 := pos h (eq611 r) rfl
  let h47 := pos h (eq196 r) rfl
  let h48 := pos h (eq198 r) rfl
  let h49 := pos h (eq200 r) rfl
  let h50 := pos h (eq854 r) rfl
  let h51 := pos h (eq855 r) rfl
  let h52 := pos h (eq856 r) rfl
  fourTest r.q 3 0 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_7_up r 0 h9 h10 h11 h12)
    (cut3_7_z_5p r 7 h13 h14 h15 h16)
    (cut0_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_7_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_7p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 3 h35 h36 h37 h38 h39)
    (cut5_7_z_up r 0 5 h40 h41 h42 h43)
    (cut7_3_z_up r 5 7 h44 h45 h46)
    (cut7_0_z_up r 5 3 h47 h48 h49)
    (cut7_5_z_up r 5 0 h50 h51 h52)

theorem seed14948 (r : Model) : Yes (asgn r) (seeds 14948) :=
  moveClause r 14948 (sparseMask 0xc800cc00d000d100d800dc01340138013c0140014401a601aa0404040a0410041c0422048e04900494049604d604d8060c06120618061e062406640666066a066c06be06c00865086c08700876087c08ac08ae08b008b208ce08d008d208d409e90b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq819 r) rfl
  let h10 := pos h (eq820 r) rfl
  let h11 := pos h (eq822 r) rfl
  let h12 := pos h (eq823 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq1079 r) rfl
  let h28 := pos h (eq1081 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq585 r) rfl
  let h33 := pos h (eq587 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq620 r) rfl
  let h45 := pos h (eq621 r) rfl
  let h46 := pos h (eq212 r) rfl
  let h47 := pos h (eq214 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 3 0 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_8_up r 0 h9 h10 h11 h12)
    (cut3_8_z_5p r 8 h13 h14 h15 h16)
    (cut0_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_8_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_8p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 3 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 0 5 h40 h41 h42 h43)
    (cut8_3_z_up r 5 8 h44 h45)
    (cut8_0_z_up r 5 3 h46 h47)
    (cut8_5_z_up r 5 0 h48 h49)

theorem seed14949 (r : Model) : Yes (asgn r) (seeds 14949) :=
  moveClause r 14949 (sparseMask 0xc800cc00d000d400d500dc01340138013c0140014401c00404040a041004160422048e04900492049604ea060c06120618061e0624066406660668066c06d008fd09040908090c091209360938093a093c095009520954095609e90b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq819 r) rfl
  let h10 := pos h (eq820 r) rfl
  let h11 := pos h (eq821 r) rfl
  let h12 := pos h (eq823 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq524 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq1155 r) rfl
  let h28 := pos h (eq1157 r) rfl
  let h29 := pos h (eq1159 r) rfl
  let h30 := pos h (eq1162 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq585 r) rfl
  let h33 := pos h (eq586 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq1193 r) rfl
  let h41 := pos h (eq1194 r) rfl
  let h42 := pos h (eq1195 r) rfl
  let h43 := pos h (eq1196 r) rfl
  let h44 := pos h (eq630 r) rfl
  let h45 := pos h (eq225 r) rfl
  let h46 := pos h (eq873 r) rfl
  fourTest r.q 3 0 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_9_up r 0 h9 h10 h11 h12)
    (cut3_9_z_5p r 9 h13 h14 h15 h16)
    (cut0_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_9_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_9p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 3 h35 h36 h37 h38 h39)
    (cut5_9_z_up r 0 5 h40 h41 h42 h43)
    (cut9_3_z_up r 5 9 h44)
    (cut9_0_z_up r 5 3 h45)
    (cut9_5_z_up r 5 0 h46)

theorem seed14950 (r : Model) : Yes (asgn r) (seeds 14950) :=
  moveClause r 14950 (sparseMask 0xc800cc00d000d400d800d901340138013c014001440404040a04100416041c048e049004920494060c06120618061e0624066406660668066a09710978097c0980098409a209a409a609a809b809ba09bc09be09e90b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq109 r) rfl
  let h9 := pos h (eq819 r) rfl
  let h10 := pos h (eq820 r) rfl
  let h11 := pos h (eq821 r) rfl
  let h12 := pos h (eq822 r) rfl
  let h13 := pos h (eq1234 r) rfl
  let h14 := pos h (eq1235 r) rfl
  let h15 := pos h (eq1236 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq524 r) rfl
  let h21 := pos h (eq527 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq1213 r) rfl
  let h28 := pos h (eq1215 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq585 r) rfl
  let h33 := pos h (eq586 r) rfl
  let h34 := pos h (eq587 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 3 0 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_10_up r 0 h9 h10 h11 h12)
    (cut3_10_z_5p r 10 h13 h14 h15 h16)
    (cut0_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_10_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_10p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 3 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 0 5 h40 h41 h42 h43)
    (cut10_3_z_up r 5 10)
    (cut10_0_z_up r 5 3)
    (cut10_5_z_up r 5 0)

theorem seed14951 (r : Model) : Yes (asgn r) (seeds 14951) :=
  moveClause r 14951 (sparseMask 0xc500cc00d000d400d800dc0138013c01400144016001640168016c040a04100416041c0422049004920494049604a804aa04ac04ae060906120618061e062406660668066a066c069406960698069a06ea06f006f606fc0702073e0740074207440768076a076c076e09e90bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq103 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq928 r) rfl
  let h10 := pos h (eq929 r) rfl
  let h11 := pos h (eq930 r) rfl
  let h12 := pos h (eq931 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq518 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq778 r) rfl
  let h28 := pos h (eq781 r) rfl
  let h29 := pos h (eq784 r) rfl
  let h30 := pos h (eq787 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq599 r) rfl
  let h34 := pos h (eq600 r) rfl
  let h35 := pos h (eq177 r) rfl
  let h36 := pos h (eq179 r) rfl
  let h37 := pos h (eq181 r) rfl
  let h38 := pos h (eq183 r) rfl
  let h39 := pos h (eq843 r) rfl
  let h40 := pos h (eq844 r) rfl
  let h41 := pos h (eq845 r) rfl
  let h42 := pos h (eq846 r) rfl
  let h43 := pos h (eq585 r) rfl
  let h44 := pos h (eq586 r) rfl
  let h45 := pos h (eq587 r) rfl
  let h46 := pos h (eq588 r) rfl
  let h47 := pos h (eq157 r) rfl
  let h48 := pos h (eq159 r) rfl
  let h49 := pos h (eq161 r) rfl
  let h50 := pos h (eq163 r) rfl
  let h51 := pos h (eq949 r) rfl
  let h52 := pos h (eq950 r) rfl
  let h53 := pos h (eq951 r) rfl
  let h54 := pos h (eq952 r) rfl
  fourTest r.q 3 0 6 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_5_up r 0 h9 h10 h11 h12)
    (cut3_5_z_6p r 5 h13 h14 h15 h16)
    (cut0_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_5_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_up r 0 5 h31 h32 h33 h34)
    (cut6_0_z_up r 0 3 h35 h36 h37 h38)
    (cut6_5_z_up r 0 6 h39 h40 h41 h42)
    (cut5_3_6_up r 5 h43 h44 h45 h46)
    (cut5_0_6_up r 3 h47 h48 h49 h50)
    (cut5_6_z_up r 6 0 h51 h52 h53 h54)

theorem seed14952 (r : Model) : Yes (asgn r) (seeds 14952) :=
  moveClause r 14952 (sparseMask 0xc800cc00cd00d400d800dc016001640168016c0186018a018e0404040a0416041c042204aa04ac04ae04c004c204c406ea06f006f606fc0702073c074007420744077c077e078007b407b507be07c407ca07fe0802080408060838083a083c09e90bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq927 r) rfl
  let h10 := pos h (eq929 r) rfl
  let h11 := pos h (eq930 r) rfl
  let h12 := pos h (eq931 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq987 r) rfl
  let h28 := pos h (eq992 r) rfl
  let h29 := pos h (eq995 r) rfl
  let h30 := pos h (eq998 r) rfl
  let h31 := pos h (eq598 r) rfl
  let h32 := pos h (eq599 r) rfl
  let h33 := pos h (eq600 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq609 r) rfl
  let h42 := pos h (eq610 r) rfl
  let h43 := pos h (eq611 r) rfl
  let h44 := pos h (eq196 r) rfl
  let h45 := pos h (eq198 r) rfl
  let h46 := pos h (eq200 r) rfl
  let h47 := pos h (eq959 r) rfl
  let h48 := pos h (eq960 r) rfl
  let h49 := pos h (eq961 r) rfl
  fourTest r.q 3 0 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_7_up r 0 h9 h10 h11 h12)
    (cut3_7_z_6p r 7 h13 h14 h15 h16)
    (cut0_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_7_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_7p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 3 h34 h35 h36 h37)
    (cut6_7_z_up r 0 6 h38 h39 h40)
    (cut7_3_z_up r 6 7 h41 h42 h43)
    (cut7_0_z_up r 6 3 h44 h45 h46)
    (cut7_6_z_up r 6 0 h47 h48 h49)

theorem seed14953 (r : Model) : Yes (asgn r) (seeds 14953) :=
  moveClause r 14953 (sparseMask 0xc800cc00d000d100d800dc016001640168016c01a601aa0404040a0410041c042204a804ac04ae04d604d806ea06f006f606fc0702073c073e07420744078e07900868086908700876087c08aa08ae08b008b208de08e008e209e90bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq927 r) rfl
  let h10 := pos h (eq928 r) rfl
  let h11 := pos h (eq930 r) rfl
  let h12 := pos h (eq931 r) rfl
  let h13 := pos h (eq1110 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1081 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq599 r) rfl
  let h33 := pos h (eq600 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq620 r) rfl
  let h42 := pos h (eq621 r) rfl
  let h43 := pos h (eq212 r) rfl
  let h44 := pos h (eq214 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 3 0 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_8_up r 0 h9 h10 h11 h12)
    (cut3_8_z_6p r 8 h13 h14 h15 h16)
    (cut0_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_8_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_8p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 3 h34 h35 h36 h37)
    (cut6_8_z_up r 0 6 h38 h39 h40)
    (cut8_3_z_up r 6 8 h41 h42)
    (cut8_0_z_up r 6 3 h43 h44)
    (cut8_6_z_up r 6 0 h45 h46)

theorem seed14954 (r : Model) : Yes (asgn r) (seeds 14954) :=
  moveClause r 14954 (sparseMask 0xc800cc00d000d400d500dc016001640168016c01c00404040a04100416042204a804aa04ae04ea06ea06f006f606fc0702073c073e07400744079e090009010908090c091209340938093a093c095c095e096009e90bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq927 r) rfl
  let h10 := pos h (eq928 r) rfl
  let h11 := pos h (eq929 r) rfl
  let h12 := pos h (eq931 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq524 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq1153 r) rfl
  let h28 := pos h (eq1157 r) rfl
  let h29 := pos h (eq1159 r) rfl
  let h30 := pos h (eq1162 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq600 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq630 r) rfl
  let h42 := pos h (eq225 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 3 0 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_9_up r 0 h9 h10 h11 h12)
    (cut3_9_z_6p r 9 h13 h14 h15 h16)
    (cut0_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_9_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_9p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 3 h34 h35 h36 h37)
    (cut6_9_z_up r 0 6 h38 h39 h40)
    (cut9_3_z_up r 6 9 h41)
    (cut9_0_z_up r 6 3 h42)
    (cut9_6_z_up r 6 0 h43)

theorem seed14955 (r : Model) : Yes (asgn r) (seeds 14955) :=
  moveClause r 14955 (sparseMask 0xc800cc00d000d400d800d9016001640168016c0404040a04100416041c04a804aa04ac06ea06f006f606fc0702073c073e0740074209740975097c0980098409a009a409a609a809c209c409c609e90bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq109 r) rfl
  let h9 := pos h (eq927 r) rfl
  let h10 := pos h (eq928 r) rfl
  let h11 := pos h (eq929 r) rfl
  let h12 := pos h (eq930 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1235 r) rfl
  let h15 := pos h (eq1236 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq524 r) rfl
  let h21 := pos h (eq527 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1215 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq599 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 3 0 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_10_up r 0 h9 h10 h11 h12)
    (cut3_10_z_6p r 10 h13 h14 h15 h16)
    (cut0_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_10_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_10p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 3 h34 h35 h36 h37)
    (cut6_10_z_up r 0 6 h38 h39 h40)
    (cut10_3_z_up r 6 10)
    (cut10_0_z_up r 6 3)
    (cut10_6_z_up r 6 0)

theorem seed14956 (r : Model) : Yes (asgn r) (seeds 14956) :=
  moveClause r 14956 (sparseMask 0xc500cc00d000d400d800dc0134013c014001440186018a018e040a04100416041c0422048e04920494049604c004c204c4060c060f0618061e062406640668066a066c06aa06ac06ae07b407b807be07c407ca080008020804080608260828082a082c09e90c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq103 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1026 r) rfl
  let h11 := pos h (eq1027 r) rfl
  let h12 := pos h (eq1028 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq518 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq775 r) rfl
  let h28 := pos h (eq781 r) rfl
  let h29 := pos h (eq784 r) rfl
  let h30 := pos h (eq787 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq611 r) rfl
  let h34 := pos h (eq196 r) rfl
  let h35 := pos h (eq198 r) rfl
  let h36 := pos h (eq200 r) rfl
  let h37 := pos h (eq854 r) rfl
  let h38 := pos h (eq855 r) rfl
  let h39 := pos h (eq856 r) rfl
  let h40 := pos h (eq584 r) rfl
  let h41 := pos h (eq586 r) rfl
  let h42 := pos h (eq587 r) rfl
  let h43 := pos h (eq588 r) rfl
  let h44 := pos h (eq155 r) rfl
  let h45 := pos h (eq159 r) rfl
  let h46 := pos h (eq161 r) rfl
  let h47 := pos h (eq163 r) rfl
  let h48 := pos h (eq1044 r) rfl
  let h49 := pos h (eq1045 r) rfl
  let h50 := pos h (eq1046 r) rfl
  let h51 := pos h (eq1047 r) rfl
  fourTest r.q 3 0 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_5_up r 0 h9 h10 h11 h12)
    (cut3_5_z_7p r 5 h13 h14 h15 h16)
    (cut0_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_5_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_up r 0 5 h31 h32 h33)
    (cut7_0_z_up r 0 3 h34 h35 h36)
    (cut7_5_z_up r 0 7 h37 h38 h39)
    (cut5_3_7_up r 5 h40 h41 h42 h43)
    (cut5_0_7_up r 3 h44 h45 h46 h47)
    (cut5_7_z_up r 7 0 h48 h49 h50 h51)

theorem seed14957 (r : Model) : Yes (asgn r) (seeds 14957) :=
  moveClause r 14957 (sparseMask 0xc800c900d000d400d800dc01640168016c0186018a018e040404100416041c042204aa04ac04ae04c004c204c406ea06ed06f606fc0702073c074007420744077c077e078007b407b807be07c407ca07fe0802080408060838083a083c09e90c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1026 r) rfl
  let h11 := pos h (eq1027 r) rfl
  let h12 := pos h (eq1028 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq886 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq611 r) rfl
  let h34 := pos h (eq196 r) rfl
  let h35 := pos h (eq198 r) rfl
  let h36 := pos h (eq200 r) rfl
  let h37 := pos h (eq959 r) rfl
  let h38 := pos h (eq960 r) rfl
  let h39 := pos h (eq961 r) rfl
  let h40 := pos h (eq598 r) rfl
  let h41 := pos h (eq599 r) rfl
  let h42 := pos h (eq600 r) rfl
  let h43 := pos h (eq179 r) rfl
  let h44 := pos h (eq181 r) rfl
  let h45 := pos h (eq183 r) rfl
  let h46 := pos h (eq1053 r) rfl
  let h47 := pos h (eq1054 r) rfl
  let h48 := pos h (eq1055 r) rfl
  fourTest r.q 3 0 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_6_up r 0 h9 h10 h11 h12)
    (cut3_6_z_7p r 6 h13 h14 h15 h16)
    (cut0_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_6_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_up r 0 6 h31 h32 h33)
    (cut7_0_z_up r 0 3 h34 h35 h36)
    (cut7_6_z_up r 0 7 h37 h38 h39)
    (cut6_3_7_up r 6 h40 h41 h42)
    (cut6_0_7_up r 3 h43 h44 h45)
    (cut6_7_z_up r 7 0 h46 h47 h48)

theorem seed14958 (r : Model) : Yes (asgn r) (seeds 14958) :=
  moveClause r 14958 (sparseMask 0xc800cc00d000d100d800dc0186018a018e01a601aa0404040a0410041c042204c204c404d604d807b407b807be07c407ca07fe0800080408060848084a0868086c086d0876087c08aa08ac08b008b208ec08ee09e90c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1025 r) rfl
  let h11 := pos h (eq1027 r) rfl
  let h12 := pos h (eq1028 r) rfl
  let h13 := pos h (eq1110 r) rfl
  let h14 := pos h (eq1111 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq610 r) rfl
  let h32 := pos h (eq611 r) rfl
  let h33 := pos h (eq196 r) rfl
  let h34 := pos h (eq198 r) rfl
  let h35 := pos h (eq200 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq620 r) rfl
  let h39 := pos h (eq621 r) rfl
  let h40 := pos h (eq212 r) rfl
  let h41 := pos h (eq214 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 3 0 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_8_up r 0 h9 h10 h11 h12)
    (cut3_8_z_7p r 8 h13 h14 h15 h16)
    (cut0_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_8_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_8p r 0 h31 h32)
    (cut7_0_z_up r 0 3 h33 h34 h35)
    (cut7_8_z_up r 0 7 h36 h37)
    (cut8_3_z_up r 7 8 h38 h39)
    (cut8_0_z_up r 7 3 h40 h41)
    (cut8_7_z_up r 7 0 h42 h43)

theorem seed14959 (r : Model) : Yes (asgn r) (seeds 14959) :=
  moveClause r 14959 (sparseMask 0xc800cc00d000d400d500dc0186018a018e01c00404040a04100416042204c004c404ea07b407b807be07c407ca07fe0800080208060856090009040905090c091209340936093a093c0966096809e90c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1025 r) rfl
  let h11 := pos h (eq1026 r) rfl
  let h12 := pos h (eq1028 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1180 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq524 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq1153 r) rfl
  let h28 := pos h (eq1155 r) rfl
  let h29 := pos h (eq1159 r) rfl
  let h30 := pos h (eq1162 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq611 r) rfl
  let h33 := pos h (eq196 r) rfl
  let h34 := pos h (eq198 r) rfl
  let h35 := pos h (eq200 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq630 r) rfl
  let h39 := pos h (eq225 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 3 0 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_9_up r 0 h9 h10 h11 h12)
    (cut3_9_z_7p r 9 h13 h14 h15 h16)
    (cut0_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_9_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_9p r 0 h31 h32)
    (cut7_0_z_up r 0 3 h33 h34 h35)
    (cut7_9_z_up r 0 7 h36 h37)
    (cut9_3_z_up r 7 9 h38)
    (cut9_0_z_up r 7 3 h39)
    (cut9_7_z_up r 7 0 h40)

theorem seed14960 (r : Model) : Yes (asgn r) (seeds 14960) :=
  moveClause r 14960 (sparseMask 0xc800cc00d000d400d800d90186018a018e0404040a04100416041c04c004c207b407b807be07c407ca07fe0800080208040974097809790980098409a009a209a609a809ca09cc09e90c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq109 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1025 r) rfl
  let h11 := pos h (eq1026 r) rfl
  let h12 := pos h (eq1027 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1236 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq524 r) rfl
  let h21 := pos h (eq527 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1213 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq196 r) rfl
  let h34 := pos h (eq198 r) rfl
  let h35 := pos h (eq200 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 3 0 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_10_up r 0 h9 h10 h11 h12)
    (cut3_10_z_7p r 10 h13 h14 h15 h16)
    (cut0_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_10_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_10p r 0 h31 h32)
    (cut7_0_z_up r 0 3 h33 h34 h35)
    (cut7_10_z_up r 0 7 h36 h37)
    (cut10_3_z_up r 7 10)
    (cut10_0_z_up r 7 3)
    (cut10_7_z_up r 7 0)

theorem seed14961 (r : Model) : Yes (asgn r) (seeds 14961) :=
  moveClause r 14961 (sparseMask 0xc500cc00d000d400d800dc013401380140014401a601aa040a04100416041c0422048e04900494049604d604d8060c06120615061e062406640666066a066c06be06c00868086c08700876087c08ac08ae08b008b208ce08d008d208d409e90c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq103 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1111 r) rfl
  let h10 := pos h (eq1112 r) rfl
  let h11 := pos h (eq1113 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq518 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq775 r) rfl
  let h28 := pos h (eq778 r) rfl
  let h29 := pos h (eq784 r) rfl
  let h30 := pos h (eq787 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq621 r) rfl
  let h33 := pos h (eq212 r) rfl
  let h34 := pos h (eq214 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq584 r) rfl
  let h38 := pos h (eq585 r) rfl
  let h39 := pos h (eq587 r) rfl
  let h40 := pos h (eq588 r) rfl
  let h41 := pos h (eq155 r) rfl
  let h42 := pos h (eq157 r) rfl
  let h43 := pos h (eq161 r) rfl
  let h44 := pos h (eq163 r) rfl
  let h45 := pos h (eq1128 r) rfl
  let h46 := pos h (eq1129 r) rfl
  let h47 := pos h (eq1130 r) rfl
  let h48 := pos h (eq1131 r) rfl
  fourTest r.q 3 0 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_5_up r 0 h9 h10 h11 h12)
    (cut3_5_z_8p r 5 h13 h14 h15 h16)
    (cut0_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_5_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_up r 0 5 h31 h32)
    (cut8_0_z_up r 0 3 h33 h34)
    (cut8_5_z_up r 0 8 h35 h36)
    (cut5_3_8_up r 5 h37 h38 h39 h40)
    (cut5_0_8_up r 3 h41 h42 h43 h44)
    (cut5_8_z_up r 8 0 h45 h46 h47 h48)

theorem seed14962 (r : Model) : Yes (asgn r) (seeds 14962) :=
  moveClause r 14962 (sparseMask 0xc800c900d000d400d800dc01600168016c01a601aa040404100416041c042204a804ac04ae04d604d806ea06f006f306fc0702073c073e07420744078e07900868086c08700876087c08aa08ae08b008b208de08e008e209e90c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1112 r) rfl
  let h11 := pos h (eq1113 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq886 r) rfl
  let h28 := pos h (eq889 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq621 r) rfl
  let h33 := pos h (eq212 r) rfl
  let h34 := pos h (eq214 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq597 r) rfl
  let h38 := pos h (eq599 r) rfl
  let h39 := pos h (eq600 r) rfl
  let h40 := pos h (eq177 r) rfl
  let h41 := pos h (eq181 r) rfl
  let h42 := pos h (eq183 r) rfl
  let h43 := pos h (eq1136 r) rfl
  let h44 := pos h (eq1137 r) rfl
  let h45 := pos h (eq1138 r) rfl
  fourTest r.q 3 0 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_6_up r 0 h9 h10 h11 h12)
    (cut3_6_z_8p r 6 h13 h14 h15 h16)
    (cut0_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_6_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_up r 0 6 h31 h32)
    (cut8_0_z_up r 0 3 h33 h34)
    (cut8_6_z_up r 0 8 h35 h36)
    (cut6_3_8_up r 6 h37 h38 h39)
    (cut6_0_8_up r 3 h40 h41 h42)
    (cut6_8_z_up r 8 0 h43 h44 h45)

theorem seed14963 (r : Model) : Yes (asgn r) (seeds 14963) :=
  moveClause r 14963 (sparseMask 0xc800cc00cd00d400d800dc018a018e01a601aa0404040a0416041c042204c204c404d604d807b407b807bb07c407ca07fe0800080408060848084a0868086c08700876087c08aa08ac08b008b208ec08ee09e90c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1111 r) rfl
  let h11 := pos h (eq1113 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1025 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq987 r) rfl
  let h28 := pos h (eq989 r) rfl
  let h29 := pos h (eq995 r) rfl
  let h30 := pos h (eq998 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq621 r) rfl
  let h33 := pos h (eq212 r) rfl
  let h34 := pos h (eq214 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq610 r) rfl
  let h38 := pos h (eq611 r) rfl
  let h39 := pos h (eq198 r) rfl
  let h40 := pos h (eq200 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 3 0 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_7_up r 0 h9 h10 h11 h12)
    (cut3_7_z_8p r 7 h13 h14 h15 h16)
    (cut0_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_7_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_up r 0 7 h31 h32)
    (cut8_0_z_up r 0 3 h33 h34)
    (cut8_7_z_up r 0 8 h35 h36)
    (cut7_3_8_up r 7 h37 h38)
    (cut7_0_8_up r 3 h39 h40)
    (cut7_8_z_up r 8 0 h41 h42)

theorem seed14964 (r : Model) : Yes (asgn r) (seeds 14964) :=
  moveClause r 14964 (sparseMask 0xc800cc00d000d400d500dc01a601aa01c00404040a04100416042204d804ea0868086c08700876087c08aa08ac08ae08b208f609000904090809090912093409360938093c096e09e90c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1111 r) rfl
  let h11 := pos h (eq1112 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1180 r) rfl
  let h15 := pos h (eq1181 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq524 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq1153 r) rfl
  let h28 := pos h (eq1155 r) rfl
  let h29 := pos h (eq1157 r) rfl
  let h30 := pos h (eq1162 r) rfl
  let h31 := pos h (eq621 r) rfl
  let h32 := pos h (eq212 r) rfl
  let h33 := pos h (eq214 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq630 r) rfl
  let h36 := pos h (eq225 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 3 0 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_9_up r 0 h9 h10 h11 h12)
    (cut3_9_z_8p r 9 h13 h14 h15 h16)
    (cut0_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_9_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_9p r 0 h31)
    (cut8_0_z_up r 0 3 h32 h33)
    (cut8_9_z_up r 0 8 h34)
    (cut9_3_z_up r 8 9 h35)
    (cut9_0_z_up r 8 3 h36)
    (cut9_8_z_up r 8 0 h37)

theorem seed14965 (r : Model) : Yes (asgn r) (seeds 14965) :=
  moveClause r 14965 (sparseMask 0xc800cc00d000d400d800d901a601aa0404040a04100416041c04d60868086c08700876087c08aa08ac08ae08b009740978097c097d098409a009a209a409a809d009e90c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq109 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1111 r) rfl
  let h11 := pos h (eq1112 r) rfl
  let h12 := pos h (eq1113 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq524 r) rfl
  let h21 := pos h (eq527 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1213 r) rfl
  let h29 := pos h (eq1215 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq212 r) rfl
  let h33 := pos h (eq214 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 3 0 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_10_up r 0 h9 h10 h11 h12)
    (cut3_10_z_8p r 10 h13 h14 h15 h16)
    (cut0_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_10_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_10p r 0 h31)
    (cut8_0_z_up r 0 3 h32 h33)
    (cut8_10_z_up r 0 8 h34)
    (cut10_3_z_up r 8 10)
    (cut10_0_z_up r 8 3)
    (cut10_8_z_up r 8 0)

theorem seed14966 (r : Model) : Yes (asgn r) (seeds 14966) :=
  moveClause r 14966 (sparseMask 0xc500cc00d000d400d800dc01340138013c014401c0040a04100416041c0422048e04900492049604ea060c06120618061b0624066406660668066c06d0090009040908090c091209360938093a093c095009520954095609e90c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq103 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1180 r) rfl
  let h10 := pos h (eq1181 r) rfl
  let h11 := pos h (eq1182 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq518 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1155 r) rfl
  let h24 := pos h (eq1157 r) rfl
  let h25 := pos h (eq1159 r) rfl
  let h26 := pos h (eq1162 r) rfl
  let h27 := pos h (eq775 r) rfl
  let h28 := pos h (eq778 r) rfl
  let h29 := pos h (eq781 r) rfl
  let h30 := pos h (eq787 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq225 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq584 r) rfl
  let h35 := pos h (eq585 r) rfl
  let h36 := pos h (eq586 r) rfl
  let h37 := pos h (eq588 r) rfl
  let h38 := pos h (eq155 r) rfl
  let h39 := pos h (eq157 r) rfl
  let h40 := pos h (eq159 r) rfl
  let h41 := pos h (eq163 r) rfl
  let h42 := pos h (eq1193 r) rfl
  let h43 := pos h (eq1194 r) rfl
  let h44 := pos h (eq1195 r) rfl
  let h45 := pos h (eq1196 r) rfl
  fourTest r.q 3 0 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_5_up r 0 h9 h10 h11 h12)
    (cut3_5_z_9p r 5 h13 h14 h15 h16)
    (cut0_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut0_9_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_5_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 0 5 h31)
    (cut9_0_z_up r 0 3 h32)
    (cut9_5_z_up r 0 9 h33)
    (cut5_3_9_up r 5 h34 h35 h36 h37)
    (cut5_0_9_up r 3 h38 h39 h40 h41)
    (cut5_9_z_up r 9 0 h42 h43 h44 h45)

theorem seed14967 (r : Model) : Yes (asgn r) (seeds 14967) :=
  moveClause r 14967 (sparseMask 0xc800c900d000d400d800dc01600164016c01c0040404100416041c042204a804aa04ae04ea06ea06f006f606f90702073c073e07400744079e090009040908090c091209340938093a093c095c095e096009e90c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1181 r) rfl
  let h11 := pos h (eq1182 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1155 r) rfl
  let h24 := pos h (eq1157 r) rfl
  let h25 := pos h (eq1159 r) rfl
  let h26 := pos h (eq1162 r) rfl
  let h27 := pos h (eq886 r) rfl
  let h28 := pos h (eq889 r) rfl
  let h29 := pos h (eq892 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq225 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq600 r) rfl
  let h37 := pos h (eq177 r) rfl
  let h38 := pos h (eq179 r) rfl
  let h39 := pos h (eq183 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 3 0 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_6_up r 0 h9 h10 h11 h12)
    (cut3_6_z_9p r 6 h13 h14 h15 h16)
    (cut0_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut0_9_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_6_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 0 6 h31)
    (cut9_0_z_up r 0 3 h32)
    (cut9_6_z_up r 0 9 h33)
    (cut6_3_9_up r 6 h34 h35 h36)
    (cut6_0_9_up r 3 h37 h38 h39)
    (cut6_9_z_up r 9 0 h40 h41 h42)

theorem seed14968 (r : Model) : Yes (asgn r) (seeds 14968) :=
  moveClause r 14968 (sparseMask 0xc800cc00cd00d400d800dc0186018e01c00404040a0416041c042204c004c404ea07b407b807be07c107ca07fe0800080208060856090009040908090c091209340936093a093c0966096809e90c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1180 r) rfl
  let h11 := pos h (eq1182 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1025 r) rfl
  let h15 := pos h (eq1026 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1155 r) rfl
  let h24 := pos h (eq1157 r) rfl
  let h25 := pos h (eq1159 r) rfl
  let h26 := pos h (eq1162 r) rfl
  let h27 := pos h (eq987 r) rfl
  let h28 := pos h (eq989 r) rfl
  let h29 := pos h (eq992 r) rfl
  let h30 := pos h (eq998 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq225 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq609 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq196 r) rfl
  let h37 := pos h (eq200 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 3 0 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_7_up r 0 h9 h10 h11 h12)
    (cut3_7_z_9p r 7 h13 h14 h15 h16)
    (cut0_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut0_9_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_7_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 0 7 h31)
    (cut9_0_z_up r 0 3 h32)
    (cut9_7_z_up r 0 9 h33)
    (cut7_3_9_up r 7 h34 h35)
    (cut7_0_9_up r 3 h36 h37)
    (cut7_9_z_up r 9 0 h38 h39)

theorem seed14969 (r : Model) : Yes (asgn r) (seeds 14969) :=
  moveClause r 14969 (sparseMask 0xc800cc00d000d100d800dc01aa01c00404040a0410041c042204d804ea0868086c08700873087c08aa08ac08ae08b208f6090009040908090c0912093409360938093c096e09e90c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1180 r) rfl
  let h11 := pos h (eq1181 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq1110 r) rfl
  let h14 := pos h (eq1111 r) rfl
  let h15 := pos h (eq1112 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1155 r) rfl
  let h24 := pos h (eq1157 r) rfl
  let h25 := pos h (eq1159 r) rfl
  let h26 := pos h (eq1162 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq225 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq621 r) rfl
  let h35 := pos h (eq214 r) rfl
  let h36 := pos h (eq1208 r) rfl
  fourTest r.q 3 0 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_8_up r 0 h9 h10 h11 h12)
    (cut3_8_z_9p r 8 h13 h14 h15 h16)
    (cut0_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut0_9_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_8_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 0 8 h31)
    (cut9_0_z_up r 0 3 h32)
    (cut9_8_z_up r 0 9 h33)
    (cut8_3_9_up r 8 h34)
    (cut8_0_9_up r 3 h35)
    (cut8_9_z_up r 9 0 h36)

theorem seed14970 (r : Model) : Yes (asgn r) (seeds 14970) :=
  moveClause r 14970 (sparseMask 0xc800cc00d000d400d800d901c00404040a04100416041c090009040908090c0912093409360938093a09740978097c0980098109a009a209a409a609e90c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq109 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1180 r) rfl
  let h11 := pos h (eq1181 r) rfl
  let h12 := pos h (eq1182 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1236 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq524 r) rfl
  let h21 := pos h (eq527 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1155 r) rfl
  let h24 := pos h (eq1157 r) rfl
  let h25 := pos h (eq1159 r) rfl
  let h26 := pos h (eq1162 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1213 r) rfl
  let h29 := pos h (eq1215 r) rfl
  let h30 := pos h (eq1217 r) rfl
  let h31 := pos h (eq225 r) rfl
  fourTest r.q 3 0 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_0_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_10_up r 0 h9 h10 h11 h12)
    (cut3_10_z_9p r 10 h13 h14 h15 h16)
    (cut0_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut0_9_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_10_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_10p r 0)
    (cut9_0_z_up r 0 3 h31)
    (cut9_10_z_up r 0 9)
    (cut10_3_z_up r 9 10)
    (cut10_0_z_up r 9 3)
    (cut10_9_z_up r 9 0)

theorem seed14971 (r : Model) : Yes (asgn r) (seeds 14971) :=
  moveClause r 14971 (sparseMask 0xc500cc00d000d400d800dc01340138013c0140040a04100416041c0422048e049004920494060c06120618061e0621066406660668066a09740978097c0980098409a209a409a609a809b809ba09bc09be09e90ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq103 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1234 r) rfl
  let h10 := pos h (eq1235 r) rfl
  let h11 := pos h (eq1236 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq518 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq775 r) rfl
  let h28 := pos h (eq778 r) rfl
  let h29 := pos h (eq781 r) rfl
  let h30 := pos h (eq784 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq585 r) rfl
  let h33 := pos h (eq586 r) rfl
  let h34 := pos h (eq587 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq1245 r) rfl
  let h40 := pos h (eq1246 r) rfl
  let h41 := pos h (eq1247 r) rfl
  let h42 := pos h (eq1248 r) rfl
  fourTest r.q 3 0 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_5_up r 0 h9 h10 h11 h12)
    (cut3_5_z_10p r 5 h13 h14 h15 h16)
    (cut0_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_5_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 0 5)
    (cut10_0_z_up r 0 3)
    (cut10_5_z_up r 0 10)
    (cut5_3_10_up r 5 h31 h32 h33 h34)
    (cut5_0_10_up r 3 h35 h36 h37 h38)
    (cut5_10_z_up r 10 0 h39 h40 h41 h42)

theorem seed14972 (r : Model) : Yes (asgn r) (seeds 14972) :=
  moveClause r 14972 (sparseMask 0xc800c900d000d400d800dc016001640168040404100416041c042204a804aa04ac06ea06f006f606fc06ff073c073e0740074209740978097c0980098409a009a409a609a809c209c409c609e90ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq105 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1235 r) rfl
  let h11 := pos h (eq1236 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq930 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq886 r) rfl
  let h28 := pos h (eq889 r) rfl
  let h29 := pos h (eq892 r) rfl
  let h30 := pos h (eq895 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq599 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 3 0 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_6_up r 0 h9 h10 h11 h12)
    (cut3_6_z_10p r 6 h13 h14 h15 h16)
    (cut0_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_6_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 0 6)
    (cut10_0_z_up r 0 3)
    (cut10_6_z_up r 0 10)
    (cut6_3_10_up r 6 h31 h32 h33)
    (cut6_0_10_up r 3 h34 h35 h36)
    (cut6_10_z_up r 10 0 h37 h38 h39)

theorem seed14973 (r : Model) : Yes (asgn r) (seeds 14973) :=
  moveClause r 14973 (sparseMask 0xc800cc00cd00d400d800dc0186018a0404040a0416041c042204c004c207b407b807be07c407c707fe08000802080409740978097c0980098409a009a209a609a809ca09cc09e90ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq107 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1234 r) rfl
  let h11 := pos h (eq1236 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1025 r) rfl
  let h15 := pos h (eq1026 r) rfl
  let h16 := pos h (eq1027 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq987 r) rfl
  let h28 := pos h (eq989 r) rfl
  let h29 := pos h (eq992 r) rfl
  let h30 := pos h (eq995 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq196 r) rfl
  let h34 := pos h (eq198 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 3 0 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_7_up r 0 h9 h10 h11 h12)
    (cut3_7_z_10p r 7 h13 h14 h15 h16)
    (cut0_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_7_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 0 7)
    (cut10_0_z_up r 0 3)
    (cut10_7_z_up r 0 10)
    (cut7_3_10_up r 7 h31 h32)
    (cut7_0_10_up r 3 h33 h34)
    (cut7_10_z_up r 10 0 h35 h36)

theorem seed14974 (r : Model) : Yes (asgn r) (seeds 14974) :=
  moveClause r 14974 (sparseMask 0xc800cc00d000d100d800dc01a60404040a0410041c042204d60868086c08700876087908aa08ac08ae08b009740978097c0980098409a009a209a409a809d009e90ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq109 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1234 r) rfl
  let h11 := pos h (eq1235 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq1110 r) rfl
  let h14 := pos h (eq1111 r) rfl
  let h15 := pos h (eq1112 r) rfl
  let h16 := pos h (eq1113 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1084 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq212 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 3 0 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_8_up r 0 h9 h10 h11 h12)
    (cut3_8_z_10p r 8 h13 h14 h15 h16)
    (cut0_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_8_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 0 8)
    (cut10_0_z_up r 0 3)
    (cut10_8_z_up r 0 10)
    (cut8_3_10_up r 8 h31)
    (cut8_0_10_up r 3 h32)
    (cut8_10_z_up r 10 0 h33)

theorem seed14975 (r : Model) : Yes (asgn r) (seeds 14975) :=
  moveClause r 14975 (sparseMask 0xc800cc00d000d400d500dc0404040a041004160422090009040908090c090f093409360938093a09740978097c0980098409a009a209a409a609e90ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1270 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq101 r) rfl
  let h5 := pos h (eq103 r) rfl
  let h6 := pos h (eq105 r) rfl
  let h7 := pos h (eq107 r) rfl
  let h8 := pos h (eq111 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1234 r) rfl
  let h11 := pos h (eq1235 r) rfl
  let h12 := pos h (eq1236 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1180 r) rfl
  let h15 := pos h (eq1181 r) rfl
  let h16 := pos h (eq1182 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq524 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq1153 r) rfl
  let h28 := pos h (eq1155 r) rfl
  let h29 := pos h (eq1157 r) rfl
  let h30 := pos h (eq1159 r) rfl
  fourTest r.q 3 0 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_0_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_9_up r 0 h9 h10 h11 h12)
    (cut3_9_z_10p r 9 h13 h14 h15 h16)
    (cut0_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 3 0 h22 h23 h24 h25 h26)
    (cut0_9_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 0 9)
    (cut10_0_z_up r 0 3)
    (cut10_9_z_up r 0 10)
    (cut9_3_10_up r 9)
    (cut9_0_10_up r 3)
    (cut9_10_z_up r 10 0)

theorem seed14976 (r : Model) : Yes (asgn r) (seeds 14976) :=
  moveClause r 14976 (sparseMask 0x360040004a0054005e006800c500cc00d000d400d800dc01340138013c0140014401e201e801ee01f401fa0200023c023e0240024202440278027a027c027e0280040a04100416041c042204360438043a043c043e048e0490049204940496060c06120618061e0624063406360638063a063c066406660668066a066c0a4f0ac30b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq287 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq103 r) rfl
  let h10 := pos h (eq105 r) rfl
  let h11 := pos h (eq107 r) rfl
  let h12 := pos h (eq109 r) rfl
  let h13 := pos h (eq111 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq822 r) rfl
  let h18 := pos h (eq823 r) rfl
  let h19 := pos h (eq540 r) rfl
  let h20 := pos h (eq541 r) rfl
  let h21 := pos h (eq542 r) rfl
  let h22 := pos h (eq543 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq28 r) rfl
  let h25 := pos h (eq33 r) rfl
  let h26 := pos h (eq38 r) rfl
  let h27 := pos h (eq43 r) rfl
  let h28 := pos h (eq48 r) rfl
  let h29 := pos h (eq53 r) rfl
  let h30 := pos h (eq795 r) rfl
  let h31 := pos h (eq796 r) rfl
  let h32 := pos h (eq797 r) rfl
  let h33 := pos h (eq798 r) rfl
  let h34 := pos h (eq799 r) rfl
  let h35 := pos h (eq518 r) rfl
  let h36 := pos h (eq521 r) rfl
  let h37 := pos h (eq524 r) rfl
  let h38 := pos h (eq527 r) rfl
  let h39 := pos h (eq530 r) rfl
  let h40 := pos h (eq242 r) rfl
  let h41 := pos h (eq245 r) rfl
  let h42 := pos h (eq248 r) rfl
  let h43 := pos h (eq251 r) rfl
  let h44 := pos h (eq254 r) rfl
  let h45 := pos h (eq257 r) rfl
  let h46 := pos h (eq775 r) rfl
  let h47 := pos h (eq778 r) rfl
  let h48 := pos h (eq781 r) rfl
  let h49 := pos h (eq784 r) rfl
  let h50 := pos h (eq787 r) rfl
  let h51 := pos h (eq584 r) rfl
  let h52 := pos h (eq585 r) rfl
  let h53 := pos h (eq586 r) rfl
  let h54 := pos h (eq587 r) rfl
  let h55 := pos h (eq588 r) rfl
  let h56 := pos h (eq317 r) rfl
  let h57 := pos h (eq318 r) rfl
  let h58 := pos h (eq319 r) rfl
  let h59 := pos h (eq320 r) rfl
  let h60 := pos h (eq321 r) rfl
  let h61 := pos h (eq155 r) rfl
  let h62 := pos h (eq157 r) rfl
  let h63 := pos h (eq159 r) rfl
  let h64 := pos h (eq161 r) rfl
  let h65 := pos h (eq163 r) rfl
  fourTest r.q 3 1 0 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_5_up r 1 h9 h10 h11 h12 h13)
    (cut3_5_z_up r 5 0 h14 h15 h16 h17 h18)
    (cut1_3_z_5p r 3 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_5_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_5p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut0_5_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut5_3_z_up r 0 5 h51 h52 h53 h54 h55)
    (cut5_1_z_up r 0 3 h56 h57 h58 h59 h60)
    (cut5_0_z_up r 0 1 h61 h62 h63 h64 h65)

theorem seed14977 (r : Model) : Yes (asgn r) (seeds 14977) :=
  moveClause r 14977 (sparseMask 0x360040004a0054005e006800c800c900d000d400d800dc016001640168016c01e201e801ee01f401fa0200023a023e0240024202440292029402960298040404100416041c042204340438043a043c043e04a804aa04ac04ae06ea06f006f606fc070207100712071407160718073c073e0740074207440a4f0ac30bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq101 r) rfl
  let h10 := pos h (eq105 r) rfl
  let h11 := pos h (eq107 r) rfl
  let h12 := pos h (eq109 r) rfl
  let h13 := pos h (eq111 r) rfl
  let h14 := pos h (eq927 r) rfl
  let h15 := pos h (eq928 r) rfl
  let h16 := pos h (eq929 r) rfl
  let h17 := pos h (eq930 r) rfl
  let h18 := pos h (eq931 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq541 r) rfl
  let h21 := pos h (eq542 r) rfl
  let h22 := pos h (eq543 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq28 r) rfl
  let h25 := pos h (eq33 r) rfl
  let h26 := pos h (eq38 r) rfl
  let h27 := pos h (eq43 r) rfl
  let h28 := pos h (eq48 r) rfl
  let h29 := pos h (eq53 r) rfl
  let h30 := pos h (eq905 r) rfl
  let h31 := pos h (eq906 r) rfl
  let h32 := pos h (eq907 r) rfl
  let h33 := pos h (eq908 r) rfl
  let h34 := pos h (eq909 r) rfl
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq521 r) rfl
  let h37 := pos h (eq524 r) rfl
  let h38 := pos h (eq527 r) rfl
  let h39 := pos h (eq530 r) rfl
  let h40 := pos h (eq242 r) rfl
  let h41 := pos h (eq245 r) rfl
  let h42 := pos h (eq248 r) rfl
  let h43 := pos h (eq251 r) rfl
  let h44 := pos h (eq254 r) rfl
  let h45 := pos h (eq257 r) rfl
  let h46 := pos h (eq886 r) rfl
  let h47 := pos h (eq889 r) rfl
  let h48 := pos h (eq892 r) rfl
  let h49 := pos h (eq895 r) rfl
  let h50 := pos h (eq898 r) rfl
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  let h55 := pos h (eq330 r) rfl
  let h56 := pos h (eq331 r) rfl
  let h57 := pos h (eq332 r) rfl
  let h58 := pos h (eq333 r) rfl
  let h59 := pos h (eq177 r) rfl
  let h60 := pos h (eq179 r) rfl
  let h61 := pos h (eq181 r) rfl
  let h62 := pos h (eq183 r) rfl
  fourTest r.q 3 1 0 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_6_up r 1 h9 h10 h11 h12 h13)
    (cut3_6_z_up r 6 0 h14 h15 h16 h17 h18)
    (cut1_3_z_6p r 3 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_6_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_6p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut0_6_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut6_3_z_up r 0 6 h51 h52 h53 h54)
    (cut6_1_z_up r 0 3 h55 h56 h57 h58)
    (cut6_0_z_up r 0 1 h59 h60 h61 h62)

theorem seed14978 (r : Model) : Yes (asgn r) (seeds 14978) :=
  moveClause r 14978 (sparseMask 0x360040004a0054005e006800c800cc00cd00d400d800dc0186018a018e01e201e801ee01f401fa0200023a023c02400242024402aa02ac02ae0404040a0416041c042204340436043a043c043e04c004c204c407b407b807be07c407ca07d607d807da07dc07de07fe08000802080408060a4f0ac30c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq101 r) rfl
  let h10 := pos h (eq103 r) rfl
  let h11 := pos h (eq107 r) rfl
  let h12 := pos h (eq109 r) rfl
  let h13 := pos h (eq111 r) rfl
  let h14 := pos h (eq1024 r) rfl
  let h15 := pos h (eq1025 r) rfl
  let h16 := pos h (eq1026 r) rfl
  let h17 := pos h (eq1027 r) rfl
  let h18 := pos h (eq1028 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq542 r) rfl
  let h22 := pos h (eq543 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq28 r) rfl
  let h25 := pos h (eq33 r) rfl
  let h26 := pos h (eq38 r) rfl
  let h27 := pos h (eq43 r) rfl
  let h28 := pos h (eq48 r) rfl
  let h29 := pos h (eq53 r) rfl
  let h30 := pos h (eq1004 r) rfl
  let h31 := pos h (eq1005 r) rfl
  let h32 := pos h (eq1006 r) rfl
  let h33 := pos h (eq1007 r) rfl
  let h34 := pos h (eq1008 r) rfl
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq518 r) rfl
  let h37 := pos h (eq524 r) rfl
  let h38 := pos h (eq527 r) rfl
  let h39 := pos h (eq530 r) rfl
  let h40 := pos h (eq242 r) rfl
  let h41 := pos h (eq245 r) rfl
  let h42 := pos h (eq248 r) rfl
  let h43 := pos h (eq251 r) rfl
  let h44 := pos h (eq254 r) rfl
  let h45 := pos h (eq257 r) rfl
  let h46 := pos h (eq987 r) rfl
  let h47 := pos h (eq989 r) rfl
  let h48 := pos h (eq992 r) rfl
  let h49 := pos h (eq995 r) rfl
  let h50 := pos h (eq998 r) rfl
  let h51 := pos h (eq609 r) rfl
  let h52 := pos h (eq610 r) rfl
  let h53 := pos h (eq611 r) rfl
  let h54 := pos h (eq342 r) rfl
  let h55 := pos h (eq343 r) rfl
  let h56 := pos h (eq344 r) rfl
  let h57 := pos h (eq196 r) rfl
  let h58 := pos h (eq198 r) rfl
  let h59 := pos h (eq200 r) rfl
  fourTest r.q 3 1 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_7_up r 1 h9 h10 h11 h12 h13)
    (cut3_7_z_up r 7 0 h14 h15 h16 h17 h18)
    (cut1_3_z_7p r 3 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_7_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_7p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut0_7_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut7_3_z_up r 0 7 h51 h52 h53)
    (cut7_1_z_up r 0 3 h54 h55 h56)
    (cut7_0_z_up r 0 1 h57 h58 h59)

theorem seed14979 (r : Model) : Yes (asgn r) (seeds 14979) :=
  moveClause r 14979 (sparseMask 0x360040004a0054005e006800c800cc00d000d100d800dc01a601aa01e201e801ee01f401fa0200023a023c023e0242024402c002c20404040a0410041c0422043404360438043c043e04d604d80868086c08700876087c08860888088a088c088e08aa08ac08ae08b008b20a4f0ac30c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq101 r) rfl
  let h10 := pos h (eq103 r) rfl
  let h11 := pos h (eq105 r) rfl
  let h12 := pos h (eq109 r) rfl
  let h13 := pos h (eq111 r) rfl
  let h14 := pos h (eq1110 r) rfl
  let h15 := pos h (eq1111 r) rfl
  let h16 := pos h (eq1112 r) rfl
  let h17 := pos h (eq1113 r) rfl
  let h18 := pos h (eq1114 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq543 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq28 r) rfl
  let h25 := pos h (eq33 r) rfl
  let h26 := pos h (eq38 r) rfl
  let h27 := pos h (eq43 r) rfl
  let h28 := pos h (eq48 r) rfl
  let h29 := pos h (eq53 r) rfl
  let h30 := pos h (eq1092 r) rfl
  let h31 := pos h (eq1093 r) rfl
  let h32 := pos h (eq1094 r) rfl
  let h33 := pos h (eq1095 r) rfl
  let h34 := pos h (eq1096 r) rfl
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq518 r) rfl
  let h37 := pos h (eq521 r) rfl
  let h38 := pos h (eq527 r) rfl
  let h39 := pos h (eq530 r) rfl
  let h40 := pos h (eq242 r) rfl
  let h41 := pos h (eq245 r) rfl
  let h42 := pos h (eq248 r) rfl
  let h43 := pos h (eq251 r) rfl
  let h44 := pos h (eq254 r) rfl
  let h45 := pos h (eq257 r) rfl
  let h46 := pos h (eq1077 r) rfl
  let h47 := pos h (eq1079 r) rfl
  let h48 := pos h (eq1081 r) rfl
  let h49 := pos h (eq1084 r) rfl
  let h50 := pos h (eq1087 r) rfl
  let h51 := pos h (eq620 r) rfl
  let h52 := pos h (eq621 r) rfl
  let h53 := pos h (eq353 r) rfl
  let h54 := pos h (eq354 r) rfl
  let h55 := pos h (eq212 r) rfl
  let h56 := pos h (eq214 r) rfl
  fourTest r.q 3 1 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_8_up r 1 h9 h10 h11 h12 h13)
    (cut3_8_z_up r 8 0 h14 h15 h16 h17 h18)
    (cut1_3_z_8p r 3 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_8_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_8p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut0_8_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut8_3_z_up r 0 8 h51 h52)
    (cut8_1_z_up r 0 3 h53 h54)
    (cut8_0_z_up r 0 1 h55 h56)

theorem seed14980 (r : Model) : Yes (asgn r) (seeds 14980) :=
  moveClause r 14980 (sparseMask 0x360040004a0054005e006800c800cc00d000d400d500dc01c001e201e801ee01f401fa0200023a023c023e0240024402d40404040a041004160422043404360438043a043e04ea090009040908090c09120918091a091c091e0920093409360938093a093c0a4f0ac30c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq289 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq101 r) rfl
  let h10 := pos h (eq103 r) rfl
  let h11 := pos h (eq105 r) rfl
  let h12 := pos h (eq107 r) rfl
  let h13 := pos h (eq111 r) rfl
  let h14 := pos h (eq1179 r) rfl
  let h15 := pos h (eq1180 r) rfl
  let h16 := pos h (eq1181 r) rfl
  let h17 := pos h (eq1182 r) rfl
  let h18 := pos h (eq1183 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq542 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq28 r) rfl
  let h25 := pos h (eq33 r) rfl
  let h26 := pos h (eq38 r) rfl
  let h27 := pos h (eq43 r) rfl
  let h28 := pos h (eq48 r) rfl
  let h29 := pos h (eq53 r) rfl
  let h30 := pos h (eq1165 r) rfl
  let h31 := pos h (eq1166 r) rfl
  let h32 := pos h (eq1167 r) rfl
  let h33 := pos h (eq1168 r) rfl
  let h34 := pos h (eq1169 r) rfl
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq518 r) rfl
  let h37 := pos h (eq521 r) rfl
  let h38 := pos h (eq524 r) rfl
  let h39 := pos h (eq530 r) rfl
  let h40 := pos h (eq242 r) rfl
  let h41 := pos h (eq245 r) rfl
  let h42 := pos h (eq248 r) rfl
  let h43 := pos h (eq251 r) rfl
  let h44 := pos h (eq254 r) rfl
  let h45 := pos h (eq257 r) rfl
  let h46 := pos h (eq1153 r) rfl
  let h47 := pos h (eq1155 r) rfl
  let h48 := pos h (eq1157 r) rfl
  let h49 := pos h (eq1159 r) rfl
  let h50 := pos h (eq1162 r) rfl
  let h51 := pos h (eq630 r) rfl
  let h52 := pos h (eq363 r) rfl
  let h53 := pos h (eq225 r) rfl
  fourTest r.q 3 1 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_9_up r 1 h9 h10 h11 h12 h13)
    (cut3_9_z_up r 9 0 h14 h15 h16 h17 h18)
    (cut1_3_z_9p r 3 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_9_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_9p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut0_9_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut9_3_z_up r 0 9 h51)
    (cut9_1_z_up r 0 3 h52)
    (cut9_0_z_up r 0 1 h53)

theorem seed14981 (r : Model) : Yes (asgn r) (seeds 14981) :=
  moveClause r 14981 (sparseMask 0x360040004a0054005e006800c800cc00d000d400d800d901e201e801ee01f401fa0200023a023c023e024002420404040a04100416041c043404360438043a043c09740978097c098009840988098a098c098e099009a009a209a409a609a80a4f0ac30ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq289 r) rfl
  let h8 := pos h (eq290 r) rfl
  let h9 := pos h (eq101 r) rfl
  let h10 := pos h (eq103 r) rfl
  let h11 := pos h (eq105 r) rfl
  let h12 := pos h (eq107 r) rfl
  let h13 := pos h (eq109 r) rfl
  let h14 := pos h (eq1233 r) rfl
  let h15 := pos h (eq1234 r) rfl
  let h16 := pos h (eq1235 r) rfl
  let h17 := pos h (eq1236 r) rfl
  let h18 := pos h (eq1237 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq542 r) rfl
  let h23 := pos h (eq543 r) rfl
  let h24 := pos h (eq28 r) rfl
  let h25 := pos h (eq33 r) rfl
  let h26 := pos h (eq38 r) rfl
  let h27 := pos h (eq43 r) rfl
  let h28 := pos h (eq48 r) rfl
  let h29 := pos h (eq53 r) rfl
  let h30 := pos h (eq1221 r) rfl
  let h31 := pos h (eq1222 r) rfl
  let h32 := pos h (eq1223 r) rfl
  let h33 := pos h (eq1224 r) rfl
  let h34 := pos h (eq1225 r) rfl
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq518 r) rfl
  let h37 := pos h (eq521 r) rfl
  let h38 := pos h (eq524 r) rfl
  let h39 := pos h (eq527 r) rfl
  let h40 := pos h (eq242 r) rfl
  let h41 := pos h (eq245 r) rfl
  let h42 := pos h (eq248 r) rfl
  let h43 := pos h (eq251 r) rfl
  let h44 := pos h (eq254 r) rfl
  let h45 := pos h (eq257 r) rfl
  let h46 := pos h (eq1211 r) rfl
  let h47 := pos h (eq1213 r) rfl
  let h48 := pos h (eq1215 r) rfl
  let h49 := pos h (eq1217 r) rfl
  let h50 := pos h (eq1219 r) rfl
  fourTest r.q 3 1 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_10_up r 1 h9 h10 h11 h12 h13)
    (cut3_10_z_up r 10 0 h14 h15 h16 h17 h18)
    (cut1_3_z_10p r 3 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_10_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_10p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut0_10_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut10_3_z_up r 0 10)
    (cut10_1_z_up r 0 3)
    (cut10_0_z_up r 0 1)

theorem seed14982 (r : Model) : Yes (asgn r) (seeds 14982) :=
  moveClause r 14982 (sparseMask 0xc50218021a021c021e02200222023c023e0240024202440278027a027c027e028003260328032a032c032e0330034a034c034e0350035203860388038a038c038e04360438043a043c043e0452045404560458045a048e0490049204940496063406360638063a063c064c064e065006520654066406660668066a066c09e30a8b0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq287 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq422 r) rfl
  let h10 := pos h (eq423 r) rfl
  let h11 := pos h (eq424 r) rfl
  let h12 := pos h (eq425 r) rfl
  let h13 := pos h (eq426 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq822 r) rfl
  let h18 := pos h (eq823 r) rfl
  let h19 := pos h (eq540 r) rfl
  let h20 := pos h (eq541 r) rfl
  let h21 := pos h (eq542 r) rfl
  let h22 := pos h (eq543 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq404 r) rfl
  let h25 := pos h (eq405 r) rfl
  let h26 := pos h (eq406 r) rfl
  let h27 := pos h (eq407 r) rfl
  let h28 := pos h (eq408 r) rfl
  let h29 := pos h (eq409 r) rfl
  let h30 := pos h (eq795 r) rfl
  let h31 := pos h (eq796 r) rfl
  let h32 := pos h (eq797 r) rfl
  let h33 := pos h (eq798 r) rfl
  let h34 := pos h (eq799 r) rfl
  let h35 := pos h (eq554 r) rfl
  let h36 := pos h (eq555 r) rfl
  let h37 := pos h (eq556 r) rfl
  let h38 := pos h (eq557 r) rfl
  let h39 := pos h (eq558 r) rfl
  let h40 := pos h (eq269 r) rfl
  let h41 := pos h (eq270 r) rfl
  let h42 := pos h (eq271 r) rfl
  let h43 := pos h (eq272 r) rfl
  let h44 := pos h (eq273 r) rfl
  let h45 := pos h (eq274 r) rfl
  let h46 := pos h (eq807 r) rfl
  let h47 := pos h (eq808 r) rfl
  let h48 := pos h (eq809 r) rfl
  let h49 := pos h (eq810 r) rfl
  let h50 := pos h (eq811 r) rfl
  let h51 := pos h (eq584 r) rfl
  let h52 := pos h (eq585 r) rfl
  let h53 := pos h (eq586 r) rfl
  let h54 := pos h (eq587 r) rfl
  let h55 := pos h (eq588 r) rfl
  let h56 := pos h (eq317 r) rfl
  let h57 := pos h (eq318 r) rfl
  let h58 := pos h (eq319 r) rfl
  let h59 := pos h (eq320 r) rfl
  let h60 := pos h (eq321 r) rfl
  let h61 := pos h (eq452 r) rfl
  let h62 := pos h (eq453 r) rfl
  let h63 := pos h (eq454 r) rfl
  let h64 := pos h (eq455 r) rfl
  let h65 := pos h (eq456 r) rfl
  fourTest r.q 3 1 2 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_5_up r 1 h9 h10 h11 h12 h13)
    (cut3_5_z_up r 5 2 h14 h15 h16 h17 h18)
    (cut1_3_z_5p r 3 h19 h20 h21 h22 h23)
    (cut1_2_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_5_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_5p r 1 h35 h36 h37 h38 h39)
    (cut2_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut2_5_z_up r 1 2 h46 h47 h48 h49 h50)
    (cut5_3_z_up r 2 5 h51 h52 h53 h54 h55)
    (cut5_1_z_up r 2 3 h56 h57 h58 h59 h60)
    (cut5_2_z_up r 2 1 h61 h62 h63 h64 h65)

theorem seed14983 (r : Model) : Yes (asgn r) (seeds 14983) :=
  moveClause r 14983 (sparseMask 0xc90218021a021c021e02200222023a023e024002420244029202940296029803260328032a032c032e03300348034c034e0350035203a003a203a403a604340438043a043c043e0450045404560458045a04a804aa04ac04ae0710071207140716071807260728072a072c072e073c073e07400742074409e30a970ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq421 r) rfl
  let h10 := pos h (eq423 r) rfl
  let h11 := pos h (eq424 r) rfl
  let h12 := pos h (eq425 r) rfl
  let h13 := pos h (eq426 r) rfl
  let h14 := pos h (eq927 r) rfl
  let h15 := pos h (eq928 r) rfl
  let h16 := pos h (eq929 r) rfl
  let h17 := pos h (eq930 r) rfl
  let h18 := pos h (eq931 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq541 r) rfl
  let h21 := pos h (eq542 r) rfl
  let h22 := pos h (eq543 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq404 r) rfl
  let h25 := pos h (eq405 r) rfl
  let h26 := pos h (eq406 r) rfl
  let h27 := pos h (eq407 r) rfl
  let h28 := pos h (eq408 r) rfl
  let h29 := pos h (eq409 r) rfl
  let h30 := pos h (eq905 r) rfl
  let h31 := pos h (eq906 r) rfl
  let h32 := pos h (eq907 r) rfl
  let h33 := pos h (eq908 r) rfl
  let h34 := pos h (eq909 r) rfl
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq555 r) rfl
  let h37 := pos h (eq556 r) rfl
  let h38 := pos h (eq557 r) rfl
  let h39 := pos h (eq558 r) rfl
  let h40 := pos h (eq269 r) rfl
  let h41 := pos h (eq270 r) rfl
  let h42 := pos h (eq271 r) rfl
  let h43 := pos h (eq272 r) rfl
  let h44 := pos h (eq273 r) rfl
  let h45 := pos h (eq274 r) rfl
  let h46 := pos h (eq916 r) rfl
  let h47 := pos h (eq917 r) rfl
  let h48 := pos h (eq918 r) rfl
  let h49 := pos h (eq919 r) rfl
  let h50 := pos h (eq920 r) rfl
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  let h55 := pos h (eq330 r) rfl
  let h56 := pos h (eq331 r) rfl
  let h57 := pos h (eq332 r) rfl
  let h58 := pos h (eq333 r) rfl
  let h59 := pos h (eq465 r) rfl
  let h60 := pos h (eq466 r) rfl
  let h61 := pos h (eq467 r) rfl
  let h62 := pos h (eq468 r) rfl
  fourTest r.q 3 1 2 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_6_up r 1 h9 h10 h11 h12 h13)
    (cut3_6_z_up r 6 2 h14 h15 h16 h17 h18)
    (cut1_3_z_6p r 3 h19 h20 h21 h22 h23)
    (cut1_2_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_6_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_6p r 1 h35 h36 h37 h38 h39)
    (cut2_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut2_6_z_up r 1 2 h46 h47 h48 h49 h50)
    (cut6_3_z_up r 2 6 h51 h52 h53 h54)
    (cut6_1_z_up r 2 3 h55 h56 h57 h58)
    (cut6_2_z_up r 2 1 h59 h60 h61 h62)

theorem seed14984 (r : Model) : Yes (asgn r) (seeds 14984) :=
  moveClause r 14984 (sparseMask 0xcd0218021a021c021e02200222023a023c02400242024402aa02ac02ae03260328032a032c032e03300348034a034e0350035203b803ba03bc04340436043a043c043e0450045204560458045a04c004c204c407d607d807da07dc07de07ea07ec07ee07f007f207fe080008020804080609e30aa10ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq421 r) rfl
  let h10 := pos h (eq422 r) rfl
  let h11 := pos h (eq424 r) rfl
  let h12 := pos h (eq425 r) rfl
  let h13 := pos h (eq426 r) rfl
  let h14 := pos h (eq1024 r) rfl
  let h15 := pos h (eq1025 r) rfl
  let h16 := pos h (eq1026 r) rfl
  let h17 := pos h (eq1027 r) rfl
  let h18 := pos h (eq1028 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq542 r) rfl
  let h22 := pos h (eq543 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq404 r) rfl
  let h25 := pos h (eq405 r) rfl
  let h26 := pos h (eq406 r) rfl
  let h27 := pos h (eq407 r) rfl
  let h28 := pos h (eq408 r) rfl
  let h29 := pos h (eq409 r) rfl
  let h30 := pos h (eq1004 r) rfl
  let h31 := pos h (eq1005 r) rfl
  let h32 := pos h (eq1006 r) rfl
  let h33 := pos h (eq1007 r) rfl
  let h34 := pos h (eq1008 r) rfl
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq554 r) rfl
  let h37 := pos h (eq556 r) rfl
  let h38 := pos h (eq557 r) rfl
  let h39 := pos h (eq558 r) rfl
  let h40 := pos h (eq269 r) rfl
  let h41 := pos h (eq270 r) rfl
  let h42 := pos h (eq271 r) rfl
  let h43 := pos h (eq272 r) rfl
  let h44 := pos h (eq273 r) rfl
  let h45 := pos h (eq274 r) rfl
  let h46 := pos h (eq1014 r) rfl
  let h47 := pos h (eq1015 r) rfl
  let h48 := pos h (eq1016 r) rfl
  let h49 := pos h (eq1017 r) rfl
  let h50 := pos h (eq1018 r) rfl
  let h51 := pos h (eq609 r) rfl
  let h52 := pos h (eq610 r) rfl
  let h53 := pos h (eq611 r) rfl
  let h54 := pos h (eq342 r) rfl
  let h55 := pos h (eq343 r) rfl
  let h56 := pos h (eq344 r) rfl
  let h57 := pos h (eq477 r) rfl
  let h58 := pos h (eq478 r) rfl
  let h59 := pos h (eq479 r) rfl
  fourTest r.q 3 1 2 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_7_up r 1 h9 h10 h11 h12 h13)
    (cut3_7_z_up r 7 2 h14 h15 h16 h17 h18)
    (cut1_3_z_7p r 3 h19 h20 h21 h22 h23)
    (cut1_2_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_7_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_7p r 1 h35 h36 h37 h38 h39)
    (cut2_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut2_7_z_up r 1 2 h46 h47 h48 h49 h50)
    (cut7_3_z_up r 2 7 h51 h52 h53)
    (cut7_1_z_up r 2 3 h54 h55 h56)
    (cut7_2_z_up r 2 1 h57 h58 h59)

theorem seed14985 (r : Model) : Yes (asgn r) (seeds 14985) :=
  moveClause r 14985 (sparseMask 0xd10218021a021c021e02200222023a023c023e0242024402c002c203260328032a032c032e03300348034a034c0350035203ce03d0043404360438043c043e0450045204540458045a04d604d808860888088a088c088e0898089a089c089e08a008aa08ac08ae08b008b209e30aa90ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq421 r) rfl
  let h10 := pos h (eq422 r) rfl
  let h11 := pos h (eq423 r) rfl
  let h12 := pos h (eq425 r) rfl
  let h13 := pos h (eq426 r) rfl
  let h14 := pos h (eq1110 r) rfl
  let h15 := pos h (eq1111 r) rfl
  let h16 := pos h (eq1112 r) rfl
  let h17 := pos h (eq1113 r) rfl
  let h18 := pos h (eq1114 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq543 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq404 r) rfl
  let h25 := pos h (eq405 r) rfl
  let h26 := pos h (eq406 r) rfl
  let h27 := pos h (eq407 r) rfl
  let h28 := pos h (eq408 r) rfl
  let h29 := pos h (eq409 r) rfl
  let h30 := pos h (eq1092 r) rfl
  let h31 := pos h (eq1093 r) rfl
  let h32 := pos h (eq1094 r) rfl
  let h33 := pos h (eq1095 r) rfl
  let h34 := pos h (eq1096 r) rfl
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq554 r) rfl
  let h37 := pos h (eq555 r) rfl
  let h38 := pos h (eq557 r) rfl
  let h39 := pos h (eq558 r) rfl
  let h40 := pos h (eq269 r) rfl
  let h41 := pos h (eq270 r) rfl
  let h42 := pos h (eq271 r) rfl
  let h43 := pos h (eq272 r) rfl
  let h44 := pos h (eq273 r) rfl
  let h45 := pos h (eq274 r) rfl
  let h46 := pos h (eq1101 r) rfl
  let h47 := pos h (eq1102 r) rfl
  let h48 := pos h (eq1103 r) rfl
  let h49 := pos h (eq1104 r) rfl
  let h50 := pos h (eq1105 r) rfl
  let h51 := pos h (eq620 r) rfl
  let h52 := pos h (eq621 r) rfl
  let h53 := pos h (eq353 r) rfl
  let h54 := pos h (eq354 r) rfl
  let h55 := pos h (eq488 r) rfl
  let h56 := pos h (eq489 r) rfl
  fourTest r.q 3 1 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_8_up r 1 h9 h10 h11 h12 h13)
    (cut3_8_z_up r 8 2 h14 h15 h16 h17 h18)
    (cut1_3_z_8p r 3 h19 h20 h21 h22 h23)
    (cut1_2_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_8_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_8p r 1 h35 h36 h37 h38 h39)
    (cut2_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut2_8_z_up r 1 2 h46 h47 h48 h49 h50)
    (cut8_3_z_up r 2 8 h51 h52)
    (cut8_1_z_up r 2 3 h53 h54)
    (cut8_2_z_up r 2 1 h55 h56)

theorem seed14986 (r : Model) : Yes (asgn r) (seeds 14986) :=
  moveClause r 14986 (sparseMask 0xd50218021a021c021e02200222023a023c023e0240024402d403260328032a032c032e03300348034a034c034e035203e2043404360438043a043e0450045204540456045a04ea0918091a091c091e092009260928092a092c092e093409360938093a093c09e30aaf0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq289 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq421 r) rfl
  let h10 := pos h (eq422 r) rfl
  let h11 := pos h (eq423 r) rfl
  let h12 := pos h (eq424 r) rfl
  let h13 := pos h (eq426 r) rfl
  let h14 := pos h (eq1179 r) rfl
  let h15 := pos h (eq1180 r) rfl
  let h16 := pos h (eq1181 r) rfl
  let h17 := pos h (eq1182 r) rfl
  let h18 := pos h (eq1183 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq542 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq404 r) rfl
  let h25 := pos h (eq405 r) rfl
  let h26 := pos h (eq406 r) rfl
  let h27 := pos h (eq407 r) rfl
  let h28 := pos h (eq408 r) rfl
  let h29 := pos h (eq409 r) rfl
  let h30 := pos h (eq1165 r) rfl
  let h31 := pos h (eq1166 r) rfl
  let h32 := pos h (eq1167 r) rfl
  let h33 := pos h (eq1168 r) rfl
  let h34 := pos h (eq1169 r) rfl
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq554 r) rfl
  let h37 := pos h (eq555 r) rfl
  let h38 := pos h (eq556 r) rfl
  let h39 := pos h (eq558 r) rfl
  let h40 := pos h (eq269 r) rfl
  let h41 := pos h (eq270 r) rfl
  let h42 := pos h (eq271 r) rfl
  let h43 := pos h (eq272 r) rfl
  let h44 := pos h (eq273 r) rfl
  let h45 := pos h (eq274 r) rfl
  let h46 := pos h (eq1172 r) rfl
  let h47 := pos h (eq1173 r) rfl
  let h48 := pos h (eq1174 r) rfl
  let h49 := pos h (eq1175 r) rfl
  let h50 := pos h (eq1176 r) rfl
  let h51 := pos h (eq630 r) rfl
  let h52 := pos h (eq363 r) rfl
  let h53 := pos h (eq498 r) rfl
  fourTest r.q 3 1 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_9_up r 1 h9 h10 h11 h12 h13)
    (cut3_9_z_up r 9 2 h14 h15 h16 h17 h18)
    (cut1_3_z_9p r 3 h19 h20 h21 h22 h23)
    (cut1_2_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_9_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_9p r 1 h35 h36 h37 h38 h39)
    (cut2_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut2_9_z_up r 1 2 h46 h47 h48 h49 h50)
    (cut9_3_z_up r 2 9 h51)
    (cut9_1_z_up r 2 3 h52)
    (cut9_2_z_up r 2 1 h53)

theorem seed14987 (r : Model) : Yes (asgn r) (seeds 14987) :=
  moveClause r 14987 (sparseMask 0xd90218021a021c021e02200222023a023c023e0240024203260328032a032c032e03300348034a034c034e0350043404360438043a043c045004520454045604580988098a098c098e0990099409960998099a099c09a009a209a409a609a809e30ab30ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq289 r) rfl
  let h8 := pos h (eq290 r) rfl
  let h9 := pos h (eq421 r) rfl
  let h10 := pos h (eq422 r) rfl
  let h11 := pos h (eq423 r) rfl
  let h12 := pos h (eq424 r) rfl
  let h13 := pos h (eq425 r) rfl
  let h14 := pos h (eq1233 r) rfl
  let h15 := pos h (eq1234 r) rfl
  let h16 := pos h (eq1235 r) rfl
  let h17 := pos h (eq1236 r) rfl
  let h18 := pos h (eq1237 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq542 r) rfl
  let h23 := pos h (eq543 r) rfl
  let h24 := pos h (eq404 r) rfl
  let h25 := pos h (eq405 r) rfl
  let h26 := pos h (eq406 r) rfl
  let h27 := pos h (eq407 r) rfl
  let h28 := pos h (eq408 r) rfl
  let h29 := pos h (eq409 r) rfl
  let h30 := pos h (eq1221 r) rfl
  let h31 := pos h (eq1222 r) rfl
  let h32 := pos h (eq1223 r) rfl
  let h33 := pos h (eq1224 r) rfl
  let h34 := pos h (eq1225 r) rfl
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq554 r) rfl
  let h37 := pos h (eq555 r) rfl
  let h38 := pos h (eq556 r) rfl
  let h39 := pos h (eq557 r) rfl
  let h40 := pos h (eq269 r) rfl
  let h41 := pos h (eq270 r) rfl
  let h42 := pos h (eq271 r) rfl
  let h43 := pos h (eq272 r) rfl
  let h44 := pos h (eq273 r) rfl
  let h45 := pos h (eq274 r) rfl
  let h46 := pos h (eq1227 r) rfl
  let h47 := pos h (eq1228 r) rfl
  let h48 := pos h (eq1229 r) rfl
  let h49 := pos h (eq1230 r) rfl
  let h50 := pos h (eq1231 r) rfl
  fourTest r.q 3 1 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_10_up r 1 h9 h10 h11 h12 h13)
    (cut3_10_z_up r 10 2 h14 h15 h16 h17 h18)
    (cut1_3_z_10p r 3 h19 h20 h21 h22 h23)
    (cut1_2_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_10_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_10p r 1 h35 h36 h37 h38 h39)
    (cut2_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut2_10_z_up r 1 2 h46 h47 h48 h49 h50)
    (cut10_3_z_up r 2 10)
    (cut10_1_z_up r 2 3)
    (cut10_2_z_up r 2 1)

theorem seed14988 (r : Model) : Yes (asgn r) (seeds 14988) :=
  moveClause r 14988 (sparseMask 0xc5023c023e024002420244025c025e02600262026402660278027a027c027e028004360438043a043c043e047404760478047a047c048e0490049204940496053c053e054005420544054605760578057a057c057e05900592059405960598063406360638063a063c066406660668066a066c067c067e0680068206840a0d0ac30b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq287 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq700 r) rfl
  let h10 := pos h (eq701 r) rfl
  let h11 := pos h (eq702 r) rfl
  let h12 := pos h (eq703 r) rfl
  let h13 := pos h (eq704 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq822 r) rfl
  let h18 := pos h (eq823 r) rfl
  let h19 := pos h (eq540 r) rfl
  let h20 := pos h (eq541 r) rfl
  let h21 := pos h (eq542 r) rfl
  let h22 := pos h (eq543 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq671 r) rfl
  let h25 := pos h (eq672 r) rfl
  let h26 := pos h (eq673 r) rfl
  let h27 := pos h (eq674 r) rfl
  let h28 := pos h (eq675 r) rfl
  let h29 := pos h (eq676 r) rfl
  let h30 := pos h (eq795 r) rfl
  let h31 := pos h (eq796 r) rfl
  let h32 := pos h (eq797 r) rfl
  let h33 := pos h (eq798 r) rfl
  let h34 := pos h (eq799 r) rfl
  let h35 := pos h (eq571 r) rfl
  let h36 := pos h (eq572 r) rfl
  let h37 := pos h (eq573 r) rfl
  let h38 := pos h (eq574 r) rfl
  let h39 := pos h (eq575 r) rfl
  let h40 := pos h (eq303 r) rfl
  let h41 := pos h (eq304 r) rfl
  let h42 := pos h (eq305 r) rfl
  let h43 := pos h (eq306 r) rfl
  let h44 := pos h (eq307 r) rfl
  let h45 := pos h (eq308 r) rfl
  let h46 := pos h (eq831 r) rfl
  let h47 := pos h (eq832 r) rfl
  let h48 := pos h (eq833 r) rfl
  let h49 := pos h (eq834 r) rfl
  let h50 := pos h (eq835 r) rfl
  let h51 := pos h (eq584 r) rfl
  let h52 := pos h (eq585 r) rfl
  let h53 := pos h (eq586 r) rfl
  let h54 := pos h (eq587 r) rfl
  let h55 := pos h (eq588 r) rfl
  let h56 := pos h (eq317 r) rfl
  let h57 := pos h (eq318 r) rfl
  let h58 := pos h (eq319 r) rfl
  let h59 := pos h (eq320 r) rfl
  let h60 := pos h (eq321 r) rfl
  let h61 := pos h (eq713 r) rfl
  let h62 := pos h (eq714 r) rfl
  let h63 := pos h (eq715 r) rfl
  let h64 := pos h (eq716 r) rfl
  let h65 := pos h (eq717 r) rfl
  fourTest r.q 3 1 4 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_5_up r 1 h9 h10 h11 h12 h13)
    (cut3_5_z_up r 5 4 h14 h15 h16 h17 h18)
    (cut1_3_z_5p r 3 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_5_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_5p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut4_5_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut5_3_z_up r 4 5 h51 h52 h53 h54 h55)
    (cut5_1_z_up r 4 3 h56 h57 h58 h59 h60)
    (cut5_4_z_up r 4 1 h61 h62 h63 h64 h65)

theorem seed14989 (r : Model) : Yes (asgn r) (seeds 14989) :=
  moveClause r 14989 (sparseMask 0xc9023a023e024002420244025c025e0260026202640266029202940296029804340438043a043c043e047204760478047a047c04a804aa04ac04ae053c053e054005420544054605740578057a057c057e05aa05ac05ae05b007100712071407160718073c073e0740074207440752075407560758075a0a0d0ac30b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq701 r) rfl
  let h11 := pos h (eq702 r) rfl
  let h12 := pos h (eq703 r) rfl
  let h13 := pos h (eq704 r) rfl
  let h14 := pos h (eq927 r) rfl
  let h15 := pos h (eq928 r) rfl
  let h16 := pos h (eq929 r) rfl
  let h17 := pos h (eq930 r) rfl
  let h18 := pos h (eq931 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq541 r) rfl
  let h21 := pos h (eq542 r) rfl
  let h22 := pos h (eq543 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq671 r) rfl
  let h25 := pos h (eq672 r) rfl
  let h26 := pos h (eq673 r) rfl
  let h27 := pos h (eq674 r) rfl
  let h28 := pos h (eq675 r) rfl
  let h29 := pos h (eq676 r) rfl
  let h30 := pos h (eq905 r) rfl
  let h31 := pos h (eq906 r) rfl
  let h32 := pos h (eq907 r) rfl
  let h33 := pos h (eq908 r) rfl
  let h34 := pos h (eq909 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq572 r) rfl
  let h37 := pos h (eq573 r) rfl
  let h38 := pos h (eq574 r) rfl
  let h39 := pos h (eq575 r) rfl
  let h40 := pos h (eq303 r) rfl
  let h41 := pos h (eq304 r) rfl
  let h42 := pos h (eq305 r) rfl
  let h43 := pos h (eq306 r) rfl
  let h44 := pos h (eq307 r) rfl
  let h45 := pos h (eq308 r) rfl
  let h46 := pos h (eq938 r) rfl
  let h47 := pos h (eq939 r) rfl
  let h48 := pos h (eq940 r) rfl
  let h49 := pos h (eq941 r) rfl
  let h50 := pos h (eq942 r) rfl
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  let h55 := pos h (eq330 r) rfl
  let h56 := pos h (eq331 r) rfl
  let h57 := pos h (eq332 r) rfl
  let h58 := pos h (eq333 r) rfl
  let h59 := pos h (eq726 r) rfl
  let h60 := pos h (eq727 r) rfl
  let h61 := pos h (eq728 r) rfl
  let h62 := pos h (eq729 r) rfl
  fourTest r.q 3 1 4 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_6_up r 1 h9 h10 h11 h12 h13)
    (cut3_6_z_up r 6 4 h14 h15 h16 h17 h18)
    (cut1_3_z_6p r 3 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_6_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_6p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut4_6_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut6_3_z_up r 4 6 h51 h52 h53 h54)
    (cut6_1_z_up r 4 3 h55 h56 h57 h58)
    (cut6_4_z_up r 4 1 h59 h60 h61 h62)

theorem seed14990 (r : Model) : Yes (asgn r) (seeds 14990) :=
  moveClause r 14990 (sparseMask 0xcd023a023c024002420244025c025e026002620264026602aa02ac02ae04340436043a043c043e047204740478047a047c04c004c204c4053c053e054005420544054605740576057a057c057e05c205c405c607d607d807da07dc07de07fe08000802080408060812081408160818081a0a0d0ac30b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq700 r) rfl
  let h11 := pos h (eq702 r) rfl
  let h12 := pos h (eq703 r) rfl
  let h13 := pos h (eq704 r) rfl
  let h14 := pos h (eq1024 r) rfl
  let h15 := pos h (eq1025 r) rfl
  let h16 := pos h (eq1026 r) rfl
  let h17 := pos h (eq1027 r) rfl
  let h18 := pos h (eq1028 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq542 r) rfl
  let h22 := pos h (eq543 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq671 r) rfl
  let h25 := pos h (eq672 r) rfl
  let h26 := pos h (eq673 r) rfl
  let h27 := pos h (eq674 r) rfl
  let h28 := pos h (eq675 r) rfl
  let h29 := pos h (eq676 r) rfl
  let h30 := pos h (eq1004 r) rfl
  let h31 := pos h (eq1005 r) rfl
  let h32 := pos h (eq1006 r) rfl
  let h33 := pos h (eq1007 r) rfl
  let h34 := pos h (eq1008 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq571 r) rfl
  let h37 := pos h (eq573 r) rfl
  let h38 := pos h (eq574 r) rfl
  let h39 := pos h (eq575 r) rfl
  let h40 := pos h (eq303 r) rfl
  let h41 := pos h (eq304 r) rfl
  let h42 := pos h (eq305 r) rfl
  let h43 := pos h (eq306 r) rfl
  let h44 := pos h (eq307 r) rfl
  let h45 := pos h (eq308 r) rfl
  let h46 := pos h (eq1034 r) rfl
  let h47 := pos h (eq1035 r) rfl
  let h48 := pos h (eq1036 r) rfl
  let h49 := pos h (eq1037 r) rfl
  let h50 := pos h (eq1038 r) rfl
  let h51 := pos h (eq609 r) rfl
  let h52 := pos h (eq610 r) rfl
  let h53 := pos h (eq611 r) rfl
  let h54 := pos h (eq342 r) rfl
  let h55 := pos h (eq343 r) rfl
  let h56 := pos h (eq344 r) rfl
  let h57 := pos h (eq738 r) rfl
  let h58 := pos h (eq739 r) rfl
  let h59 := pos h (eq740 r) rfl
  fourTest r.q 3 1 4 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_7_up r 1 h9 h10 h11 h12 h13)
    (cut3_7_z_up r 7 4 h14 h15 h16 h17 h18)
    (cut1_3_z_7p r 3 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_7_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_7p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut4_7_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut7_3_z_up r 4 7 h51 h52 h53)
    (cut7_1_z_up r 4 3 h54 h55 h56)
    (cut7_4_z_up r 4 1 h57 h58 h59)

theorem seed14991 (r : Model) : Yes (asgn r) (seeds 14991) :=
  moveClause r 14991 (sparseMask 0xd1023a023c023e02420244025c025e026002620264026602c002c2043404360438043c043e047204740476047a047c04d604d8053c053e0540054205440546057405760578057c057e05d805da08860888088a088c088e08aa08ac08ae08b008b208bc08be08c008c208c40a0d0ac30b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq700 r) rfl
  let h11 := pos h (eq701 r) rfl
  let h12 := pos h (eq703 r) rfl
  let h13 := pos h (eq704 r) rfl
  let h14 := pos h (eq1110 r) rfl
  let h15 := pos h (eq1111 r) rfl
  let h16 := pos h (eq1112 r) rfl
  let h17 := pos h (eq1113 r) rfl
  let h18 := pos h (eq1114 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq543 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq671 r) rfl
  let h25 := pos h (eq672 r) rfl
  let h26 := pos h (eq673 r) rfl
  let h27 := pos h (eq674 r) rfl
  let h28 := pos h (eq675 r) rfl
  let h29 := pos h (eq676 r) rfl
  let h30 := pos h (eq1092 r) rfl
  let h31 := pos h (eq1093 r) rfl
  let h32 := pos h (eq1094 r) rfl
  let h33 := pos h (eq1095 r) rfl
  let h34 := pos h (eq1096 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq571 r) rfl
  let h37 := pos h (eq572 r) rfl
  let h38 := pos h (eq574 r) rfl
  let h39 := pos h (eq575 r) rfl
  let h40 := pos h (eq303 r) rfl
  let h41 := pos h (eq304 r) rfl
  let h42 := pos h (eq305 r) rfl
  let h43 := pos h (eq306 r) rfl
  let h44 := pos h (eq307 r) rfl
  let h45 := pos h (eq308 r) rfl
  let h46 := pos h (eq1119 r) rfl
  let h47 := pos h (eq1120 r) rfl
  let h48 := pos h (eq1121 r) rfl
  let h49 := pos h (eq1122 r) rfl
  let h50 := pos h (eq1123 r) rfl
  let h51 := pos h (eq620 r) rfl
  let h52 := pos h (eq621 r) rfl
  let h53 := pos h (eq353 r) rfl
  let h54 := pos h (eq354 r) rfl
  let h55 := pos h (eq749 r) rfl
  let h56 := pos h (eq750 r) rfl
  fourTest r.q 3 1 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_8_up r 1 h9 h10 h11 h12 h13)
    (cut3_8_z_up r 8 4 h14 h15 h16 h17 h18)
    (cut1_3_z_8p r 3 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_8_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_8p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut4_8_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut8_3_z_up r 4 8 h51 h52)
    (cut8_1_z_up r 4 3 h53 h54)
    (cut8_4_z_up r 4 1 h55 h56)

theorem seed14992 (r : Model) : Yes (asgn r) (seeds 14992) :=
  moveClause r 14992 (sparseMask 0xd5023a023c023e02400244025c025e026002620264026602d4043404360438043a043e0472047404760478047c04ea053c053e0540054205440546057405760578057a057e05ec0918091a091c091e0920093409360938093a093c0942094409460948094a0a0d0ac30b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq289 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq700 r) rfl
  let h11 := pos h (eq701 r) rfl
  let h12 := pos h (eq702 r) rfl
  let h13 := pos h (eq704 r) rfl
  let h14 := pos h (eq1179 r) rfl
  let h15 := pos h (eq1180 r) rfl
  let h16 := pos h (eq1181 r) rfl
  let h17 := pos h (eq1182 r) rfl
  let h18 := pos h (eq1183 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq542 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq671 r) rfl
  let h25 := pos h (eq672 r) rfl
  let h26 := pos h (eq673 r) rfl
  let h27 := pos h (eq674 r) rfl
  let h28 := pos h (eq675 r) rfl
  let h29 := pos h (eq676 r) rfl
  let h30 := pos h (eq1165 r) rfl
  let h31 := pos h (eq1166 r) rfl
  let h32 := pos h (eq1167 r) rfl
  let h33 := pos h (eq1168 r) rfl
  let h34 := pos h (eq1169 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq571 r) rfl
  let h37 := pos h (eq572 r) rfl
  let h38 := pos h (eq573 r) rfl
  let h39 := pos h (eq575 r) rfl
  let h40 := pos h (eq303 r) rfl
  let h41 := pos h (eq304 r) rfl
  let h42 := pos h (eq305 r) rfl
  let h43 := pos h (eq306 r) rfl
  let h44 := pos h (eq307 r) rfl
  let h45 := pos h (eq308 r) rfl
  let h46 := pos h (eq1186 r) rfl
  let h47 := pos h (eq1187 r) rfl
  let h48 := pos h (eq1188 r) rfl
  let h49 := pos h (eq1189 r) rfl
  let h50 := pos h (eq1190 r) rfl
  let h51 := pos h (eq630 r) rfl
  let h52 := pos h (eq363 r) rfl
  let h53 := pos h (eq759 r) rfl
  fourTest r.q 3 1 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_9_up r 1 h9 h10 h11 h12 h13)
    (cut3_9_z_up r 9 4 h14 h15 h16 h17 h18)
    (cut1_3_z_9p r 3 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_9_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_9p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut4_9_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut9_3_z_up r 4 9 h51)
    (cut9_1_z_up r 4 3 h52)
    (cut9_4_z_up r 4 1 h53)

theorem seed14993 (r : Model) : Yes (asgn r) (seeds 14993) :=
  moveClause r 14993 (sparseMask 0xd9023a023c023e02400242025c025e0260026202640266043404360438043a043c0472047404760478047a053c053e0540054205440546057405760578057a057c0988098a098c098e099009a009a209a409a609a809ac09ae09b009b209b40a0d0ac30b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq289 r) rfl
  let h8 := pos h (eq290 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq700 r) rfl
  let h11 := pos h (eq701 r) rfl
  let h12 := pos h (eq702 r) rfl
  let h13 := pos h (eq703 r) rfl
  let h14 := pos h (eq1233 r) rfl
  let h15 := pos h (eq1234 r) rfl
  let h16 := pos h (eq1235 r) rfl
  let h17 := pos h (eq1236 r) rfl
  let h18 := pos h (eq1237 r) rfl
  let h19 := pos h (eq539 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq542 r) rfl
  let h23 := pos h (eq543 r) rfl
  let h24 := pos h (eq671 r) rfl
  let h25 := pos h (eq672 r) rfl
  let h26 := pos h (eq673 r) rfl
  let h27 := pos h (eq674 r) rfl
  let h28 := pos h (eq675 r) rfl
  let h29 := pos h (eq676 r) rfl
  let h30 := pos h (eq1221 r) rfl
  let h31 := pos h (eq1222 r) rfl
  let h32 := pos h (eq1223 r) rfl
  let h33 := pos h (eq1224 r) rfl
  let h34 := pos h (eq1225 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq571 r) rfl
  let h37 := pos h (eq572 r) rfl
  let h38 := pos h (eq573 r) rfl
  let h39 := pos h (eq574 r) rfl
  let h40 := pos h (eq303 r) rfl
  let h41 := pos h (eq304 r) rfl
  let h42 := pos h (eq305 r) rfl
  let h43 := pos h (eq306 r) rfl
  let h44 := pos h (eq307 r) rfl
  let h45 := pos h (eq308 r) rfl
  let h46 := pos h (eq1239 r) rfl
  let h47 := pos h (eq1240 r) rfl
  let h48 := pos h (eq1241 r) rfl
  let h49 := pos h (eq1242 r) rfl
  let h50 := pos h (eq1243 r) rfl
  fourTest r.q 3 1 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_10_up r 1 h9 h10 h11 h12 h13)
    (cut3_10_z_up r 10 4 h14 h15 h16 h17 h18)
    (cut1_3_z_10p r 3 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 3 1 h24 h25 h26 h27 h28 h29)
    (cut1_10_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_10p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 3 h40 h41 h42 h43 h44 h45)
    (cut4_10_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut10_3_z_up r 4 10)
    (cut10_1_z_up r 4 3)
    (cut10_4_z_up r 4 1)

theorem seed14994 (r : Model) : Yes (asgn r) (seeds 14994) :=
  moveClause r 14994 (sparseMask 0xc9023a023e0240024202440278027a027c027e0280029202940296029804340438043a043c043e049004920494049604a804aa04ac04ae063406360638063a063c06660668066a066c069406960698069a06e70712071407160718073e0740074207440768076a076c076e0a1d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq820 r) rfl
  let h10 := pos h (eq821 r) rfl
  let h11 := pos h (eq822 r) rfl
  let h12 := pos h (eq823 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq909 r) rfl
  let h31 := pos h (eq585 r) rfl
  let h32 := pos h (eq586 r) rfl
  let h33 := pos h (eq587 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq949 r) rfl
  let h41 := pos h (eq950 r) rfl
  let h42 := pos h (eq951 r) rfl
  let h43 := pos h (eq952 r) rfl
  let h44 := pos h (eq597 r) rfl
  let h45 := pos h (eq598 r) rfl
  let h46 := pos h (eq599 r) rfl
  let h47 := pos h (eq600 r) rfl
  let h48 := pos h (eq330 r) rfl
  let h49 := pos h (eq331 r) rfl
  let h50 := pos h (eq332 r) rfl
  let h51 := pos h (eq333 r) rfl
  let h52 := pos h (eq843 r) rfl
  let h53 := pos h (eq844 r) rfl
  let h54 := pos h (eq845 r) rfl
  let h55 := pos h (eq846 r) rfl
  fourTest r.q 3 1 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_6_up r 1 h9 h10 h11 h12)
    (cut3_6_z_5p r 6 h13 h14 h15 h16)
    (cut1_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_6_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_6p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 3 h35 h36 h37 h38 h39)
    (cut5_6_z_up r 1 5 h40 h41 h42 h43)
    (cut6_3_z_up r 5 6 h44 h45 h46 h47)
    (cut6_1_z_up r 5 3 h48 h49 h50 h51)
    (cut6_5_z_up r 5 1 h52 h53 h54 h55)

theorem seed14995 (r : Model) : Yes (asgn r) (seeds 14995) :=
  moveClause r 14995 (sparseMask 0xcd023a023c0240024202440278027a027c027e028002aa02ac02ae04340436043a043c043e048e04920494049604c004c204c4063406360638063a063c06640668066a066c06aa06ac06ae07b107d807da07dc07de080008020804080608260828082a082c0a1d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq819 r) rfl
  let h10 := pos h (eq821 r) rfl
  let h11 := pos h (eq822 r) rfl
  let h12 := pos h (eq823 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1005 r) rfl
  let h28 := pos h (eq1006 r) rfl
  let h29 := pos h (eq1007 r) rfl
  let h30 := pos h (eq1008 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq586 r) rfl
  let h33 := pos h (eq587 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq1044 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  let h44 := pos h (eq609 r) rfl
  let h45 := pos h (eq610 r) rfl
  let h46 := pos h (eq611 r) rfl
  let h47 := pos h (eq342 r) rfl
  let h48 := pos h (eq343 r) rfl
  let h49 := pos h (eq344 r) rfl
  let h50 := pos h (eq854 r) rfl
  let h51 := pos h (eq855 r) rfl
  let h52 := pos h (eq856 r) rfl
  fourTest r.q 3 1 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_7_up r 1 h9 h10 h11 h12)
    (cut3_7_z_5p r 7 h13 h14 h15 h16)
    (cut1_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_7_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_7p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 3 h35 h36 h37 h38 h39)
    (cut5_7_z_up r 1 5 h40 h41 h42 h43)
    (cut7_3_z_up r 5 7 h44 h45 h46)
    (cut7_1_z_up r 5 3 h47 h48 h49)
    (cut7_5_z_up r 5 1 h50 h51 h52)

theorem seed14996 (r : Model) : Yes (asgn r) (seeds 14996) :=
  moveClause r 14996 (sparseMask 0xd1023a023c023e024202440278027a027c027e028002c002c2043404360438043c043e048e04900494049604d604d8063406360638063a063c06640666066a066c06be06c008650888088a088c088e08ac08ae08b008b208ce08d008d208d40a1d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq819 r) rfl
  let h10 := pos h (eq820 r) rfl
  let h11 := pos h (eq822 r) rfl
  let h12 := pos h (eq823 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1093 r) rfl
  let h28 := pos h (eq1094 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq585 r) rfl
  let h33 := pos h (eq587 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq620 r) rfl
  let h45 := pos h (eq621 r) rfl
  let h46 := pos h (eq353 r) rfl
  let h47 := pos h (eq354 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 3 1 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_8_up r 1 h9 h10 h11 h12)
    (cut3_8_z_5p r 8 h13 h14 h15 h16)
    (cut1_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_8_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_8p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 3 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 1 5 h40 h41 h42 h43)
    (cut8_3_z_up r 5 8 h44 h45)
    (cut8_1_z_up r 5 3 h46 h47)
    (cut8_5_z_up r 5 1 h48 h49)

theorem seed14997 (r : Model) : Yes (asgn r) (seeds 14997) :=
  moveClause r 14997 (sparseMask 0xd5023a023c023e024002440278027a027c027e028002d4043404360438043a043e048e04900492049604ea063406360638063a063c066406660668066c06d008fd091a091c091e092009360938093a093c09500952095409560a1d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq289 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq819 r) rfl
  let h10 := pos h (eq820 r) rfl
  let h11 := pos h (eq821 r) rfl
  let h12 := pos h (eq823 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq542 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1166 r) rfl
  let h28 := pos h (eq1167 r) rfl
  let h29 := pos h (eq1168 r) rfl
  let h30 := pos h (eq1169 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq585 r) rfl
  let h33 := pos h (eq586 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq1193 r) rfl
  let h41 := pos h (eq1194 r) rfl
  let h42 := pos h (eq1195 r) rfl
  let h43 := pos h (eq1196 r) rfl
  let h44 := pos h (eq630 r) rfl
  let h45 := pos h (eq363 r) rfl
  let h46 := pos h (eq873 r) rfl
  fourTest r.q 3 1 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_9_up r 1 h9 h10 h11 h12)
    (cut3_9_z_5p r 9 h13 h14 h15 h16)
    (cut1_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_9_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_9p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 3 h35 h36 h37 h38 h39)
    (cut5_9_z_up r 1 5 h40 h41 h42 h43)
    (cut9_3_z_up r 5 9 h44)
    (cut9_1_z_up r 5 3 h45)
    (cut9_5_z_up r 5 1 h46)

theorem seed14998 (r : Model) : Yes (asgn r) (seeds 14998) :=
  moveClause r 14998 (sparseMask 0xd9023a023c023e024002420278027a027c027e0280043404360438043a043c048e049004920494063406360638063a063c066406660668066a0971098a098c098e099009a209a409a609a809b809ba09bc09be0a1d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq289 r) rfl
  let h8 := pos h (eq290 r) rfl
  let h9 := pos h (eq819 r) rfl
  let h10 := pos h (eq820 r) rfl
  let h11 := pos h (eq821 r) rfl
  let h12 := pos h (eq822 r) rfl
  let h13 := pos h (eq1234 r) rfl
  let h14 := pos h (eq1235 r) rfl
  let h15 := pos h (eq1236 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq542 r) rfl
  let h21 := pos h (eq543 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1222 r) rfl
  let h28 := pos h (eq1223 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq585 r) rfl
  let h33 := pos h (eq586 r) rfl
  let h34 := pos h (eq587 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 3 1 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_10_up r 1 h9 h10 h11 h12)
    (cut3_10_z_5p r 10 h13 h14 h15 h16)
    (cut1_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_10_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_10p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 3 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 1 5 h40 h41 h42 h43)
    (cut10_3_z_up r 5 10)
    (cut10_1_z_up r 5 3)
    (cut10_5_z_up r 5 1)

theorem seed14999 (r : Model) : Yes (asgn r) (seeds 14999) :=
  moveClause r 14999 (sparseMask 0xc5023c023e024002420244027a027c027e0280029202940296029804360438043a043c043e049004920494049604a804aa04ac04ae060906360638063a063c06660668066a066c069406960698069a07100712071407160718073e0740074207440768076a076c076e0a2b0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq287 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq928 r) rfl
  let h10 := pos h (eq929 r) rfl
  let h11 := pos h (eq930 r) rfl
  let h12 := pos h (eq931 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq540 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq796 r) rfl
  let h28 := pos h (eq797 r) rfl
  let h29 := pos h (eq798 r) rfl
  let h30 := pos h (eq799 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq599 r) rfl
  let h34 := pos h (eq600 r) rfl
  let h35 := pos h (eq330 r) rfl
  let h36 := pos h (eq331 r) rfl
  let h37 := pos h (eq332 r) rfl
  let h38 := pos h (eq333 r) rfl
  let h39 := pos h (eq843 r) rfl
  let h40 := pos h (eq844 r) rfl
  let h41 := pos h (eq845 r) rfl
  let h42 := pos h (eq846 r) rfl
  let h43 := pos h (eq585 r) rfl
  let h44 := pos h (eq586 r) rfl
  let h45 := pos h (eq587 r) rfl
  let h46 := pos h (eq588 r) rfl
  let h47 := pos h (eq318 r) rfl
  let h48 := pos h (eq319 r) rfl
  let h49 := pos h (eq320 r) rfl
  let h50 := pos h (eq321 r) rfl
  let h51 := pos h (eq949 r) rfl
  let h52 := pos h (eq950 r) rfl
  let h53 := pos h (eq951 r) rfl
  let h54 := pos h (eq952 r) rfl
  fourTest r.q 3 1 6 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_5_up r 1 h9 h10 h11 h12)
    (cut3_5_z_6p r 5 h13 h14 h15 h16)
    (cut1_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_5_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_up r 1 5 h31 h32 h33 h34)
    (cut6_1_z_up r 1 3 h35 h36 h37 h38)
    (cut6_5_z_up r 1 6 h39 h40 h41 h42)
    (cut5_3_6_up r 5 h43 h44 h45 h46)
    (cut5_1_6_up r 3 h47 h48 h49 h50)
    (cut5_6_z_up r 6 1 h51 h52 h53 h54)

theorem seed15000 (r : Model) : Yes (asgn r) (seeds 15000) :=
  moveClause r 15000 (sparseMask 0xcd023a023c024002420244029202940296029802aa02ac02ae04340436043a043c043e04aa04ac04ae04c004c204c407100712071407160718073c074007420744077c077e078007b507d607da07dc07de07fe0802080408060838083a083c0a2b0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq927 r) rfl
  let h10 := pos h (eq929 r) rfl
  let h11 := pos h (eq930 r) rfl
  let h12 := pos h (eq931 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq1004 r) rfl
  let h28 := pos h (eq1006 r) rfl
  let h29 := pos h (eq1007 r) rfl
  let h30 := pos h (eq1008 r) rfl
  let h31 := pos h (eq598 r) rfl
  let h32 := pos h (eq599 r) rfl
  let h33 := pos h (eq600 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq333 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq609 r) rfl
  let h42 := pos h (eq610 r) rfl
  let h43 := pos h (eq611 r) rfl
  let h44 := pos h (eq342 r) rfl
  let h45 := pos h (eq343 r) rfl
  let h46 := pos h (eq344 r) rfl
  let h47 := pos h (eq959 r) rfl
  let h48 := pos h (eq960 r) rfl
  let h49 := pos h (eq961 r) rfl
  fourTest r.q 3 1 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_7_up r 1 h9 h10 h11 h12)
    (cut3_7_z_6p r 7 h13 h14 h15 h16)
    (cut1_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_7_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_7p r 1 h31 h32 h33)
    (cut6_1_z_up r 1 3 h34 h35 h36 h37)
    (cut6_7_z_up r 1 6 h38 h39 h40)
    (cut7_3_z_up r 6 7 h41 h42 h43)
    (cut7_1_z_up r 6 3 h44 h45 h46)
    (cut7_6_z_up r 6 1 h47 h48 h49)

theorem seed15001 (r : Model) : Yes (asgn r) (seeds 15001) :=
  moveClause r 15001 (sparseMask 0xd1023a023c023e02420244029202940296029802c002c2043404360438043c043e04a804ac04ae04d604d807100712071407160718073c073e07420744078e079008690886088a088c088e08aa08ae08b008b208de08e008e20a2b0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq927 r) rfl
  let h10 := pos h (eq928 r) rfl
  let h11 := pos h (eq930 r) rfl
  let h12 := pos h (eq931 r) rfl
  let h13 := pos h (eq1110 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1094 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq599 r) rfl
  let h33 := pos h (eq600 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq333 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq620 r) rfl
  let h42 := pos h (eq621 r) rfl
  let h43 := pos h (eq353 r) rfl
  let h44 := pos h (eq354 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 3 1 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_8_up r 1 h9 h10 h11 h12)
    (cut3_8_z_6p r 8 h13 h14 h15 h16)
    (cut1_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_8_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_8p r 1 h31 h32 h33)
    (cut6_1_z_up r 1 3 h34 h35 h36 h37)
    (cut6_8_z_up r 1 6 h38 h39 h40)
    (cut8_3_z_up r 6 8 h41 h42)
    (cut8_1_z_up r 6 3 h43 h44)
    (cut8_6_z_up r 6 1 h45 h46)

theorem seed15002 (r : Model) : Yes (asgn r) (seeds 15002) :=
  moveClause r 15002 (sparseMask 0xd5023a023c023e02400244029202940296029802d4043404360438043a043e04a804aa04ae04ea07100712071407160718073c073e07400744079e09010918091c091e092009340938093a093c095c095e09600a2b0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq289 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq927 r) rfl
  let h10 := pos h (eq928 r) rfl
  let h11 := pos h (eq929 r) rfl
  let h12 := pos h (eq931 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq542 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq1165 r) rfl
  let h28 := pos h (eq1167 r) rfl
  let h29 := pos h (eq1168 r) rfl
  let h30 := pos h (eq1169 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq600 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq333 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq630 r) rfl
  let h42 := pos h (eq363 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 3 1 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_9_up r 1 h9 h10 h11 h12)
    (cut3_9_z_6p r 9 h13 h14 h15 h16)
    (cut1_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_9_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_9p r 1 h31 h32 h33)
    (cut6_1_z_up r 1 3 h34 h35 h36 h37)
    (cut6_9_z_up r 1 6 h38 h39 h40)
    (cut9_3_z_up r 6 9 h41)
    (cut9_1_z_up r 6 3 h42)
    (cut9_6_z_up r 6 1 h43)

theorem seed15003 (r : Model) : Yes (asgn r) (seeds 15003) :=
  moveClause r 15003 (sparseMask 0xd9023a023c023e024002420292029402960298043404360438043a043c04a804aa04ac07100712071407160718073c073e0740074209750988098c098e099009a009a409a609a809c209c409c60a2b0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq289 r) rfl
  let h8 := pos h (eq290 r) rfl
  let h9 := pos h (eq927 r) rfl
  let h10 := pos h (eq928 r) rfl
  let h11 := pos h (eq929 r) rfl
  let h12 := pos h (eq930 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1235 r) rfl
  let h15 := pos h (eq1236 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq542 r) rfl
  let h21 := pos h (eq543 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1223 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq599 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq333 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 3 1 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_10_up r 1 h9 h10 h11 h12)
    (cut3_10_z_6p r 10 h13 h14 h15 h16)
    (cut1_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_10_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_10p r 1 h31 h32 h33)
    (cut6_1_z_up r 1 3 h34 h35 h36 h37)
    (cut6_10_z_up r 1 6 h38 h39 h40)
    (cut10_3_z_up r 6 10)
    (cut10_1_z_up r 6 3)
    (cut10_6_z_up r 6 1)

theorem seed15004 (r : Model) : Yes (asgn r) (seeds 15004) :=
  moveClause r 15004 (sparseMask 0xc5023c023e0240024202440278027c027e028002aa02ac02ae04360438043a043c043e048e04920494049604c004c204c4060f06340638063a063c06640668066a066c06aa06ac06ae07d607d807da07dc07de080008020804080608260828082a082c0a370ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq287 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1026 r) rfl
  let h11 := pos h (eq1027 r) rfl
  let h12 := pos h (eq1028 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq540 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq795 r) rfl
  let h28 := pos h (eq797 r) rfl
  let h29 := pos h (eq798 r) rfl
  let h30 := pos h (eq799 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq611 r) rfl
  let h34 := pos h (eq342 r) rfl
  let h35 := pos h (eq343 r) rfl
  let h36 := pos h (eq344 r) rfl
  let h37 := pos h (eq854 r) rfl
  let h38 := pos h (eq855 r) rfl
  let h39 := pos h (eq856 r) rfl
  let h40 := pos h (eq584 r) rfl
  let h41 := pos h (eq586 r) rfl
  let h42 := pos h (eq587 r) rfl
  let h43 := pos h (eq588 r) rfl
  let h44 := pos h (eq317 r) rfl
  let h45 := pos h (eq319 r) rfl
  let h46 := pos h (eq320 r) rfl
  let h47 := pos h (eq321 r) rfl
  let h48 := pos h (eq1044 r) rfl
  let h49 := pos h (eq1045 r) rfl
  let h50 := pos h (eq1046 r) rfl
  let h51 := pos h (eq1047 r) rfl
  fourTest r.q 3 1 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_5_up r 1 h9 h10 h11 h12)
    (cut3_5_z_7p r 5 h13 h14 h15 h16)
    (cut1_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_5_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_up r 1 5 h31 h32 h33)
    (cut7_1_z_up r 1 3 h34 h35 h36)
    (cut7_5_z_up r 1 7 h37 h38 h39)
    (cut5_3_7_up r 5 h40 h41 h42 h43)
    (cut5_1_7_up r 3 h44 h45 h46 h47)
    (cut5_7_z_up r 7 1 h48 h49 h50 h51)

theorem seed15005 (r : Model) : Yes (asgn r) (seeds 15005) :=
  moveClause r 15005 (sparseMask 0xc9023a023e02400242024402940296029802aa02ac02ae04340438043a043c043e04aa04ac04ae04c004c204c406ed0710071407160718073c074007420744077c077e078007d607d807da07dc07de07fe0802080408060838083a083c0a370ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1026 r) rfl
  let h11 := pos h (eq1027 r) rfl
  let h12 := pos h (eq1028 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq905 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq909 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq611 r) rfl
  let h34 := pos h (eq342 r) rfl
  let h35 := pos h (eq343 r) rfl
  let h36 := pos h (eq344 r) rfl
  let h37 := pos h (eq959 r) rfl
  let h38 := pos h (eq960 r) rfl
  let h39 := pos h (eq961 r) rfl
  let h40 := pos h (eq598 r) rfl
  let h41 := pos h (eq599 r) rfl
  let h42 := pos h (eq600 r) rfl
  let h43 := pos h (eq331 r) rfl
  let h44 := pos h (eq332 r) rfl
  let h45 := pos h (eq333 r) rfl
  let h46 := pos h (eq1053 r) rfl
  let h47 := pos h (eq1054 r) rfl
  let h48 := pos h (eq1055 r) rfl
  fourTest r.q 3 1 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_6_up r 1 h9 h10 h11 h12)
    (cut3_6_z_7p r 6 h13 h14 h15 h16)
    (cut1_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_6_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_up r 1 6 h31 h32 h33)
    (cut7_1_z_up r 1 3 h34 h35 h36)
    (cut7_6_z_up r 1 7 h37 h38 h39)
    (cut6_3_7_up r 6 h40 h41 h42)
    (cut6_1_7_up r 3 h43 h44 h45)
    (cut6_7_z_up r 7 1 h46 h47 h48)

theorem seed15006 (r : Model) : Yes (asgn r) (seeds 15006) :=
  moveClause r 15006 (sparseMask 0xd1023a023c023e0242024402aa02ac02ae02c002c2043404360438043c043e04c204c404d604d807d607d807da07dc07de07fe0800080408060848084a086d08860888088c088e08aa08ac08b008b208ec08ee0a370ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1025 r) rfl
  let h11 := pos h (eq1027 r) rfl
  let h12 := pos h (eq1028 r) rfl
  let h13 := pos h (eq1110 r) rfl
  let h14 := pos h (eq1111 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq610 r) rfl
  let h32 := pos h (eq611 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq620 r) rfl
  let h39 := pos h (eq621 r) rfl
  let h40 := pos h (eq353 r) rfl
  let h41 := pos h (eq354 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 3 1 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_8_up r 1 h9 h10 h11 h12)
    (cut3_8_z_7p r 8 h13 h14 h15 h16)
    (cut1_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_8_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_8p r 1 h31 h32)
    (cut7_1_z_up r 1 3 h33 h34 h35)
    (cut7_8_z_up r 1 7 h36 h37)
    (cut8_3_z_up r 7 8 h38 h39)
    (cut8_1_z_up r 7 3 h40 h41)
    (cut8_7_z_up r 7 1 h42 h43)

theorem seed15007 (r : Model) : Yes (asgn r) (seeds 15007) :=
  moveClause r 15007 (sparseMask 0xd5023a023c023e0240024402aa02ac02ae02d4043404360438043a043e04c004c404ea07d607d807da07dc07de07fe080008020806085609050918091a091e092009340936093a093c096609680a370ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq289 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1025 r) rfl
  let h11 := pos h (eq1026 r) rfl
  let h12 := pos h (eq1028 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1180 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq542 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq1165 r) rfl
  let h28 := pos h (eq1166 r) rfl
  let h29 := pos h (eq1168 r) rfl
  let h30 := pos h (eq1169 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq611 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq630 r) rfl
  let h39 := pos h (eq363 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 3 1 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_9_up r 1 h9 h10 h11 h12)
    (cut3_9_z_7p r 9 h13 h14 h15 h16)
    (cut1_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_9_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_9p r 1 h31 h32)
    (cut7_1_z_up r 1 3 h33 h34 h35)
    (cut7_9_z_up r 1 7 h36 h37)
    (cut9_3_z_up r 7 9 h38)
    (cut9_1_z_up r 7 3 h39)
    (cut9_7_z_up r 7 1 h40)

theorem seed15008 (r : Model) : Yes (asgn r) (seeds 15008) :=
  moveClause r 15008 (sparseMask 0xd9023a023c023e0240024202aa02ac02ae043404360438043a043c04c004c207d607d807da07dc07de07fe08000802080409790988098a098e099009a009a209a609a809ca09cc0a370ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq289 r) rfl
  let h8 := pos h (eq290 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1025 r) rfl
  let h11 := pos h (eq1026 r) rfl
  let h12 := pos h (eq1027 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1236 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq542 r) rfl
  let h21 := pos h (eq543 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1222 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 3 1 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_10_up r 1 h9 h10 h11 h12)
    (cut3_10_z_7p r 10 h13 h14 h15 h16)
    (cut1_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_10_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_10p r 1 h31 h32)
    (cut7_1_z_up r 1 3 h33 h34 h35)
    (cut7_10_z_up r 1 7 h36 h37)
    (cut10_3_z_up r 7 10)
    (cut10_1_z_up r 7 3)
    (cut10_7_z_up r 7 1)

theorem seed15009 (r : Model) : Yes (asgn r) (seeds 15009) :=
  moveClause r 15009 (sparseMask 0xc5023c023e0240024202440278027a027e028002c002c204360438043a043c043e048e04900494049604d604d8061506340636063a063c06640666066a066c06be06c008860888088a088c088e08ac08ae08b008b208ce08d008d208d40a410ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq287 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1111 r) rfl
  let h10 := pos h (eq1112 r) rfl
  let h11 := pos h (eq1113 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq540 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq795 r) rfl
  let h28 := pos h (eq796 r) rfl
  let h29 := pos h (eq798 r) rfl
  let h30 := pos h (eq799 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq621 r) rfl
  let h33 := pos h (eq353 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq584 r) rfl
  let h38 := pos h (eq585 r) rfl
  let h39 := pos h (eq587 r) rfl
  let h40 := pos h (eq588 r) rfl
  let h41 := pos h (eq317 r) rfl
  let h42 := pos h (eq318 r) rfl
  let h43 := pos h (eq320 r) rfl
  let h44 := pos h (eq321 r) rfl
  let h45 := pos h (eq1128 r) rfl
  let h46 := pos h (eq1129 r) rfl
  let h47 := pos h (eq1130 r) rfl
  let h48 := pos h (eq1131 r) rfl
  fourTest r.q 3 1 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_5_up r 1 h9 h10 h11 h12)
    (cut3_5_z_8p r 5 h13 h14 h15 h16)
    (cut1_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_5_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_up r 1 5 h31 h32)
    (cut8_1_z_up r 1 3 h33 h34)
    (cut8_5_z_up r 1 8 h35 h36)
    (cut5_3_8_up r 5 h37 h38 h39 h40)
    (cut5_1_8_up r 3 h41 h42 h43 h44)
    (cut5_8_z_up r 8 1 h45 h46 h47 h48)

theorem seed15010 (r : Model) : Yes (asgn r) (seeds 15010) :=
  moveClause r 15010 (sparseMask 0xc9023a023e02400242024402920296029802c002c204340438043a043c043e04a804ac04ae04d604d806f30710071207160718073c073e07420744078e079008860888088a088c088e08aa08ae08b008b208de08e008e20a410ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1112 r) rfl
  let h11 := pos h (eq1113 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq905 r) rfl
  let h28 := pos h (eq906 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq909 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq621 r) rfl
  let h33 := pos h (eq353 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq597 r) rfl
  let h38 := pos h (eq599 r) rfl
  let h39 := pos h (eq600 r) rfl
  let h40 := pos h (eq330 r) rfl
  let h41 := pos h (eq332 r) rfl
  let h42 := pos h (eq333 r) rfl
  let h43 := pos h (eq1136 r) rfl
  let h44 := pos h (eq1137 r) rfl
  let h45 := pos h (eq1138 r) rfl
  fourTest r.q 3 1 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_6_up r 1 h9 h10 h11 h12)
    (cut3_6_z_8p r 6 h13 h14 h15 h16)
    (cut1_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_6_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_up r 1 6 h31 h32)
    (cut8_1_z_up r 1 3 h33 h34)
    (cut8_6_z_up r 1 8 h35 h36)
    (cut6_3_8_up r 6 h37 h38 h39)
    (cut6_1_8_up r 3 h40 h41 h42)
    (cut6_8_z_up r 8 1 h43 h44 h45)

theorem seed15011 (r : Model) : Yes (asgn r) (seeds 15011) :=
  moveClause r 15011 (sparseMask 0xcd023a023c02400242024402ac02ae02c002c204340436043a043c043e04c204c404d604d807bb07d607d807dc07de07fe0800080408060848084a08860888088a088c088e08aa08ac08b008b208ec08ee0a410ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1111 r) rfl
  let h11 := pos h (eq1113 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1025 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq1004 r) rfl
  let h28 := pos h (eq1005 r) rfl
  let h29 := pos h (eq1007 r) rfl
  let h30 := pos h (eq1008 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq621 r) rfl
  let h33 := pos h (eq353 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq610 r) rfl
  let h38 := pos h (eq611 r) rfl
  let h39 := pos h (eq343 r) rfl
  let h40 := pos h (eq344 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 3 1 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_7_up r 1 h9 h10 h11 h12)
    (cut3_7_z_8p r 7 h13 h14 h15 h16)
    (cut1_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_7_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_up r 1 7 h31 h32)
    (cut8_1_z_up r 1 3 h33 h34)
    (cut8_7_z_up r 1 8 h35 h36)
    (cut7_3_8_up r 7 h37 h38)
    (cut7_1_8_up r 3 h39 h40)
    (cut7_8_z_up r 8 1 h41 h42)

theorem seed15012 (r : Model) : Yes (asgn r) (seeds 15012) :=
  moveClause r 15012 (sparseMask 0xd9023a023c023e0240024202c002c2043404360438043a043c04d608860888088a088c088e08aa08ac08ae08b0097d0988098a098c099009a009a209a409a809d00a410ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq289 r) rfl
  let h8 := pos h (eq290 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1111 r) rfl
  let h11 := pos h (eq1112 r) rfl
  let h12 := pos h (eq1113 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq542 r) rfl
  let h21 := pos h (eq543 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1222 r) rfl
  let h29 := pos h (eq1223 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq353 r) rfl
  let h33 := pos h (eq354 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 3 1 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_1_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_10_up r 1 h9 h10 h11 h12)
    (cut3_10_z_8p r 10 h13 h14 h15 h16)
    (cut1_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_10_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_10p r 1 h31)
    (cut8_1_z_up r 1 3 h32 h33)
    (cut8_10_z_up r 1 8 h34)
    (cut10_3_z_up r 8 10)
    (cut10_1_z_up r 8 3)
    (cut10_8_z_up r 8 1)

theorem seed15013 (r : Model) : Yes (asgn r) (seeds 15013) :=
  moveClause r 15013 (sparseMask 0xc5023c023e0240024202440278027a027c028002d404360438043a043c043e048e04900492049604ea061b063406360638063c066406660668066c06d00918091a091c091e092009360938093a093c09500952095409560a490ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq287 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1180 r) rfl
  let h10 := pos h (eq1181 r) rfl
  let h11 := pos h (eq1182 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq540 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq795 r) rfl
  let h28 := pos h (eq796 r) rfl
  let h29 := pos h (eq797 r) rfl
  let h30 := pos h (eq799 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq584 r) rfl
  let h35 := pos h (eq585 r) rfl
  let h36 := pos h (eq586 r) rfl
  let h37 := pos h (eq588 r) rfl
  let h38 := pos h (eq317 r) rfl
  let h39 := pos h (eq318 r) rfl
  let h40 := pos h (eq319 r) rfl
  let h41 := pos h (eq321 r) rfl
  let h42 := pos h (eq1193 r) rfl
  let h43 := pos h (eq1194 r) rfl
  let h44 := pos h (eq1195 r) rfl
  let h45 := pos h (eq1196 r) rfl
  fourTest r.q 3 1 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_5_up r 1 h9 h10 h11 h12)
    (cut3_5_z_9p r 5 h13 h14 h15 h16)
    (cut1_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut1_9_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_5_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 1 5 h31)
    (cut9_1_z_up r 1 3 h32)
    (cut9_5_z_up r 1 9 h33)
    (cut5_3_9_up r 5 h34 h35 h36 h37)
    (cut5_1_9_up r 3 h38 h39 h40 h41)
    (cut5_9_z_up r 9 1 h42 h43 h44 h45)

theorem seed15014 (r : Model) : Yes (asgn r) (seeds 15014) :=
  moveClause r 15014 (sparseMask 0xc9023a023e02400242024402920294029802d404340438043a043c043e04a804aa04ae04ea06f90710071207140718073c073e07400744079e0918091a091c091e092009340938093a093c095c095e09600a490ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1181 r) rfl
  let h11 := pos h (eq1182 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq905 r) rfl
  let h28 := pos h (eq906 r) rfl
  let h29 := pos h (eq907 r) rfl
  let h30 := pos h (eq909 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq600 r) rfl
  let h37 := pos h (eq330 r) rfl
  let h38 := pos h (eq331 r) rfl
  let h39 := pos h (eq333 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 3 1 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_6_up r 1 h9 h10 h11 h12)
    (cut3_6_z_9p r 6 h13 h14 h15 h16)
    (cut1_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut1_9_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_6_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 1 6 h31)
    (cut9_1_z_up r 1 3 h32)
    (cut9_6_z_up r 1 9 h33)
    (cut6_3_9_up r 6 h34 h35 h36)
    (cut6_1_9_up r 3 h37 h38 h39)
    (cut6_9_z_up r 9 1 h40 h41 h42)

theorem seed15015 (r : Model) : Yes (asgn r) (seeds 15015) :=
  moveClause r 15015 (sparseMask 0xcd023a023c02400242024402aa02ae02d404340436043a043c043e04c004c404ea07c107d607d807da07de07fe08000802080608560918091a091c091e092009340936093a093c096609680a490ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1180 r) rfl
  let h11 := pos h (eq1182 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1025 r) rfl
  let h15 := pos h (eq1026 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq1004 r) rfl
  let h28 := pos h (eq1005 r) rfl
  let h29 := pos h (eq1006 r) rfl
  let h30 := pos h (eq1008 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq609 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq342 r) rfl
  let h37 := pos h (eq344 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 3 1 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_7_up r 1 h9 h10 h11 h12)
    (cut3_7_z_9p r 7 h13 h14 h15 h16)
    (cut1_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut1_9_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_7_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 1 7 h31)
    (cut9_1_z_up r 1 3 h32)
    (cut9_7_z_up r 1 9 h33)
    (cut7_3_9_up r 7 h34 h35)
    (cut7_1_9_up r 3 h36 h37)
    (cut7_9_z_up r 9 1 h38 h39)

theorem seed15016 (r : Model) : Yes (asgn r) (seeds 15016) :=
  moveClause r 15016 (sparseMask 0xd1023a023c023e0242024402c202d4043404360438043c043e04d804ea087308860888088a088e08aa08ac08ae08b208f60918091a091c091e0920093409360938093c096e0a490ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1180 r) rfl
  let h11 := pos h (eq1181 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq1110 r) rfl
  let h14 := pos h (eq1111 r) rfl
  let h15 := pos h (eq1112 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1094 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq621 r) rfl
  let h35 := pos h (eq354 r) rfl
  let h36 := pos h (eq1208 r) rfl
  fourTest r.q 3 1 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_8_up r 1 h9 h10 h11 h12)
    (cut3_8_z_9p r 8 h13 h14 h15 h16)
    (cut1_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut1_9_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_8_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 1 8 h31)
    (cut9_1_z_up r 1 3 h32)
    (cut9_8_z_up r 1 9 h33)
    (cut8_3_9_up r 8 h34)
    (cut8_1_9_up r 3 h35)
    (cut8_9_z_up r 9 1 h36)

theorem seed15017 (r : Model) : Yes (asgn r) (seeds 15017) :=
  moveClause r 15017 (sparseMask 0xc5023c023e0240024202440278027a027c027e04360438043a043c043e048e0490049204940621063406360638063a066406660668066a0988098a098c098e099009a209a409a609a809b809ba09bc09be0a4d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq287 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1234 r) rfl
  let h10 := pos h (eq1235 r) rfl
  let h11 := pos h (eq1236 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq540 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1222 r) rfl
  let h24 := pos h (eq1223 r) rfl
  let h25 := pos h (eq1224 r) rfl
  let h26 := pos h (eq1225 r) rfl
  let h27 := pos h (eq795 r) rfl
  let h28 := pos h (eq796 r) rfl
  let h29 := pos h (eq797 r) rfl
  let h30 := pos h (eq798 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq585 r) rfl
  let h33 := pos h (eq586 r) rfl
  let h34 := pos h (eq587 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq1245 r) rfl
  let h40 := pos h (eq1246 r) rfl
  let h41 := pos h (eq1247 r) rfl
  let h42 := pos h (eq1248 r) rfl
  fourTest r.q 3 1 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_5_up r 1 h9 h10 h11 h12)
    (cut3_5_z_10p r 5 h13 h14 h15 h16)
    (cut1_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut1_10_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_5_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 1 5)
    (cut10_1_z_up r 1 3)
    (cut10_5_z_up r 1 10)
    (cut5_3_10_up r 5 h31 h32 h33 h34)
    (cut5_1_10_up r 3 h35 h36 h37 h38)
    (cut5_10_z_up r 10 1 h39 h40 h41 h42)

theorem seed15018 (r : Model) : Yes (asgn r) (seeds 15018) :=
  moveClause r 15018 (sparseMask 0xc9023a023e02400242024402920294029604340438043a043c043e04a804aa04ac06ff0710071207140716073c073e074007420988098a098c098e099009a009a409a609a809c209c409c60a4d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq288 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1235 r) rfl
  let h11 := pos h (eq1236 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq930 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1222 r) rfl
  let h24 := pos h (eq1223 r) rfl
  let h25 := pos h (eq1224 r) rfl
  let h26 := pos h (eq1225 r) rfl
  let h27 := pos h (eq905 r) rfl
  let h28 := pos h (eq906 r) rfl
  let h29 := pos h (eq907 r) rfl
  let h30 := pos h (eq908 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq599 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 3 1 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_6_up r 1 h9 h10 h11 h12)
    (cut3_6_z_10p r 6 h13 h14 h15 h16)
    (cut1_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut1_10_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_6_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 1 6)
    (cut10_1_z_up r 1 3)
    (cut10_6_z_up r 1 10)
    (cut6_3_10_up r 6 h31 h32 h33)
    (cut6_1_10_up r 3 h34 h35 h36)
    (cut6_10_z_up r 10 1 h37 h38 h39)

theorem seed15019 (r : Model) : Yes (asgn r) (seeds 15019) :=
  moveClause r 15019 (sparseMask 0xcd023a023c02400242024402aa02ac04340436043a043c043e04c004c207c707d607d807da07dc07fe0800080208040988098a098c098e099009a009a209a609a809ca09cc0a4d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq289 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1234 r) rfl
  let h11 := pos h (eq1236 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1025 r) rfl
  let h15 := pos h (eq1026 r) rfl
  let h16 := pos h (eq1027 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1222 r) rfl
  let h24 := pos h (eq1223 r) rfl
  let h25 := pos h (eq1224 r) rfl
  let h26 := pos h (eq1225 r) rfl
  let h27 := pos h (eq1004 r) rfl
  let h28 := pos h (eq1005 r) rfl
  let h29 := pos h (eq1006 r) rfl
  let h30 := pos h (eq1007 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 3 1 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_7_up r 1 h9 h10 h11 h12)
    (cut3_7_z_10p r 7 h13 h14 h15 h16)
    (cut1_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut1_10_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_7_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 1 7)
    (cut10_1_z_up r 1 3)
    (cut10_7_z_up r 1 10)
    (cut7_3_10_up r 7 h31 h32)
    (cut7_1_10_up r 3 h33 h34)
    (cut7_10_z_up r 10 1 h35 h36)

theorem seed15020 (r : Model) : Yes (asgn r) (seeds 15020) :=
  moveClause r 15020 (sparseMask 0xd1023a023c023e0242024402c0043404360438043c043e04d6087908860888088a088c08aa08ac08ae08b00988098a098c098e099009a009a209a409a809d00a4d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq290 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1234 r) rfl
  let h11 := pos h (eq1235 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq1110 r) rfl
  let h14 := pos h (eq1111 r) rfl
  let h15 := pos h (eq1112 r) rfl
  let h16 := pos h (eq1113 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1222 r) rfl
  let h24 := pos h (eq1223 r) rfl
  let h25 := pos h (eq1224 r) rfl
  let h26 := pos h (eq1225 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1094 r) rfl
  let h30 := pos h (eq1095 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq353 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 3 1 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_8_up r 1 h9 h10 h11 h12)
    (cut3_8_z_10p r 8 h13 h14 h15 h16)
    (cut1_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut1_10_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_8_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 1 8)
    (cut10_1_z_up r 1 3)
    (cut10_8_z_up r 1 10)
    (cut8_3_10_up r 8 h31)
    (cut8_1_10_up r 3 h32)
    (cut8_10_z_up r 10 1 h33)

theorem seed15021 (r : Model) : Yes (asgn r) (seeds 15021) :=
  moveClause r 15021 (sparseMask 0xd5023a023c023e02400244043404360438043a043e090f0918091a091c091e093409360938093a0988098a098c098e099009a009a209a409a60a4d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1379 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq286 r) rfl
  let h5 := pos h (eq287 r) rfl
  let h6 := pos h (eq288 r) rfl
  let h7 := pos h (eq289 r) rfl
  let h8 := pos h (eq291 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1234 r) rfl
  let h11 := pos h (eq1235 r) rfl
  let h12 := pos h (eq1236 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1180 r) rfl
  let h15 := pos h (eq1181 r) rfl
  let h16 := pos h (eq1182 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq542 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1222 r) rfl
  let h24 := pos h (eq1223 r) rfl
  let h25 := pos h (eq1224 r) rfl
  let h26 := pos h (eq1225 r) rfl
  let h27 := pos h (eq1165 r) rfl
  let h28 := pos h (eq1166 r) rfl
  let h29 := pos h (eq1167 r) rfl
  let h30 := pos h (eq1168 r) rfl
  fourTest r.q 3 1 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_1_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_9_up r 1 h9 h10 h11 h12)
    (cut3_9_z_10p r 9 h13 h14 h15 h16)
    (cut1_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut1_10_z_up r 3 1 h22 h23 h24 h25 h26)
    (cut1_9_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 1 9)
    (cut10_1_z_up r 1 3)
    (cut10_9_z_up r 1 10)
    (cut9_3_10_up r 9)
    (cut9_1_10_up r 3)
    (cut9_10_z_up r 10 1)

theorem seed15022 (r : Model) : Yes (asgn r) (seeds 15022) :=
  moveClause r 15022 (sparseMask 0x8e00920096009a009e00a200c500cc00d000d400d800dc01340138013c0140014402f602fc03020308030e0314034a034c034e0350035203860388038a038c038e040a04100416041c04220452045404560458045a048e0490049204940496060c06120618061e0624064c064e065006520654066406660668066a066c09d10ad10b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq422 r) rfl
  let h5 := pos h (eq423 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq103 r) rfl
  let h10 := pos h (eq105 r) rfl
  let h11 := pos h (eq107 r) rfl
  let h12 := pos h (eq109 r) rfl
  let h13 := pos h (eq111 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq822 r) rfl
  let h18 := pos h (eq823 r) rfl
  let h19 := pos h (eq554 r) rfl
  let h20 := pos h (eq555 r) rfl
  let h21 := pos h (eq556 r) rfl
  let h22 := pos h (eq557 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq72 r) rfl
  let h25 := pos h (eq74 r) rfl
  let h26 := pos h (eq76 r) rfl
  let h27 := pos h (eq78 r) rfl
  let h28 := pos h (eq80 r) rfl
  let h29 := pos h (eq82 r) rfl
  let h30 := pos h (eq807 r) rfl
  let h31 := pos h (eq808 r) rfl
  let h32 := pos h (eq809 r) rfl
  let h33 := pos h (eq810 r) rfl
  let h34 := pos h (eq811 r) rfl
  let h35 := pos h (eq518 r) rfl
  let h36 := pos h (eq521 r) rfl
  let h37 := pos h (eq524 r) rfl
  let h38 := pos h (eq527 r) rfl
  let h39 := pos h (eq530 r) rfl
  let h40 := pos h (eq380 r) rfl
  let h41 := pos h (eq383 r) rfl
  let h42 := pos h (eq386 r) rfl
  let h43 := pos h (eq389 r) rfl
  let h44 := pos h (eq392 r) rfl
  let h45 := pos h (eq395 r) rfl
  let h46 := pos h (eq775 r) rfl
  let h47 := pos h (eq778 r) rfl
  let h48 := pos h (eq781 r) rfl
  let h49 := pos h (eq784 r) rfl
  let h50 := pos h (eq787 r) rfl
  let h51 := pos h (eq584 r) rfl
  let h52 := pos h (eq585 r) rfl
  let h53 := pos h (eq586 r) rfl
  let h54 := pos h (eq587 r) rfl
  let h55 := pos h (eq588 r) rfl
  let h56 := pos h (eq452 r) rfl
  let h57 := pos h (eq453 r) rfl
  let h58 := pos h (eq454 r) rfl
  let h59 := pos h (eq455 r) rfl
  let h60 := pos h (eq456 r) rfl
  let h61 := pos h (eq155 r) rfl
  let h62 := pos h (eq157 r) rfl
  let h63 := pos h (eq159 r) rfl
  let h64 := pos h (eq161 r) rfl
  let h65 := pos h (eq163 r) rfl
  fourTest r.q 3 2 0 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_5_up r 2 h9 h10 h11 h12 h13)
    (cut3_5_z_up r 5 0 h14 h15 h16 h17 h18)
    (cut2_3_z_5p r 3 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_5_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_5p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut0_5_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut5_3_z_up r 0 5 h51 h52 h53 h54 h55)
    (cut5_2_z_up r 0 3 h56 h57 h58 h59 h60)
    (cut5_0_z_up r 0 2 h61 h62 h63 h64 h65)

theorem seed15023 (r : Model) : Yes (asgn r) (seeds 15023) :=
  moveClause r 15023 (sparseMask 0x8e00920096009a009e00a200c800c900d000d400d800dc016001640168016c02f602fc03020308030e03140348034c034e0350035203a003a203a403a6040404100416041c04220450045404560458045a04a804aa04ac04ae06ea06f006f606fc070207260728072a072c072e073c073e07400742074409d10ad10bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq423 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq101 r) rfl
  let h10 := pos h (eq105 r) rfl
  let h11 := pos h (eq107 r) rfl
  let h12 := pos h (eq109 r) rfl
  let h13 := pos h (eq111 r) rfl
  let h14 := pos h (eq927 r) rfl
  let h15 := pos h (eq928 r) rfl
  let h16 := pos h (eq929 r) rfl
  let h17 := pos h (eq930 r) rfl
  let h18 := pos h (eq931 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq555 r) rfl
  let h21 := pos h (eq556 r) rfl
  let h22 := pos h (eq557 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq72 r) rfl
  let h25 := pos h (eq74 r) rfl
  let h26 := pos h (eq76 r) rfl
  let h27 := pos h (eq78 r) rfl
  let h28 := pos h (eq80 r) rfl
  let h29 := pos h (eq82 r) rfl
  let h30 := pos h (eq916 r) rfl
  let h31 := pos h (eq917 r) rfl
  let h32 := pos h (eq918 r) rfl
  let h33 := pos h (eq919 r) rfl
  let h34 := pos h (eq920 r) rfl
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq521 r) rfl
  let h37 := pos h (eq524 r) rfl
  let h38 := pos h (eq527 r) rfl
  let h39 := pos h (eq530 r) rfl
  let h40 := pos h (eq380 r) rfl
  let h41 := pos h (eq383 r) rfl
  let h42 := pos h (eq386 r) rfl
  let h43 := pos h (eq389 r) rfl
  let h44 := pos h (eq392 r) rfl
  let h45 := pos h (eq395 r) rfl
  let h46 := pos h (eq886 r) rfl
  let h47 := pos h (eq889 r) rfl
  let h48 := pos h (eq892 r) rfl
  let h49 := pos h (eq895 r) rfl
  let h50 := pos h (eq898 r) rfl
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  let h55 := pos h (eq465 r) rfl
  let h56 := pos h (eq466 r) rfl
  let h57 := pos h (eq467 r) rfl
  let h58 := pos h (eq468 r) rfl
  let h59 := pos h (eq177 r) rfl
  let h60 := pos h (eq179 r) rfl
  let h61 := pos h (eq181 r) rfl
  let h62 := pos h (eq183 r) rfl
  fourTest r.q 3 2 0 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_6_up r 2 h9 h10 h11 h12 h13)
    (cut3_6_z_up r 6 0 h14 h15 h16 h17 h18)
    (cut2_3_z_6p r 3 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_6_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_6p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut0_6_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut6_3_z_up r 0 6 h51 h52 h53 h54)
    (cut6_2_z_up r 0 3 h55 h56 h57 h58)
    (cut6_0_z_up r 0 2 h59 h60 h61 h62)

theorem seed15024 (r : Model) : Yes (asgn r) (seeds 15024) :=
  moveClause r 15024 (sparseMask 0x8e00920096009a009e00a200c800cc00cd00d400d800dc0186018a018e02f602fc03020308030e03140348034a034e0350035203b803ba03bc0404040a0416041c04220450045204560458045a04c004c204c407b407b807be07c407ca07ea07ec07ee07f007f207fe080008020804080609d10ad10c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq101 r) rfl
  let h10 := pos h (eq103 r) rfl
  let h11 := pos h (eq107 r) rfl
  let h12 := pos h (eq109 r) rfl
  let h13 := pos h (eq111 r) rfl
  let h14 := pos h (eq1024 r) rfl
  let h15 := pos h (eq1025 r) rfl
  let h16 := pos h (eq1026 r) rfl
  let h17 := pos h (eq1027 r) rfl
  let h18 := pos h (eq1028 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq556 r) rfl
  let h22 := pos h (eq557 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq72 r) rfl
  let h25 := pos h (eq74 r) rfl
  let h26 := pos h (eq76 r) rfl
  let h27 := pos h (eq78 r) rfl
  let h28 := pos h (eq80 r) rfl
  let h29 := pos h (eq82 r) rfl
  let h30 := pos h (eq1014 r) rfl
  let h31 := pos h (eq1015 r) rfl
  let h32 := pos h (eq1016 r) rfl
  let h33 := pos h (eq1017 r) rfl
  let h34 := pos h (eq1018 r) rfl
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq518 r) rfl
  let h37 := pos h (eq524 r) rfl
  let h38 := pos h (eq527 r) rfl
  let h39 := pos h (eq530 r) rfl
  let h40 := pos h (eq380 r) rfl
  let h41 := pos h (eq383 r) rfl
  let h42 := pos h (eq386 r) rfl
  let h43 := pos h (eq389 r) rfl
  let h44 := pos h (eq392 r) rfl
  let h45 := pos h (eq395 r) rfl
  let h46 := pos h (eq987 r) rfl
  let h47 := pos h (eq989 r) rfl
  let h48 := pos h (eq992 r) rfl
  let h49 := pos h (eq995 r) rfl
  let h50 := pos h (eq998 r) rfl
  let h51 := pos h (eq609 r) rfl
  let h52 := pos h (eq610 r) rfl
  let h53 := pos h (eq611 r) rfl
  let h54 := pos h (eq477 r) rfl
  let h55 := pos h (eq478 r) rfl
  let h56 := pos h (eq479 r) rfl
  let h57 := pos h (eq196 r) rfl
  let h58 := pos h (eq198 r) rfl
  let h59 := pos h (eq200 r) rfl
  fourTest r.q 3 2 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_7_up r 2 h9 h10 h11 h12 h13)
    (cut3_7_z_up r 7 0 h14 h15 h16 h17 h18)
    (cut2_3_z_7p r 3 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_7_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_7p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut0_7_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut7_3_z_up r 0 7 h51 h52 h53)
    (cut7_2_z_up r 0 3 h54 h55 h56)
    (cut7_0_z_up r 0 2 h57 h58 h59)

theorem seed15025 (r : Model) : Yes (asgn r) (seeds 15025) :=
  moveClause r 15025 (sparseMask 0x8e00920096009a009e00a200c800cc00d000d100d800dc01a601aa02f602fc03020308030e03140348034a034c0350035203ce03d00404040a0410041c04220450045204540458045a04d604d80868086c08700876087c0898089a089c089e08a008aa08ac08ae08b008b209d10ad10c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq101 r) rfl
  let h10 := pos h (eq103 r) rfl
  let h11 := pos h (eq105 r) rfl
  let h12 := pos h (eq109 r) rfl
  let h13 := pos h (eq111 r) rfl
  let h14 := pos h (eq1110 r) rfl
  let h15 := pos h (eq1111 r) rfl
  let h16 := pos h (eq1112 r) rfl
  let h17 := pos h (eq1113 r) rfl
  let h18 := pos h (eq1114 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq557 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq72 r) rfl
  let h25 := pos h (eq74 r) rfl
  let h26 := pos h (eq76 r) rfl
  let h27 := pos h (eq78 r) rfl
  let h28 := pos h (eq80 r) rfl
  let h29 := pos h (eq82 r) rfl
  let h30 := pos h (eq1101 r) rfl
  let h31 := pos h (eq1102 r) rfl
  let h32 := pos h (eq1103 r) rfl
  let h33 := pos h (eq1104 r) rfl
  let h34 := pos h (eq1105 r) rfl
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq518 r) rfl
  let h37 := pos h (eq521 r) rfl
  let h38 := pos h (eq527 r) rfl
  let h39 := pos h (eq530 r) rfl
  let h40 := pos h (eq380 r) rfl
  let h41 := pos h (eq383 r) rfl
  let h42 := pos h (eq386 r) rfl
  let h43 := pos h (eq389 r) rfl
  let h44 := pos h (eq392 r) rfl
  let h45 := pos h (eq395 r) rfl
  let h46 := pos h (eq1077 r) rfl
  let h47 := pos h (eq1079 r) rfl
  let h48 := pos h (eq1081 r) rfl
  let h49 := pos h (eq1084 r) rfl
  let h50 := pos h (eq1087 r) rfl
  let h51 := pos h (eq620 r) rfl
  let h52 := pos h (eq621 r) rfl
  let h53 := pos h (eq488 r) rfl
  let h54 := pos h (eq489 r) rfl
  let h55 := pos h (eq212 r) rfl
  let h56 := pos h (eq214 r) rfl
  fourTest r.q 3 2 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_8_up r 2 h9 h10 h11 h12 h13)
    (cut3_8_z_up r 8 0 h14 h15 h16 h17 h18)
    (cut2_3_z_8p r 3 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_8_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_8p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut0_8_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut8_3_z_up r 0 8 h51 h52)
    (cut8_2_z_up r 0 3 h53 h54)
    (cut8_0_z_up r 0 2 h55 h56)

theorem seed15026 (r : Model) : Yes (asgn r) (seeds 15026) :=
  moveClause r 15026 (sparseMask 0x8e00920096009a009e00a200c800cc00d000d400d500dc01c002f602fc03020308030e03140348034a034c034e035203e20404040a0410041604220450045204540456045a04ea090009040908090c091209260928092a092c092e093409360938093a093c09d10ad10c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq101 r) rfl
  let h10 := pos h (eq103 r) rfl
  let h11 := pos h (eq105 r) rfl
  let h12 := pos h (eq107 r) rfl
  let h13 := pos h (eq111 r) rfl
  let h14 := pos h (eq1179 r) rfl
  let h15 := pos h (eq1180 r) rfl
  let h16 := pos h (eq1181 r) rfl
  let h17 := pos h (eq1182 r) rfl
  let h18 := pos h (eq1183 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq556 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq72 r) rfl
  let h25 := pos h (eq74 r) rfl
  let h26 := pos h (eq76 r) rfl
  let h27 := pos h (eq78 r) rfl
  let h28 := pos h (eq80 r) rfl
  let h29 := pos h (eq82 r) rfl
  let h30 := pos h (eq1172 r) rfl
  let h31 := pos h (eq1173 r) rfl
  let h32 := pos h (eq1174 r) rfl
  let h33 := pos h (eq1175 r) rfl
  let h34 := pos h (eq1176 r) rfl
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq518 r) rfl
  let h37 := pos h (eq521 r) rfl
  let h38 := pos h (eq524 r) rfl
  let h39 := pos h (eq530 r) rfl
  let h40 := pos h (eq380 r) rfl
  let h41 := pos h (eq383 r) rfl
  let h42 := pos h (eq386 r) rfl
  let h43 := pos h (eq389 r) rfl
  let h44 := pos h (eq392 r) rfl
  let h45 := pos h (eq395 r) rfl
  let h46 := pos h (eq1153 r) rfl
  let h47 := pos h (eq1155 r) rfl
  let h48 := pos h (eq1157 r) rfl
  let h49 := pos h (eq1159 r) rfl
  let h50 := pos h (eq1162 r) rfl
  let h51 := pos h (eq630 r) rfl
  let h52 := pos h (eq498 r) rfl
  let h53 := pos h (eq225 r) rfl
  fourTest r.q 3 2 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_9_up r 2 h9 h10 h11 h12 h13)
    (cut3_9_z_up r 9 0 h14 h15 h16 h17 h18)
    (cut2_3_z_9p r 3 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_9_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_9p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut0_9_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut9_3_z_up r 0 9 h51)
    (cut9_2_z_up r 0 3 h52)
    (cut9_0_z_up r 0 2 h53)

theorem seed15027 (r : Model) : Yes (asgn r) (seeds 15027) :=
  moveClause r 15027 (sparseMask 0x8e00920096009a009e00a200c800cc00d000d400d800d902f602fc03020308030e03140348034a034c034e03500404040a04100416041c0450045204540456045809740978097c09800984099409960998099a099c09a009a209a409a609a809d10ad10ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq425 r) rfl
  let h9 := pos h (eq101 r) rfl
  let h10 := pos h (eq103 r) rfl
  let h11 := pos h (eq105 r) rfl
  let h12 := pos h (eq107 r) rfl
  let h13 := pos h (eq109 r) rfl
  let h14 := pos h (eq1233 r) rfl
  let h15 := pos h (eq1234 r) rfl
  let h16 := pos h (eq1235 r) rfl
  let h17 := pos h (eq1236 r) rfl
  let h18 := pos h (eq1237 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq556 r) rfl
  let h23 := pos h (eq557 r) rfl
  let h24 := pos h (eq72 r) rfl
  let h25 := pos h (eq74 r) rfl
  let h26 := pos h (eq76 r) rfl
  let h27 := pos h (eq78 r) rfl
  let h28 := pos h (eq80 r) rfl
  let h29 := pos h (eq82 r) rfl
  let h30 := pos h (eq1227 r) rfl
  let h31 := pos h (eq1228 r) rfl
  let h32 := pos h (eq1229 r) rfl
  let h33 := pos h (eq1230 r) rfl
  let h34 := pos h (eq1231 r) rfl
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq518 r) rfl
  let h37 := pos h (eq521 r) rfl
  let h38 := pos h (eq524 r) rfl
  let h39 := pos h (eq527 r) rfl
  let h40 := pos h (eq380 r) rfl
  let h41 := pos h (eq383 r) rfl
  let h42 := pos h (eq386 r) rfl
  let h43 := pos h (eq389 r) rfl
  let h44 := pos h (eq392 r) rfl
  let h45 := pos h (eq395 r) rfl
  let h46 := pos h (eq1211 r) rfl
  let h47 := pos h (eq1213 r) rfl
  let h48 := pos h (eq1215 r) rfl
  let h49 := pos h (eq1217 r) rfl
  let h50 := pos h (eq1219 r) rfl
  fourTest r.q 3 2 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_10_up r 2 h9 h10 h11 h12 h13)
    (cut3_10_z_up r 10 0 h14 h15 h16 h17 h18)
    (cut2_3_z_10p r 3 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_10_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_10p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut0_10_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut10_3_z_up r 0 10)
    (cut10_2_z_up r 0 3)
    (cut10_0_z_up r 0 2)

theorem seed15028 (r : Model) : Yes (asgn r) (seeds 15028) :=
  moveClause r 15028 (sparseMask 0xc50218021a021c021e02200222023c023e0240024202440278027a027c027e028003260328032a032c032e0330034a034c034e0350035203860388038a038c038e04360438043a043c043e0452045404560458045a048e0490049204940496063406360638063a063c064c064e065006520654066406660668066a066c0a1d0a5f0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq422 r) rfl
  let h5 := pos h (eq423 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq287 r) rfl
  let h10 := pos h (eq288 r) rfl
  let h11 := pos h (eq289 r) rfl
  let h12 := pos h (eq290 r) rfl
  let h13 := pos h (eq291 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq822 r) rfl
  let h18 := pos h (eq823 r) rfl
  let h19 := pos h (eq554 r) rfl
  let h20 := pos h (eq555 r) rfl
  let h21 := pos h (eq556 r) rfl
  let h22 := pos h (eq557 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq269 r) rfl
  let h25 := pos h (eq270 r) rfl
  let h26 := pos h (eq271 r) rfl
  let h27 := pos h (eq272 r) rfl
  let h28 := pos h (eq273 r) rfl
  let h29 := pos h (eq274 r) rfl
  let h30 := pos h (eq807 r) rfl
  let h31 := pos h (eq808 r) rfl
  let h32 := pos h (eq809 r) rfl
  let h33 := pos h (eq810 r) rfl
  let h34 := pos h (eq811 r) rfl
  let h35 := pos h (eq540 r) rfl
  let h36 := pos h (eq541 r) rfl
  let h37 := pos h (eq542 r) rfl
  let h38 := pos h (eq543 r) rfl
  let h39 := pos h (eq544 r) rfl
  let h40 := pos h (eq404 r) rfl
  let h41 := pos h (eq405 r) rfl
  let h42 := pos h (eq406 r) rfl
  let h43 := pos h (eq407 r) rfl
  let h44 := pos h (eq408 r) rfl
  let h45 := pos h (eq409 r) rfl
  let h46 := pos h (eq795 r) rfl
  let h47 := pos h (eq796 r) rfl
  let h48 := pos h (eq797 r) rfl
  let h49 := pos h (eq798 r) rfl
  let h50 := pos h (eq799 r) rfl
  let h51 := pos h (eq584 r) rfl
  let h52 := pos h (eq585 r) rfl
  let h53 := pos h (eq586 r) rfl
  let h54 := pos h (eq587 r) rfl
  let h55 := pos h (eq588 r) rfl
  let h56 := pos h (eq452 r) rfl
  let h57 := pos h (eq453 r) rfl
  let h58 := pos h (eq454 r) rfl
  let h59 := pos h (eq455 r) rfl
  let h60 := pos h (eq456 r) rfl
  let h61 := pos h (eq317 r) rfl
  let h62 := pos h (eq318 r) rfl
  let h63 := pos h (eq319 r) rfl
  let h64 := pos h (eq320 r) rfl
  let h65 := pos h (eq321 r) rfl
  fourTest r.q 3 2 1 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_5_up r 2 h9 h10 h11 h12 h13)
    (cut3_5_z_up r 5 1 h14 h15 h16 h17 h18)
    (cut2_3_z_5p r 3 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_5_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_5p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut1_5_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut5_3_z_up r 1 5 h51 h52 h53 h54 h55)
    (cut5_2_z_up r 1 3 h56 h57 h58 h59 h60)
    (cut5_1_z_up r 1 2 h61 h62 h63 h64 h65)

theorem seed15029 (r : Model) : Yes (asgn r) (seeds 15029) :=
  moveClause r 15029 (sparseMask 0xc90218021a021c021e02200222023a023e024002420244029202940296029803260328032a032c032e03300348034c034e0350035203a003a203a403a604340438043a043c043e0450045404560458045a04a804aa04ac04ae0710071207140716071807260728072a072c072e073c073e0740074207440a2b0a5f0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq423 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq286 r) rfl
  let h10 := pos h (eq288 r) rfl
  let h11 := pos h (eq289 r) rfl
  let h12 := pos h (eq290 r) rfl
  let h13 := pos h (eq291 r) rfl
  let h14 := pos h (eq927 r) rfl
  let h15 := pos h (eq928 r) rfl
  let h16 := pos h (eq929 r) rfl
  let h17 := pos h (eq930 r) rfl
  let h18 := pos h (eq931 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq555 r) rfl
  let h21 := pos h (eq556 r) rfl
  let h22 := pos h (eq557 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq269 r) rfl
  let h25 := pos h (eq270 r) rfl
  let h26 := pos h (eq271 r) rfl
  let h27 := pos h (eq272 r) rfl
  let h28 := pos h (eq273 r) rfl
  let h29 := pos h (eq274 r) rfl
  let h30 := pos h (eq916 r) rfl
  let h31 := pos h (eq917 r) rfl
  let h32 := pos h (eq918 r) rfl
  let h33 := pos h (eq919 r) rfl
  let h34 := pos h (eq920 r) rfl
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq541 r) rfl
  let h37 := pos h (eq542 r) rfl
  let h38 := pos h (eq543 r) rfl
  let h39 := pos h (eq544 r) rfl
  let h40 := pos h (eq404 r) rfl
  let h41 := pos h (eq405 r) rfl
  let h42 := pos h (eq406 r) rfl
  let h43 := pos h (eq407 r) rfl
  let h44 := pos h (eq408 r) rfl
  let h45 := pos h (eq409 r) rfl
  let h46 := pos h (eq905 r) rfl
  let h47 := pos h (eq906 r) rfl
  let h48 := pos h (eq907 r) rfl
  let h49 := pos h (eq908 r) rfl
  let h50 := pos h (eq909 r) rfl
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  let h55 := pos h (eq465 r) rfl
  let h56 := pos h (eq466 r) rfl
  let h57 := pos h (eq467 r) rfl
  let h58 := pos h (eq468 r) rfl
  let h59 := pos h (eq330 r) rfl
  let h60 := pos h (eq331 r) rfl
  let h61 := pos h (eq332 r) rfl
  let h62 := pos h (eq333 r) rfl
  fourTest r.q 3 2 1 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_6_up r 2 h9 h10 h11 h12 h13)
    (cut3_6_z_up r 6 1 h14 h15 h16 h17 h18)
    (cut2_3_z_6p r 3 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_6_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_6p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut1_6_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut6_3_z_up r 1 6 h51 h52 h53 h54)
    (cut6_2_z_up r 1 3 h55 h56 h57 h58)
    (cut6_1_z_up r 1 2 h59 h60 h61 h62)

theorem seed15030 (r : Model) : Yes (asgn r) (seeds 15030) :=
  moveClause r 15030 (sparseMask 0xcd0218021a021c021e02200222023a023c02400242024402aa02ac02ae03260328032a032c032e03300348034a034e0350035203b803ba03bc04340436043a043c043e0450045204560458045a04c004c204c407d607d807da07dc07de07ea07ec07ee07f007f207fe08000802080408060a370a5f0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq286 r) rfl
  let h10 := pos h (eq287 r) rfl
  let h11 := pos h (eq289 r) rfl
  let h12 := pos h (eq290 r) rfl
  let h13 := pos h (eq291 r) rfl
  let h14 := pos h (eq1024 r) rfl
  let h15 := pos h (eq1025 r) rfl
  let h16 := pos h (eq1026 r) rfl
  let h17 := pos h (eq1027 r) rfl
  let h18 := pos h (eq1028 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq556 r) rfl
  let h22 := pos h (eq557 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq269 r) rfl
  let h25 := pos h (eq270 r) rfl
  let h26 := pos h (eq271 r) rfl
  let h27 := pos h (eq272 r) rfl
  let h28 := pos h (eq273 r) rfl
  let h29 := pos h (eq274 r) rfl
  let h30 := pos h (eq1014 r) rfl
  let h31 := pos h (eq1015 r) rfl
  let h32 := pos h (eq1016 r) rfl
  let h33 := pos h (eq1017 r) rfl
  let h34 := pos h (eq1018 r) rfl
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq540 r) rfl
  let h37 := pos h (eq542 r) rfl
  let h38 := pos h (eq543 r) rfl
  let h39 := pos h (eq544 r) rfl
  let h40 := pos h (eq404 r) rfl
  let h41 := pos h (eq405 r) rfl
  let h42 := pos h (eq406 r) rfl
  let h43 := pos h (eq407 r) rfl
  let h44 := pos h (eq408 r) rfl
  let h45 := pos h (eq409 r) rfl
  let h46 := pos h (eq1004 r) rfl
  let h47 := pos h (eq1005 r) rfl
  let h48 := pos h (eq1006 r) rfl
  let h49 := pos h (eq1007 r) rfl
  let h50 := pos h (eq1008 r) rfl
  let h51 := pos h (eq609 r) rfl
  let h52 := pos h (eq610 r) rfl
  let h53 := pos h (eq611 r) rfl
  let h54 := pos h (eq477 r) rfl
  let h55 := pos h (eq478 r) rfl
  let h56 := pos h (eq479 r) rfl
  let h57 := pos h (eq342 r) rfl
  let h58 := pos h (eq343 r) rfl
  let h59 := pos h (eq344 r) rfl
  fourTest r.q 3 2 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_7_up r 2 h9 h10 h11 h12 h13)
    (cut3_7_z_up r 7 1 h14 h15 h16 h17 h18)
    (cut2_3_z_7p r 3 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_7_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_7p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut1_7_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut7_3_z_up r 1 7 h51 h52 h53)
    (cut7_2_z_up r 1 3 h54 h55 h56)
    (cut7_1_z_up r 1 2 h57 h58 h59)

theorem seed15031 (r : Model) : Yes (asgn r) (seeds 15031) :=
  moveClause r 15031 (sparseMask 0xd10218021a021c021e02200222023a023c023e0242024402c002c203260328032a032c032e03300348034a034c0350035203ce03d0043404360438043c043e0450045204540458045a04d604d808860888088a088c088e0898089a089c089e08a008aa08ac08ae08b008b20a410a5f0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq286 r) rfl
  let h10 := pos h (eq287 r) rfl
  let h11 := pos h (eq288 r) rfl
  let h12 := pos h (eq290 r) rfl
  let h13 := pos h (eq291 r) rfl
  let h14 := pos h (eq1110 r) rfl
  let h15 := pos h (eq1111 r) rfl
  let h16 := pos h (eq1112 r) rfl
  let h17 := pos h (eq1113 r) rfl
  let h18 := pos h (eq1114 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq557 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq269 r) rfl
  let h25 := pos h (eq270 r) rfl
  let h26 := pos h (eq271 r) rfl
  let h27 := pos h (eq272 r) rfl
  let h28 := pos h (eq273 r) rfl
  let h29 := pos h (eq274 r) rfl
  let h30 := pos h (eq1101 r) rfl
  let h31 := pos h (eq1102 r) rfl
  let h32 := pos h (eq1103 r) rfl
  let h33 := pos h (eq1104 r) rfl
  let h34 := pos h (eq1105 r) rfl
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq540 r) rfl
  let h37 := pos h (eq541 r) rfl
  let h38 := pos h (eq543 r) rfl
  let h39 := pos h (eq544 r) rfl
  let h40 := pos h (eq404 r) rfl
  let h41 := pos h (eq405 r) rfl
  let h42 := pos h (eq406 r) rfl
  let h43 := pos h (eq407 r) rfl
  let h44 := pos h (eq408 r) rfl
  let h45 := pos h (eq409 r) rfl
  let h46 := pos h (eq1092 r) rfl
  let h47 := pos h (eq1093 r) rfl
  let h48 := pos h (eq1094 r) rfl
  let h49 := pos h (eq1095 r) rfl
  let h50 := pos h (eq1096 r) rfl
  let h51 := pos h (eq620 r) rfl
  let h52 := pos h (eq621 r) rfl
  let h53 := pos h (eq488 r) rfl
  let h54 := pos h (eq489 r) rfl
  let h55 := pos h (eq353 r) rfl
  let h56 := pos h (eq354 r) rfl
  fourTest r.q 3 2 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_8_up r 2 h9 h10 h11 h12 h13)
    (cut3_8_z_up r 8 1 h14 h15 h16 h17 h18)
    (cut2_3_z_8p r 3 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_8_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_8p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut1_8_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut8_3_z_up r 1 8 h51 h52)
    (cut8_2_z_up r 1 3 h53 h54)
    (cut8_1_z_up r 1 2 h55 h56)

theorem seed15032 (r : Model) : Yes (asgn r) (seeds 15032) :=
  moveClause r 15032 (sparseMask 0xd50218021a021c021e02200222023a023c023e0240024402d403260328032a032c032e03300348034a034c034e035203e2043404360438043a043e0450045204540456045a04ea0918091a091c091e092009260928092a092c092e093409360938093a093c0a490a5f0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq286 r) rfl
  let h10 := pos h (eq287 r) rfl
  let h11 := pos h (eq288 r) rfl
  let h12 := pos h (eq289 r) rfl
  let h13 := pos h (eq291 r) rfl
  let h14 := pos h (eq1179 r) rfl
  let h15 := pos h (eq1180 r) rfl
  let h16 := pos h (eq1181 r) rfl
  let h17 := pos h (eq1182 r) rfl
  let h18 := pos h (eq1183 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq556 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq269 r) rfl
  let h25 := pos h (eq270 r) rfl
  let h26 := pos h (eq271 r) rfl
  let h27 := pos h (eq272 r) rfl
  let h28 := pos h (eq273 r) rfl
  let h29 := pos h (eq274 r) rfl
  let h30 := pos h (eq1172 r) rfl
  let h31 := pos h (eq1173 r) rfl
  let h32 := pos h (eq1174 r) rfl
  let h33 := pos h (eq1175 r) rfl
  let h34 := pos h (eq1176 r) rfl
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq540 r) rfl
  let h37 := pos h (eq541 r) rfl
  let h38 := pos h (eq542 r) rfl
  let h39 := pos h (eq544 r) rfl
  let h40 := pos h (eq404 r) rfl
  let h41 := pos h (eq405 r) rfl
  let h42 := pos h (eq406 r) rfl
  let h43 := pos h (eq407 r) rfl
  let h44 := pos h (eq408 r) rfl
  let h45 := pos h (eq409 r) rfl
  let h46 := pos h (eq1165 r) rfl
  let h47 := pos h (eq1166 r) rfl
  let h48 := pos h (eq1167 r) rfl
  let h49 := pos h (eq1168 r) rfl
  let h50 := pos h (eq1169 r) rfl
  let h51 := pos h (eq630 r) rfl
  let h52 := pos h (eq498 r) rfl
  let h53 := pos h (eq363 r) rfl
  fourTest r.q 3 2 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_9_up r 2 h9 h10 h11 h12 h13)
    (cut3_9_z_up r 9 1 h14 h15 h16 h17 h18)
    (cut2_3_z_9p r 3 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_9_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_9p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut1_9_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut9_3_z_up r 1 9 h51)
    (cut9_2_z_up r 1 3 h52)
    (cut9_1_z_up r 1 2 h53)

theorem seed15033 (r : Model) : Yes (asgn r) (seeds 15033) :=
  moveClause r 15033 (sparseMask 0xd90218021a021c021e02200222023a023c023e0240024203260328032a032c032e03300348034a034c034e0350043404360438043a043c045004520454045604580988098a098c098e0990099409960998099a099c09a009a209a409a609a80a4d0a5f0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq425 r) rfl
  let h9 := pos h (eq286 r) rfl
  let h10 := pos h (eq287 r) rfl
  let h11 := pos h (eq288 r) rfl
  let h12 := pos h (eq289 r) rfl
  let h13 := pos h (eq290 r) rfl
  let h14 := pos h (eq1233 r) rfl
  let h15 := pos h (eq1234 r) rfl
  let h16 := pos h (eq1235 r) rfl
  let h17 := pos h (eq1236 r) rfl
  let h18 := pos h (eq1237 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq556 r) rfl
  let h23 := pos h (eq557 r) rfl
  let h24 := pos h (eq269 r) rfl
  let h25 := pos h (eq270 r) rfl
  let h26 := pos h (eq271 r) rfl
  let h27 := pos h (eq272 r) rfl
  let h28 := pos h (eq273 r) rfl
  let h29 := pos h (eq274 r) rfl
  let h30 := pos h (eq1227 r) rfl
  let h31 := pos h (eq1228 r) rfl
  let h32 := pos h (eq1229 r) rfl
  let h33 := pos h (eq1230 r) rfl
  let h34 := pos h (eq1231 r) rfl
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq540 r) rfl
  let h37 := pos h (eq541 r) rfl
  let h38 := pos h (eq542 r) rfl
  let h39 := pos h (eq543 r) rfl
  let h40 := pos h (eq404 r) rfl
  let h41 := pos h (eq405 r) rfl
  let h42 := pos h (eq406 r) rfl
  let h43 := pos h (eq407 r) rfl
  let h44 := pos h (eq408 r) rfl
  let h45 := pos h (eq409 r) rfl
  let h46 := pos h (eq1221 r) rfl
  let h47 := pos h (eq1222 r) rfl
  let h48 := pos h (eq1223 r) rfl
  let h49 := pos h (eq1224 r) rfl
  let h50 := pos h (eq1225 r) rfl
  fourTest r.q 3 2 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_10_up r 2 h9 h10 h11 h12 h13)
    (cut3_10_z_up r 10 1 h14 h15 h16 h17 h18)
    (cut2_3_z_10p r 3 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_10_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_10p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut1_10_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut10_3_z_up r 1 10)
    (cut10_2_z_up r 1 3)
    (cut10_1_z_up r 1 2)

theorem seed15034 (r : Model) : Yes (asgn r) (seeds 15034) :=
  moveClause r 15034 (sparseMask 0xc90348034c034e03500352036a036c036e03700372037403a003a203a403a60450045404560458045a047204760478047a047c04a804aa04ac04ae0558055a055c055e0560056205740578057a057c057e05aa05ac05ae05b007260728072a072c072e073c073e0740074207440752075407560758075a0a7d0ad10b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq423 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq701 r) rfl
  let h11 := pos h (eq702 r) rfl
  let h12 := pos h (eq703 r) rfl
  let h13 := pos h (eq704 r) rfl
  let h14 := pos h (eq927 r) rfl
  let h15 := pos h (eq928 r) rfl
  let h16 := pos h (eq929 r) rfl
  let h17 := pos h (eq930 r) rfl
  let h18 := pos h (eq931 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq555 r) rfl
  let h21 := pos h (eq556 r) rfl
  let h22 := pos h (eq557 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq685 r) rfl
  let h25 := pos h (eq686 r) rfl
  let h26 := pos h (eq687 r) rfl
  let h27 := pos h (eq688 r) rfl
  let h28 := pos h (eq689 r) rfl
  let h29 := pos h (eq690 r) rfl
  let h30 := pos h (eq916 r) rfl
  let h31 := pos h (eq917 r) rfl
  let h32 := pos h (eq918 r) rfl
  let h33 := pos h (eq919 r) rfl
  let h34 := pos h (eq920 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq572 r) rfl
  let h37 := pos h (eq573 r) rfl
  let h38 := pos h (eq574 r) rfl
  let h39 := pos h (eq575 r) rfl
  let h40 := pos h (eq438 r) rfl
  let h41 := pos h (eq439 r) rfl
  let h42 := pos h (eq440 r) rfl
  let h43 := pos h (eq441 r) rfl
  let h44 := pos h (eq442 r) rfl
  let h45 := pos h (eq443 r) rfl
  let h46 := pos h (eq938 r) rfl
  let h47 := pos h (eq939 r) rfl
  let h48 := pos h (eq940 r) rfl
  let h49 := pos h (eq941 r) rfl
  let h50 := pos h (eq942 r) rfl
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  let h55 := pos h (eq465 r) rfl
  let h56 := pos h (eq466 r) rfl
  let h57 := pos h (eq467 r) rfl
  let h58 := pos h (eq468 r) rfl
  let h59 := pos h (eq726 r) rfl
  let h60 := pos h (eq727 r) rfl
  let h61 := pos h (eq728 r) rfl
  let h62 := pos h (eq729 r) rfl
  fourTest r.q 3 2 4 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_6_up r 2 h9 h10 h11 h12 h13)
    (cut3_6_z_up r 6 4 h14 h15 h16 h17 h18)
    (cut2_3_z_6p r 3 h19 h20 h21 h22 h23)
    (cut2_4_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_6_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_6p r 2 h35 h36 h37 h38 h39)
    (cut4_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut4_6_z_up r 2 4 h46 h47 h48 h49 h50)
    (cut6_3_z_up r 4 6 h51 h52 h53 h54)
    (cut6_2_z_up r 4 3 h55 h56 h57 h58)
    (cut6_4_z_up r 4 2 h59 h60 h61 h62)

theorem seed15035 (r : Model) : Yes (asgn r) (seeds 15035) :=
  moveClause r 15035 (sparseMask 0xcd0348034a034e03500352036a036c036e03700372037403b803ba03bc0450045204560458045a047204740478047a047c04c004c204c40558055a055c055e0560056205740576057a057c057e05c205c405c607ea07ec07ee07f007f207fe08000802080408060812081408160818081a0a7d0ad10b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq700 r) rfl
  let h11 := pos h (eq702 r) rfl
  let h12 := pos h (eq703 r) rfl
  let h13 := pos h (eq704 r) rfl
  let h14 := pos h (eq1024 r) rfl
  let h15 := pos h (eq1025 r) rfl
  let h16 := pos h (eq1026 r) rfl
  let h17 := pos h (eq1027 r) rfl
  let h18 := pos h (eq1028 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq556 r) rfl
  let h22 := pos h (eq557 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq685 r) rfl
  let h25 := pos h (eq686 r) rfl
  let h26 := pos h (eq687 r) rfl
  let h27 := pos h (eq688 r) rfl
  let h28 := pos h (eq689 r) rfl
  let h29 := pos h (eq690 r) rfl
  let h30 := pos h (eq1014 r) rfl
  let h31 := pos h (eq1015 r) rfl
  let h32 := pos h (eq1016 r) rfl
  let h33 := pos h (eq1017 r) rfl
  let h34 := pos h (eq1018 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq571 r) rfl
  let h37 := pos h (eq573 r) rfl
  let h38 := pos h (eq574 r) rfl
  let h39 := pos h (eq575 r) rfl
  let h40 := pos h (eq438 r) rfl
  let h41 := pos h (eq439 r) rfl
  let h42 := pos h (eq440 r) rfl
  let h43 := pos h (eq441 r) rfl
  let h44 := pos h (eq442 r) rfl
  let h45 := pos h (eq443 r) rfl
  let h46 := pos h (eq1034 r) rfl
  let h47 := pos h (eq1035 r) rfl
  let h48 := pos h (eq1036 r) rfl
  let h49 := pos h (eq1037 r) rfl
  let h50 := pos h (eq1038 r) rfl
  let h51 := pos h (eq609 r) rfl
  let h52 := pos h (eq610 r) rfl
  let h53 := pos h (eq611 r) rfl
  let h54 := pos h (eq477 r) rfl
  let h55 := pos h (eq478 r) rfl
  let h56 := pos h (eq479 r) rfl
  let h57 := pos h (eq738 r) rfl
  let h58 := pos h (eq739 r) rfl
  let h59 := pos h (eq740 r) rfl
  fourTest r.q 3 2 4 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_7_up r 2 h9 h10 h11 h12 h13)
    (cut3_7_z_up r 7 4 h14 h15 h16 h17 h18)
    (cut2_3_z_7p r 3 h19 h20 h21 h22 h23)
    (cut2_4_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_7_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_7p r 2 h35 h36 h37 h38 h39)
    (cut4_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut4_7_z_up r 2 4 h46 h47 h48 h49 h50)
    (cut7_3_z_up r 4 7 h51 h52 h53)
    (cut7_2_z_up r 4 3 h54 h55 h56)
    (cut7_4_z_up r 4 2 h57 h58 h59)

theorem seed15036 (r : Model) : Yes (asgn r) (seeds 15036) :=
  moveClause r 15036 (sparseMask 0xd10348034a034c03500352036a036c036e03700372037403ce03d00450045204540458045a047204740476047a047c04d604d80558055a055c055e05600562057405760578057c057e05d805da0898089a089c089e08a008aa08ac08ae08b008b208bc08be08c008c208c40a7d0ad10b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq700 r) rfl
  let h11 := pos h (eq701 r) rfl
  let h12 := pos h (eq703 r) rfl
  let h13 := pos h (eq704 r) rfl
  let h14 := pos h (eq1110 r) rfl
  let h15 := pos h (eq1111 r) rfl
  let h16 := pos h (eq1112 r) rfl
  let h17 := pos h (eq1113 r) rfl
  let h18 := pos h (eq1114 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq557 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq685 r) rfl
  let h25 := pos h (eq686 r) rfl
  let h26 := pos h (eq687 r) rfl
  let h27 := pos h (eq688 r) rfl
  let h28 := pos h (eq689 r) rfl
  let h29 := pos h (eq690 r) rfl
  let h30 := pos h (eq1101 r) rfl
  let h31 := pos h (eq1102 r) rfl
  let h32 := pos h (eq1103 r) rfl
  let h33 := pos h (eq1104 r) rfl
  let h34 := pos h (eq1105 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq571 r) rfl
  let h37 := pos h (eq572 r) rfl
  let h38 := pos h (eq574 r) rfl
  let h39 := pos h (eq575 r) rfl
  let h40 := pos h (eq438 r) rfl
  let h41 := pos h (eq439 r) rfl
  let h42 := pos h (eq440 r) rfl
  let h43 := pos h (eq441 r) rfl
  let h44 := pos h (eq442 r) rfl
  let h45 := pos h (eq443 r) rfl
  let h46 := pos h (eq1119 r) rfl
  let h47 := pos h (eq1120 r) rfl
  let h48 := pos h (eq1121 r) rfl
  let h49 := pos h (eq1122 r) rfl
  let h50 := pos h (eq1123 r) rfl
  let h51 := pos h (eq620 r) rfl
  let h52 := pos h (eq621 r) rfl
  let h53 := pos h (eq488 r) rfl
  let h54 := pos h (eq489 r) rfl
  let h55 := pos h (eq749 r) rfl
  let h56 := pos h (eq750 r) rfl
  fourTest r.q 3 2 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_8_up r 2 h9 h10 h11 h12 h13)
    (cut3_8_z_up r 8 4 h14 h15 h16 h17 h18)
    (cut2_3_z_8p r 3 h19 h20 h21 h22 h23)
    (cut2_4_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_8_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_8p r 2 h35 h36 h37 h38 h39)
    (cut4_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut4_8_z_up r 2 4 h46 h47 h48 h49 h50)
    (cut8_3_z_up r 4 8 h51 h52)
    (cut8_2_z_up r 4 3 h53 h54)
    (cut8_4_z_up r 4 2 h55 h56)

theorem seed15037 (r : Model) : Yes (asgn r) (seeds 15037) :=
  moveClause r 15037 (sparseMask 0xd50348034a034c034e0352036a036c036e03700372037403e20450045204540456045a0472047404760478047c04ea0558055a055c055e05600562057405760578057a057e05ec09260928092a092c092e093409360938093a093c0942094409460948094a0a7d0ad10b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq700 r) rfl
  let h11 := pos h (eq701 r) rfl
  let h12 := pos h (eq702 r) rfl
  let h13 := pos h (eq704 r) rfl
  let h14 := pos h (eq1179 r) rfl
  let h15 := pos h (eq1180 r) rfl
  let h16 := pos h (eq1181 r) rfl
  let h17 := pos h (eq1182 r) rfl
  let h18 := pos h (eq1183 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq556 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq685 r) rfl
  let h25 := pos h (eq686 r) rfl
  let h26 := pos h (eq687 r) rfl
  let h27 := pos h (eq688 r) rfl
  let h28 := pos h (eq689 r) rfl
  let h29 := pos h (eq690 r) rfl
  let h30 := pos h (eq1172 r) rfl
  let h31 := pos h (eq1173 r) rfl
  let h32 := pos h (eq1174 r) rfl
  let h33 := pos h (eq1175 r) rfl
  let h34 := pos h (eq1176 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq571 r) rfl
  let h37 := pos h (eq572 r) rfl
  let h38 := pos h (eq573 r) rfl
  let h39 := pos h (eq575 r) rfl
  let h40 := pos h (eq438 r) rfl
  let h41 := pos h (eq439 r) rfl
  let h42 := pos h (eq440 r) rfl
  let h43 := pos h (eq441 r) rfl
  let h44 := pos h (eq442 r) rfl
  let h45 := pos h (eq443 r) rfl
  let h46 := pos h (eq1186 r) rfl
  let h47 := pos h (eq1187 r) rfl
  let h48 := pos h (eq1188 r) rfl
  let h49 := pos h (eq1189 r) rfl
  let h50 := pos h (eq1190 r) rfl
  let h51 := pos h (eq630 r) rfl
  let h52 := pos h (eq498 r) rfl
  let h53 := pos h (eq759 r) rfl
  fourTest r.q 3 2 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_9_up r 2 h9 h10 h11 h12 h13)
    (cut3_9_z_up r 9 4 h14 h15 h16 h17 h18)
    (cut2_3_z_9p r 3 h19 h20 h21 h22 h23)
    (cut2_4_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_9_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_9p r 2 h35 h36 h37 h38 h39)
    (cut4_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut4_9_z_up r 2 4 h46 h47 h48 h49 h50)
    (cut9_3_z_up r 4 9 h51)
    (cut9_2_z_up r 4 3 h52)
    (cut9_4_z_up r 4 2 h53)

theorem seed15038 (r : Model) : Yes (asgn r) (seeds 15038) :=
  moveClause r 15038 (sparseMask 0xd90348034a034c034e0350036a036c036e037003720374045004520454045604580472047404760478047a0558055a055c055e05600562057405760578057a057c099409960998099a099c09a009a209a409a609a809ac09ae09b009b209b40a7d0ad10b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq425 r) rfl
  let h9 := pos h (eq699 r) rfl
  let h10 := pos h (eq700 r) rfl
  let h11 := pos h (eq701 r) rfl
  let h12 := pos h (eq702 r) rfl
  let h13 := pos h (eq703 r) rfl
  let h14 := pos h (eq1233 r) rfl
  let h15 := pos h (eq1234 r) rfl
  let h16 := pos h (eq1235 r) rfl
  let h17 := pos h (eq1236 r) rfl
  let h18 := pos h (eq1237 r) rfl
  let h19 := pos h (eq553 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq556 r) rfl
  let h23 := pos h (eq557 r) rfl
  let h24 := pos h (eq685 r) rfl
  let h25 := pos h (eq686 r) rfl
  let h26 := pos h (eq687 r) rfl
  let h27 := pos h (eq688 r) rfl
  let h28 := pos h (eq689 r) rfl
  let h29 := pos h (eq690 r) rfl
  let h30 := pos h (eq1227 r) rfl
  let h31 := pos h (eq1228 r) rfl
  let h32 := pos h (eq1229 r) rfl
  let h33 := pos h (eq1230 r) rfl
  let h34 := pos h (eq1231 r) rfl
  let h35 := pos h (eq570 r) rfl
  let h36 := pos h (eq571 r) rfl
  let h37 := pos h (eq572 r) rfl
  let h38 := pos h (eq573 r) rfl
  let h39 := pos h (eq574 r) rfl
  let h40 := pos h (eq438 r) rfl
  let h41 := pos h (eq439 r) rfl
  let h42 := pos h (eq440 r) rfl
  let h43 := pos h (eq441 r) rfl
  let h44 := pos h (eq442 r) rfl
  let h45 := pos h (eq443 r) rfl
  let h46 := pos h (eq1239 r) rfl
  let h47 := pos h (eq1240 r) rfl
  let h48 := pos h (eq1241 r) rfl
  let h49 := pos h (eq1242 r) rfl
  let h50 := pos h (eq1243 r) rfl
  fourTest r.q 3 2 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_4_10_up r 2 h9 h10 h11 h12 h13)
    (cut3_10_z_up r 10 4 h14 h15 h16 h17 h18)
    (cut2_3_z_10p r 3 h19 h20 h21 h22 h23)
    (cut2_4_z_up r 3 2 h24 h25 h26 h27 h28 h29)
    (cut2_10_z_up r 3 4 h30 h31 h32 h33 h34)
    (cut4_3_z_10p r 2 h35 h36 h37 h38 h39)
    (cut4_2_z_up r 2 3 h40 h41 h42 h43 h44 h45)
    (cut4_10_z_up r 2 4 h46 h47 h48 h49 h50)
    (cut10_3_z_up r 4 10)
    (cut10_2_z_up r 4 3)
    (cut10_4_z_up r 4 2)

theorem seed15039 (r : Model) : Yes (asgn r) (seeds 15039) :=
  moveClause r 15039 (sparseMask 0xc90348034c034e0350035203860388038a038c038e03a003a203a403a60450045404560458045a049004920494049604a804aa04ac04ae064c064e06500652065406660668066a066c069406960698069a06e70728072a072c072e073e0740074207440768076a076c076e0a8b0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq423 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq820 r) rfl
  let h10 := pos h (eq821 r) rfl
  let h11 := pos h (eq822 r) rfl
  let h12 := pos h (eq823 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq555 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq807 r) rfl
  let h23 := pos h (eq808 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq918 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq920 r) rfl
  let h31 := pos h (eq585 r) rfl
  let h32 := pos h (eq586 r) rfl
  let h33 := pos h (eq587 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq456 r) rfl
  let h40 := pos h (eq949 r) rfl
  let h41 := pos h (eq950 r) rfl
  let h42 := pos h (eq951 r) rfl
  let h43 := pos h (eq952 r) rfl
  let h44 := pos h (eq597 r) rfl
  let h45 := pos h (eq598 r) rfl
  let h46 := pos h (eq599 r) rfl
  let h47 := pos h (eq600 r) rfl
  let h48 := pos h (eq465 r) rfl
  let h49 := pos h (eq466 r) rfl
  let h50 := pos h (eq467 r) rfl
  let h51 := pos h (eq468 r) rfl
  let h52 := pos h (eq843 r) rfl
  let h53 := pos h (eq844 r) rfl
  let h54 := pos h (eq845 r) rfl
  let h55 := pos h (eq846 r) rfl
  fourTest r.q 3 2 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_6_up r 2 h9 h10 h11 h12)
    (cut3_6_z_5p r 6 h13 h14 h15 h16)
    (cut2_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut2_5_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_6_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_6p r 2 h31 h32 h33 h34)
    (cut5_2_z_up r 2 3 h35 h36 h37 h38 h39)
    (cut5_6_z_up r 2 5 h40 h41 h42 h43)
    (cut6_3_z_up r 5 6 h44 h45 h46 h47)
    (cut6_2_z_up r 5 3 h48 h49 h50 h51)
    (cut6_5_z_up r 5 2 h52 h53 h54 h55)

end ElevenFiveSAT
