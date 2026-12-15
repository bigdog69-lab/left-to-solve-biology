import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed14560 (r : Model) : Yes (asgn r) (seeds 14560) :=
  moveClause r 14560 (sparseMask 0x8e00920096009a009e009f01020106010a010e0112011602f602fc03020308030e036a036c036e03700372050c05120518051e0524052a0558055a055c055e056009740978097c09800984099409960998099a099c09ac09ae09b009b209b409d10b230b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq80 r) rfl
  let h9 := pos h (eq685 r) rfl
  let h10 := pos h (eq686 r) rfl
  let h11 := pos h (eq687 r) rfl
  let h12 := pos h (eq688 r) rfl
  let h13 := pos h (eq689 r) rfl
  let h14 := pos h (eq1227 r) rfl
  let h15 := pos h (eq1228 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1230 r) rfl
  let h18 := pos h (eq1231 r) rfl
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq389 r) rfl
  let h23 := pos h (eq392 r) rfl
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
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq439 r) rfl
  let h37 := pos h (eq440 r) rfl
  let h38 := pos h (eq441 r) rfl
  let h39 := pos h (eq442 r) rfl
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
  fourTest r.q 2 0 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_10_up r 0 h9 h10 h11 h12 h13)
    (cut2_10_z_up r 10 4 h14 h15 h16 h17 h18)
    (cut0_2_z_10p r 2 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_10_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_10p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut4_10_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut10_2_z_up r 4 10)
    (cut10_0_z_up r 4 2)
    (cut10_4_z_up r 4 0)

theorem seed14561 (r : Model) : Yes (asgn r) (seeds 14561) :=
  moveClause r 14561 (sparseMask 0x8e008f0096009a009e00a201340138013c01400144016001640168016c02f603020308030e03140388038a038c038e03a003a203a403a6060c06120618061e0624064e065006520654069406960698069a06e706f006f606fc07020728072a072c072e0768076a076c076e09d10b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq76 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq808 r) rfl
  let h10 := pos h (eq809 r) rfl
  let h11 := pos h (eq810 r) rfl
  let h12 := pos h (eq811 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq386 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq453 r) rfl
  let h32 := pos h (eq454 r) rfl
  let h33 := pos h (eq455 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq949 r) rfl
  let h41 := pos h (eq950 r) rfl
  let h42 := pos h (eq951 r) rfl
  let h43 := pos h (eq952 r) rfl
  let h44 := pos h (eq465 r) rfl
  let h45 := pos h (eq466 r) rfl
  let h46 := pos h (eq467 r) rfl
  let h47 := pos h (eq468 r) rfl
  let h48 := pos h (eq177 r) rfl
  let h49 := pos h (eq179 r) rfl
  let h50 := pos h (eq181 r) rfl
  let h51 := pos h (eq183 r) rfl
  let h52 := pos h (eq843 r) rfl
  let h53 := pos h (eq844 r) rfl
  let h54 := pos h (eq845 r) rfl
  let h55 := pos h (eq846 r) rfl
  fourTest r.q 2 0 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_6_up r 0 h9 h10 h11 h12)
    (cut2_6_z_5p r 6 h13 h14 h15 h16)
    (cut0_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_6_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_6p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 2 h35 h36 h37 h38 h39)
    (cut5_6_z_up r 0 5 h40 h41 h42 h43)
    (cut6_2_z_up r 5 6 h44 h45 h46 h47)
    (cut6_0_z_up r 5 2 h48 h49 h50 h51)
    (cut6_5_z_up r 5 0 h52 h53 h54 h55)

theorem seed14562 (r : Model) : Yes (asgn r) (seeds 14562) :=
  moveClause r 14562 (sparseMask 0x8e00920093009a009e00a201340138013c014001440186018a018e02f602fc0308030e03140386038a038c038e03b803ba03bc060c06120618061e0624064c06500652065406aa06ac06ae07b107b807be07c407ca07ec07ee07f007f208260828082a082c09d10b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq807 r) rfl
  let h10 := pos h (eq809 r) rfl
  let h11 := pos h (eq810 r) rfl
  let h12 := pos h (eq811 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq989 r) rfl
  let h28 := pos h (eq992 r) rfl
  let h29 := pos h (eq995 r) rfl
  let h30 := pos h (eq998 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq454 r) rfl
  let h33 := pos h (eq455 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq1044 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  let h44 := pos h (eq477 r) rfl
  let h45 := pos h (eq478 r) rfl
  let h46 := pos h (eq479 r) rfl
  let h47 := pos h (eq196 r) rfl
  let h48 := pos h (eq198 r) rfl
  let h49 := pos h (eq200 r) rfl
  let h50 := pos h (eq854 r) rfl
  let h51 := pos h (eq855 r) rfl
  let h52 := pos h (eq856 r) rfl
  fourTest r.q 2 0 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_7_up r 0 h9 h10 h11 h12)
    (cut2_7_z_5p r 7 h13 h14 h15 h16)
    (cut0_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_7_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_7p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 2 h35 h36 h37 h38 h39)
    (cut5_7_z_up r 0 5 h40 h41 h42 h43)
    (cut7_2_z_up r 5 7 h44 h45 h46)
    (cut7_0_z_up r 5 2 h47 h48 h49)
    (cut7_5_z_up r 5 0 h50 h51 h52)

theorem seed14563 (r : Model) : Yes (asgn r) (seeds 14563) :=
  moveClause r 14563 (sparseMask 0x8e009200960097009e00a201340138013c0140014401a601aa02f602fc0302030e031403860388038c038e03ce03d0060c06120618061e0624064c064e0652065406be06c00865086c08700876087c089a089c089e08a008ce08d008d208d409d10b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq807 r) rfl
  let h10 := pos h (eq808 r) rfl
  let h11 := pos h (eq810 r) rfl
  let h12 := pos h (eq811 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq1079 r) rfl
  let h28 := pos h (eq1081 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq453 r) rfl
  let h33 := pos h (eq455 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq488 r) rfl
  let h45 := pos h (eq489 r) rfl
  let h46 := pos h (eq212 r) rfl
  let h47 := pos h (eq214 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 2 0 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_8_up r 0 h9 h10 h11 h12)
    (cut2_8_z_5p r 8 h13 h14 h15 h16)
    (cut0_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_8_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_8p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 2 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 0 5 h40 h41 h42 h43)
    (cut8_2_z_up r 5 8 h44 h45)
    (cut8_0_z_up r 5 2 h46 h47)
    (cut8_5_z_up r 5 0 h48 h49)

theorem seed14564 (r : Model) : Yes (asgn r) (seeds 14564) :=
  moveClause r 14564 (sparseMask 0x8e00920096009a009b00a201340138013c0140014401c002f602fc03020308031403860388038a038e03e2060c06120618061e0624064c064e0650065406d008fd09040908090c09120928092a092c092e095009520954095609d10b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq807 r) rfl
  let h10 := pos h (eq808 r) rfl
  let h11 := pos h (eq809 r) rfl
  let h12 := pos h (eq811 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq389 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq1155 r) rfl
  let h28 := pos h (eq1157 r) rfl
  let h29 := pos h (eq1159 r) rfl
  let h30 := pos h (eq1162 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq453 r) rfl
  let h33 := pos h (eq454 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq1193 r) rfl
  let h41 := pos h (eq1194 r) rfl
  let h42 := pos h (eq1195 r) rfl
  let h43 := pos h (eq1196 r) rfl
  let h44 := pos h (eq498 r) rfl
  let h45 := pos h (eq225 r) rfl
  let h46 := pos h (eq873 r) rfl
  fourTest r.q 2 0 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_9_up r 0 h9 h10 h11 h12)
    (cut2_9_z_5p r 9 h13 h14 h15 h16)
    (cut0_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_9_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_9p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 2 h35 h36 h37 h38 h39)
    (cut5_9_z_up r 0 5 h40 h41 h42 h43)
    (cut9_2_z_up r 5 9 h44)
    (cut9_0_z_up r 5 2 h45)
    (cut9_5_z_up r 5 0 h46)

theorem seed14565 (r : Model) : Yes (asgn r) (seeds 14565) :=
  moveClause r 14565 (sparseMask 0x8e00920096009a009e009f01340138013c0140014402f602fc03020308030e03860388038a038c060c06120618061e0624064c064e0650065209710978097c0980098409960998099a099c09b809ba09bc09be09d10b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq80 r) rfl
  let h9 := pos h (eq807 r) rfl
  let h10 := pos h (eq808 r) rfl
  let h11 := pos h (eq809 r) rfl
  let h12 := pos h (eq810 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq389 r) rfl
  let h21 := pos h (eq392 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq1213 r) rfl
  let h28 := pos h (eq1215 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq453 r) rfl
  let h33 := pos h (eq454 r) rfl
  let h34 := pos h (eq455 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 2 0 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_10_up r 0 h9 h10 h11 h12)
    (cut2_10_z_5p r 10 h13 h14 h15 h16)
    (cut0_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_10_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_10p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 2 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 0 5 h40 h41 h42 h43)
    (cut10_2_z_up r 5 10)
    (cut10_0_z_up r 5 2)
    (cut10_5_z_up r 5 0)

theorem seed14566 (r : Model) : Yes (asgn r) (seeds 14566) :=
  moveClause r 14566 (sparseMask 0x8b00920096009a009e00a20138013c01400144016001640168016c02fc03020308030e03140388038a038c038e03a003a203a403a6060906120618061e0624064e065006520654069406960698069a06ea06f006f606fc07020728072a072c072e0768076a076c076e09d10bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq74 r) rfl
  let h5 := pos h (eq76 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq917 r) rfl
  let h10 := pos h (eq918 r) rfl
  let h11 := pos h (eq919 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq383 r) rfl
  let h18 := pos h (eq386 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq778 r) rfl
  let h28 := pos h (eq781 r) rfl
  let h29 := pos h (eq784 r) rfl
  let h30 := pos h (eq787 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq467 r) rfl
  let h34 := pos h (eq468 r) rfl
  let h35 := pos h (eq177 r) rfl
  let h36 := pos h (eq179 r) rfl
  let h37 := pos h (eq181 r) rfl
  let h38 := pos h (eq183 r) rfl
  let h39 := pos h (eq843 r) rfl
  let h40 := pos h (eq844 r) rfl
  let h41 := pos h (eq845 r) rfl
  let h42 := pos h (eq846 r) rfl
  let h43 := pos h (eq453 r) rfl
  let h44 := pos h (eq454 r) rfl
  let h45 := pos h (eq455 r) rfl
  let h46 := pos h (eq456 r) rfl
  let h47 := pos h (eq157 r) rfl
  let h48 := pos h (eq159 r) rfl
  let h49 := pos h (eq161 r) rfl
  let h50 := pos h (eq163 r) rfl
  let h51 := pos h (eq949 r) rfl
  let h52 := pos h (eq950 r) rfl
  let h53 := pos h (eq951 r) rfl
  let h54 := pos h (eq952 r) rfl
  fourTest r.q 2 0 6 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_0_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_5_up r 0 h9 h10 h11 h12)
    (cut2_5_z_6p r 5 h13 h14 h15 h16)
    (cut0_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_5_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_up r 0 5 h31 h32 h33 h34)
    (cut6_0_z_up r 0 2 h35 h36 h37 h38)
    (cut6_5_z_up r 0 6 h39 h40 h41 h42)
    (cut5_2_6_up r 5 h43 h44 h45 h46)
    (cut5_0_6_up r 2 h47 h48 h49 h50)
    (cut5_6_z_up r 6 0 h51 h52 h53 h54)

theorem seed14567 (r : Model) : Yes (asgn r) (seeds 14567) :=
  moveClause r 14567 (sparseMask 0x8e00920093009a009e00a2016001640168016c0186018a018e02f602fc0308030e031403a203a403a603b803ba03bc06ea06f006f606fc07020726072a072c072e077c077e078007b407b507be07c407ca07ea07ee07f007f20838083a083c09d10bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq918 r) rfl
  let h11 := pos h (eq919 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq987 r) rfl
  let h28 := pos h (eq992 r) rfl
  let h29 := pos h (eq995 r) rfl
  let h30 := pos h (eq998 r) rfl
  let h31 := pos h (eq466 r) rfl
  let h32 := pos h (eq467 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq477 r) rfl
  let h42 := pos h (eq478 r) rfl
  let h43 := pos h (eq479 r) rfl
  let h44 := pos h (eq196 r) rfl
  let h45 := pos h (eq198 r) rfl
  let h46 := pos h (eq200 r) rfl
  let h47 := pos h (eq959 r) rfl
  let h48 := pos h (eq960 r) rfl
  let h49 := pos h (eq961 r) rfl
  fourTest r.q 2 0 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_7_up r 0 h9 h10 h11 h12)
    (cut2_7_z_6p r 7 h13 h14 h15 h16)
    (cut0_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_7_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_7p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 2 h34 h35 h36 h37)
    (cut6_7_z_up r 0 6 h38 h39 h40)
    (cut7_2_z_up r 6 7 h41 h42 h43)
    (cut7_0_z_up r 6 2 h44 h45 h46)
    (cut7_6_z_up r 6 0 h47 h48 h49)

theorem seed14568 (r : Model) : Yes (asgn r) (seeds 14568) :=
  moveClause r 14568 (sparseMask 0x8e009200960097009e00a2016001640168016c01a601aa02f602fc0302030e031403a003a403a603ce03d006ea06f006f606fc070207260728072c072e078e07900868086908700876087c0898089c089e08a008de08e008e209d10bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq917 r) rfl
  let h11 := pos h (eq919 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1081 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq467 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq488 r) rfl
  let h42 := pos h (eq489 r) rfl
  let h43 := pos h (eq212 r) rfl
  let h44 := pos h (eq214 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 2 0 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_8_up r 0 h9 h10 h11 h12)
    (cut2_8_z_6p r 8 h13 h14 h15 h16)
    (cut0_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_8_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_8p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 2 h34 h35 h36 h37)
    (cut6_8_z_up r 0 6 h38 h39 h40)
    (cut8_2_z_up r 6 8 h41 h42)
    (cut8_0_z_up r 6 2 h43 h44)
    (cut8_6_z_up r 6 0 h45 h46)

theorem seed14569 (r : Model) : Yes (asgn r) (seeds 14569) :=
  moveClause r 14569 (sparseMask 0x8e00920096009a009b00a2016001640168016c01c002f602fc03020308031403a003a203a603e206ea06f006f606fc070207260728072a072e079e090009010908090c09120926092a092c092e095c095e096009d10bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq917 r) rfl
  let h11 := pos h (eq918 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq389 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq1153 r) rfl
  let h28 := pos h (eq1157 r) rfl
  let h29 := pos h (eq1159 r) rfl
  let h30 := pos h (eq1162 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq498 r) rfl
  let h42 := pos h (eq225 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 2 0 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_9_up r 0 h9 h10 h11 h12)
    (cut2_9_z_6p r 9 h13 h14 h15 h16)
    (cut0_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_9_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_9p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 2 h34 h35 h36 h37)
    (cut6_9_z_up r 0 6 h38 h39 h40)
    (cut9_2_z_up r 6 9 h41)
    (cut9_0_z_up r 6 2 h42)
    (cut9_6_z_up r 6 0 h43)

theorem seed14570 (r : Model) : Yes (asgn r) (seeds 14570) :=
  moveClause r 14570 (sparseMask 0x8e00920096009a009e009f016001640168016c02f602fc03020308030e03a003a203a406ea06f006f606fc070207260728072a072c09740975097c0980098409940998099a099c09c209c409c609d10bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq80 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq917 r) rfl
  let h11 := pos h (eq918 r) rfl
  let h12 := pos h (eq919 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq389 r) rfl
  let h21 := pos h (eq392 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1215 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq467 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 2 0 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_10_up r 0 h9 h10 h11 h12)
    (cut2_10_z_6p r 10 h13 h14 h15 h16)
    (cut0_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_10_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_10p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 2 h34 h35 h36 h37)
    (cut6_10_z_up r 0 6 h38 h39 h40)
    (cut10_2_z_up r 6 10)
    (cut10_0_z_up r 6 2)
    (cut10_6_z_up r 6 0)

theorem seed14571 (r : Model) : Yes (asgn r) (seeds 14571) :=
  moveClause r 14571 (sparseMask 0x8b00920096009a009e00a20134013c014001440186018a018e02fc03020308030e03140386038a038c038e03b803ba03bc060c060f0618061e0624064c06500652065406aa06ac06ae07b407b807be07c407ca07ec07ee07f007f208260828082a082c09d10c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq74 r) rfl
  let h5 := pos h (eq76 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1015 r) rfl
  let h10 := pos h (eq1016 r) rfl
  let h11 := pos h (eq1017 r) rfl
  let h12 := pos h (eq1018 r) rfl
  let h13 := pos h (eq807 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq383 r) rfl
  let h18 := pos h (eq386 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq775 r) rfl
  let h28 := pos h (eq781 r) rfl
  let h29 := pos h (eq784 r) rfl
  let h30 := pos h (eq787 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq479 r) rfl
  let h34 := pos h (eq196 r) rfl
  let h35 := pos h (eq198 r) rfl
  let h36 := pos h (eq200 r) rfl
  let h37 := pos h (eq854 r) rfl
  let h38 := pos h (eq855 r) rfl
  let h39 := pos h (eq856 r) rfl
  let h40 := pos h (eq452 r) rfl
  let h41 := pos h (eq454 r) rfl
  let h42 := pos h (eq455 r) rfl
  let h43 := pos h (eq456 r) rfl
  let h44 := pos h (eq155 r) rfl
  let h45 := pos h (eq159 r) rfl
  let h46 := pos h (eq161 r) rfl
  let h47 := pos h (eq163 r) rfl
  let h48 := pos h (eq1044 r) rfl
  let h49 := pos h (eq1045 r) rfl
  let h50 := pos h (eq1046 r) rfl
  let h51 := pos h (eq1047 r) rfl
  fourTest r.q 2 0 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_0_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_5_up r 0 h9 h10 h11 h12)
    (cut2_5_z_7p r 5 h13 h14 h15 h16)
    (cut0_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_5_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_up r 0 5 h31 h32 h33)
    (cut7_0_z_up r 0 2 h34 h35 h36)
    (cut7_5_z_up r 0 7 h37 h38 h39)
    (cut5_2_7_up r 5 h40 h41 h42 h43)
    (cut5_0_7_up r 2 h44 h45 h46 h47)
    (cut5_7_z_up r 7 0 h48 h49 h50 h51)

theorem seed14572 (r : Model) : Yes (asgn r) (seeds 14572) :=
  moveClause r 14572 (sparseMask 0x8e008f0096009a009e00a201640168016c0186018a018e02f603020308030e031403a203a403a603b803ba03bc06ea06ed06f606fc07020726072a072c072e077c077e078007b407b807be07c407ca07ea07ee07f007f20838083a083c09d10c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq76 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1014 r) rfl
  let h10 := pos h (eq1016 r) rfl
  let h11 := pos h (eq1017 r) rfl
  let h12 := pos h (eq1018 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq386 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq886 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq479 r) rfl
  let h34 := pos h (eq196 r) rfl
  let h35 := pos h (eq198 r) rfl
  let h36 := pos h (eq200 r) rfl
  let h37 := pos h (eq959 r) rfl
  let h38 := pos h (eq960 r) rfl
  let h39 := pos h (eq961 r) rfl
  let h40 := pos h (eq466 r) rfl
  let h41 := pos h (eq467 r) rfl
  let h42 := pos h (eq468 r) rfl
  let h43 := pos h (eq179 r) rfl
  let h44 := pos h (eq181 r) rfl
  let h45 := pos h (eq183 r) rfl
  let h46 := pos h (eq1053 r) rfl
  let h47 := pos h (eq1054 r) rfl
  let h48 := pos h (eq1055 r) rfl
  fourTest r.q 2 0 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_0_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_6_up r 0 h9 h10 h11 h12)
    (cut2_6_z_7p r 6 h13 h14 h15 h16)
    (cut0_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_6_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_up r 0 6 h31 h32 h33)
    (cut7_0_z_up r 0 2 h34 h35 h36)
    (cut7_6_z_up r 0 7 h37 h38 h39)
    (cut6_2_7_up r 6 h40 h41 h42)
    (cut6_0_7_up r 2 h43 h44 h45)
    (cut6_7_z_up r 7 0 h46 h47 h48)

theorem seed14573 (r : Model) : Yes (asgn r) (seeds 14573) :=
  moveClause r 14573 (sparseMask 0x8e009200960097009e00a20186018a018e01a601aa02f602fc0302030e031403ba03bc03ce03d007b407b807be07c407ca07ea07ec07f007f20848084a0868086c086d0876087c0898089a089e08a008ec08ee09d10c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1014 r) rfl
  let h10 := pos h (eq1015 r) rfl
  let h11 := pos h (eq1017 r) rfl
  let h12 := pos h (eq1018 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1102 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq478 r) rfl
  let h32 := pos h (eq479 r) rfl
  let h33 := pos h (eq196 r) rfl
  let h34 := pos h (eq198 r) rfl
  let h35 := pos h (eq200 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq488 r) rfl
  let h39 := pos h (eq489 r) rfl
  let h40 := pos h (eq212 r) rfl
  let h41 := pos h (eq214 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 2 0 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_8_up r 0 h9 h10 h11 h12)
    (cut2_8_z_7p r 8 h13 h14 h15 h16)
    (cut0_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_8_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_8p r 0 h31 h32)
    (cut7_0_z_up r 0 2 h33 h34 h35)
    (cut7_8_z_up r 0 7 h36 h37)
    (cut8_2_z_up r 7 8 h38 h39)
    (cut8_0_z_up r 7 2 h40 h41)
    (cut8_7_z_up r 7 0 h42 h43)

theorem seed14574 (r : Model) : Yes (asgn r) (seeds 14574) :=
  moveClause r 14574 (sparseMask 0x8e00920096009a009b00a20186018a018e01c002f602fc03020308031403b803bc03e207b407b807be07c407ca07ea07ec07ee07f20856090009040905090c091209260928092c092e0966096809d10c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1014 r) rfl
  let h10 := pos h (eq1015 r) rfl
  let h11 := pos h (eq1016 r) rfl
  let h12 := pos h (eq1018 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1173 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq389 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq1153 r) rfl
  let h28 := pos h (eq1155 r) rfl
  let h29 := pos h (eq1159 r) rfl
  let h30 := pos h (eq1162 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq479 r) rfl
  let h33 := pos h (eq196 r) rfl
  let h34 := pos h (eq198 r) rfl
  let h35 := pos h (eq200 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq498 r) rfl
  let h39 := pos h (eq225 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 2 0 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_9_up r 0 h9 h10 h11 h12)
    (cut2_9_z_7p r 9 h13 h14 h15 h16)
    (cut0_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_9_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_9p r 0 h31 h32)
    (cut7_0_z_up r 0 2 h33 h34 h35)
    (cut7_9_z_up r 0 7 h36 h37)
    (cut9_2_z_up r 7 9 h38)
    (cut9_0_z_up r 7 2 h39)
    (cut9_7_z_up r 7 0 h40)

theorem seed14575 (r : Model) : Yes (asgn r) (seeds 14575) :=
  moveClause r 14575 (sparseMask 0x8e00920096009a009e009f0186018a018e02f602fc03020308030e03b803ba07b407b807be07c407ca07ea07ec07ee07f00974097809790980098409940996099a099c09ca09cc09d10c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq80 r) rfl
  let h9 := pos h (eq1014 r) rfl
  let h10 := pos h (eq1015 r) rfl
  let h11 := pos h (eq1016 r) rfl
  let h12 := pos h (eq1017 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq389 r) rfl
  let h21 := pos h (eq392 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1213 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq196 r) rfl
  let h34 := pos h (eq198 r) rfl
  let h35 := pos h (eq200 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 2 0 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_10_up r 0 h9 h10 h11 h12)
    (cut2_10_z_7p r 10 h13 h14 h15 h16)
    (cut0_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_10_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_10p r 0 h31 h32)
    (cut7_0_z_up r 0 2 h33 h34 h35)
    (cut7_10_z_up r 0 7 h36 h37)
    (cut10_2_z_up r 7 10)
    (cut10_0_z_up r 7 2)
    (cut10_7_z_up r 7 0)

theorem seed14576 (r : Model) : Yes (asgn r) (seeds 14576) :=
  moveClause r 14576 (sparseMask 0x8b00920096009a009e00a2013401380140014401a601aa02fc03020308030e031403860388038c038e03ce03d0060c06120615061e0624064c064e0652065406be06c00868086c08700876087c089a089c089e08a008ce08d008d208d409d10c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq74 r) rfl
  let h5 := pos h (eq76 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1102 r) rfl
  let h10 := pos h (eq1103 r) rfl
  let h11 := pos h (eq1104 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq807 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq383 r) rfl
  let h18 := pos h (eq386 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq775 r) rfl
  let h28 := pos h (eq778 r) rfl
  let h29 := pos h (eq784 r) rfl
  let h30 := pos h (eq787 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq489 r) rfl
  let h33 := pos h (eq212 r) rfl
  let h34 := pos h (eq214 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq452 r) rfl
  let h38 := pos h (eq453 r) rfl
  let h39 := pos h (eq455 r) rfl
  let h40 := pos h (eq456 r) rfl
  let h41 := pos h (eq155 r) rfl
  let h42 := pos h (eq157 r) rfl
  let h43 := pos h (eq161 r) rfl
  let h44 := pos h (eq163 r) rfl
  let h45 := pos h (eq1128 r) rfl
  let h46 := pos h (eq1129 r) rfl
  let h47 := pos h (eq1130 r) rfl
  let h48 := pos h (eq1131 r) rfl
  fourTest r.q 2 0 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_0_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_5_up r 0 h9 h10 h11 h12)
    (cut2_5_z_8p r 5 h13 h14 h15 h16)
    (cut0_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_5_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_up r 0 5 h31 h32)
    (cut8_0_z_up r 0 2 h33 h34)
    (cut8_5_z_up r 0 8 h35 h36)
    (cut5_2_8_up r 5 h37 h38 h39 h40)
    (cut5_0_8_up r 2 h41 h42 h43 h44)
    (cut5_8_z_up r 8 0 h45 h46 h47 h48)

theorem seed14577 (r : Model) : Yes (asgn r) (seeds 14577) :=
  moveClause r 14577 (sparseMask 0x8e008f0096009a009e00a201600168016c01a601aa02f603020308030e031403a003a403a603ce03d006ea06f006f306fc070207260728072c072e078e07900868086c08700876087c0898089c089e08a008de08e008e209d10c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq76 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1103 r) rfl
  let h11 := pos h (eq1104 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq386 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq886 r) rfl
  let h28 := pos h (eq889 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq489 r) rfl
  let h33 := pos h (eq212 r) rfl
  let h34 := pos h (eq214 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq465 r) rfl
  let h38 := pos h (eq467 r) rfl
  let h39 := pos h (eq468 r) rfl
  let h40 := pos h (eq177 r) rfl
  let h41 := pos h (eq181 r) rfl
  let h42 := pos h (eq183 r) rfl
  let h43 := pos h (eq1136 r) rfl
  let h44 := pos h (eq1137 r) rfl
  let h45 := pos h (eq1138 r) rfl
  fourTest r.q 2 0 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_0_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_6_up r 0 h9 h10 h11 h12)
    (cut2_6_z_8p r 6 h13 h14 h15 h16)
    (cut0_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_6_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_up r 0 6 h31 h32)
    (cut8_0_z_up r 0 2 h33 h34)
    (cut8_6_z_up r 0 8 h35 h36)
    (cut6_2_8_up r 6 h37 h38 h39)
    (cut6_0_8_up r 2 h40 h41 h42)
    (cut6_8_z_up r 8 0 h43 h44 h45)

theorem seed14578 (r : Model) : Yes (asgn r) (seeds 14578) :=
  moveClause r 14578 (sparseMask 0x8e00920093009a009e00a2018a018e01a601aa02f602fc0308030e031403ba03bc03ce03d007b407b807bb07c407ca07ea07ec07f007f20848084a0868086c08700876087c0898089a089e08a008ec08ee09d10c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1102 r) rfl
  let h11 := pos h (eq1104 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1015 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq987 r) rfl
  let h28 := pos h (eq989 r) rfl
  let h29 := pos h (eq995 r) rfl
  let h30 := pos h (eq998 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq489 r) rfl
  let h33 := pos h (eq212 r) rfl
  let h34 := pos h (eq214 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq478 r) rfl
  let h38 := pos h (eq479 r) rfl
  let h39 := pos h (eq198 r) rfl
  let h40 := pos h (eq200 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 2 0 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_0_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_7_up r 0 h9 h10 h11 h12)
    (cut2_7_z_8p r 7 h13 h14 h15 h16)
    (cut0_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_7_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_up r 0 7 h31 h32)
    (cut8_0_z_up r 0 2 h33 h34)
    (cut8_7_z_up r 0 8 h35 h36)
    (cut7_2_8_up r 7 h37 h38)
    (cut7_0_8_up r 2 h39 h40)
    (cut7_8_z_up r 8 0 h41 h42)

theorem seed14579 (r : Model) : Yes (asgn r) (seeds 14579) :=
  moveClause r 14579 (sparseMask 0x8e00920096009a009b00a201a601aa01c002f602fc03020308031403d003e20868086c08700876087c0898089a089c08a008f60900090409080909091209260928092a092e096e09d10c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1102 r) rfl
  let h11 := pos h (eq1103 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1173 r) rfl
  let h15 := pos h (eq1174 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq389 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq1153 r) rfl
  let h28 := pos h (eq1155 r) rfl
  let h29 := pos h (eq1157 r) rfl
  let h30 := pos h (eq1162 r) rfl
  let h31 := pos h (eq489 r) rfl
  let h32 := pos h (eq212 r) rfl
  let h33 := pos h (eq214 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq498 r) rfl
  let h36 := pos h (eq225 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 2 0 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_9_up r 0 h9 h10 h11 h12)
    (cut2_9_z_8p r 9 h13 h14 h15 h16)
    (cut0_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_9_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_9p r 0 h31)
    (cut8_0_z_up r 0 2 h32 h33)
    (cut8_9_z_up r 0 8 h34)
    (cut9_2_z_up r 8 9 h35)
    (cut9_0_z_up r 8 2 h36)
    (cut9_8_z_up r 8 0 h37)

theorem seed14580 (r : Model) : Yes (asgn r) (seeds 14580) :=
  moveClause r 14580 (sparseMask 0x8e00920096009a009e009f01a601aa02f602fc03020308030e03ce0868086c08700876087c0898089a089c089e09740978097c097d0984099409960998099c09d009d10c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq80 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1102 r) rfl
  let h11 := pos h (eq1103 r) rfl
  let h12 := pos h (eq1104 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq389 r) rfl
  let h21 := pos h (eq392 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1213 r) rfl
  let h29 := pos h (eq1215 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq212 r) rfl
  let h33 := pos h (eq214 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 2 0 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_10_up r 0 h9 h10 h11 h12)
    (cut2_10_z_8p r 10 h13 h14 h15 h16)
    (cut0_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_10_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_10p r 0 h31)
    (cut8_0_z_up r 0 2 h32 h33)
    (cut8_10_z_up r 0 8 h34)
    (cut10_2_z_up r 8 10)
    (cut10_0_z_up r 8 2)
    (cut10_8_z_up r 8 0)

theorem seed14581 (r : Model) : Yes (asgn r) (seeds 14581) :=
  moveClause r 14581 (sparseMask 0x8e008f0096009a009e00a201600164016c01c002f603020308030e031403a003a203a603e206ea06f006f606f9070207260728072a072e079e090009040908090c09120926092a092c092e095c095e096009d10c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq76 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1174 r) rfl
  let h11 := pos h (eq1175 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq386 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1155 r) rfl
  let h24 := pos h (eq1157 r) rfl
  let h25 := pos h (eq1159 r) rfl
  let h26 := pos h (eq1162 r) rfl
  let h27 := pos h (eq886 r) rfl
  let h28 := pos h (eq889 r) rfl
  let h29 := pos h (eq892 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq225 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq468 r) rfl
  let h37 := pos h (eq177 r) rfl
  let h38 := pos h (eq179 r) rfl
  let h39 := pos h (eq183 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 2 0 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_0_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_6_up r 0 h9 h10 h11 h12)
    (cut2_6_z_9p r 6 h13 h14 h15 h16)
    (cut0_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut0_9_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_6_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 0 6 h31)
    (cut9_0_z_up r 0 2 h32)
    (cut9_6_z_up r 0 9 h33)
    (cut6_2_9_up r 6 h34 h35 h36)
    (cut6_0_9_up r 2 h37 h38 h39)
    (cut6_9_z_up r 9 0 h40 h41 h42)

theorem seed14582 (r : Model) : Yes (asgn r) (seeds 14582) :=
  moveClause r 14582 (sparseMask 0x8e00920093009a009e00a20186018e01c002f602fc0308030e031403b803bc03e207b407b807be07c107ca07ea07ec07ee07f20856090009040908090c091209260928092c092e0966096809d10c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1173 r) rfl
  let h11 := pos h (eq1175 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1015 r) rfl
  let h15 := pos h (eq1016 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1155 r) rfl
  let h24 := pos h (eq1157 r) rfl
  let h25 := pos h (eq1159 r) rfl
  let h26 := pos h (eq1162 r) rfl
  let h27 := pos h (eq987 r) rfl
  let h28 := pos h (eq989 r) rfl
  let h29 := pos h (eq992 r) rfl
  let h30 := pos h (eq998 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq225 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq477 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq196 r) rfl
  let h37 := pos h (eq200 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 2 0 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_0_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_7_up r 0 h9 h10 h11 h12)
    (cut2_7_z_9p r 7 h13 h14 h15 h16)
    (cut0_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut0_9_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_7_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 0 7 h31)
    (cut9_0_z_up r 0 2 h32)
    (cut9_7_z_up r 0 9 h33)
    (cut7_2_9_up r 7 h34 h35)
    (cut7_0_9_up r 2 h36 h37)
    (cut7_9_z_up r 9 0 h38 h39)

theorem seed14583 (r : Model) : Yes (asgn r) (seeds 14583) :=
  moveClause r 14583 (sparseMask 0x8e009200960097009e00a201aa01c002f602fc0302030e031403d003e20868086c08700873087c0898089a089c08a008f6090009040908090c091209260928092a092e096e09d10c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1173 r) rfl
  let h11 := pos h (eq1174 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1102 r) rfl
  let h15 := pos h (eq1103 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1155 r) rfl
  let h24 := pos h (eq1157 r) rfl
  let h25 := pos h (eq1159 r) rfl
  let h26 := pos h (eq1162 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq225 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq214 r) rfl
  let h36 := pos h (eq1208 r) rfl
  fourTest r.q 2 0 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_0_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_8_up r 0 h9 h10 h11 h12)
    (cut2_8_z_9p r 8 h13 h14 h15 h16)
    (cut0_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut0_9_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_8_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 0 8 h31)
    (cut9_0_z_up r 0 2 h32)
    (cut9_8_z_up r 0 9 h33)
    (cut8_2_9_up r 8 h34)
    (cut8_0_9_up r 2 h35)
    (cut8_9_z_up r 9 0 h36)

theorem seed14584 (r : Model) : Yes (asgn r) (seeds 14584) :=
  moveClause r 14584 (sparseMask 0x8e00920096009a009e009f01c002f602fc03020308030e090009040908090c091209260928092a092c09740978097c09800981099409960998099a09d10c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq80 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1173 r) rfl
  let h11 := pos h (eq1174 r) rfl
  let h12 := pos h (eq1175 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1230 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq389 r) rfl
  let h21 := pos h (eq392 r) rfl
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
  fourTest r.q 2 0 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_10_up r 0 h9 h10 h11 h12)
    (cut2_10_z_9p r 10 h13 h14 h15 h16)
    (cut0_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut0_9_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_10_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_10p r 0)
    (cut9_0_z_up r 0 2 h31)
    (cut9_10_z_up r 0 9)
    (cut10_2_z_up r 9 10)
    (cut10_0_z_up r 9 2)
    (cut10_9_z_up r 9 0)

theorem seed14585 (r : Model) : Yes (asgn r) (seeds 14585) :=
  moveClause r 14585 (sparseMask 0x8e008f0096009a009e00a201600164016802f603020308030e031403a003a203a406ea06f006f606fc06ff07260728072a072c09740978097c0980098409940998099a099c09c209c409c609d10ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq76 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1229 r) rfl
  let h11 := pos h (eq1230 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq919 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq386 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq886 r) rfl
  let h28 := pos h (eq889 r) rfl
  let h29 := pos h (eq892 r) rfl
  let h30 := pos h (eq895 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq467 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 2 0 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_0_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_6_up r 0 h9 h10 h11 h12)
    (cut2_6_z_10p r 6 h13 h14 h15 h16)
    (cut0_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_6_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 0 6)
    (cut10_0_z_up r 0 2)
    (cut10_6_z_up r 0 10)
    (cut6_2_10_up r 6 h31 h32 h33)
    (cut6_0_10_up r 2 h34 h35 h36)
    (cut6_10_z_up r 10 0 h37 h38 h39)

theorem seed14586 (r : Model) : Yes (asgn r) (seeds 14586) :=
  moveClause r 14586 (sparseMask 0x8e00920093009a009e00a20186018a02f602fc0308030e031403b803ba07b407b807be07c407c707ea07ec07ee07f009740978097c0980098409940996099a099c09ca09cc09d10ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1228 r) rfl
  let h11 := pos h (eq1230 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1015 r) rfl
  let h15 := pos h (eq1016 r) rfl
  let h16 := pos h (eq1017 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq987 r) rfl
  let h28 := pos h (eq989 r) rfl
  let h29 := pos h (eq992 r) rfl
  let h30 := pos h (eq995 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq196 r) rfl
  let h34 := pos h (eq198 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 2 0 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_0_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_7_up r 0 h9 h10 h11 h12)
    (cut2_7_z_10p r 7 h13 h14 h15 h16)
    (cut0_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_7_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 0 7)
    (cut10_0_z_up r 0 2)
    (cut10_7_z_up r 0 10)
    (cut7_2_10_up r 7 h31 h32)
    (cut7_0_10_up r 2 h33 h34)
    (cut7_10_z_up r 10 0 h35 h36)

theorem seed14587 (r : Model) : Yes (asgn r) (seeds 14587) :=
  moveClause r 14587 (sparseMask 0x8e009200960097009e00a201a602f602fc0302030e031403ce0868086c0870087608790898089a089c089e09740978097c09800984099409960998099c09d009d10ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1228 r) rfl
  let h11 := pos h (eq1229 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1102 r) rfl
  let h15 := pos h (eq1103 r) rfl
  let h16 := pos h (eq1104 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1084 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq212 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 2 0 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_0_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_8_up r 0 h9 h10 h11 h12)
    (cut2_8_z_10p r 8 h13 h14 h15 h16)
    (cut0_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_8_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 0 8)
    (cut10_0_z_up r 0 2)
    (cut10_8_z_up r 0 10)
    (cut8_2_10_up r 8 h31)
    (cut8_0_10_up r 2 h32)
    (cut8_10_z_up r 10 0 h33)

theorem seed14588 (r : Model) : Yes (asgn r) (seeds 14588) :=
  moveClause r 14588 (sparseMask 0x8e00920096009a009b00a202f602fc030203080314090009040908090c090f09260928092a092c09740978097c09800984099409960998099a09d10ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq82 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1228 r) rfl
  let h11 := pos h (eq1229 r) rfl
  let h12 := pos h (eq1230 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1173 r) rfl
  let h15 := pos h (eq1174 r) rfl
  let h16 := pos h (eq1175 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq383 r) rfl
  let h19 := pos h (eq386 r) rfl
  let h20 := pos h (eq389 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq1153 r) rfl
  let h28 := pos h (eq1155 r) rfl
  let h29 := pos h (eq1157 r) rfl
  let h30 := pos h (eq1159 r) rfl
  fourTest r.q 2 0 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_0_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_9_up r 0 h9 h10 h11 h12)
    (cut2_9_z_10p r 9 h13 h14 h15 h16)
    (cut0_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 2 0 h22 h23 h24 h25 h26)
    (cut0_9_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 0 9)
    (cut10_0_z_up r 0 2)
    (cut10_9_z_up r 0 10)
    (cut9_2_10_up r 9)
    (cut9_0_10_up r 2)
    (cut9_10_z_up r 10 0)

theorem seed14589 (r : Model) : Yes (asgn r) (seeds 14589) :=
  moveClause r 14589 (sparseMask 0x360040004a0054005e0068008b00920096009a009e00a201340138013c0140014401e201e801ee01f401fa0200021a021c021e022002220278027a027c027e028002fc03020308030e03140328032a032c032e033003860388038a038c038e060c06120618061e0624063406360638063a063c064c064e0650065206540a4f0a5f0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq270 r) rfl
  let h5 := pos h (eq271 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq76 r) rfl
  let h11 := pos h (eq78 r) rfl
  let h12 := pos h (eq80 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq810 r) rfl
  let h18 := pos h (eq811 r) rfl
  let h19 := pos h (eq405 r) rfl
  let h20 := pos h (eq406 r) rfl
  let h21 := pos h (eq407 r) rfl
  let h22 := pos h (eq408 r) rfl
  let h23 := pos h (eq409 r) rfl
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
  let h35 := pos h (eq383 r) rfl
  let h36 := pos h (eq386 r) rfl
  let h37 := pos h (eq389 r) rfl
  let h38 := pos h (eq392 r) rfl
  let h39 := pos h (eq395 r) rfl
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
  let h51 := pos h (eq452 r) rfl
  let h52 := pos h (eq453 r) rfl
  let h53 := pos h (eq454 r) rfl
  let h54 := pos h (eq455 r) rfl
  let h55 := pos h (eq456 r) rfl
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
  fourTest r.q 2 1 0 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_5_up r 1 h9 h10 h11 h12 h13)
    (cut2_5_z_up r 5 0 h14 h15 h16 h17 h18)
    (cut1_2_z_5p r 2 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_5_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_5p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut0_5_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut5_2_z_up r 0 5 h51 h52 h53 h54 h55)
    (cut5_1_z_up r 0 2 h56 h57 h58 h59 h60)
    (cut5_0_z_up r 0 1 h61 h62 h63 h64 h65)

theorem seed14590 (r : Model) : Yes (asgn r) (seeds 14590) :=
  moveClause r 14590 (sparseMask 0x360040004a0054005e0068008e008f0096009a009e00a2016001640168016c01e201e801ee01f401fa02000218021c021e02200222029202940296029802f603020308030e03140326032a032c032e033003a003a203a403a606ea06f006f606fc07020710071207140716071807260728072a072c072e0a4f0a5f0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq271 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq76 r) rfl
  let h11 := pos h (eq78 r) rfl
  let h12 := pos h (eq80 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq916 r) rfl
  let h15 := pos h (eq917 r) rfl
  let h16 := pos h (eq918 r) rfl
  let h17 := pos h (eq919 r) rfl
  let h18 := pos h (eq920 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq406 r) rfl
  let h21 := pos h (eq407 r) rfl
  let h22 := pos h (eq408 r) rfl
  let h23 := pos h (eq409 r) rfl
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
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq386 r) rfl
  let h37 := pos h (eq389 r) rfl
  let h38 := pos h (eq392 r) rfl
  let h39 := pos h (eq395 r) rfl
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
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  let h55 := pos h (eq330 r) rfl
  let h56 := pos h (eq331 r) rfl
  let h57 := pos h (eq332 r) rfl
  let h58 := pos h (eq333 r) rfl
  let h59 := pos h (eq177 r) rfl
  let h60 := pos h (eq179 r) rfl
  let h61 := pos h (eq181 r) rfl
  let h62 := pos h (eq183 r) rfl
  fourTest r.q 2 1 0 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_6_up r 1 h9 h10 h11 h12 h13)
    (cut2_6_z_up r 6 0 h14 h15 h16 h17 h18)
    (cut1_2_z_6p r 2 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_6_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_6p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut0_6_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut6_2_z_up r 0 6 h51 h52 h53 h54)
    (cut6_1_z_up r 0 2 h55 h56 h57 h58)
    (cut6_0_z_up r 0 1 h59 h60 h61 h62)

theorem seed14591 (r : Model) : Yes (asgn r) (seeds 14591) :=
  moveClause r 14591 (sparseMask 0x360040004a0054005e0068008e00920093009a009e00a20186018a018e01e201e801ee01f401fa02000218021a021e0220022202aa02ac02ae02f602fc0308030e031403260328032c032e033003b803ba03bc07b407b807be07c407ca07d607d807da07dc07de07ea07ec07ee07f007f20a4f0a5f0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq74 r) rfl
  let h11 := pos h (eq78 r) rfl
  let h12 := pos h (eq80 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq1014 r) rfl
  let h15 := pos h (eq1015 r) rfl
  let h16 := pos h (eq1016 r) rfl
  let h17 := pos h (eq1017 r) rfl
  let h18 := pos h (eq1018 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq407 r) rfl
  let h22 := pos h (eq408 r) rfl
  let h23 := pos h (eq409 r) rfl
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
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq383 r) rfl
  let h37 := pos h (eq389 r) rfl
  let h38 := pos h (eq392 r) rfl
  let h39 := pos h (eq395 r) rfl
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
  let h51 := pos h (eq477 r) rfl
  let h52 := pos h (eq478 r) rfl
  let h53 := pos h (eq479 r) rfl
  let h54 := pos h (eq342 r) rfl
  let h55 := pos h (eq343 r) rfl
  let h56 := pos h (eq344 r) rfl
  let h57 := pos h (eq196 r) rfl
  let h58 := pos h (eq198 r) rfl
  let h59 := pos h (eq200 r) rfl
  fourTest r.q 2 1 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_7_up r 1 h9 h10 h11 h12 h13)
    (cut2_7_z_up r 7 0 h14 h15 h16 h17 h18)
    (cut1_2_z_7p r 2 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_7_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_7p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut0_7_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut7_2_z_up r 0 7 h51 h52 h53)
    (cut7_1_z_up r 0 2 h54 h55 h56)
    (cut7_0_z_up r 0 1 h57 h58 h59)

theorem seed14592 (r : Model) : Yes (asgn r) (seeds 14592) :=
  moveClause r 14592 (sparseMask 0x360040004a0054005e0068008e009200960097009e00a201a601aa01e201e801ee01f401fa02000218021a021c0220022202c002c202f602fc0302030e031403260328032a032e033003ce03d00868086c08700876087c08860888088a088c088e0898089a089c089e08a00a4f0a5f0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq74 r) rfl
  let h11 := pos h (eq76 r) rfl
  let h12 := pos h (eq80 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq1101 r) rfl
  let h15 := pos h (eq1102 r) rfl
  let h16 := pos h (eq1103 r) rfl
  let h17 := pos h (eq1104 r) rfl
  let h18 := pos h (eq1105 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq408 r) rfl
  let h23 := pos h (eq409 r) rfl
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
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq383 r) rfl
  let h37 := pos h (eq386 r) rfl
  let h38 := pos h (eq392 r) rfl
  let h39 := pos h (eq395 r) rfl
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
  let h51 := pos h (eq488 r) rfl
  let h52 := pos h (eq489 r) rfl
  let h53 := pos h (eq353 r) rfl
  let h54 := pos h (eq354 r) rfl
  let h55 := pos h (eq212 r) rfl
  let h56 := pos h (eq214 r) rfl
  fourTest r.q 2 1 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_8_up r 1 h9 h10 h11 h12 h13)
    (cut2_8_z_up r 8 0 h14 h15 h16 h17 h18)
    (cut1_2_z_8p r 2 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_8_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_8p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut0_8_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut8_2_z_up r 0 8 h51 h52)
    (cut8_1_z_up r 0 2 h53 h54)
    (cut8_0_z_up r 0 1 h55 h56)

theorem seed14593 (r : Model) : Yes (asgn r) (seeds 14593) :=
  moveClause r 14593 (sparseMask 0x360040004a0054005e0068008e00920096009a009b00a201c001e201e801ee01f401fa02000218021a021c021e022202d402f602fc03020308031403260328032a032c033003e2090009040908090c09120918091a091c091e092009260928092a092c092e0a4f0a5f0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq74 r) rfl
  let h11 := pos h (eq76 r) rfl
  let h12 := pos h (eq78 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq1172 r) rfl
  let h15 := pos h (eq1173 r) rfl
  let h16 := pos h (eq1174 r) rfl
  let h17 := pos h (eq1175 r) rfl
  let h18 := pos h (eq1176 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq407 r) rfl
  let h23 := pos h (eq409 r) rfl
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
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq383 r) rfl
  let h37 := pos h (eq386 r) rfl
  let h38 := pos h (eq389 r) rfl
  let h39 := pos h (eq395 r) rfl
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
  let h51 := pos h (eq498 r) rfl
  let h52 := pos h (eq363 r) rfl
  let h53 := pos h (eq225 r) rfl
  fourTest r.q 2 1 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_9_up r 1 h9 h10 h11 h12 h13)
    (cut2_9_z_up r 9 0 h14 h15 h16 h17 h18)
    (cut1_2_z_9p r 2 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_9_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_9p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut0_9_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut9_2_z_up r 0 9 h51)
    (cut9_1_z_up r 0 2 h52)
    (cut9_0_z_up r 0 1 h53)

theorem seed14594 (r : Model) : Yes (asgn r) (seeds 14594) :=
  moveClause r 14594 (sparseMask 0x360040004a0054005e0068008e00920096009a009e009f01e201e801ee01f401fa02000218021a021c021e022002f602fc03020308030e03260328032a032c032e09740978097c098009840988098a098c098e0990099409960998099a099c0a4f0a5f0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq273 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq74 r) rfl
  let h11 := pos h (eq76 r) rfl
  let h12 := pos h (eq78 r) rfl
  let h13 := pos h (eq80 r) rfl
  let h14 := pos h (eq1227 r) rfl
  let h15 := pos h (eq1228 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1230 r) rfl
  let h18 := pos h (eq1231 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq407 r) rfl
  let h23 := pos h (eq408 r) rfl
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
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq383 r) rfl
  let h37 := pos h (eq386 r) rfl
  let h38 := pos h (eq389 r) rfl
  let h39 := pos h (eq392 r) rfl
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
  fourTest r.q 2 1 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_10_up r 1 h9 h10 h11 h12 h13)
    (cut2_10_z_up r 10 0 h14 h15 h16 h17 h18)
    (cut1_2_z_10p r 2 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_10_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_10p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut0_10_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut10_2_z_up r 0 10)
    (cut10_1_z_up r 0 2)
    (cut10_0_z_up r 0 1)

theorem seed14595 (r : Model) : Yes (asgn r) (seeds 14595) :=
  moveClause r 14595 (sparseMask 0x8b021a021c021e02200222023a023c023e0240024202440278027a027c027e02800328032a032c032e0330034a034c034e0350035203860388038a038c038e043404360438043a043c043e0452045404560458045a048e0490049204940496063406360638063a063c064c064e065006520654066406660668066a066c09f90a5f0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq270 r) rfl
  let h5 := pos h (eq271 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq554 r) rfl
  let h10 := pos h (eq555 r) rfl
  let h11 := pos h (eq556 r) rfl
  let h12 := pos h (eq557 r) rfl
  let h13 := pos h (eq558 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq810 r) rfl
  let h18 := pos h (eq811 r) rfl
  let h19 := pos h (eq405 r) rfl
  let h20 := pos h (eq406 r) rfl
  let h21 := pos h (eq407 r) rfl
  let h22 := pos h (eq408 r) rfl
  let h23 := pos h (eq409 r) rfl
  let h24 := pos h (eq539 r) rfl
  let h25 := pos h (eq540 r) rfl
  let h26 := pos h (eq541 r) rfl
  let h27 := pos h (eq542 r) rfl
  let h28 := pos h (eq543 r) rfl
  let h29 := pos h (eq544 r) rfl
  let h30 := pos h (eq795 r) rfl
  let h31 := pos h (eq796 r) rfl
  let h32 := pos h (eq797 r) rfl
  let h33 := pos h (eq798 r) rfl
  let h34 := pos h (eq799 r) rfl
  let h35 := pos h (eq422 r) rfl
  let h36 := pos h (eq423 r) rfl
  let h37 := pos h (eq424 r) rfl
  let h38 := pos h (eq425 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq286 r) rfl
  let h41 := pos h (eq287 r) rfl
  let h42 := pos h (eq288 r) rfl
  let h43 := pos h (eq289 r) rfl
  let h44 := pos h (eq290 r) rfl
  let h45 := pos h (eq291 r) rfl
  let h46 := pos h (eq819 r) rfl
  let h47 := pos h (eq820 r) rfl
  let h48 := pos h (eq821 r) rfl
  let h49 := pos h (eq822 r) rfl
  let h50 := pos h (eq823 r) rfl
  let h51 := pos h (eq452 r) rfl
  let h52 := pos h (eq453 r) rfl
  let h53 := pos h (eq454 r) rfl
  let h54 := pos h (eq455 r) rfl
  let h55 := pos h (eq456 r) rfl
  let h56 := pos h (eq317 r) rfl
  let h57 := pos h (eq318 r) rfl
  let h58 := pos h (eq319 r) rfl
  let h59 := pos h (eq320 r) rfl
  let h60 := pos h (eq321 r) rfl
  let h61 := pos h (eq584 r) rfl
  let h62 := pos h (eq585 r) rfl
  let h63 := pos h (eq586 r) rfl
  let h64 := pos h (eq587 r) rfl
  let h65 := pos h (eq588 r) rfl
  fourTest r.q 2 1 3 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_5_up r 1 h9 h10 h11 h12 h13)
    (cut2_5_z_up r 5 3 h14 h15 h16 h17 h18)
    (cut1_2_z_5p r 2 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_5_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_5p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut3_5_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut5_2_z_up r 3 5 h51 h52 h53 h54 h55)
    (cut5_1_z_up r 3 2 h56 h57 h58 h59 h60)
    (cut5_3_z_up r 3 1 h61 h62 h63 h64 h65)

theorem seed14596 (r : Model) : Yes (asgn r) (seeds 14596) :=
  moveClause r 14596 (sparseMask 0x8f0218021c021e02200222023a023c023e02400242024402920294029602980326032a032c032e03300348034c034e0350035203a003a203a403a6043404360438043a043c043e0450045404560458045a04a804aa04ac04ae0710071207140716071807260728072a072c072e073c073e07400742074409f90a5f0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq271 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq553 r) rfl
  let h10 := pos h (eq555 r) rfl
  let h11 := pos h (eq556 r) rfl
  let h12 := pos h (eq557 r) rfl
  let h13 := pos h (eq558 r) rfl
  let h14 := pos h (eq916 r) rfl
  let h15 := pos h (eq917 r) rfl
  let h16 := pos h (eq918 r) rfl
  let h17 := pos h (eq919 r) rfl
  let h18 := pos h (eq920 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq406 r) rfl
  let h21 := pos h (eq407 r) rfl
  let h22 := pos h (eq408 r) rfl
  let h23 := pos h (eq409 r) rfl
  let h24 := pos h (eq539 r) rfl
  let h25 := pos h (eq540 r) rfl
  let h26 := pos h (eq541 r) rfl
  let h27 := pos h (eq542 r) rfl
  let h28 := pos h (eq543 r) rfl
  let h29 := pos h (eq544 r) rfl
  let h30 := pos h (eq905 r) rfl
  let h31 := pos h (eq906 r) rfl
  let h32 := pos h (eq907 r) rfl
  let h33 := pos h (eq908 r) rfl
  let h34 := pos h (eq909 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq423 r) rfl
  let h37 := pos h (eq424 r) rfl
  let h38 := pos h (eq425 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq286 r) rfl
  let h41 := pos h (eq287 r) rfl
  let h42 := pos h (eq288 r) rfl
  let h43 := pos h (eq289 r) rfl
  let h44 := pos h (eq290 r) rfl
  let h45 := pos h (eq291 r) rfl
  let h46 := pos h (eq927 r) rfl
  let h47 := pos h (eq928 r) rfl
  let h48 := pos h (eq929 r) rfl
  let h49 := pos h (eq930 r) rfl
  let h50 := pos h (eq931 r) rfl
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  let h55 := pos h (eq330 r) rfl
  let h56 := pos h (eq331 r) rfl
  let h57 := pos h (eq332 r) rfl
  let h58 := pos h (eq333 r) rfl
  let h59 := pos h (eq597 r) rfl
  let h60 := pos h (eq598 r) rfl
  let h61 := pos h (eq599 r) rfl
  let h62 := pos h (eq600 r) rfl
  fourTest r.q 2 1 3 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_6_up r 1 h9 h10 h11 h12 h13)
    (cut2_6_z_up r 6 3 h14 h15 h16 h17 h18)
    (cut1_2_z_6p r 2 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_6_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_6p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut3_6_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut6_2_z_up r 3 6 h51 h52 h53 h54)
    (cut6_1_z_up r 3 2 h55 h56 h57 h58)
    (cut6_3_z_up r 3 1 h59 h60 h61 h62)

theorem seed14597 (r : Model) : Yes (asgn r) (seeds 14597) :=
  moveClause r 14597 (sparseMask 0x930218021a021e02200222023a023c023e02400242024402aa02ac02ae03260328032c032e03300348034a034e0350035203b803ba03bc043404360438043a043c043e0450045204560458045a04c004c204c407d607d807da07dc07de07ea07ec07ee07f007f207fe080008020804080609f90a5f0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq553 r) rfl
  let h10 := pos h (eq554 r) rfl
  let h11 := pos h (eq556 r) rfl
  let h12 := pos h (eq557 r) rfl
  let h13 := pos h (eq558 r) rfl
  let h14 := pos h (eq1014 r) rfl
  let h15 := pos h (eq1015 r) rfl
  let h16 := pos h (eq1016 r) rfl
  let h17 := pos h (eq1017 r) rfl
  let h18 := pos h (eq1018 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq407 r) rfl
  let h22 := pos h (eq408 r) rfl
  let h23 := pos h (eq409 r) rfl
  let h24 := pos h (eq539 r) rfl
  let h25 := pos h (eq540 r) rfl
  let h26 := pos h (eq541 r) rfl
  let h27 := pos h (eq542 r) rfl
  let h28 := pos h (eq543 r) rfl
  let h29 := pos h (eq544 r) rfl
  let h30 := pos h (eq1004 r) rfl
  let h31 := pos h (eq1005 r) rfl
  let h32 := pos h (eq1006 r) rfl
  let h33 := pos h (eq1007 r) rfl
  let h34 := pos h (eq1008 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq422 r) rfl
  let h37 := pos h (eq424 r) rfl
  let h38 := pos h (eq425 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq286 r) rfl
  let h41 := pos h (eq287 r) rfl
  let h42 := pos h (eq288 r) rfl
  let h43 := pos h (eq289 r) rfl
  let h44 := pos h (eq290 r) rfl
  let h45 := pos h (eq291 r) rfl
  let h46 := pos h (eq1024 r) rfl
  let h47 := pos h (eq1025 r) rfl
  let h48 := pos h (eq1026 r) rfl
  let h49 := pos h (eq1027 r) rfl
  let h50 := pos h (eq1028 r) rfl
  let h51 := pos h (eq477 r) rfl
  let h52 := pos h (eq478 r) rfl
  let h53 := pos h (eq479 r) rfl
  let h54 := pos h (eq342 r) rfl
  let h55 := pos h (eq343 r) rfl
  let h56 := pos h (eq344 r) rfl
  let h57 := pos h (eq609 r) rfl
  let h58 := pos h (eq610 r) rfl
  let h59 := pos h (eq611 r) rfl
  fourTest r.q 2 1 3 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_7_up r 1 h9 h10 h11 h12 h13)
    (cut2_7_z_up r 7 3 h14 h15 h16 h17 h18)
    (cut1_2_z_7p r 2 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_7_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_7p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut3_7_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut7_2_z_up r 3 7 h51 h52 h53)
    (cut7_1_z_up r 3 2 h54 h55 h56)
    (cut7_3_z_up r 3 1 h57 h58 h59)

theorem seed14598 (r : Model) : Yes (asgn r) (seeds 14598) :=
  moveClause r 14598 (sparseMask 0x970218021a021c02200222023a023c023e02400242024402c002c203260328032a032e03300348034a034c0350035203ce03d0043404360438043a043c043e0450045204540458045a04d604d808860888088a088c088e0898089a089c089e08a008aa08ac08ae08b008b209f90a5f0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq553 r) rfl
  let h10 := pos h (eq554 r) rfl
  let h11 := pos h (eq555 r) rfl
  let h12 := pos h (eq557 r) rfl
  let h13 := pos h (eq558 r) rfl
  let h14 := pos h (eq1101 r) rfl
  let h15 := pos h (eq1102 r) rfl
  let h16 := pos h (eq1103 r) rfl
  let h17 := pos h (eq1104 r) rfl
  let h18 := pos h (eq1105 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq408 r) rfl
  let h23 := pos h (eq409 r) rfl
  let h24 := pos h (eq539 r) rfl
  let h25 := pos h (eq540 r) rfl
  let h26 := pos h (eq541 r) rfl
  let h27 := pos h (eq542 r) rfl
  let h28 := pos h (eq543 r) rfl
  let h29 := pos h (eq544 r) rfl
  let h30 := pos h (eq1092 r) rfl
  let h31 := pos h (eq1093 r) rfl
  let h32 := pos h (eq1094 r) rfl
  let h33 := pos h (eq1095 r) rfl
  let h34 := pos h (eq1096 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq422 r) rfl
  let h37 := pos h (eq423 r) rfl
  let h38 := pos h (eq425 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq286 r) rfl
  let h41 := pos h (eq287 r) rfl
  let h42 := pos h (eq288 r) rfl
  let h43 := pos h (eq289 r) rfl
  let h44 := pos h (eq290 r) rfl
  let h45 := pos h (eq291 r) rfl
  let h46 := pos h (eq1110 r) rfl
  let h47 := pos h (eq1111 r) rfl
  let h48 := pos h (eq1112 r) rfl
  let h49 := pos h (eq1113 r) rfl
  let h50 := pos h (eq1114 r) rfl
  let h51 := pos h (eq488 r) rfl
  let h52 := pos h (eq489 r) rfl
  let h53 := pos h (eq353 r) rfl
  let h54 := pos h (eq354 r) rfl
  let h55 := pos h (eq620 r) rfl
  let h56 := pos h (eq621 r) rfl
  fourTest r.q 2 1 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_8_up r 1 h9 h10 h11 h12 h13)
    (cut2_8_z_up r 8 3 h14 h15 h16 h17 h18)
    (cut1_2_z_8p r 2 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_8_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_8p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut3_8_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut8_2_z_up r 3 8 h51 h52)
    (cut8_1_z_up r 3 2 h53 h54)
    (cut8_3_z_up r 3 1 h55 h56)

theorem seed14599 (r : Model) : Yes (asgn r) (seeds 14599) :=
  moveClause r 14599 (sparseMask 0x9b0218021a021c021e0222023a023c023e02400242024402d403260328032a032c03300348034a034c034e035203e2043404360438043a043c043e0450045204540456045a04ea0918091a091c091e092009260928092a092c092e093409360938093a093c09f90a5f0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq553 r) rfl
  let h10 := pos h (eq554 r) rfl
  let h11 := pos h (eq555 r) rfl
  let h12 := pos h (eq556 r) rfl
  let h13 := pos h (eq558 r) rfl
  let h14 := pos h (eq1172 r) rfl
  let h15 := pos h (eq1173 r) rfl
  let h16 := pos h (eq1174 r) rfl
  let h17 := pos h (eq1175 r) rfl
  let h18 := pos h (eq1176 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq407 r) rfl
  let h23 := pos h (eq409 r) rfl
  let h24 := pos h (eq539 r) rfl
  let h25 := pos h (eq540 r) rfl
  let h26 := pos h (eq541 r) rfl
  let h27 := pos h (eq542 r) rfl
  let h28 := pos h (eq543 r) rfl
  let h29 := pos h (eq544 r) rfl
  let h30 := pos h (eq1165 r) rfl
  let h31 := pos h (eq1166 r) rfl
  let h32 := pos h (eq1167 r) rfl
  let h33 := pos h (eq1168 r) rfl
  let h34 := pos h (eq1169 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq422 r) rfl
  let h37 := pos h (eq423 r) rfl
  let h38 := pos h (eq424 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq286 r) rfl
  let h41 := pos h (eq287 r) rfl
  let h42 := pos h (eq288 r) rfl
  let h43 := pos h (eq289 r) rfl
  let h44 := pos h (eq290 r) rfl
  let h45 := pos h (eq291 r) rfl
  let h46 := pos h (eq1179 r) rfl
  let h47 := pos h (eq1180 r) rfl
  let h48 := pos h (eq1181 r) rfl
  let h49 := pos h (eq1182 r) rfl
  let h50 := pos h (eq1183 r) rfl
  let h51 := pos h (eq498 r) rfl
  let h52 := pos h (eq363 r) rfl
  let h53 := pos h (eq630 r) rfl
  fourTest r.q 2 1 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_9_up r 1 h9 h10 h11 h12 h13)
    (cut2_9_z_up r 9 3 h14 h15 h16 h17 h18)
    (cut1_2_z_9p r 2 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_9_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_9p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut3_9_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut9_2_z_up r 3 9 h51)
    (cut9_1_z_up r 3 2 h52)
    (cut9_3_z_up r 3 1 h53)

theorem seed14600 (r : Model) : Yes (asgn r) (seeds 14600) :=
  moveClause r 14600 (sparseMask 0x9f0218021a021c021e0220023a023c023e02400242024403260328032a032c032e0348034a034c034e0350043404360438043a043c043e045004520454045604580988098a098c098e0990099409960998099a099c09a009a209a409a609a809f90a5f0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq273 r) rfl
  let h9 := pos h (eq553 r) rfl
  let h10 := pos h (eq554 r) rfl
  let h11 := pos h (eq555 r) rfl
  let h12 := pos h (eq556 r) rfl
  let h13 := pos h (eq557 r) rfl
  let h14 := pos h (eq1227 r) rfl
  let h15 := pos h (eq1228 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1230 r) rfl
  let h18 := pos h (eq1231 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq407 r) rfl
  let h23 := pos h (eq408 r) rfl
  let h24 := pos h (eq539 r) rfl
  let h25 := pos h (eq540 r) rfl
  let h26 := pos h (eq541 r) rfl
  let h27 := pos h (eq542 r) rfl
  let h28 := pos h (eq543 r) rfl
  let h29 := pos h (eq544 r) rfl
  let h30 := pos h (eq1221 r) rfl
  let h31 := pos h (eq1222 r) rfl
  let h32 := pos h (eq1223 r) rfl
  let h33 := pos h (eq1224 r) rfl
  let h34 := pos h (eq1225 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq422 r) rfl
  let h37 := pos h (eq423 r) rfl
  let h38 := pos h (eq424 r) rfl
  let h39 := pos h (eq425 r) rfl
  let h40 := pos h (eq286 r) rfl
  let h41 := pos h (eq287 r) rfl
  let h42 := pos h (eq288 r) rfl
  let h43 := pos h (eq289 r) rfl
  let h44 := pos h (eq290 r) rfl
  let h45 := pos h (eq291 r) rfl
  let h46 := pos h (eq1233 r) rfl
  let h47 := pos h (eq1234 r) rfl
  let h48 := pos h (eq1235 r) rfl
  let h49 := pos h (eq1236 r) rfl
  let h50 := pos h (eq1237 r) rfl
  fourTest r.q 2 1 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_10_up r 1 h9 h10 h11 h12 h13)
    (cut2_10_z_up r 10 3 h14 h15 h16 h17 h18)
    (cut1_2_z_10p r 2 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_10_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_10p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut3_10_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut10_2_z_up r 3 10)
    (cut10_1_z_up r 3 2)
    (cut10_3_z_up r 3 1)

theorem seed14601 (r : Model) : Yes (asgn r) (seeds 14601) :=
  moveClause r 14601 (sparseMask 0x8b021a021c021e02200222025c025e02600262026402660278027a027c027e02800328032a032c032e0330036c036e03700372037403860388038a038c038e053c053e0540054205440546055a055c055e0560056205900592059405960598063406360638063a063c064c064e065006520654067c067e0680068206840a0d0a5f0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq270 r) rfl
  let h5 := pos h (eq271 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq687 r) rfl
  let h11 := pos h (eq688 r) rfl
  let h12 := pos h (eq689 r) rfl
  let h13 := pos h (eq690 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq810 r) rfl
  let h18 := pos h (eq811 r) rfl
  let h19 := pos h (eq405 r) rfl
  let h20 := pos h (eq406 r) rfl
  let h21 := pos h (eq407 r) rfl
  let h22 := pos h (eq408 r) rfl
  let h23 := pos h (eq409 r) rfl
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
  let h35 := pos h (eq439 r) rfl
  let h36 := pos h (eq440 r) rfl
  let h37 := pos h (eq441 r) rfl
  let h38 := pos h (eq442 r) rfl
  let h39 := pos h (eq443 r) rfl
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
  let h51 := pos h (eq452 r) rfl
  let h52 := pos h (eq453 r) rfl
  let h53 := pos h (eq454 r) rfl
  let h54 := pos h (eq455 r) rfl
  let h55 := pos h (eq456 r) rfl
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
  fourTest r.q 2 1 4 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_5_up r 1 h9 h10 h11 h12 h13)
    (cut2_5_z_up r 5 4 h14 h15 h16 h17 h18)
    (cut1_2_z_5p r 2 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_5_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_5p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut4_5_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut5_2_z_up r 4 5 h51 h52 h53 h54 h55)
    (cut5_1_z_up r 4 2 h56 h57 h58 h59 h60)
    (cut5_4_z_up r 4 1 h61 h62 h63 h64 h65)

theorem seed14602 (r : Model) : Yes (asgn r) (seeds 14602) :=
  moveClause r 14602 (sparseMask 0x8f0218021c021e02200222025c025e026002620264026602920294029602980326032a032c032e0330036a036e03700372037403a003a203a403a6053c053e05400542054405460558055c055e0560056205aa05ac05ae05b00710071207140716071807260728072a072c072e0752075407560758075a0a0d0a5f0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq271 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq685 r) rfl
  let h10 := pos h (eq687 r) rfl
  let h11 := pos h (eq688 r) rfl
  let h12 := pos h (eq689 r) rfl
  let h13 := pos h (eq690 r) rfl
  let h14 := pos h (eq916 r) rfl
  let h15 := pos h (eq917 r) rfl
  let h16 := pos h (eq918 r) rfl
  let h17 := pos h (eq919 r) rfl
  let h18 := pos h (eq920 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq406 r) rfl
  let h21 := pos h (eq407 r) rfl
  let h22 := pos h (eq408 r) rfl
  let h23 := pos h (eq409 r) rfl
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
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq440 r) rfl
  let h37 := pos h (eq441 r) rfl
  let h38 := pos h (eq442 r) rfl
  let h39 := pos h (eq443 r) rfl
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
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  let h55 := pos h (eq330 r) rfl
  let h56 := pos h (eq331 r) rfl
  let h57 := pos h (eq332 r) rfl
  let h58 := pos h (eq333 r) rfl
  let h59 := pos h (eq726 r) rfl
  let h60 := pos h (eq727 r) rfl
  let h61 := pos h (eq728 r) rfl
  let h62 := pos h (eq729 r) rfl
  fourTest r.q 2 1 4 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_6_up r 1 h9 h10 h11 h12 h13)
    (cut2_6_z_up r 6 4 h14 h15 h16 h17 h18)
    (cut1_2_z_6p r 2 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_6_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_6p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut4_6_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut6_2_z_up r 4 6 h51 h52 h53 h54)
    (cut6_1_z_up r 4 2 h55 h56 h57 h58)
    (cut6_4_z_up r 4 1 h59 h60 h61 h62)

theorem seed14603 (r : Model) : Yes (asgn r) (seeds 14603) :=
  moveClause r 14603 (sparseMask 0x930218021a021e02200222025c025e026002620264026602aa02ac02ae03260328032c032e0330036a036c03700372037403b803ba03bc053c053e05400542054405460558055a055e0560056205c205c405c607d607d807da07dc07de07ea07ec07ee07f007f20812081408160818081a0a0d0a5f0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq685 r) rfl
  let h10 := pos h (eq686 r) rfl
  let h11 := pos h (eq688 r) rfl
  let h12 := pos h (eq689 r) rfl
  let h13 := pos h (eq690 r) rfl
  let h14 := pos h (eq1014 r) rfl
  let h15 := pos h (eq1015 r) rfl
  let h16 := pos h (eq1016 r) rfl
  let h17 := pos h (eq1017 r) rfl
  let h18 := pos h (eq1018 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq407 r) rfl
  let h22 := pos h (eq408 r) rfl
  let h23 := pos h (eq409 r) rfl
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
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq439 r) rfl
  let h37 := pos h (eq441 r) rfl
  let h38 := pos h (eq442 r) rfl
  let h39 := pos h (eq443 r) rfl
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
  let h51 := pos h (eq477 r) rfl
  let h52 := pos h (eq478 r) rfl
  let h53 := pos h (eq479 r) rfl
  let h54 := pos h (eq342 r) rfl
  let h55 := pos h (eq343 r) rfl
  let h56 := pos h (eq344 r) rfl
  let h57 := pos h (eq738 r) rfl
  let h58 := pos h (eq739 r) rfl
  let h59 := pos h (eq740 r) rfl
  fourTest r.q 2 1 4 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_7_up r 1 h9 h10 h11 h12 h13)
    (cut2_7_z_up r 7 4 h14 h15 h16 h17 h18)
    (cut1_2_z_7p r 2 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_7_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_7p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut4_7_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut7_2_z_up r 4 7 h51 h52 h53)
    (cut7_1_z_up r 4 2 h54 h55 h56)
    (cut7_4_z_up r 4 1 h57 h58 h59)

theorem seed14604 (r : Model) : Yes (asgn r) (seeds 14604) :=
  moveClause r 14604 (sparseMask 0x970218021a021c02200222025c025e026002620264026602c002c203260328032a032e0330036a036c036e0372037403ce03d0053c053e05400542054405460558055a055c0560056205d805da08860888088a088c088e0898089a089c089e08a008bc08be08c008c208c40a0d0a5f0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq685 r) rfl
  let h10 := pos h (eq686 r) rfl
  let h11 := pos h (eq687 r) rfl
  let h12 := pos h (eq689 r) rfl
  let h13 := pos h (eq690 r) rfl
  let h14 := pos h (eq1101 r) rfl
  let h15 := pos h (eq1102 r) rfl
  let h16 := pos h (eq1103 r) rfl
  let h17 := pos h (eq1104 r) rfl
  let h18 := pos h (eq1105 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq408 r) rfl
  let h23 := pos h (eq409 r) rfl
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
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq439 r) rfl
  let h37 := pos h (eq440 r) rfl
  let h38 := pos h (eq442 r) rfl
  let h39 := pos h (eq443 r) rfl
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
  let h51 := pos h (eq488 r) rfl
  let h52 := pos h (eq489 r) rfl
  let h53 := pos h (eq353 r) rfl
  let h54 := pos h (eq354 r) rfl
  let h55 := pos h (eq749 r) rfl
  let h56 := pos h (eq750 r) rfl
  fourTest r.q 2 1 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_8_up r 1 h9 h10 h11 h12 h13)
    (cut2_8_z_up r 8 4 h14 h15 h16 h17 h18)
    (cut1_2_z_8p r 2 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_8_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_8p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut4_8_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut8_2_z_up r 4 8 h51 h52)
    (cut8_1_z_up r 4 2 h53 h54)
    (cut8_4_z_up r 4 1 h55 h56)

theorem seed14605 (r : Model) : Yes (asgn r) (seeds 14605) :=
  moveClause r 14605 (sparseMask 0x9b0218021a021c021e0222025c025e026002620264026602d403260328032a032c0330036a036c036e0370037403e2053c053e05400542054405460558055a055c055e056205ec0918091a091c091e092009260928092a092c092e0942094409460948094a0a0d0a5f0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq685 r) rfl
  let h10 := pos h (eq686 r) rfl
  let h11 := pos h (eq687 r) rfl
  let h12 := pos h (eq688 r) rfl
  let h13 := pos h (eq690 r) rfl
  let h14 := pos h (eq1172 r) rfl
  let h15 := pos h (eq1173 r) rfl
  let h16 := pos h (eq1174 r) rfl
  let h17 := pos h (eq1175 r) rfl
  let h18 := pos h (eq1176 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq407 r) rfl
  let h23 := pos h (eq409 r) rfl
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
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq439 r) rfl
  let h37 := pos h (eq440 r) rfl
  let h38 := pos h (eq441 r) rfl
  let h39 := pos h (eq443 r) rfl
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
  let h51 := pos h (eq498 r) rfl
  let h52 := pos h (eq363 r) rfl
  let h53 := pos h (eq759 r) rfl
  fourTest r.q 2 1 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_9_up r 1 h9 h10 h11 h12 h13)
    (cut2_9_z_up r 9 4 h14 h15 h16 h17 h18)
    (cut1_2_z_9p r 2 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_9_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_9p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut4_9_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut9_2_z_up r 4 9 h51)
    (cut9_1_z_up r 4 2 h52)
    (cut9_4_z_up r 4 1 h53)

theorem seed14606 (r : Model) : Yes (asgn r) (seeds 14606) :=
  moveClause r 14606 (sparseMask 0x9f0218021a021c021e0220025c025e026002620264026603260328032a032c032e036a036c036e03700372053c053e05400542054405460558055a055c055e05600988098a098c098e0990099409960998099a099c09ac09ae09b009b209b40a0d0a5f0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq273 r) rfl
  let h9 := pos h (eq685 r) rfl
  let h10 := pos h (eq686 r) rfl
  let h11 := pos h (eq687 r) rfl
  let h12 := pos h (eq688 r) rfl
  let h13 := pos h (eq689 r) rfl
  let h14 := pos h (eq1227 r) rfl
  let h15 := pos h (eq1228 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1230 r) rfl
  let h18 := pos h (eq1231 r) rfl
  let h19 := pos h (eq404 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq407 r) rfl
  let h23 := pos h (eq408 r) rfl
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
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq439 r) rfl
  let h37 := pos h (eq440 r) rfl
  let h38 := pos h (eq441 r) rfl
  let h39 := pos h (eq442 r) rfl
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
  fourTest r.q 2 1 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_10_up r 1 h9 h10 h11 h12 h13)
    (cut2_10_z_up r 10 4 h14 h15 h16 h17 h18)
    (cut1_2_z_10p r 2 h19 h20 h21 h22 h23)
    (cut1_4_z_up r 2 1 h24 h25 h26 h27 h28 h29)
    (cut1_10_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_10p r 1 h35 h36 h37 h38 h39)
    (cut4_1_z_up r 1 2 h40 h41 h42 h43 h44 h45)
    (cut4_10_z_up r 1 4 h46 h47 h48 h49 h50)
    (cut10_2_z_up r 4 10)
    (cut10_1_z_up r 4 2)
    (cut10_4_z_up r 4 1)

theorem seed14607 (r : Model) : Yes (asgn r) (seeds 14607) :=
  moveClause r 14607 (sparseMask 0x8f0218021c021e022002220278027a027c027e028002920294029602980326032a032c032e03300388038a038c038e03a003a203a403a6063406360638063a063c064e065006520654069406960698069a06e707120714071607180728072a072c072e0768076a076c076e0a1d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq271 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq808 r) rfl
  let h10 := pos h (eq809 r) rfl
  let h11 := pos h (eq810 r) rfl
  let h12 := pos h (eq811 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq406 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq909 r) rfl
  let h31 := pos h (eq453 r) rfl
  let h32 := pos h (eq454 r) rfl
  let h33 := pos h (eq455 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq949 r) rfl
  let h41 := pos h (eq950 r) rfl
  let h42 := pos h (eq951 r) rfl
  let h43 := pos h (eq952 r) rfl
  let h44 := pos h (eq465 r) rfl
  let h45 := pos h (eq466 r) rfl
  let h46 := pos h (eq467 r) rfl
  let h47 := pos h (eq468 r) rfl
  let h48 := pos h (eq330 r) rfl
  let h49 := pos h (eq331 r) rfl
  let h50 := pos h (eq332 r) rfl
  let h51 := pos h (eq333 r) rfl
  let h52 := pos h (eq843 r) rfl
  let h53 := pos h (eq844 r) rfl
  let h54 := pos h (eq845 r) rfl
  let h55 := pos h (eq846 r) rfl
  fourTest r.q 2 1 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_6_up r 1 h9 h10 h11 h12)
    (cut2_6_z_5p r 6 h13 h14 h15 h16)
    (cut1_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_6_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_6p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 2 h35 h36 h37 h38 h39)
    (cut5_6_z_up r 1 5 h40 h41 h42 h43)
    (cut6_2_z_up r 5 6 h44 h45 h46 h47)
    (cut6_1_z_up r 5 2 h48 h49 h50 h51)
    (cut6_5_z_up r 5 1 h52 h53 h54 h55)

theorem seed14608 (r : Model) : Yes (asgn r) (seeds 14608) :=
  moveClause r 14608 (sparseMask 0x930218021a021e022002220278027a027c027e028002aa02ac02ae03260328032c032e03300386038a038c038e03b803ba03bc063406360638063a063c064c06500652065406aa06ac06ae07b107d807da07dc07de07ec07ee07f007f208260828082a082c0a1d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq807 r) rfl
  let h10 := pos h (eq809 r) rfl
  let h11 := pos h (eq810 r) rfl
  let h12 := pos h (eq811 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1005 r) rfl
  let h28 := pos h (eq1006 r) rfl
  let h29 := pos h (eq1007 r) rfl
  let h30 := pos h (eq1008 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq454 r) rfl
  let h33 := pos h (eq455 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq1044 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  let h44 := pos h (eq477 r) rfl
  let h45 := pos h (eq478 r) rfl
  let h46 := pos h (eq479 r) rfl
  let h47 := pos h (eq342 r) rfl
  let h48 := pos h (eq343 r) rfl
  let h49 := pos h (eq344 r) rfl
  let h50 := pos h (eq854 r) rfl
  let h51 := pos h (eq855 r) rfl
  let h52 := pos h (eq856 r) rfl
  fourTest r.q 2 1 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_7_up r 1 h9 h10 h11 h12)
    (cut2_7_z_5p r 7 h13 h14 h15 h16)
    (cut1_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_7_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_7p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 2 h35 h36 h37 h38 h39)
    (cut5_7_z_up r 1 5 h40 h41 h42 h43)
    (cut7_2_z_up r 5 7 h44 h45 h46)
    (cut7_1_z_up r 5 2 h47 h48 h49)
    (cut7_5_z_up r 5 1 h50 h51 h52)

theorem seed14609 (r : Model) : Yes (asgn r) (seeds 14609) :=
  moveClause r 14609 (sparseMask 0x970218021a021c022002220278027a027c027e028002c002c203260328032a032e033003860388038c038e03ce03d0063406360638063a063c064c064e0652065406be06c008650888088a088c088e089a089c089e08a008ce08d008d208d40a1d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq807 r) rfl
  let h10 := pos h (eq808 r) rfl
  let h11 := pos h (eq810 r) rfl
  let h12 := pos h (eq811 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1093 r) rfl
  let h28 := pos h (eq1094 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq453 r) rfl
  let h33 := pos h (eq455 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq488 r) rfl
  let h45 := pos h (eq489 r) rfl
  let h46 := pos h (eq353 r) rfl
  let h47 := pos h (eq354 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 2 1 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_8_up r 1 h9 h10 h11 h12)
    (cut2_8_z_5p r 8 h13 h14 h15 h16)
    (cut1_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_8_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_8p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 2 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 1 5 h40 h41 h42 h43)
    (cut8_2_z_up r 5 8 h44 h45)
    (cut8_1_z_up r 5 2 h46 h47)
    (cut8_5_z_up r 5 1 h48 h49)

theorem seed14610 (r : Model) : Yes (asgn r) (seeds 14610) :=
  moveClause r 14610 (sparseMask 0x9b0218021a021c021e02220278027a027c027e028002d403260328032a032c033003860388038a038e03e2063406360638063a063c064c064e0650065406d008fd091a091c091e09200928092a092c092e09500952095409560a1d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq807 r) rfl
  let h10 := pos h (eq808 r) rfl
  let h11 := pos h (eq809 r) rfl
  let h12 := pos h (eq811 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq407 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1166 r) rfl
  let h28 := pos h (eq1167 r) rfl
  let h29 := pos h (eq1168 r) rfl
  let h30 := pos h (eq1169 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq453 r) rfl
  let h33 := pos h (eq454 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq1193 r) rfl
  let h41 := pos h (eq1194 r) rfl
  let h42 := pos h (eq1195 r) rfl
  let h43 := pos h (eq1196 r) rfl
  let h44 := pos h (eq498 r) rfl
  let h45 := pos h (eq363 r) rfl
  let h46 := pos h (eq873 r) rfl
  fourTest r.q 2 1 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_9_up r 1 h9 h10 h11 h12)
    (cut2_9_z_5p r 9 h13 h14 h15 h16)
    (cut1_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_9_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_9p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 2 h35 h36 h37 h38 h39)
    (cut5_9_z_up r 1 5 h40 h41 h42 h43)
    (cut9_2_z_up r 5 9 h44)
    (cut9_1_z_up r 5 2 h45)
    (cut9_5_z_up r 5 1 h46)

theorem seed14611 (r : Model) : Yes (asgn r) (seeds 14611) :=
  moveClause r 14611 (sparseMask 0x9f0218021a021c021e02200278027a027c027e028003260328032a032c032e03860388038a038c063406360638063a063c064c064e065006520971098a098c098e099009960998099a099c09b809ba09bc09be0a1d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq273 r) rfl
  let h9 := pos h (eq807 r) rfl
  let h10 := pos h (eq808 r) rfl
  let h11 := pos h (eq809 r) rfl
  let h12 := pos h (eq810 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq407 r) rfl
  let h21 := pos h (eq408 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1222 r) rfl
  let h28 := pos h (eq1223 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq453 r) rfl
  let h33 := pos h (eq454 r) rfl
  let h34 := pos h (eq455 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 2 1 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_10_up r 1 h9 h10 h11 h12)
    (cut2_10_z_5p r 10 h13 h14 h15 h16)
    (cut1_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_10_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_10p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 2 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 1 5 h40 h41 h42 h43)
    (cut10_2_z_up r 5 10)
    (cut10_1_z_up r 5 2)
    (cut10_5_z_up r 5 1)

theorem seed14612 (r : Model) : Yes (asgn r) (seeds 14612) :=
  moveClause r 14612 (sparseMask 0x930218021a021e02200222029202940296029802aa02ac02ae03260328032c032e033003a203a403a603b803ba03bc071007120714071607180726072a072c072e077c077e078007b507d607da07dc07de07ea07ee07f007f20838083a083c0a2b0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq918 r) rfl
  let h11 := pos h (eq919 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq1004 r) rfl
  let h28 := pos h (eq1006 r) rfl
  let h29 := pos h (eq1007 r) rfl
  let h30 := pos h (eq1008 r) rfl
  let h31 := pos h (eq466 r) rfl
  let h32 := pos h (eq467 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq333 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq477 r) rfl
  let h42 := pos h (eq478 r) rfl
  let h43 := pos h (eq479 r) rfl
  let h44 := pos h (eq342 r) rfl
  let h45 := pos h (eq343 r) rfl
  let h46 := pos h (eq344 r) rfl
  let h47 := pos h (eq959 r) rfl
  let h48 := pos h (eq960 r) rfl
  let h49 := pos h (eq961 r) rfl
  fourTest r.q 2 1 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_7_up r 1 h9 h10 h11 h12)
    (cut2_7_z_6p r 7 h13 h14 h15 h16)
    (cut1_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_7_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_7p r 1 h31 h32 h33)
    (cut6_1_z_up r 1 2 h34 h35 h36 h37)
    (cut6_7_z_up r 1 6 h38 h39 h40)
    (cut7_2_z_up r 6 7 h41 h42 h43)
    (cut7_1_z_up r 6 2 h44 h45 h46)
    (cut7_6_z_up r 6 1 h47 h48 h49)

theorem seed14613 (r : Model) : Yes (asgn r) (seeds 14613) :=
  moveClause r 14613 (sparseMask 0x970218021a021c02200222029202940296029802c002c203260328032a032e033003a003a403a603ce03d00710071207140716071807260728072c072e078e079008690886088a088c088e0898089c089e08a008de08e008e20a2b0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq917 r) rfl
  let h11 := pos h (eq919 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1094 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq467 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq333 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq488 r) rfl
  let h42 := pos h (eq489 r) rfl
  let h43 := pos h (eq353 r) rfl
  let h44 := pos h (eq354 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 2 1 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_8_up r 1 h9 h10 h11 h12)
    (cut2_8_z_6p r 8 h13 h14 h15 h16)
    (cut1_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_8_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_8p r 1 h31 h32 h33)
    (cut6_1_z_up r 1 2 h34 h35 h36 h37)
    (cut6_8_z_up r 1 6 h38 h39 h40)
    (cut8_2_z_up r 6 8 h41 h42)
    (cut8_1_z_up r 6 2 h43 h44)
    (cut8_6_z_up r 6 1 h45 h46)

theorem seed14614 (r : Model) : Yes (asgn r) (seeds 14614) :=
  moveClause r 14614 (sparseMask 0x9b0218021a021c021e0222029202940296029802d403260328032a032c033003a003a203a603e20710071207140716071807260728072a072e079e09010918091c091e09200926092a092c092e095c095e09600a2b0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq917 r) rfl
  let h11 := pos h (eq918 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq407 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq1165 r) rfl
  let h28 := pos h (eq1167 r) rfl
  let h29 := pos h (eq1168 r) rfl
  let h30 := pos h (eq1169 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq333 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq498 r) rfl
  let h42 := pos h (eq363 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 2 1 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_9_up r 1 h9 h10 h11 h12)
    (cut2_9_z_6p r 9 h13 h14 h15 h16)
    (cut1_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_9_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_9p r 1 h31 h32 h33)
    (cut6_1_z_up r 1 2 h34 h35 h36 h37)
    (cut6_9_z_up r 1 6 h38 h39 h40)
    (cut9_2_z_up r 6 9 h41)
    (cut9_1_z_up r 6 2 h42)
    (cut9_6_z_up r 6 1 h43)

theorem seed14615 (r : Model) : Yes (asgn r) (seeds 14615) :=
  moveClause r 14615 (sparseMask 0x9f0218021a021c021e0220029202940296029803260328032a032c032e03a003a203a40710071207140716071807260728072a072c09750988098c098e099009940998099a099c09c209c409c60a2b0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq273 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq917 r) rfl
  let h11 := pos h (eq918 r) rfl
  let h12 := pos h (eq919 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq407 r) rfl
  let h21 := pos h (eq408 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1223 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq467 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq333 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 2 1 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_10_up r 1 h9 h10 h11 h12)
    (cut2_10_z_6p r 10 h13 h14 h15 h16)
    (cut1_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_10_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_10p r 1 h31 h32 h33)
    (cut6_1_z_up r 1 2 h34 h35 h36 h37)
    (cut6_10_z_up r 1 6 h38 h39 h40)
    (cut10_2_z_up r 6 10)
    (cut10_1_z_up r 6 2)
    (cut10_6_z_up r 6 1)

theorem seed14616 (r : Model) : Yes (asgn r) (seeds 14616) :=
  moveClause r 14616 (sparseMask 0x970218021a021c0220022202aa02ac02ae02c002c203260328032a032e033003ba03bc03ce03d007d607d807da07dc07de07ea07ec07f007f20848084a086d08860888088c088e0898089a089e08a008ec08ee0a370a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1014 r) rfl
  let h10 := pos h (eq1015 r) rfl
  let h11 := pos h (eq1017 r) rfl
  let h12 := pos h (eq1018 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1102 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq478 r) rfl
  let h32 := pos h (eq479 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq488 r) rfl
  let h39 := pos h (eq489 r) rfl
  let h40 := pos h (eq353 r) rfl
  let h41 := pos h (eq354 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 2 1 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_8_up r 1 h9 h10 h11 h12)
    (cut2_8_z_7p r 8 h13 h14 h15 h16)
    (cut1_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_8_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_8p r 1 h31 h32)
    (cut7_1_z_up r 1 2 h33 h34 h35)
    (cut7_8_z_up r 1 7 h36 h37)
    (cut8_2_z_up r 7 8 h38 h39)
    (cut8_1_z_up r 7 2 h40 h41)
    (cut8_7_z_up r 7 1 h42 h43)

theorem seed14617 (r : Model) : Yes (asgn r) (seeds 14617) :=
  moveClause r 14617 (sparseMask 0x9b0218021a021c021e022202aa02ac02ae02d403260328032a032c033003b803bc03e207d607d807da07dc07de07ea07ec07ee07f2085609050918091a091e092009260928092c092e096609680a370a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1014 r) rfl
  let h10 := pos h (eq1015 r) rfl
  let h11 := pos h (eq1016 r) rfl
  let h12 := pos h (eq1018 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1173 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq407 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq1165 r) rfl
  let h28 := pos h (eq1166 r) rfl
  let h29 := pos h (eq1168 r) rfl
  let h30 := pos h (eq1169 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq479 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq498 r) rfl
  let h39 := pos h (eq363 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 2 1 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_9_up r 1 h9 h10 h11 h12)
    (cut2_9_z_7p r 9 h13 h14 h15 h16)
    (cut1_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_9_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_9p r 1 h31 h32)
    (cut7_1_z_up r 1 2 h33 h34 h35)
    (cut7_9_z_up r 1 7 h36 h37)
    (cut9_2_z_up r 7 9 h38)
    (cut9_1_z_up r 7 2 h39)
    (cut9_7_z_up r 7 1 h40)

theorem seed14618 (r : Model) : Yes (asgn r) (seeds 14618) :=
  moveClause r 14618 (sparseMask 0x9f0218021a021c021e022002aa02ac02ae03260328032a032c032e03b803ba07d607d807da07dc07de07ea07ec07ee07f009790988098a098e099009940996099a099c09ca09cc0a370a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq273 r) rfl
  let h9 := pos h (eq1014 r) rfl
  let h10 := pos h (eq1015 r) rfl
  let h11 := pos h (eq1016 r) rfl
  let h12 := pos h (eq1017 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq407 r) rfl
  let h21 := pos h (eq408 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1222 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 2 1 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_10_up r 1 h9 h10 h11 h12)
    (cut2_10_z_7p r 10 h13 h14 h15 h16)
    (cut1_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_10_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_10p r 1 h31 h32)
    (cut7_1_z_up r 1 2 h33 h34 h35)
    (cut7_10_z_up r 1 7 h36 h37)
    (cut10_2_z_up r 7 10)
    (cut10_1_z_up r 7 2)
    (cut10_7_z_up r 7 1)

theorem seed14619 (r : Model) : Yes (asgn r) (seeds 14619) :=
  moveClause r 14619 (sparseMask 0x8b021a021c021e022002220278027a027e028002c002c20328032a032c032e033003860388038c038e03ce03d0061506340636063a063c064c064e0652065406be06c008860888088a088c088e089a089c089e08a008ce08d008d208d40a410a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq270 r) rfl
  let h5 := pos h (eq271 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1102 r) rfl
  let h10 := pos h (eq1103 r) rfl
  let h11 := pos h (eq1104 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq807 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq405 r) rfl
  let h18 := pos h (eq406 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq795 r) rfl
  let h28 := pos h (eq796 r) rfl
  let h29 := pos h (eq798 r) rfl
  let h30 := pos h (eq799 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq489 r) rfl
  let h33 := pos h (eq353 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq452 r) rfl
  let h38 := pos h (eq453 r) rfl
  let h39 := pos h (eq455 r) rfl
  let h40 := pos h (eq456 r) rfl
  let h41 := pos h (eq317 r) rfl
  let h42 := pos h (eq318 r) rfl
  let h43 := pos h (eq320 r) rfl
  let h44 := pos h (eq321 r) rfl
  let h45 := pos h (eq1128 r) rfl
  let h46 := pos h (eq1129 r) rfl
  let h47 := pos h (eq1130 r) rfl
  let h48 := pos h (eq1131 r) rfl
  fourTest r.q 2 1 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_1_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_5_up r 1 h9 h10 h11 h12)
    (cut2_5_z_8p r 5 h13 h14 h15 h16)
    (cut1_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_5_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_up r 1 5 h31 h32)
    (cut8_1_z_up r 1 2 h33 h34)
    (cut8_5_z_up r 1 8 h35 h36)
    (cut5_2_8_up r 5 h37 h38 h39 h40)
    (cut5_1_8_up r 2 h41 h42 h43 h44)
    (cut5_8_z_up r 8 1 h45 h46 h47 h48)

theorem seed14620 (r : Model) : Yes (asgn r) (seeds 14620) :=
  moveClause r 14620 (sparseMask 0x8f0218021c021e0220022202920296029802c002c20326032a032c032e033003a003a403a603ce03d006f3071007120716071807260728072c072e078e079008860888088a088c088e0898089c089e08a008de08e008e20a410a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq271 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1103 r) rfl
  let h11 := pos h (eq1104 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq406 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq905 r) rfl
  let h28 := pos h (eq906 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq909 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq489 r) rfl
  let h33 := pos h (eq353 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq465 r) rfl
  let h38 := pos h (eq467 r) rfl
  let h39 := pos h (eq468 r) rfl
  let h40 := pos h (eq330 r) rfl
  let h41 := pos h (eq332 r) rfl
  let h42 := pos h (eq333 r) rfl
  let h43 := pos h (eq1136 r) rfl
  let h44 := pos h (eq1137 r) rfl
  let h45 := pos h (eq1138 r) rfl
  fourTest r.q 2 1 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_1_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_6_up r 1 h9 h10 h11 h12)
    (cut2_6_z_8p r 6 h13 h14 h15 h16)
    (cut1_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_6_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_up r 1 6 h31 h32)
    (cut8_1_z_up r 1 2 h33 h34)
    (cut8_6_z_up r 1 8 h35 h36)
    (cut6_2_8_up r 6 h37 h38 h39)
    (cut6_1_8_up r 2 h40 h41 h42)
    (cut6_8_z_up r 8 1 h43 h44 h45)

theorem seed14621 (r : Model) : Yes (asgn r) (seeds 14621) :=
  moveClause r 14621 (sparseMask 0x930218021a021e0220022202ac02ae02c002c203260328032c032e033003ba03bc03ce03d007bb07d607d807dc07de07ea07ec07f007f20848084a08860888088a088c088e0898089a089e08a008ec08ee0a410a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1102 r) rfl
  let h11 := pos h (eq1104 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1015 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq1004 r) rfl
  let h28 := pos h (eq1005 r) rfl
  let h29 := pos h (eq1007 r) rfl
  let h30 := pos h (eq1008 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq489 r) rfl
  let h33 := pos h (eq353 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq478 r) rfl
  let h38 := pos h (eq479 r) rfl
  let h39 := pos h (eq343 r) rfl
  let h40 := pos h (eq344 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 2 1 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_1_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_7_up r 1 h9 h10 h11 h12)
    (cut2_7_z_8p r 7 h13 h14 h15 h16)
    (cut1_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_7_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_up r 1 7 h31 h32)
    (cut8_1_z_up r 1 2 h33 h34)
    (cut8_7_z_up r 1 8 h35 h36)
    (cut7_2_8_up r 7 h37 h38)
    (cut7_1_8_up r 2 h39 h40)
    (cut7_8_z_up r 8 1 h41 h42)

theorem seed14622 (r : Model) : Yes (asgn r) (seeds 14622) :=
  moveClause r 14622 (sparseMask 0x9b0218021a021c021e022202c002c202d403260328032a032c033003d003e208860888088a088c088e0898089a089c08a008f609090918091a091c092009260928092a092e096e0a410a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1102 r) rfl
  let h11 := pos h (eq1103 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1173 r) rfl
  let h15 := pos h (eq1174 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq407 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq1165 r) rfl
  let h28 := pos h (eq1166 r) rfl
  let h29 := pos h (eq1167 r) rfl
  let h30 := pos h (eq1169 r) rfl
  let h31 := pos h (eq489 r) rfl
  let h32 := pos h (eq353 r) rfl
  let h33 := pos h (eq354 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq498 r) rfl
  let h36 := pos h (eq363 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 2 1 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_9_up r 1 h9 h10 h11 h12)
    (cut2_9_z_8p r 9 h13 h14 h15 h16)
    (cut1_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_9_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_9p r 1 h31)
    (cut8_1_z_up r 1 2 h32 h33)
    (cut8_9_z_up r 1 8 h34)
    (cut9_2_z_up r 8 9 h35)
    (cut9_1_z_up r 8 2 h36)
    (cut9_8_z_up r 8 1 h37)

theorem seed14623 (r : Model) : Yes (asgn r) (seeds 14623) :=
  moveClause r 14623 (sparseMask 0x9f0218021a021c021e022002c002c203260328032a032c032e03ce08860888088a088c088e0898089a089c089e097d0988098a098c0990099409960998099c09d00a410a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq273 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1102 r) rfl
  let h11 := pos h (eq1103 r) rfl
  let h12 := pos h (eq1104 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq407 r) rfl
  let h21 := pos h (eq408 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1222 r) rfl
  let h29 := pos h (eq1223 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq353 r) rfl
  let h33 := pos h (eq354 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 2 1 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_10_up r 1 h9 h10 h11 h12)
    (cut2_10_z_8p r 10 h13 h14 h15 h16)
    (cut1_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_10_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_10p r 1 h31)
    (cut8_1_z_up r 1 2 h32 h33)
    (cut8_10_z_up r 1 8 h34)
    (cut10_2_z_up r 8 10)
    (cut10_1_z_up r 8 2)
    (cut10_8_z_up r 8 1)

theorem seed14624 (r : Model) : Yes (asgn r) (seeds 14624) :=
  moveClause r 14624 (sparseMask 0x8b021a021c021e022002220278027a027c028002d40328032a032c032e033003860388038a038e03e2061b063406360638063c064c064e0650065406d00918091a091c091e09200928092a092c092e09500952095409560a490a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq270 r) rfl
  let h5 := pos h (eq271 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1173 r) rfl
  let h10 := pos h (eq1174 r) rfl
  let h11 := pos h (eq1175 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq807 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq405 r) rfl
  let h18 := pos h (eq406 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq795 r) rfl
  let h28 := pos h (eq796 r) rfl
  let h29 := pos h (eq797 r) rfl
  let h30 := pos h (eq799 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq452 r) rfl
  let h35 := pos h (eq453 r) rfl
  let h36 := pos h (eq454 r) rfl
  let h37 := pos h (eq456 r) rfl
  let h38 := pos h (eq317 r) rfl
  let h39 := pos h (eq318 r) rfl
  let h40 := pos h (eq319 r) rfl
  let h41 := pos h (eq321 r) rfl
  let h42 := pos h (eq1193 r) rfl
  let h43 := pos h (eq1194 r) rfl
  let h44 := pos h (eq1195 r) rfl
  let h45 := pos h (eq1196 r) rfl
  fourTest r.q 2 1 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_1_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_5_up r 1 h9 h10 h11 h12)
    (cut2_5_z_9p r 5 h13 h14 h15 h16)
    (cut1_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut1_9_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_5_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 1 5 h31)
    (cut9_1_z_up r 1 2 h32)
    (cut9_5_z_up r 1 9 h33)
    (cut5_2_9_up r 5 h34 h35 h36 h37)
    (cut5_1_9_up r 2 h38 h39 h40 h41)
    (cut5_9_z_up r 9 1 h42 h43 h44 h45)

theorem seed14625 (r : Model) : Yes (asgn r) (seeds 14625) :=
  moveClause r 14625 (sparseMask 0x8f0218021c021e0220022202920294029802d40326032a032c032e033003a003a203a603e206f9071007120714071807260728072a072e079e0918091a091c091e09200926092a092c092e095c095e09600a490a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq271 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1174 r) rfl
  let h11 := pos h (eq1175 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq406 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq905 r) rfl
  let h28 := pos h (eq906 r) rfl
  let h29 := pos h (eq907 r) rfl
  let h30 := pos h (eq909 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq468 r) rfl
  let h37 := pos h (eq330 r) rfl
  let h38 := pos h (eq331 r) rfl
  let h39 := pos h (eq333 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 2 1 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_1_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_6_up r 1 h9 h10 h11 h12)
    (cut2_6_z_9p r 6 h13 h14 h15 h16)
    (cut1_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut1_9_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_6_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 1 6 h31)
    (cut9_1_z_up r 1 2 h32)
    (cut9_6_z_up r 1 9 h33)
    (cut6_2_9_up r 6 h34 h35 h36)
    (cut6_1_9_up r 2 h37 h38 h39)
    (cut6_9_z_up r 9 1 h40 h41 h42)

theorem seed14626 (r : Model) : Yes (asgn r) (seeds 14626) :=
  moveClause r 14626 (sparseMask 0x930218021a021e0220022202aa02ae02d403260328032c032e033003b803bc03e207c107d607d807da07de07ea07ec07ee07f208560918091a091c091e092009260928092c092e096609680a490a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1173 r) rfl
  let h11 := pos h (eq1175 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1015 r) rfl
  let h15 := pos h (eq1016 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq1004 r) rfl
  let h28 := pos h (eq1005 r) rfl
  let h29 := pos h (eq1006 r) rfl
  let h30 := pos h (eq1008 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq477 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq342 r) rfl
  let h37 := pos h (eq344 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 2 1 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_1_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_7_up r 1 h9 h10 h11 h12)
    (cut2_7_z_9p r 7 h13 h14 h15 h16)
    (cut1_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut1_9_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_7_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 1 7 h31)
    (cut9_1_z_up r 1 2 h32)
    (cut9_7_z_up r 1 9 h33)
    (cut7_2_9_up r 7 h34 h35)
    (cut7_1_9_up r 2 h36 h37)
    (cut7_9_z_up r 9 1 h38 h39)

theorem seed14627 (r : Model) : Yes (asgn r) (seeds 14627) :=
  moveClause r 14627 (sparseMask 0x970218021a021c0220022202c202d403260328032a032e033003d003e2087308860888088a088e0898089a089c08a008f60918091a091c091e092009260928092a092e096e0a490a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1173 r) rfl
  let h11 := pos h (eq1174 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1102 r) rfl
  let h15 := pos h (eq1103 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1094 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq354 r) rfl
  let h36 := pos h (eq1208 r) rfl
  fourTest r.q 2 1 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_1_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_8_up r 1 h9 h10 h11 h12)
    (cut2_8_z_9p r 8 h13 h14 h15 h16)
    (cut1_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut1_9_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_8_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 1 8 h31)
    (cut9_1_z_up r 1 2 h32)
    (cut9_8_z_up r 1 9 h33)
    (cut8_2_9_up r 8 h34)
    (cut8_1_9_up r 2 h35)
    (cut8_9_z_up r 9 1 h36)

theorem seed14628 (r : Model) : Yes (asgn r) (seeds 14628) :=
  moveClause r 14628 (sparseMask 0x9f0218021a021c021e022002d403260328032a032c032e0918091a091c091e092009260928092a092c09810988098a098c098e099409960998099a0a490a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq273 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1173 r) rfl
  let h11 := pos h (eq1174 r) rfl
  let h12 := pos h (eq1175 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1230 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq407 r) rfl
  let h21 := pos h (eq408 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1222 r) rfl
  let h29 := pos h (eq1223 r) rfl
  let h30 := pos h (eq1224 r) rfl
  let h31 := pos h (eq363 r) rfl
  fourTest r.q 2 1 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_1_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_10_up r 1 h9 h10 h11 h12)
    (cut2_10_z_9p r 10 h13 h14 h15 h16)
    (cut1_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut1_9_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_10_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_10p r 1)
    (cut9_1_z_up r 1 2 h31)
    (cut9_10_z_up r 1 9)
    (cut10_2_z_up r 9 10)
    (cut10_1_z_up r 9 2)
    (cut10_9_z_up r 9 1)

theorem seed14629 (r : Model) : Yes (asgn r) (seeds 14629) :=
  moveClause r 14629 (sparseMask 0x8b021a021c021e022002220278027a027c027e0328032a032c032e033003860388038a038c0621063406360638063a064c064e065006520988098a098c098e099009960998099a099c09b809ba09bc09be0a4d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq270 r) rfl
  let h5 := pos h (eq271 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1228 r) rfl
  let h10 := pos h (eq1229 r) rfl
  let h11 := pos h (eq1230 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq807 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq405 r) rfl
  let h18 := pos h (eq406 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1222 r) rfl
  let h24 := pos h (eq1223 r) rfl
  let h25 := pos h (eq1224 r) rfl
  let h26 := pos h (eq1225 r) rfl
  let h27 := pos h (eq795 r) rfl
  let h28 := pos h (eq796 r) rfl
  let h29 := pos h (eq797 r) rfl
  let h30 := pos h (eq798 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq453 r) rfl
  let h33 := pos h (eq454 r) rfl
  let h34 := pos h (eq455 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq1245 r) rfl
  let h40 := pos h (eq1246 r) rfl
  let h41 := pos h (eq1247 r) rfl
  let h42 := pos h (eq1248 r) rfl
  fourTest r.q 2 1 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_1_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_5_up r 1 h9 h10 h11 h12)
    (cut2_5_z_10p r 5 h13 h14 h15 h16)
    (cut1_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut1_10_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_5_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 1 5)
    (cut10_1_z_up r 1 2)
    (cut10_5_z_up r 1 10)
    (cut5_2_10_up r 5 h31 h32 h33 h34)
    (cut5_1_10_up r 2 h35 h36 h37 h38)
    (cut5_10_z_up r 10 1 h39 h40 h41 h42)

theorem seed14630 (r : Model) : Yes (asgn r) (seeds 14630) :=
  moveClause r 14630 (sparseMask 0x8f0218021c021e022002220292029402960326032a032c032e033003a003a203a406ff071007120714071607260728072a072c0988098a098c098e099009940998099a099c09c209c409c60a4d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq271 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1229 r) rfl
  let h11 := pos h (eq1230 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq919 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq406 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1222 r) rfl
  let h24 := pos h (eq1223 r) rfl
  let h25 := pos h (eq1224 r) rfl
  let h26 := pos h (eq1225 r) rfl
  let h27 := pos h (eq905 r) rfl
  let h28 := pos h (eq906 r) rfl
  let h29 := pos h (eq907 r) rfl
  let h30 := pos h (eq908 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq467 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 2 1 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_1_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_6_up r 1 h9 h10 h11 h12)
    (cut2_6_z_10p r 6 h13 h14 h15 h16)
    (cut1_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut1_10_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_6_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 1 6)
    (cut10_1_z_up r 1 2)
    (cut10_6_z_up r 1 10)
    (cut6_2_10_up r 6 h31 h32 h33)
    (cut6_1_10_up r 2 h34 h35 h36)
    (cut6_10_z_up r 10 1 h37 h38 h39)

theorem seed14631 (r : Model) : Yes (asgn r) (seeds 14631) :=
  moveClause r 14631 (sparseMask 0x930218021a021e0220022202aa02ac03260328032c032e033003b803ba07c707d607d807da07dc07ea07ec07ee07f00988098a098c098e099009940996099a099c09ca09cc0a4d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq272 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1228 r) rfl
  let h11 := pos h (eq1230 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1015 r) rfl
  let h15 := pos h (eq1016 r) rfl
  let h16 := pos h (eq1017 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1222 r) rfl
  let h24 := pos h (eq1223 r) rfl
  let h25 := pos h (eq1224 r) rfl
  let h26 := pos h (eq1225 r) rfl
  let h27 := pos h (eq1004 r) rfl
  let h28 := pos h (eq1005 r) rfl
  let h29 := pos h (eq1006 r) rfl
  let h30 := pos h (eq1007 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 2 1 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_1_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_7_up r 1 h9 h10 h11 h12)
    (cut2_7_z_10p r 7 h13 h14 h15 h16)
    (cut1_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut1_10_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_7_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 1 7)
    (cut10_1_z_up r 1 2)
    (cut10_7_z_up r 1 10)
    (cut7_2_10_up r 7 h31 h32)
    (cut7_1_10_up r 2 h33 h34)
    (cut7_10_z_up r 10 1 h35 h36)

theorem seed14632 (r : Model) : Yes (asgn r) (seeds 14632) :=
  moveClause r 14632 (sparseMask 0x970218021a021c0220022202c003260328032a032e033003ce087908860888088a088c0898089a089c089e0988098a098c098e0990099409960998099c09d00a4d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq273 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1228 r) rfl
  let h11 := pos h (eq1229 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1102 r) rfl
  let h15 := pos h (eq1103 r) rfl
  let h16 := pos h (eq1104 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1222 r) rfl
  let h24 := pos h (eq1223 r) rfl
  let h25 := pos h (eq1224 r) rfl
  let h26 := pos h (eq1225 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1094 r) rfl
  let h30 := pos h (eq1095 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq353 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 2 1 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_1_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_8_up r 1 h9 h10 h11 h12)
    (cut2_8_z_10p r 8 h13 h14 h15 h16)
    (cut1_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut1_10_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_8_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 1 8)
    (cut10_1_z_up r 1 2)
    (cut10_8_z_up r 1 10)
    (cut8_2_10_up r 8 h31)
    (cut8_1_10_up r 2 h32)
    (cut8_10_z_up r 10 1 h33)

theorem seed14633 (r : Model) : Yes (asgn r) (seeds 14633) :=
  moveClause r 14633 (sparseMask 0x9b0218021a021c021e022203260328032a032c0330090f0918091a091c091e09260928092a092c0988098a098c098e0990099409960998099a0a4d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1329 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq269 r) rfl
  let h5 := pos h (eq270 r) rfl
  let h6 := pos h (eq271 r) rfl
  let h7 := pos h (eq272 r) rfl
  let h8 := pos h (eq274 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1228 r) rfl
  let h11 := pos h (eq1229 r) rfl
  let h12 := pos h (eq1230 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1173 r) rfl
  let h15 := pos h (eq1174 r) rfl
  let h16 := pos h (eq1175 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq405 r) rfl
  let h19 := pos h (eq406 r) rfl
  let h20 := pos h (eq407 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1222 r) rfl
  let h24 := pos h (eq1223 r) rfl
  let h25 := pos h (eq1224 r) rfl
  let h26 := pos h (eq1225 r) rfl
  let h27 := pos h (eq1165 r) rfl
  let h28 := pos h (eq1166 r) rfl
  let h29 := pos h (eq1167 r) rfl
  let h30 := pos h (eq1168 r) rfl
  fourTest r.q 2 1 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_1_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_9_up r 1 h9 h10 h11 h12)
    (cut2_9_z_10p r 9 h13 h14 h15 h16)
    (cut1_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut1_10_z_up r 2 1 h22 h23 h24 h25 h26)
    (cut1_9_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 1 9)
    (cut10_1_z_up r 1 2)
    (cut10_9_z_up r 1 10)
    (cut9_2_10_up r 9)
    (cut9_1_10_up r 2)
    (cut9_10_z_up r 10 1)

theorem seed14634 (r : Model) : Yes (asgn r) (seeds 14634) :=
  moveClause r 14634 (sparseMask 0x8b00920096009a009e00a200c800cc00d000d400d800dc01340138013c0140014402fc03020308030e0314034a034c034e0350035203860388038a038c038e0404040a04100416041c04220452045404560458045a048e0490049204940496060c06120618061e0624064c064e065006520654066406660668066a066c09e90a6d0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq554 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq76 r) rfl
  let h11 := pos h (eq78 r) rfl
  let h12 := pos h (eq80 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq810 r) rfl
  let h18 := pos h (eq811 r) rfl
  let h19 := pos h (eq422 r) rfl
  let h20 := pos h (eq423 r) rfl
  let h21 := pos h (eq424 r) rfl
  let h22 := pos h (eq425 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq101 r) rfl
  let h25 := pos h (eq103 r) rfl
  let h26 := pos h (eq105 r) rfl
  let h27 := pos h (eq107 r) rfl
  let h28 := pos h (eq109 r) rfl
  let h29 := pos h (eq111 r) rfl
  let h30 := pos h (eq819 r) rfl
  let h31 := pos h (eq820 r) rfl
  let h32 := pos h (eq821 r) rfl
  let h33 := pos h (eq822 r) rfl
  let h34 := pos h (eq823 r) rfl
  let h35 := pos h (eq383 r) rfl
  let h36 := pos h (eq386 r) rfl
  let h37 := pos h (eq389 r) rfl
  let h38 := pos h (eq392 r) rfl
  let h39 := pos h (eq395 r) rfl
  let h40 := pos h (eq515 r) rfl
  let h41 := pos h (eq518 r) rfl
  let h42 := pos h (eq521 r) rfl
  let h43 := pos h (eq524 r) rfl
  let h44 := pos h (eq527 r) rfl
  let h45 := pos h (eq530 r) rfl
  let h46 := pos h (eq775 r) rfl
  let h47 := pos h (eq778 r) rfl
  let h48 := pos h (eq781 r) rfl
  let h49 := pos h (eq784 r) rfl
  let h50 := pos h (eq787 r) rfl
  let h51 := pos h (eq452 r) rfl
  let h52 := pos h (eq453 r) rfl
  let h53 := pos h (eq454 r) rfl
  let h54 := pos h (eq455 r) rfl
  let h55 := pos h (eq456 r) rfl
  let h56 := pos h (eq584 r) rfl
  let h57 := pos h (eq585 r) rfl
  let h58 := pos h (eq586 r) rfl
  let h59 := pos h (eq587 r) rfl
  let h60 := pos h (eq588 r) rfl
  let h61 := pos h (eq155 r) rfl
  let h62 := pos h (eq157 r) rfl
  let h63 := pos h (eq159 r) rfl
  let h64 := pos h (eq161 r) rfl
  let h65 := pos h (eq163 r) rfl
  fourTest r.q 2 3 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_5_up r 3 h9 h10 h11 h12 h13)
    (cut2_5_z_up r 5 0 h14 h15 h16 h17 h18)
    (cut3_2_z_5p r 2 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_5_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_5p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut0_5_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut5_2_z_up r 0 5 h51 h52 h53 h54 h55)
    (cut5_3_z_up r 0 2 h56 h57 h58 h59 h60)
    (cut5_0_z_up r 0 3 h61 h62 h63 h64 h65)

theorem seed14635 (r : Model) : Yes (asgn r) (seeds 14635) :=
  moveClause r 14635 (sparseMask 0x8e008f0096009a009e00a200c800cc00d000d400d800dc016001640168016c02f603020308030e03140348034c034e0350035203a003a203a403a60404040a04100416041c04220450045404560458045a04a804aa04ac04ae06ea06f006f606fc070207260728072a072c072e073c073e07400742074409e90a6d0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq76 r) rfl
  let h11 := pos h (eq78 r) rfl
  let h12 := pos h (eq80 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq916 r) rfl
  let h15 := pos h (eq917 r) rfl
  let h16 := pos h (eq918 r) rfl
  let h17 := pos h (eq919 r) rfl
  let h18 := pos h (eq920 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq423 r) rfl
  let h21 := pos h (eq424 r) rfl
  let h22 := pos h (eq425 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq101 r) rfl
  let h25 := pos h (eq103 r) rfl
  let h26 := pos h (eq105 r) rfl
  let h27 := pos h (eq107 r) rfl
  let h28 := pos h (eq109 r) rfl
  let h29 := pos h (eq111 r) rfl
  let h30 := pos h (eq927 r) rfl
  let h31 := pos h (eq928 r) rfl
  let h32 := pos h (eq929 r) rfl
  let h33 := pos h (eq930 r) rfl
  let h34 := pos h (eq931 r) rfl
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq386 r) rfl
  let h37 := pos h (eq389 r) rfl
  let h38 := pos h (eq392 r) rfl
  let h39 := pos h (eq395 r) rfl
  let h40 := pos h (eq515 r) rfl
  let h41 := pos h (eq518 r) rfl
  let h42 := pos h (eq521 r) rfl
  let h43 := pos h (eq524 r) rfl
  let h44 := pos h (eq527 r) rfl
  let h45 := pos h (eq530 r) rfl
  let h46 := pos h (eq886 r) rfl
  let h47 := pos h (eq889 r) rfl
  let h48 := pos h (eq892 r) rfl
  let h49 := pos h (eq895 r) rfl
  let h50 := pos h (eq898 r) rfl
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  let h55 := pos h (eq597 r) rfl
  let h56 := pos h (eq598 r) rfl
  let h57 := pos h (eq599 r) rfl
  let h58 := pos h (eq600 r) rfl
  let h59 := pos h (eq177 r) rfl
  let h60 := pos h (eq179 r) rfl
  let h61 := pos h (eq181 r) rfl
  let h62 := pos h (eq183 r) rfl
  fourTest r.q 2 3 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_6_up r 3 h9 h10 h11 h12 h13)
    (cut2_6_z_up r 6 0 h14 h15 h16 h17 h18)
    (cut3_2_z_6p r 2 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_6_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_6p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut0_6_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut6_2_z_up r 0 6 h51 h52 h53 h54)
    (cut6_3_z_up r 0 2 h55 h56 h57 h58)
    (cut6_0_z_up r 0 3 h59 h60 h61 h62)

theorem seed14636 (r : Model) : Yes (asgn r) (seeds 14636) :=
  moveClause r 14636 (sparseMask 0x8e00920093009a009e00a200c800cc00d000d400d800dc0186018a018e02f602fc0308030e03140348034a034e0350035203b803ba03bc0404040a04100416041c04220450045204560458045a04c004c204c407b407b807be07c407ca07ea07ec07ee07f007f207fe080008020804080609e90a6d0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq74 r) rfl
  let h11 := pos h (eq78 r) rfl
  let h12 := pos h (eq80 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq1014 r) rfl
  let h15 := pos h (eq1015 r) rfl
  let h16 := pos h (eq1016 r) rfl
  let h17 := pos h (eq1017 r) rfl
  let h18 := pos h (eq1018 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq424 r) rfl
  let h22 := pos h (eq425 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq101 r) rfl
  let h25 := pos h (eq103 r) rfl
  let h26 := pos h (eq105 r) rfl
  let h27 := pos h (eq107 r) rfl
  let h28 := pos h (eq109 r) rfl
  let h29 := pos h (eq111 r) rfl
  let h30 := pos h (eq1024 r) rfl
  let h31 := pos h (eq1025 r) rfl
  let h32 := pos h (eq1026 r) rfl
  let h33 := pos h (eq1027 r) rfl
  let h34 := pos h (eq1028 r) rfl
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq383 r) rfl
  let h37 := pos h (eq389 r) rfl
  let h38 := pos h (eq392 r) rfl
  let h39 := pos h (eq395 r) rfl
  let h40 := pos h (eq515 r) rfl
  let h41 := pos h (eq518 r) rfl
  let h42 := pos h (eq521 r) rfl
  let h43 := pos h (eq524 r) rfl
  let h44 := pos h (eq527 r) rfl
  let h45 := pos h (eq530 r) rfl
  let h46 := pos h (eq987 r) rfl
  let h47 := pos h (eq989 r) rfl
  let h48 := pos h (eq992 r) rfl
  let h49 := pos h (eq995 r) rfl
  let h50 := pos h (eq998 r) rfl
  let h51 := pos h (eq477 r) rfl
  let h52 := pos h (eq478 r) rfl
  let h53 := pos h (eq479 r) rfl
  let h54 := pos h (eq609 r) rfl
  let h55 := pos h (eq610 r) rfl
  let h56 := pos h (eq611 r) rfl
  let h57 := pos h (eq196 r) rfl
  let h58 := pos h (eq198 r) rfl
  let h59 := pos h (eq200 r) rfl
  fourTest r.q 2 3 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_7_up r 3 h9 h10 h11 h12 h13)
    (cut2_7_z_up r 7 0 h14 h15 h16 h17 h18)
    (cut3_2_z_7p r 2 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_7_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_7p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut0_7_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut7_2_z_up r 0 7 h51 h52 h53)
    (cut7_3_z_up r 0 2 h54 h55 h56)
    (cut7_0_z_up r 0 3 h57 h58 h59)

theorem seed14637 (r : Model) : Yes (asgn r) (seeds 14637) :=
  moveClause r 14637 (sparseMask 0x8e009200960097009e00a200c800cc00d000d400d800dc01a601aa02f602fc0302030e03140348034a034c0350035203ce03d00404040a04100416041c04220450045204540458045a04d604d80868086c08700876087c0898089a089c089e08a008aa08ac08ae08b008b209e90a6d0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq74 r) rfl
  let h11 := pos h (eq76 r) rfl
  let h12 := pos h (eq80 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq1101 r) rfl
  let h15 := pos h (eq1102 r) rfl
  let h16 := pos h (eq1103 r) rfl
  let h17 := pos h (eq1104 r) rfl
  let h18 := pos h (eq1105 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq425 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq101 r) rfl
  let h25 := pos h (eq103 r) rfl
  let h26 := pos h (eq105 r) rfl
  let h27 := pos h (eq107 r) rfl
  let h28 := pos h (eq109 r) rfl
  let h29 := pos h (eq111 r) rfl
  let h30 := pos h (eq1110 r) rfl
  let h31 := pos h (eq1111 r) rfl
  let h32 := pos h (eq1112 r) rfl
  let h33 := pos h (eq1113 r) rfl
  let h34 := pos h (eq1114 r) rfl
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq383 r) rfl
  let h37 := pos h (eq386 r) rfl
  let h38 := pos h (eq392 r) rfl
  let h39 := pos h (eq395 r) rfl
  let h40 := pos h (eq515 r) rfl
  let h41 := pos h (eq518 r) rfl
  let h42 := pos h (eq521 r) rfl
  let h43 := pos h (eq524 r) rfl
  let h44 := pos h (eq527 r) rfl
  let h45 := pos h (eq530 r) rfl
  let h46 := pos h (eq1077 r) rfl
  let h47 := pos h (eq1079 r) rfl
  let h48 := pos h (eq1081 r) rfl
  let h49 := pos h (eq1084 r) rfl
  let h50 := pos h (eq1087 r) rfl
  let h51 := pos h (eq488 r) rfl
  let h52 := pos h (eq489 r) rfl
  let h53 := pos h (eq620 r) rfl
  let h54 := pos h (eq621 r) rfl
  let h55 := pos h (eq212 r) rfl
  let h56 := pos h (eq214 r) rfl
  fourTest r.q 2 3 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_8_up r 3 h9 h10 h11 h12 h13)
    (cut2_8_z_up r 8 0 h14 h15 h16 h17 h18)
    (cut3_2_z_8p r 2 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_8_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_8p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut0_8_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut8_2_z_up r 0 8 h51 h52)
    (cut8_3_z_up r 0 2 h53 h54)
    (cut8_0_z_up r 0 3 h55 h56)

theorem seed14638 (r : Model) : Yes (asgn r) (seeds 14638) :=
  moveClause r 14638 (sparseMask 0x8e00920096009a009b00a200c800cc00d000d400d800dc01c002f602fc0302030803140348034a034c034e035203e20404040a04100416041c04220450045204540456045a04ea090009040908090c091209260928092a092c092e093409360938093a093c09e90a6d0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq556 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq74 r) rfl
  let h11 := pos h (eq76 r) rfl
  let h12 := pos h (eq78 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq1172 r) rfl
  let h15 := pos h (eq1173 r) rfl
  let h16 := pos h (eq1174 r) rfl
  let h17 := pos h (eq1175 r) rfl
  let h18 := pos h (eq1176 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq424 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq101 r) rfl
  let h25 := pos h (eq103 r) rfl
  let h26 := pos h (eq105 r) rfl
  let h27 := pos h (eq107 r) rfl
  let h28 := pos h (eq109 r) rfl
  let h29 := pos h (eq111 r) rfl
  let h30 := pos h (eq1179 r) rfl
  let h31 := pos h (eq1180 r) rfl
  let h32 := pos h (eq1181 r) rfl
  let h33 := pos h (eq1182 r) rfl
  let h34 := pos h (eq1183 r) rfl
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq383 r) rfl
  let h37 := pos h (eq386 r) rfl
  let h38 := pos h (eq389 r) rfl
  let h39 := pos h (eq395 r) rfl
  let h40 := pos h (eq515 r) rfl
  let h41 := pos h (eq518 r) rfl
  let h42 := pos h (eq521 r) rfl
  let h43 := pos h (eq524 r) rfl
  let h44 := pos h (eq527 r) rfl
  let h45 := pos h (eq530 r) rfl
  let h46 := pos h (eq1153 r) rfl
  let h47 := pos h (eq1155 r) rfl
  let h48 := pos h (eq1157 r) rfl
  let h49 := pos h (eq1159 r) rfl
  let h50 := pos h (eq1162 r) rfl
  let h51 := pos h (eq498 r) rfl
  let h52 := pos h (eq630 r) rfl
  let h53 := pos h (eq225 r) rfl
  fourTest r.q 2 3 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_9_up r 3 h9 h10 h11 h12 h13)
    (cut2_9_z_up r 9 0 h14 h15 h16 h17 h18)
    (cut3_2_z_9p r 2 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_9_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_9p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut0_9_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut9_2_z_up r 0 9 h51)
    (cut9_3_z_up r 0 2 h52)
    (cut9_0_z_up r 0 3 h53)

theorem seed14639 (r : Model) : Yes (asgn r) (seeds 14639) :=
  moveClause r 14639 (sparseMask 0x8e00920096009a009e009f00c800cc00d000d400d800dc02f602fc03020308030e0348034a034c034e03500404040a04100416041c04220450045204540456045809740978097c09800984099409960998099a099c09a009a209a409a609a809e90a6d0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq556 r) rfl
  let h8 := pos h (eq557 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq74 r) rfl
  let h11 := pos h (eq76 r) rfl
  let h12 := pos h (eq78 r) rfl
  let h13 := pos h (eq80 r) rfl
  let h14 := pos h (eq1227 r) rfl
  let h15 := pos h (eq1228 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1230 r) rfl
  let h18 := pos h (eq1231 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq424 r) rfl
  let h23 := pos h (eq425 r) rfl
  let h24 := pos h (eq101 r) rfl
  let h25 := pos h (eq103 r) rfl
  let h26 := pos h (eq105 r) rfl
  let h27 := pos h (eq107 r) rfl
  let h28 := pos h (eq109 r) rfl
  let h29 := pos h (eq111 r) rfl
  let h30 := pos h (eq1233 r) rfl
  let h31 := pos h (eq1234 r) rfl
  let h32 := pos h (eq1235 r) rfl
  let h33 := pos h (eq1236 r) rfl
  let h34 := pos h (eq1237 r) rfl
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq383 r) rfl
  let h37 := pos h (eq386 r) rfl
  let h38 := pos h (eq389 r) rfl
  let h39 := pos h (eq392 r) rfl
  let h40 := pos h (eq515 r) rfl
  let h41 := pos h (eq518 r) rfl
  let h42 := pos h (eq521 r) rfl
  let h43 := pos h (eq524 r) rfl
  let h44 := pos h (eq527 r) rfl
  let h45 := pos h (eq530 r) rfl
  let h46 := pos h (eq1211 r) rfl
  let h47 := pos h (eq1213 r) rfl
  let h48 := pos h (eq1215 r) rfl
  let h49 := pos h (eq1217 r) rfl
  let h50 := pos h (eq1219 r) rfl
  fourTest r.q 2 3 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_10_up r 3 h9 h10 h11 h12 h13)
    (cut2_10_z_up r 10 0 h14 h15 h16 h17 h18)
    (cut3_2_z_10p r 2 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_10_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_10p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut0_10_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut10_2_z_up r 0 10)
    (cut10_3_z_up r 0 2)
    (cut10_0_z_up r 0 3)

theorem seed14640 (r : Model) : Yes (asgn r) (seeds 14640) :=
  moveClause r 14640 (sparseMask 0x8b021a021c021e02200222023a023c023e0240024202440278027a027c027e02800328032a032c032e0330034a034c034e0350035203860388038a038c038e043404360438043a043c043e0452045404560458045a048e0490049204940496063406360638063a063c064c064e065006520654066406660668066a066c0a1d0a6d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq554 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq270 r) rfl
  let h10 := pos h (eq271 r) rfl
  let h11 := pos h (eq272 r) rfl
  let h12 := pos h (eq273 r) rfl
  let h13 := pos h (eq274 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq810 r) rfl
  let h18 := pos h (eq811 r) rfl
  let h19 := pos h (eq422 r) rfl
  let h20 := pos h (eq423 r) rfl
  let h21 := pos h (eq424 r) rfl
  let h22 := pos h (eq425 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq288 r) rfl
  let h27 := pos h (eq289 r) rfl
  let h28 := pos h (eq290 r) rfl
  let h29 := pos h (eq291 r) rfl
  let h30 := pos h (eq819 r) rfl
  let h31 := pos h (eq820 r) rfl
  let h32 := pos h (eq821 r) rfl
  let h33 := pos h (eq822 r) rfl
  let h34 := pos h (eq823 r) rfl
  let h35 := pos h (eq405 r) rfl
  let h36 := pos h (eq406 r) rfl
  let h37 := pos h (eq407 r) rfl
  let h38 := pos h (eq408 r) rfl
  let h39 := pos h (eq409 r) rfl
  let h40 := pos h (eq539 r) rfl
  let h41 := pos h (eq540 r) rfl
  let h42 := pos h (eq541 r) rfl
  let h43 := pos h (eq542 r) rfl
  let h44 := pos h (eq543 r) rfl
  let h45 := pos h (eq544 r) rfl
  let h46 := pos h (eq795 r) rfl
  let h47 := pos h (eq796 r) rfl
  let h48 := pos h (eq797 r) rfl
  let h49 := pos h (eq798 r) rfl
  let h50 := pos h (eq799 r) rfl
  let h51 := pos h (eq452 r) rfl
  let h52 := pos h (eq453 r) rfl
  let h53 := pos h (eq454 r) rfl
  let h54 := pos h (eq455 r) rfl
  let h55 := pos h (eq456 r) rfl
  let h56 := pos h (eq584 r) rfl
  let h57 := pos h (eq585 r) rfl
  let h58 := pos h (eq586 r) rfl
  let h59 := pos h (eq587 r) rfl
  let h60 := pos h (eq588 r) rfl
  let h61 := pos h (eq317 r) rfl
  let h62 := pos h (eq318 r) rfl
  let h63 := pos h (eq319 r) rfl
  let h64 := pos h (eq320 r) rfl
  let h65 := pos h (eq321 r) rfl
  fourTest r.q 2 3 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_5_up r 3 h9 h10 h11 h12 h13)
    (cut2_5_z_up r 5 1 h14 h15 h16 h17 h18)
    (cut3_2_z_5p r 2 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_5_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_5p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut1_5_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut5_2_z_up r 1 5 h51 h52 h53 h54 h55)
    (cut5_3_z_up r 1 2 h56 h57 h58 h59 h60)
    (cut5_1_z_up r 1 3 h61 h62 h63 h64 h65)

theorem seed14641 (r : Model) : Yes (asgn r) (seeds 14641) :=
  moveClause r 14641 (sparseMask 0x8f0218021c021e02200222023a023c023e02400242024402920294029602980326032a032c032e03300348034c034e0350035203a003a203a403a6043404360438043a043c043e0450045404560458045a04a804aa04ac04ae0710071207140716071807260728072a072c072e073c073e0740074207440a2b0a6d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq269 r) rfl
  let h10 := pos h (eq271 r) rfl
  let h11 := pos h (eq272 r) rfl
  let h12 := pos h (eq273 r) rfl
  let h13 := pos h (eq274 r) rfl
  let h14 := pos h (eq916 r) rfl
  let h15 := pos h (eq917 r) rfl
  let h16 := pos h (eq918 r) rfl
  let h17 := pos h (eq919 r) rfl
  let h18 := pos h (eq920 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq423 r) rfl
  let h21 := pos h (eq424 r) rfl
  let h22 := pos h (eq425 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq288 r) rfl
  let h27 := pos h (eq289 r) rfl
  let h28 := pos h (eq290 r) rfl
  let h29 := pos h (eq291 r) rfl
  let h30 := pos h (eq927 r) rfl
  let h31 := pos h (eq928 r) rfl
  let h32 := pos h (eq929 r) rfl
  let h33 := pos h (eq930 r) rfl
  let h34 := pos h (eq931 r) rfl
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq406 r) rfl
  let h37 := pos h (eq407 r) rfl
  let h38 := pos h (eq408 r) rfl
  let h39 := pos h (eq409 r) rfl
  let h40 := pos h (eq539 r) rfl
  let h41 := pos h (eq540 r) rfl
  let h42 := pos h (eq541 r) rfl
  let h43 := pos h (eq542 r) rfl
  let h44 := pos h (eq543 r) rfl
  let h45 := pos h (eq544 r) rfl
  let h46 := pos h (eq905 r) rfl
  let h47 := pos h (eq906 r) rfl
  let h48 := pos h (eq907 r) rfl
  let h49 := pos h (eq908 r) rfl
  let h50 := pos h (eq909 r) rfl
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  let h55 := pos h (eq597 r) rfl
  let h56 := pos h (eq598 r) rfl
  let h57 := pos h (eq599 r) rfl
  let h58 := pos h (eq600 r) rfl
  let h59 := pos h (eq330 r) rfl
  let h60 := pos h (eq331 r) rfl
  let h61 := pos h (eq332 r) rfl
  let h62 := pos h (eq333 r) rfl
  fourTest r.q 2 3 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_6_up r 3 h9 h10 h11 h12 h13)
    (cut2_6_z_up r 6 1 h14 h15 h16 h17 h18)
    (cut3_2_z_6p r 2 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_6_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_6p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut1_6_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut6_2_z_up r 1 6 h51 h52 h53 h54)
    (cut6_3_z_up r 1 2 h55 h56 h57 h58)
    (cut6_1_z_up r 1 3 h59 h60 h61 h62)

theorem seed14642 (r : Model) : Yes (asgn r) (seeds 14642) :=
  moveClause r 14642 (sparseMask 0x930218021a021e02200222023a023c023e02400242024402aa02ac02ae03260328032c032e03300348034a034e0350035203b803ba03bc043404360438043a043c043e0450045204560458045a04c004c204c407d607d807da07dc07de07ea07ec07ee07f007f207fe08000802080408060a370a6d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq269 r) rfl
  let h10 := pos h (eq270 r) rfl
  let h11 := pos h (eq272 r) rfl
  let h12 := pos h (eq273 r) rfl
  let h13 := pos h (eq274 r) rfl
  let h14 := pos h (eq1014 r) rfl
  let h15 := pos h (eq1015 r) rfl
  let h16 := pos h (eq1016 r) rfl
  let h17 := pos h (eq1017 r) rfl
  let h18 := pos h (eq1018 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq424 r) rfl
  let h22 := pos h (eq425 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq288 r) rfl
  let h27 := pos h (eq289 r) rfl
  let h28 := pos h (eq290 r) rfl
  let h29 := pos h (eq291 r) rfl
  let h30 := pos h (eq1024 r) rfl
  let h31 := pos h (eq1025 r) rfl
  let h32 := pos h (eq1026 r) rfl
  let h33 := pos h (eq1027 r) rfl
  let h34 := pos h (eq1028 r) rfl
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq405 r) rfl
  let h37 := pos h (eq407 r) rfl
  let h38 := pos h (eq408 r) rfl
  let h39 := pos h (eq409 r) rfl
  let h40 := pos h (eq539 r) rfl
  let h41 := pos h (eq540 r) rfl
  let h42 := pos h (eq541 r) rfl
  let h43 := pos h (eq542 r) rfl
  let h44 := pos h (eq543 r) rfl
  let h45 := pos h (eq544 r) rfl
  let h46 := pos h (eq1004 r) rfl
  let h47 := pos h (eq1005 r) rfl
  let h48 := pos h (eq1006 r) rfl
  let h49 := pos h (eq1007 r) rfl
  let h50 := pos h (eq1008 r) rfl
  let h51 := pos h (eq477 r) rfl
  let h52 := pos h (eq478 r) rfl
  let h53 := pos h (eq479 r) rfl
  let h54 := pos h (eq609 r) rfl
  let h55 := pos h (eq610 r) rfl
  let h56 := pos h (eq611 r) rfl
  let h57 := pos h (eq342 r) rfl
  let h58 := pos h (eq343 r) rfl
  let h59 := pos h (eq344 r) rfl
  fourTest r.q 2 3 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_7_up r 3 h9 h10 h11 h12 h13)
    (cut2_7_z_up r 7 1 h14 h15 h16 h17 h18)
    (cut3_2_z_7p r 2 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_7_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_7p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut1_7_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut7_2_z_up r 1 7 h51 h52 h53)
    (cut7_3_z_up r 1 2 h54 h55 h56)
    (cut7_1_z_up r 1 3 h57 h58 h59)

theorem seed14643 (r : Model) : Yes (asgn r) (seeds 14643) :=
  moveClause r 14643 (sparseMask 0x970218021a021c02200222023a023c023e02400242024402c002c203260328032a032e03300348034a034c0350035203ce03d0043404360438043a043c043e0450045204540458045a04d604d808860888088a088c088e0898089a089c089e08a008aa08ac08ae08b008b20a410a6d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq269 r) rfl
  let h10 := pos h (eq270 r) rfl
  let h11 := pos h (eq271 r) rfl
  let h12 := pos h (eq273 r) rfl
  let h13 := pos h (eq274 r) rfl
  let h14 := pos h (eq1101 r) rfl
  let h15 := pos h (eq1102 r) rfl
  let h16 := pos h (eq1103 r) rfl
  let h17 := pos h (eq1104 r) rfl
  let h18 := pos h (eq1105 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq425 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq288 r) rfl
  let h27 := pos h (eq289 r) rfl
  let h28 := pos h (eq290 r) rfl
  let h29 := pos h (eq291 r) rfl
  let h30 := pos h (eq1110 r) rfl
  let h31 := pos h (eq1111 r) rfl
  let h32 := pos h (eq1112 r) rfl
  let h33 := pos h (eq1113 r) rfl
  let h34 := pos h (eq1114 r) rfl
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq405 r) rfl
  let h37 := pos h (eq406 r) rfl
  let h38 := pos h (eq408 r) rfl
  let h39 := pos h (eq409 r) rfl
  let h40 := pos h (eq539 r) rfl
  let h41 := pos h (eq540 r) rfl
  let h42 := pos h (eq541 r) rfl
  let h43 := pos h (eq542 r) rfl
  let h44 := pos h (eq543 r) rfl
  let h45 := pos h (eq544 r) rfl
  let h46 := pos h (eq1092 r) rfl
  let h47 := pos h (eq1093 r) rfl
  let h48 := pos h (eq1094 r) rfl
  let h49 := pos h (eq1095 r) rfl
  let h50 := pos h (eq1096 r) rfl
  let h51 := pos h (eq488 r) rfl
  let h52 := pos h (eq489 r) rfl
  let h53 := pos h (eq620 r) rfl
  let h54 := pos h (eq621 r) rfl
  let h55 := pos h (eq353 r) rfl
  let h56 := pos h (eq354 r) rfl
  fourTest r.q 2 3 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_8_up r 3 h9 h10 h11 h12 h13)
    (cut2_8_z_up r 8 1 h14 h15 h16 h17 h18)
    (cut3_2_z_8p r 2 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_8_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_8p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut1_8_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut8_2_z_up r 1 8 h51 h52)
    (cut8_3_z_up r 1 2 h53 h54)
    (cut8_1_z_up r 1 3 h55 h56)

theorem seed14644 (r : Model) : Yes (asgn r) (seeds 14644) :=
  moveClause r 14644 (sparseMask 0x9b0218021a021c021e0222023a023c023e02400242024402d403260328032a032c03300348034a034c034e035203e2043404360438043a043c043e0450045204540456045a04ea0918091a091c091e092009260928092a092c092e093409360938093a093c0a490a6d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq556 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq269 r) rfl
  let h10 := pos h (eq270 r) rfl
  let h11 := pos h (eq271 r) rfl
  let h12 := pos h (eq272 r) rfl
  let h13 := pos h (eq274 r) rfl
  let h14 := pos h (eq1172 r) rfl
  let h15 := pos h (eq1173 r) rfl
  let h16 := pos h (eq1174 r) rfl
  let h17 := pos h (eq1175 r) rfl
  let h18 := pos h (eq1176 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq424 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq288 r) rfl
  let h27 := pos h (eq289 r) rfl
  let h28 := pos h (eq290 r) rfl
  let h29 := pos h (eq291 r) rfl
  let h30 := pos h (eq1179 r) rfl
  let h31 := pos h (eq1180 r) rfl
  let h32 := pos h (eq1181 r) rfl
  let h33 := pos h (eq1182 r) rfl
  let h34 := pos h (eq1183 r) rfl
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq405 r) rfl
  let h37 := pos h (eq406 r) rfl
  let h38 := pos h (eq407 r) rfl
  let h39 := pos h (eq409 r) rfl
  let h40 := pos h (eq539 r) rfl
  let h41 := pos h (eq540 r) rfl
  let h42 := pos h (eq541 r) rfl
  let h43 := pos h (eq542 r) rfl
  let h44 := pos h (eq543 r) rfl
  let h45 := pos h (eq544 r) rfl
  let h46 := pos h (eq1165 r) rfl
  let h47 := pos h (eq1166 r) rfl
  let h48 := pos h (eq1167 r) rfl
  let h49 := pos h (eq1168 r) rfl
  let h50 := pos h (eq1169 r) rfl
  let h51 := pos h (eq498 r) rfl
  let h52 := pos h (eq630 r) rfl
  let h53 := pos h (eq363 r) rfl
  fourTest r.q 2 3 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_9_up r 3 h9 h10 h11 h12 h13)
    (cut2_9_z_up r 9 1 h14 h15 h16 h17 h18)
    (cut3_2_z_9p r 2 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_9_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_9p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut1_9_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut9_2_z_up r 1 9 h51)
    (cut9_3_z_up r 1 2 h52)
    (cut9_1_z_up r 1 3 h53)

theorem seed14645 (r : Model) : Yes (asgn r) (seeds 14645) :=
  moveClause r 14645 (sparseMask 0x9f0218021a021c021e0220023a023c023e02400242024403260328032a032c032e0348034a034c034e0350043404360438043a043c043e045004520454045604580988098a098c098e0990099409960998099a099c09a009a209a409a609a80a4d0a6d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq556 r) rfl
  let h8 := pos h (eq557 r) rfl
  let h9 := pos h (eq269 r) rfl
  let h10 := pos h (eq270 r) rfl
  let h11 := pos h (eq271 r) rfl
  let h12 := pos h (eq272 r) rfl
  let h13 := pos h (eq273 r) rfl
  let h14 := pos h (eq1227 r) rfl
  let h15 := pos h (eq1228 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1230 r) rfl
  let h18 := pos h (eq1231 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq424 r) rfl
  let h23 := pos h (eq425 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq288 r) rfl
  let h27 := pos h (eq289 r) rfl
  let h28 := pos h (eq290 r) rfl
  let h29 := pos h (eq291 r) rfl
  let h30 := pos h (eq1233 r) rfl
  let h31 := pos h (eq1234 r) rfl
  let h32 := pos h (eq1235 r) rfl
  let h33 := pos h (eq1236 r) rfl
  let h34 := pos h (eq1237 r) rfl
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq405 r) rfl
  let h37 := pos h (eq406 r) rfl
  let h38 := pos h (eq407 r) rfl
  let h39 := pos h (eq408 r) rfl
  let h40 := pos h (eq539 r) rfl
  let h41 := pos h (eq540 r) rfl
  let h42 := pos h (eq541 r) rfl
  let h43 := pos h (eq542 r) rfl
  let h44 := pos h (eq543 r) rfl
  let h45 := pos h (eq544 r) rfl
  let h46 := pos h (eq1221 r) rfl
  let h47 := pos h (eq1222 r) rfl
  let h48 := pos h (eq1223 r) rfl
  let h49 := pos h (eq1224 r) rfl
  let h50 := pos h (eq1225 r) rfl
  fourTest r.q 2 3 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_10_up r 3 h9 h10 h11 h12 h13)
    (cut2_10_z_up r 10 1 h14 h15 h16 h17 h18)
    (cut3_2_z_10p r 2 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_10_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_10p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut1_10_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut10_2_z_up r 1 10)
    (cut10_3_z_up r 1 2)
    (cut10_1_z_up r 1 3)

theorem seed14646 (r : Model) : Yes (asgn r) (seeds 14646) :=
  moveClause r 14646 (sparseMask 0x8b034a034c034e03500352036c036e03700372037403860388038a038c038e0452045404560458045a0472047404760478047a047c048e0490049204940496055a055c055e05600562057405760578057a057c057e05900592059405960598064c064e065006520654066406660668066a066c067c067e0680068206840a6d0adf0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq554 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq687 r) rfl
  let h11 := pos h (eq688 r) rfl
  let h12 := pos h (eq689 r) rfl
  let h13 := pos h (eq690 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq810 r) rfl
  let h18 := pos h (eq811 r) rfl
  let h19 := pos h (eq422 r) rfl
  let h20 := pos h (eq423 r) rfl
  let h21 := pos h (eq424 r) rfl
  let h22 := pos h (eq425 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq699 r) rfl
  let h25 := pos h (eq700 r) rfl
  let h26 := pos h (eq701 r) rfl
  let h27 := pos h (eq702 r) rfl
  let h28 := pos h (eq703 r) rfl
  let h29 := pos h (eq704 r) rfl
  let h30 := pos h (eq819 r) rfl
  let h31 := pos h (eq820 r) rfl
  let h32 := pos h (eq821 r) rfl
  let h33 := pos h (eq822 r) rfl
  let h34 := pos h (eq823 r) rfl
  let h35 := pos h (eq439 r) rfl
  let h36 := pos h (eq440 r) rfl
  let h37 := pos h (eq441 r) rfl
  let h38 := pos h (eq442 r) rfl
  let h39 := pos h (eq443 r) rfl
  let h40 := pos h (eq570 r) rfl
  let h41 := pos h (eq571 r) rfl
  let h42 := pos h (eq572 r) rfl
  let h43 := pos h (eq573 r) rfl
  let h44 := pos h (eq574 r) rfl
  let h45 := pos h (eq575 r) rfl
  let h46 := pos h (eq831 r) rfl
  let h47 := pos h (eq832 r) rfl
  let h48 := pos h (eq833 r) rfl
  let h49 := pos h (eq834 r) rfl
  let h50 := pos h (eq835 r) rfl
  let h51 := pos h (eq452 r) rfl
  let h52 := pos h (eq453 r) rfl
  let h53 := pos h (eq454 r) rfl
  let h54 := pos h (eq455 r) rfl
  let h55 := pos h (eq456 r) rfl
  let h56 := pos h (eq584 r) rfl
  let h57 := pos h (eq585 r) rfl
  let h58 := pos h (eq586 r) rfl
  let h59 := pos h (eq587 r) rfl
  let h60 := pos h (eq588 r) rfl
  let h61 := pos h (eq713 r) rfl
  let h62 := pos h (eq714 r) rfl
  let h63 := pos h (eq715 r) rfl
  let h64 := pos h (eq716 r) rfl
  let h65 := pos h (eq717 r) rfl
  fourTest r.q 2 3 4 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_5_up r 3 h9 h10 h11 h12 h13)
    (cut2_5_z_up r 5 4 h14 h15 h16 h17 h18)
    (cut3_2_z_5p r 2 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_5_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_5p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut4_5_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut5_2_z_up r 4 5 h51 h52 h53 h54 h55)
    (cut5_3_z_up r 4 2 h56 h57 h58 h59 h60)
    (cut5_4_z_up r 4 3 h61 h62 h63 h64 h65)

theorem seed14647 (r : Model) : Yes (asgn r) (seeds 14647) :=
  moveClause r 14647 (sparseMask 0x8f0348034c034e03500352036a036e03700372037403a003a203a403a60450045404560458045a0472047404760478047a047c04a804aa04ac04ae0558055c055e05600562057405760578057a057c057e05aa05ac05ae05b007260728072a072c072e073c073e0740074207440752075407560758075a0a6d0adf0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq685 r) rfl
  let h10 := pos h (eq687 r) rfl
  let h11 := pos h (eq688 r) rfl
  let h12 := pos h (eq689 r) rfl
  let h13 := pos h (eq690 r) rfl
  let h14 := pos h (eq916 r) rfl
  let h15 := pos h (eq917 r) rfl
  let h16 := pos h (eq918 r) rfl
  let h17 := pos h (eq919 r) rfl
  let h18 := pos h (eq920 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq423 r) rfl
  let h21 := pos h (eq424 r) rfl
  let h22 := pos h (eq425 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq699 r) rfl
  let h25 := pos h (eq700 r) rfl
  let h26 := pos h (eq701 r) rfl
  let h27 := pos h (eq702 r) rfl
  let h28 := pos h (eq703 r) rfl
  let h29 := pos h (eq704 r) rfl
  let h30 := pos h (eq927 r) rfl
  let h31 := pos h (eq928 r) rfl
  let h32 := pos h (eq929 r) rfl
  let h33 := pos h (eq930 r) rfl
  let h34 := pos h (eq931 r) rfl
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq440 r) rfl
  let h37 := pos h (eq441 r) rfl
  let h38 := pos h (eq442 r) rfl
  let h39 := pos h (eq443 r) rfl
  let h40 := pos h (eq570 r) rfl
  let h41 := pos h (eq571 r) rfl
  let h42 := pos h (eq572 r) rfl
  let h43 := pos h (eq573 r) rfl
  let h44 := pos h (eq574 r) rfl
  let h45 := pos h (eq575 r) rfl
  let h46 := pos h (eq938 r) rfl
  let h47 := pos h (eq939 r) rfl
  let h48 := pos h (eq940 r) rfl
  let h49 := pos h (eq941 r) rfl
  let h50 := pos h (eq942 r) rfl
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  let h55 := pos h (eq597 r) rfl
  let h56 := pos h (eq598 r) rfl
  let h57 := pos h (eq599 r) rfl
  let h58 := pos h (eq600 r) rfl
  let h59 := pos h (eq726 r) rfl
  let h60 := pos h (eq727 r) rfl
  let h61 := pos h (eq728 r) rfl
  let h62 := pos h (eq729 r) rfl
  fourTest r.q 2 3 4 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_6_up r 3 h9 h10 h11 h12 h13)
    (cut2_6_z_up r 6 4 h14 h15 h16 h17 h18)
    (cut3_2_z_6p r 2 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_6_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_6p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut4_6_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut6_2_z_up r 4 6 h51 h52 h53 h54)
    (cut6_3_z_up r 4 2 h55 h56 h57 h58)
    (cut6_4_z_up r 4 3 h59 h60 h61 h62)

theorem seed14648 (r : Model) : Yes (asgn r) (seeds 14648) :=
  moveClause r 14648 (sparseMask 0x930348034a034e03500352036a036c03700372037403b803ba03bc0450045204560458045a0472047404760478047a047c04c004c204c40558055a055e05600562057405760578057a057c057e05c205c405c607ea07ec07ee07f007f207fe08000802080408060812081408160818081a0a6d0adf0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq685 r) rfl
  let h10 := pos h (eq686 r) rfl
  let h11 := pos h (eq688 r) rfl
  let h12 := pos h (eq689 r) rfl
  let h13 := pos h (eq690 r) rfl
  let h14 := pos h (eq1014 r) rfl
  let h15 := pos h (eq1015 r) rfl
  let h16 := pos h (eq1016 r) rfl
  let h17 := pos h (eq1017 r) rfl
  let h18 := pos h (eq1018 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq424 r) rfl
  let h22 := pos h (eq425 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq699 r) rfl
  let h25 := pos h (eq700 r) rfl
  let h26 := pos h (eq701 r) rfl
  let h27 := pos h (eq702 r) rfl
  let h28 := pos h (eq703 r) rfl
  let h29 := pos h (eq704 r) rfl
  let h30 := pos h (eq1024 r) rfl
  let h31 := pos h (eq1025 r) rfl
  let h32 := pos h (eq1026 r) rfl
  let h33 := pos h (eq1027 r) rfl
  let h34 := pos h (eq1028 r) rfl
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq439 r) rfl
  let h37 := pos h (eq441 r) rfl
  let h38 := pos h (eq442 r) rfl
  let h39 := pos h (eq443 r) rfl
  let h40 := pos h (eq570 r) rfl
  let h41 := pos h (eq571 r) rfl
  let h42 := pos h (eq572 r) rfl
  let h43 := pos h (eq573 r) rfl
  let h44 := pos h (eq574 r) rfl
  let h45 := pos h (eq575 r) rfl
  let h46 := pos h (eq1034 r) rfl
  let h47 := pos h (eq1035 r) rfl
  let h48 := pos h (eq1036 r) rfl
  let h49 := pos h (eq1037 r) rfl
  let h50 := pos h (eq1038 r) rfl
  let h51 := pos h (eq477 r) rfl
  let h52 := pos h (eq478 r) rfl
  let h53 := pos h (eq479 r) rfl
  let h54 := pos h (eq609 r) rfl
  let h55 := pos h (eq610 r) rfl
  let h56 := pos h (eq611 r) rfl
  let h57 := pos h (eq738 r) rfl
  let h58 := pos h (eq739 r) rfl
  let h59 := pos h (eq740 r) rfl
  fourTest r.q 2 3 4 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_7_up r 3 h9 h10 h11 h12 h13)
    (cut2_7_z_up r 7 4 h14 h15 h16 h17 h18)
    (cut3_2_z_7p r 2 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_7_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_7p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut4_7_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut7_2_z_up r 4 7 h51 h52 h53)
    (cut7_3_z_up r 4 2 h54 h55 h56)
    (cut7_4_z_up r 4 3 h57 h58 h59)

theorem seed14649 (r : Model) : Yes (asgn r) (seeds 14649) :=
  moveClause r 14649 (sparseMask 0x970348034a034c03500352036a036c036e0372037403ce03d00450045204540458045a0472047404760478047a047c04d604d80558055a055c05600562057405760578057a057c057e05d805da0898089a089c089e08a008aa08ac08ae08b008b208bc08be08c008c208c40a6d0adf0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq685 r) rfl
  let h10 := pos h (eq686 r) rfl
  let h11 := pos h (eq687 r) rfl
  let h12 := pos h (eq689 r) rfl
  let h13 := pos h (eq690 r) rfl
  let h14 := pos h (eq1101 r) rfl
  let h15 := pos h (eq1102 r) rfl
  let h16 := pos h (eq1103 r) rfl
  let h17 := pos h (eq1104 r) rfl
  let h18 := pos h (eq1105 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq425 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq699 r) rfl
  let h25 := pos h (eq700 r) rfl
  let h26 := pos h (eq701 r) rfl
  let h27 := pos h (eq702 r) rfl
  let h28 := pos h (eq703 r) rfl
  let h29 := pos h (eq704 r) rfl
  let h30 := pos h (eq1110 r) rfl
  let h31 := pos h (eq1111 r) rfl
  let h32 := pos h (eq1112 r) rfl
  let h33 := pos h (eq1113 r) rfl
  let h34 := pos h (eq1114 r) rfl
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq439 r) rfl
  let h37 := pos h (eq440 r) rfl
  let h38 := pos h (eq442 r) rfl
  let h39 := pos h (eq443 r) rfl
  let h40 := pos h (eq570 r) rfl
  let h41 := pos h (eq571 r) rfl
  let h42 := pos h (eq572 r) rfl
  let h43 := pos h (eq573 r) rfl
  let h44 := pos h (eq574 r) rfl
  let h45 := pos h (eq575 r) rfl
  let h46 := pos h (eq1119 r) rfl
  let h47 := pos h (eq1120 r) rfl
  let h48 := pos h (eq1121 r) rfl
  let h49 := pos h (eq1122 r) rfl
  let h50 := pos h (eq1123 r) rfl
  let h51 := pos h (eq488 r) rfl
  let h52 := pos h (eq489 r) rfl
  let h53 := pos h (eq620 r) rfl
  let h54 := pos h (eq621 r) rfl
  let h55 := pos h (eq749 r) rfl
  let h56 := pos h (eq750 r) rfl
  fourTest r.q 2 3 4 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_8_up r 3 h9 h10 h11 h12 h13)
    (cut2_8_z_up r 8 4 h14 h15 h16 h17 h18)
    (cut3_2_z_8p r 2 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_8_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_8p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut4_8_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut8_2_z_up r 4 8 h51 h52)
    (cut8_3_z_up r 4 2 h53 h54)
    (cut8_4_z_up r 4 3 h55 h56)

theorem seed14650 (r : Model) : Yes (asgn r) (seeds 14650) :=
  moveClause r 14650 (sparseMask 0x9b0348034a034c034e0352036a036c036e0370037403e20450045204540456045a0472047404760478047a047c04ea0558055a055c055e0562057405760578057a057c057e05ec09260928092a092c092e093409360938093a093c0942094409460948094a0a6d0adf0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq556 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq685 r) rfl
  let h10 := pos h (eq686 r) rfl
  let h11 := pos h (eq687 r) rfl
  let h12 := pos h (eq688 r) rfl
  let h13 := pos h (eq690 r) rfl
  let h14 := pos h (eq1172 r) rfl
  let h15 := pos h (eq1173 r) rfl
  let h16 := pos h (eq1174 r) rfl
  let h17 := pos h (eq1175 r) rfl
  let h18 := pos h (eq1176 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq424 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq699 r) rfl
  let h25 := pos h (eq700 r) rfl
  let h26 := pos h (eq701 r) rfl
  let h27 := pos h (eq702 r) rfl
  let h28 := pos h (eq703 r) rfl
  let h29 := pos h (eq704 r) rfl
  let h30 := pos h (eq1179 r) rfl
  let h31 := pos h (eq1180 r) rfl
  let h32 := pos h (eq1181 r) rfl
  let h33 := pos h (eq1182 r) rfl
  let h34 := pos h (eq1183 r) rfl
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq439 r) rfl
  let h37 := pos h (eq440 r) rfl
  let h38 := pos h (eq441 r) rfl
  let h39 := pos h (eq443 r) rfl
  let h40 := pos h (eq570 r) rfl
  let h41 := pos h (eq571 r) rfl
  let h42 := pos h (eq572 r) rfl
  let h43 := pos h (eq573 r) rfl
  let h44 := pos h (eq574 r) rfl
  let h45 := pos h (eq575 r) rfl
  let h46 := pos h (eq1186 r) rfl
  let h47 := pos h (eq1187 r) rfl
  let h48 := pos h (eq1188 r) rfl
  let h49 := pos h (eq1189 r) rfl
  let h50 := pos h (eq1190 r) rfl
  let h51 := pos h (eq498 r) rfl
  let h52 := pos h (eq630 r) rfl
  let h53 := pos h (eq759 r) rfl
  fourTest r.q 2 3 4 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_9_up r 3 h9 h10 h11 h12 h13)
    (cut2_9_z_up r 9 4 h14 h15 h16 h17 h18)
    (cut3_2_z_9p r 2 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_9_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_9p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut4_9_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut9_2_z_up r 4 9 h51)
    (cut9_3_z_up r 4 2 h52)
    (cut9_4_z_up r 4 3 h53)

theorem seed14651 (r : Model) : Yes (asgn r) (seeds 14651) :=
  moveClause r 14651 (sparseMask 0x9f0348034a034c034e0350036a036c036e03700372045004520454045604580472047404760478047a047c0558055a055c055e0560057405760578057a057c057e099409960998099a099c09a009a209a409a609a809ac09ae09b009b209b40a6d0adf0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq556 r) rfl
  let h8 := pos h (eq557 r) rfl
  let h9 := pos h (eq685 r) rfl
  let h10 := pos h (eq686 r) rfl
  let h11 := pos h (eq687 r) rfl
  let h12 := pos h (eq688 r) rfl
  let h13 := pos h (eq689 r) rfl
  let h14 := pos h (eq1227 r) rfl
  let h15 := pos h (eq1228 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1230 r) rfl
  let h18 := pos h (eq1231 r) rfl
  let h19 := pos h (eq421 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq424 r) rfl
  let h23 := pos h (eq425 r) rfl
  let h24 := pos h (eq699 r) rfl
  let h25 := pos h (eq700 r) rfl
  let h26 := pos h (eq701 r) rfl
  let h27 := pos h (eq702 r) rfl
  let h28 := pos h (eq703 r) rfl
  let h29 := pos h (eq704 r) rfl
  let h30 := pos h (eq1233 r) rfl
  let h31 := pos h (eq1234 r) rfl
  let h32 := pos h (eq1235 r) rfl
  let h33 := pos h (eq1236 r) rfl
  let h34 := pos h (eq1237 r) rfl
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq439 r) rfl
  let h37 := pos h (eq440 r) rfl
  let h38 := pos h (eq441 r) rfl
  let h39 := pos h (eq442 r) rfl
  let h40 := pos h (eq570 r) rfl
  let h41 := pos h (eq571 r) rfl
  let h42 := pos h (eq572 r) rfl
  let h43 := pos h (eq573 r) rfl
  let h44 := pos h (eq574 r) rfl
  let h45 := pos h (eq575 r) rfl
  let h46 := pos h (eq1239 r) rfl
  let h47 := pos h (eq1240 r) rfl
  let h48 := pos h (eq1241 r) rfl
  let h49 := pos h (eq1242 r) rfl
  let h50 := pos h (eq1243 r) rfl
  fourTest r.q 2 3 4 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_10_up r 3 h9 h10 h11 h12 h13)
    (cut2_10_z_up r 10 4 h14 h15 h16 h17 h18)
    (cut3_2_z_10p r 2 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 2 3 h24 h25 h26 h27 h28 h29)
    (cut3_10_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_10p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 2 h40 h41 h42 h43 h44 h45)
    (cut4_10_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut10_2_z_up r 4 10)
    (cut10_3_z_up r 4 2)
    (cut10_4_z_up r 4 3)

theorem seed14652 (r : Model) : Yes (asgn r) (seeds 14652) :=
  moveClause r 14652 (sparseMask 0x8f0348034c034e035003520388038a038c038e03a003a203a403a60450045404560458045a048e049004920494049604a804aa04ac04ae064e065006520654066406660668066a066c069406960698069a06e70728072a072c072e073e0740074207440768076a076c076e0a6d0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq808 r) rfl
  let h10 := pos h (eq809 r) rfl
  let h11 := pos h (eq810 r) rfl
  let h12 := pos h (eq811 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq930 r) rfl
  let h30 := pos h (eq931 r) rfl
  let h31 := pos h (eq453 r) rfl
  let h32 := pos h (eq454 r) rfl
  let h33 := pos h (eq455 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq949 r) rfl
  let h41 := pos h (eq950 r) rfl
  let h42 := pos h (eq951 r) rfl
  let h43 := pos h (eq952 r) rfl
  let h44 := pos h (eq465 r) rfl
  let h45 := pos h (eq466 r) rfl
  let h46 := pos h (eq467 r) rfl
  let h47 := pos h (eq468 r) rfl
  let h48 := pos h (eq597 r) rfl
  let h49 := pos h (eq598 r) rfl
  let h50 := pos h (eq599 r) rfl
  let h51 := pos h (eq600 r) rfl
  let h52 := pos h (eq843 r) rfl
  let h53 := pos h (eq844 r) rfl
  let h54 := pos h (eq845 r) rfl
  let h55 := pos h (eq846 r) rfl
  fourTest r.q 2 3 5 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_6_up r 3 h9 h10 h11 h12)
    (cut2_6_z_5p r 6 h13 h14 h15 h16)
    (cut3_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_6_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_6p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 2 h35 h36 h37 h38 h39)
    (cut5_6_z_up r 3 5 h40 h41 h42 h43)
    (cut6_2_z_up r 5 6 h44 h45 h46 h47)
    (cut6_3_z_up r 5 2 h48 h49 h50 h51)
    (cut6_5_z_up r 5 3 h52 h53 h54 h55)

theorem seed14653 (r : Model) : Yes (asgn r) (seeds 14653) :=
  moveClause r 14653 (sparseMask 0x930348034a034e035003520386038a038c038e03b803ba03bc0450045204560458045a048e049004920494049604c004c204c4064c065006520654066406660668066a066c06aa06ac06ae07b107ec07ee07f007f2080008020804080608260828082a082c0a6d0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq807 r) rfl
  let h10 := pos h (eq809 r) rfl
  let h11 := pos h (eq810 r) rfl
  let h12 := pos h (eq811 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq1025 r) rfl
  let h28 := pos h (eq1026 r) rfl
  let h29 := pos h (eq1027 r) rfl
  let h30 := pos h (eq1028 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq454 r) rfl
  let h33 := pos h (eq455 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq1044 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  let h44 := pos h (eq477 r) rfl
  let h45 := pos h (eq478 r) rfl
  let h46 := pos h (eq479 r) rfl
  let h47 := pos h (eq609 r) rfl
  let h48 := pos h (eq610 r) rfl
  let h49 := pos h (eq611 r) rfl
  let h50 := pos h (eq854 r) rfl
  let h51 := pos h (eq855 r) rfl
  let h52 := pos h (eq856 r) rfl
  fourTest r.q 2 3 5 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_7_up r 3 h9 h10 h11 h12)
    (cut2_7_z_5p r 7 h13 h14 h15 h16)
    (cut3_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_7_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_7p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 2 h35 h36 h37 h38 h39)
    (cut5_7_z_up r 3 5 h40 h41 h42 h43)
    (cut7_2_z_up r 5 7 h44 h45 h46)
    (cut7_3_z_up r 5 2 h47 h48 h49)
    (cut7_5_z_up r 5 3 h50 h51 h52)

theorem seed14654 (r : Model) : Yes (asgn r) (seeds 14654) :=
  moveClause r 14654 (sparseMask 0x970348034a034c0350035203860388038c038e03ce03d00450045204540458045a048e049004920494049604d604d8064c064e06520654066406660668066a066c06be06c00865089a089c089e08a008ac08ae08b008b208ce08d008d208d40a6d0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq807 r) rfl
  let h10 := pos h (eq808 r) rfl
  let h11 := pos h (eq810 r) rfl
  let h12 := pos h (eq811 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq1111 r) rfl
  let h28 := pos h (eq1112 r) rfl
  let h29 := pos h (eq1113 r) rfl
  let h30 := pos h (eq1114 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq453 r) rfl
  let h33 := pos h (eq455 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq488 r) rfl
  let h45 := pos h (eq489 r) rfl
  let h46 := pos h (eq620 r) rfl
  let h47 := pos h (eq621 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 2 3 5 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_8_up r 3 h9 h10 h11 h12)
    (cut2_8_z_5p r 8 h13 h14 h15 h16)
    (cut3_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_8_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_8p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 2 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 3 5 h40 h41 h42 h43)
    (cut8_2_z_up r 5 8 h44 h45)
    (cut8_3_z_up r 5 2 h46 h47)
    (cut8_5_z_up r 5 3 h48 h49)

theorem seed14655 (r : Model) : Yes (asgn r) (seeds 14655) :=
  moveClause r 14655 (sparseMask 0x9b0348034a034c034e035203860388038a038e03e20450045204540456045a048e049004920494049604ea064c064e06500654066406660668066a066c06d008fd0928092a092c092e09360938093a093c09500952095409560a6d0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq556 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq807 r) rfl
  let h10 := pos h (eq808 r) rfl
  let h11 := pos h (eq809 r) rfl
  let h12 := pos h (eq811 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq424 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq1180 r) rfl
  let h28 := pos h (eq1181 r) rfl
  let h29 := pos h (eq1182 r) rfl
  let h30 := pos h (eq1183 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq453 r) rfl
  let h33 := pos h (eq454 r) rfl
  let h34 := pos h (eq456 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq1193 r) rfl
  let h41 := pos h (eq1194 r) rfl
  let h42 := pos h (eq1195 r) rfl
  let h43 := pos h (eq1196 r) rfl
  let h44 := pos h (eq498 r) rfl
  let h45 := pos h (eq630 r) rfl
  let h46 := pos h (eq873 r) rfl
  fourTest r.q 2 3 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_9_up r 3 h9 h10 h11 h12)
    (cut2_9_z_5p r 9 h13 h14 h15 h16)
    (cut3_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_9_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_9p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 2 h35 h36 h37 h38 h39)
    (cut5_9_z_up r 3 5 h40 h41 h42 h43)
    (cut9_2_z_up r 5 9 h44)
    (cut9_3_z_up r 5 2 h45)
    (cut9_5_z_up r 5 3 h46)

theorem seed14656 (r : Model) : Yes (asgn r) (seeds 14656) :=
  moveClause r 14656 (sparseMask 0x9f0348034a034c034e035003860388038a038c04500452045404560458048e0490049204940496064c064e06500652066406660668066a066c097109960998099a099c09a209a409a609a809b809ba09bc09be0a6d0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq556 r) rfl
  let h8 := pos h (eq557 r) rfl
  let h9 := pos h (eq807 r) rfl
  let h10 := pos h (eq808 r) rfl
  let h11 := pos h (eq809 r) rfl
  let h12 := pos h (eq810 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq424 r) rfl
  let h21 := pos h (eq425 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq1234 r) rfl
  let h28 := pos h (eq1235 r) rfl
  let h29 := pos h (eq1236 r) rfl
  let h30 := pos h (eq1237 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq453 r) rfl
  let h33 := pos h (eq454 r) rfl
  let h34 := pos h (eq455 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 2 3 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_5_10_up r 3 h9 h10 h11 h12)
    (cut2_10_z_5p r 10 h13 h14 h15 h16)
    (cut3_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_10_z_5p r 2 h27 h28 h29 h30)
    (cut5_2_z_10p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 2 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 3 5 h40 h41 h42 h43)
    (cut10_2_z_up r 5 10)
    (cut10_3_z_up r 5 2)
    (cut10_5_z_up r 5 3)

theorem seed14657 (r : Model) : Yes (asgn r) (seeds 14657) :=
  moveClause r 14657 (sparseMask 0x8b034a034c034e035003520388038a038c038e03a003a203a403a60452045404560458045a049004920494049604a804aa04ac04ae0609064e06500652065406660668066a066c069406960698069a0728072a072c072e073c073e0740074207440768076a076c076e0a6d0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq554 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq917 r) rfl
  let h10 := pos h (eq918 r) rfl
  let h11 := pos h (eq919 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq422 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq927 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq930 r) rfl
  let h26 := pos h (eq931 r) rfl
  let h27 := pos h (eq820 r) rfl
  let h28 := pos h (eq821 r) rfl
  let h29 := pos h (eq822 r) rfl
  let h30 := pos h (eq823 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq467 r) rfl
  let h34 := pos h (eq468 r) rfl
  let h35 := pos h (eq597 r) rfl
  let h36 := pos h (eq598 r) rfl
  let h37 := pos h (eq599 r) rfl
  let h38 := pos h (eq600 r) rfl
  let h39 := pos h (eq843 r) rfl
  let h40 := pos h (eq844 r) rfl
  let h41 := pos h (eq845 r) rfl
  let h42 := pos h (eq846 r) rfl
  let h43 := pos h (eq453 r) rfl
  let h44 := pos h (eq454 r) rfl
  let h45 := pos h (eq455 r) rfl
  let h46 := pos h (eq456 r) rfl
  let h47 := pos h (eq585 r) rfl
  let h48 := pos h (eq586 r) rfl
  let h49 := pos h (eq587 r) rfl
  let h50 := pos h (eq588 r) rfl
  let h51 := pos h (eq949 r) rfl
  let h52 := pos h (eq950 r) rfl
  let h53 := pos h (eq951 r) rfl
  let h54 := pos h (eq952 r) rfl
  fourTest r.q 2 3 6 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_5_up r 3 h9 h10 h11 h12)
    (cut2_5_z_6p r 5 h13 h14 h15 h16)
    (cut3_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut3_6_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_5_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_up r 3 5 h31 h32 h33 h34)
    (cut6_3_z_up r 3 2 h35 h36 h37 h38)
    (cut6_5_z_up r 3 6 h39 h40 h41 h42)
    (cut5_2_6_up r 5 h43 h44 h45 h46)
    (cut5_3_6_up r 2 h47 h48 h49 h50)
    (cut5_6_z_up r 6 3 h51 h52 h53 h54)

theorem seed14658 (r : Model) : Yes (asgn r) (seeds 14658) :=
  moveClause r 14658 (sparseMask 0x930348034a034e0350035203a203a403a603b803ba03bc0450045204560458045a04a804aa04ac04ae04c004c204c40726072a072c072e073c073e074007420744077c077e078007b507ea07ee07f007f207fe0802080408060838083a083c0a6d0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq918 r) rfl
  let h11 := pos h (eq919 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq927 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq930 r) rfl
  let h26 := pos h (eq931 r) rfl
  let h27 := pos h (eq1024 r) rfl
  let h28 := pos h (eq1026 r) rfl
  let h29 := pos h (eq1027 r) rfl
  let h30 := pos h (eq1028 r) rfl
  let h31 := pos h (eq466 r) rfl
  let h32 := pos h (eq467 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq600 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq477 r) rfl
  let h42 := pos h (eq478 r) rfl
  let h43 := pos h (eq479 r) rfl
  let h44 := pos h (eq609 r) rfl
  let h45 := pos h (eq610 r) rfl
  let h46 := pos h (eq611 r) rfl
  let h47 := pos h (eq959 r) rfl
  let h48 := pos h (eq960 r) rfl
  let h49 := pos h (eq961 r) rfl
  fourTest r.q 2 3 6 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_7_up r 3 h9 h10 h11 h12)
    (cut2_7_z_6p r 7 h13 h14 h15 h16)
    (cut3_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut3_6_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_7_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_7p r 3 h31 h32 h33)
    (cut6_3_z_up r 3 2 h34 h35 h36 h37)
    (cut6_7_z_up r 3 6 h38 h39 h40)
    (cut7_2_z_up r 6 7 h41 h42 h43)
    (cut7_3_z_up r 6 2 h44 h45 h46)
    (cut7_6_z_up r 6 3 h47 h48 h49)

theorem seed14659 (r : Model) : Yes (asgn r) (seeds 14659) :=
  moveClause r 14659 (sparseMask 0x970348034a034c0350035203a003a403a603ce03d00450045204540458045a04a804aa04ac04ae04d604d807260728072c072e073c073e074007420744078e079008690898089c089e08a008aa08ae08b008b208de08e008e20a6d0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq917 r) rfl
  let h11 := pos h (eq919 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq927 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq930 r) rfl
  let h26 := pos h (eq931 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1112 r) rfl
  let h29 := pos h (eq1113 r) rfl
  let h30 := pos h (eq1114 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq467 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq600 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq488 r) rfl
  let h42 := pos h (eq489 r) rfl
  let h43 := pos h (eq620 r) rfl
  let h44 := pos h (eq621 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 2 3 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_8_up r 3 h9 h10 h11 h12)
    (cut2_8_z_6p r 8 h13 h14 h15 h16)
    (cut3_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut3_6_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_8_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_8p r 3 h31 h32 h33)
    (cut6_3_z_up r 3 2 h34 h35 h36 h37)
    (cut6_8_z_up r 3 6 h38 h39 h40)
    (cut8_2_z_up r 6 8 h41 h42)
    (cut8_3_z_up r 6 2 h43 h44)
    (cut8_6_z_up r 6 3 h45 h46)

theorem seed14660 (r : Model) : Yes (asgn r) (seeds 14660) :=
  moveClause r 14660 (sparseMask 0x9b0348034a034c034e035203a003a203a603e20450045204540456045a04a804aa04ac04ae04ea07260728072a072e073c073e074007420744079e09010926092a092c092e09340938093a093c095c095e09600a6d0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq556 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq917 r) rfl
  let h11 := pos h (eq918 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq424 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq927 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq930 r) rfl
  let h26 := pos h (eq931 r) rfl
  let h27 := pos h (eq1179 r) rfl
  let h28 := pos h (eq1181 r) rfl
  let h29 := pos h (eq1182 r) rfl
  let h30 := pos h (eq1183 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq600 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq498 r) rfl
  let h42 := pos h (eq630 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 2 3 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_9_up r 3 h9 h10 h11 h12)
    (cut2_9_z_6p r 9 h13 h14 h15 h16)
    (cut3_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut3_6_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_9_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_9p r 3 h31 h32 h33)
    (cut6_3_z_up r 3 2 h34 h35 h36 h37)
    (cut6_9_z_up r 3 6 h38 h39 h40)
    (cut9_2_z_up r 6 9 h41)
    (cut9_3_z_up r 6 2 h42)
    (cut9_6_z_up r 6 3 h43)

theorem seed14661 (r : Model) : Yes (asgn r) (seeds 14661) :=
  moveClause r 14661 (sparseMask 0x9f0348034a034c034e035003a003a203a40450045204540456045804a804aa04ac04ae07260728072a072c073c073e074007420744097509940998099a099c09a009a409a609a809c209c409c60a6d0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq556 r) rfl
  let h8 := pos h (eq557 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq917 r) rfl
  let h11 := pos h (eq918 r) rfl
  let h12 := pos h (eq919 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq424 r) rfl
  let h21 := pos h (eq425 r) rfl
  let h22 := pos h (eq927 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq930 r) rfl
  let h26 := pos h (eq931 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1235 r) rfl
  let h29 := pos h (eq1236 r) rfl
  let h30 := pos h (eq1237 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq467 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq600 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 2 3 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_10_up r 3 h9 h10 h11 h12)
    (cut2_10_z_6p r 10 h13 h14 h15 h16)
    (cut3_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut3_6_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_10_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_10p r 3 h31 h32 h33)
    (cut6_3_z_up r 3 2 h34 h35 h36 h37)
    (cut6_10_z_up r 3 6 h38 h39 h40)
    (cut10_2_z_up r 6 10)
    (cut10_3_z_up r 6 2)
    (cut10_6_z_up r 6 3)

theorem seed14662 (r : Model) : Yes (asgn r) (seeds 14662) :=
  moveClause r 14662 (sparseMask 0x8b034a034c034e035003520386038a038c038e03b803ba03bc0452045404560458045a048e04920494049604c004c204c4060f064c06500652065406640668066a066c06aa06ac06ae07ec07ee07f007f207fe080008020804080608260828082a082c0a6d0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq554 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1015 r) rfl
  let h10 := pos h (eq1016 r) rfl
  let h11 := pos h (eq1017 r) rfl
  let h12 := pos h (eq1018 r) rfl
  let h13 := pos h (eq807 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq422 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1025 r) rfl
  let h24 := pos h (eq1026 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq819 r) rfl
  let h28 := pos h (eq821 r) rfl
  let h29 := pos h (eq822 r) rfl
  let h30 := pos h (eq823 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq479 r) rfl
  let h34 := pos h (eq609 r) rfl
  let h35 := pos h (eq610 r) rfl
  let h36 := pos h (eq611 r) rfl
  let h37 := pos h (eq854 r) rfl
  let h38 := pos h (eq855 r) rfl
  let h39 := pos h (eq856 r) rfl
  let h40 := pos h (eq452 r) rfl
  let h41 := pos h (eq454 r) rfl
  let h42 := pos h (eq455 r) rfl
  let h43 := pos h (eq456 r) rfl
  let h44 := pos h (eq584 r) rfl
  let h45 := pos h (eq586 r) rfl
  let h46 := pos h (eq587 r) rfl
  let h47 := pos h (eq588 r) rfl
  let h48 := pos h (eq1044 r) rfl
  let h49 := pos h (eq1045 r) rfl
  let h50 := pos h (eq1046 r) rfl
  let h51 := pos h (eq1047 r) rfl
  fourTest r.q 2 3 7 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_5_up r 3 h9 h10 h11 h12)
    (cut2_5_z_7p r 5 h13 h14 h15 h16)
    (cut3_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut3_7_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_5_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_up r 3 5 h31 h32 h33)
    (cut7_3_z_up r 3 2 h34 h35 h36)
    (cut7_5_z_up r 3 7 h37 h38 h39)
    (cut5_2_7_up r 5 h40 h41 h42 h43)
    (cut5_3_7_up r 2 h44 h45 h46 h47)
    (cut5_7_z_up r 7 3 h48 h49 h50 h51)

theorem seed14663 (r : Model) : Yes (asgn r) (seeds 14663) :=
  moveClause r 14663 (sparseMask 0x8f0348034c034e0350035203a203a403a603b803ba03bc0450045404560458045a04aa04ac04ae04c004c204c406ed0726072a072c072e073c074007420744077c077e078007ea07ee07f007f207fe08000802080408060838083a083c0a6d0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1014 r) rfl
  let h10 := pos h (eq1016 r) rfl
  let h11 := pos h (eq1017 r) rfl
  let h12 := pos h (eq1018 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1025 r) rfl
  let h24 := pos h (eq1026 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq927 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq930 r) rfl
  let h30 := pos h (eq931 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq479 r) rfl
  let h34 := pos h (eq609 r) rfl
  let h35 := pos h (eq610 r) rfl
  let h36 := pos h (eq611 r) rfl
  let h37 := pos h (eq959 r) rfl
  let h38 := pos h (eq960 r) rfl
  let h39 := pos h (eq961 r) rfl
  let h40 := pos h (eq466 r) rfl
  let h41 := pos h (eq467 r) rfl
  let h42 := pos h (eq468 r) rfl
  let h43 := pos h (eq598 r) rfl
  let h44 := pos h (eq599 r) rfl
  let h45 := pos h (eq600 r) rfl
  let h46 := pos h (eq1053 r) rfl
  let h47 := pos h (eq1054 r) rfl
  let h48 := pos h (eq1055 r) rfl
  fourTest r.q 2 3 7 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_6_up r 3 h9 h10 h11 h12)
    (cut2_6_z_7p r 6 h13 h14 h15 h16)
    (cut3_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut3_7_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_6_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_up r 3 6 h31 h32 h33)
    (cut7_3_z_up r 3 2 h34 h35 h36)
    (cut7_6_z_up r 3 7 h37 h38 h39)
    (cut6_2_7_up r 6 h40 h41 h42)
    (cut6_3_7_up r 2 h43 h44 h45)
    (cut6_7_z_up r 7 3 h46 h47 h48)

theorem seed14664 (r : Model) : Yes (asgn r) (seeds 14664) :=
  moveClause r 14664 (sparseMask 0x970348034a034c0350035203ba03bc03ce03d00450045204540458045a04c004c204c404d604d807ea07ec07f007f207fe08000802080408060848084a086d0898089a089e08a008aa08ac08b008b208ec08ee0a6d0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1014 r) rfl
  let h10 := pos h (eq1015 r) rfl
  let h11 := pos h (eq1017 r) rfl
  let h12 := pos h (eq1018 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1102 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1025 r) rfl
  let h24 := pos h (eq1026 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1113 r) rfl
  let h30 := pos h (eq1114 r) rfl
  let h31 := pos h (eq478 r) rfl
  let h32 := pos h (eq479 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq488 r) rfl
  let h39 := pos h (eq489 r) rfl
  let h40 := pos h (eq620 r) rfl
  let h41 := pos h (eq621 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 2 3 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_8_up r 3 h9 h10 h11 h12)
    (cut2_8_z_7p r 8 h13 h14 h15 h16)
    (cut3_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut3_7_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_8_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_8p r 3 h31 h32)
    (cut7_3_z_up r 3 2 h33 h34 h35)
    (cut7_8_z_up r 3 7 h36 h37)
    (cut8_2_z_up r 7 8 h38 h39)
    (cut8_3_z_up r 7 2 h40 h41)
    (cut8_7_z_up r 7 3 h42 h43)

theorem seed14665 (r : Model) : Yes (asgn r) (seeds 14665) :=
  moveClause r 14665 (sparseMask 0x8b034a034c034e0350035203860388038c038e03ce03d00452045404560458045a048e04900494049604d604d80615064c064e0652065406640666066a066c06be06c0089a089c089e08a008aa08ac08ae08b008b208ce08d008d208d40a6d0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq554 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1102 r) rfl
  let h10 := pos h (eq1103 r) rfl
  let h11 := pos h (eq1104 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq807 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq422 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq819 r) rfl
  let h28 := pos h (eq820 r) rfl
  let h29 := pos h (eq822 r) rfl
  let h30 := pos h (eq823 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq489 r) rfl
  let h33 := pos h (eq620 r) rfl
  let h34 := pos h (eq621 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq452 r) rfl
  let h38 := pos h (eq453 r) rfl
  let h39 := pos h (eq455 r) rfl
  let h40 := pos h (eq456 r) rfl
  let h41 := pos h (eq584 r) rfl
  let h42 := pos h (eq585 r) rfl
  let h43 := pos h (eq587 r) rfl
  let h44 := pos h (eq588 r) rfl
  let h45 := pos h (eq1128 r) rfl
  let h46 := pos h (eq1129 r) rfl
  let h47 := pos h (eq1130 r) rfl
  let h48 := pos h (eq1131 r) rfl
  fourTest r.q 2 3 8 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_5_up r 3 h9 h10 h11 h12)
    (cut2_5_z_8p r 5 h13 h14 h15 h16)
    (cut3_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_5_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_up r 3 5 h31 h32)
    (cut8_3_z_up r 3 2 h33 h34)
    (cut8_5_z_up r 3 8 h35 h36)
    (cut5_2_8_up r 5 h37 h38 h39 h40)
    (cut5_3_8_up r 2 h41 h42 h43 h44)
    (cut5_8_z_up r 8 3 h45 h46 h47 h48)

theorem seed14666 (r : Model) : Yes (asgn r) (seeds 14666) :=
  moveClause r 14666 (sparseMask 0x8f0348034c034e0350035203a003a403a603ce03d00450045404560458045a04a804ac04ae04d604d806f307260728072c072e073c073e07420744078e07900898089c089e08a008aa08ac08ae08b008b208de08e008e20a6d0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1103 r) rfl
  let h11 := pos h (eq1104 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq927 r) rfl
  let h28 := pos h (eq928 r) rfl
  let h29 := pos h (eq930 r) rfl
  let h30 := pos h (eq931 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq489 r) rfl
  let h33 := pos h (eq620 r) rfl
  let h34 := pos h (eq621 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq465 r) rfl
  let h38 := pos h (eq467 r) rfl
  let h39 := pos h (eq468 r) rfl
  let h40 := pos h (eq597 r) rfl
  let h41 := pos h (eq599 r) rfl
  let h42 := pos h (eq600 r) rfl
  let h43 := pos h (eq1136 r) rfl
  let h44 := pos h (eq1137 r) rfl
  let h45 := pos h (eq1138 r) rfl
  fourTest r.q 2 3 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_6_up r 3 h9 h10 h11 h12)
    (cut2_6_z_8p r 6 h13 h14 h15 h16)
    (cut3_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_6_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_up r 3 6 h31 h32)
    (cut8_3_z_up r 3 2 h33 h34)
    (cut8_6_z_up r 3 8 h35 h36)
    (cut6_2_8_up r 6 h37 h38 h39)
    (cut6_3_8_up r 2 h40 h41 h42)
    (cut6_8_z_up r 8 3 h43 h44 h45)

theorem seed14667 (r : Model) : Yes (asgn r) (seeds 14667) :=
  moveClause r 14667 (sparseMask 0x930348034a034e0350035203ba03bc03ce03d00450045204560458045a04c204c404d604d807bb07ea07ec07f007f207fe0800080408060848084a0898089a089e08a008aa08ac08ae08b008b208ec08ee0a6d0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1102 r) rfl
  let h11 := pos h (eq1104 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1015 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq1024 r) rfl
  let h28 := pos h (eq1025 r) rfl
  let h29 := pos h (eq1027 r) rfl
  let h30 := pos h (eq1028 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq489 r) rfl
  let h33 := pos h (eq620 r) rfl
  let h34 := pos h (eq621 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq478 r) rfl
  let h38 := pos h (eq479 r) rfl
  let h39 := pos h (eq610 r) rfl
  let h40 := pos h (eq611 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 2 3 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_7_up r 3 h9 h10 h11 h12)
    (cut2_7_z_8p r 7 h13 h14 h15 h16)
    (cut3_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_7_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_up r 3 7 h31 h32)
    (cut8_3_z_up r 3 2 h33 h34)
    (cut8_7_z_up r 3 8 h35 h36)
    (cut7_2_8_up r 7 h37 h38)
    (cut7_3_8_up r 2 h39 h40)
    (cut7_8_z_up r 8 3 h41 h42)

theorem seed14668 (r : Model) : Yes (asgn r) (seeds 14668) :=
  moveClause r 14668 (sparseMask 0x9b0348034a034c034e035203d003e20450045204540456045a04d604d804ea0898089a089c08a008aa08ac08ae08b008b208f6090909260928092a092e093409360938093c096e0a6d0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq556 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1102 r) rfl
  let h11 := pos h (eq1103 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1173 r) rfl
  let h15 := pos h (eq1174 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq424 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq1179 r) rfl
  let h28 := pos h (eq1180 r) rfl
  let h29 := pos h (eq1181 r) rfl
  let h30 := pos h (eq1183 r) rfl
  let h31 := pos h (eq489 r) rfl
  let h32 := pos h (eq620 r) rfl
  let h33 := pos h (eq621 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq498 r) rfl
  let h36 := pos h (eq630 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 2 3 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_9_up r 3 h9 h10 h11 h12)
    (cut2_9_z_8p r 9 h13 h14 h15 h16)
    (cut3_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_9_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_9p r 3 h31)
    (cut8_3_z_up r 3 2 h32 h33)
    (cut8_9_z_up r 3 8 h34)
    (cut9_2_z_up r 8 9 h35)
    (cut9_3_z_up r 8 2 h36)
    (cut9_8_z_up r 8 3 h37)

theorem seed14669 (r : Model) : Yes (asgn r) (seeds 14669) :=
  moveClause r 14669 (sparseMask 0x9f0348034a034c034e035003ce0450045204540456045804d604d80898089a089c089e08aa08ac08ae08b008b2097d099409960998099c09a009a209a409a809d00a6d0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq556 r) rfl
  let h8 := pos h (eq557 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1102 r) rfl
  let h11 := pos h (eq1103 r) rfl
  let h12 := pos h (eq1104 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq424 r) rfl
  let h21 := pos h (eq425 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1234 r) rfl
  let h29 := pos h (eq1235 r) rfl
  let h30 := pos h (eq1237 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq620 r) rfl
  let h33 := pos h (eq621 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 2 3 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_10_up r 3 h9 h10 h11 h12)
    (cut2_10_z_8p r 10 h13 h14 h15 h16)
    (cut3_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_10_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_10p r 3 h31)
    (cut8_3_z_up r 3 2 h32 h33)
    (cut8_10_z_up r 3 8 h34)
    (cut10_2_z_up r 8 10)
    (cut10_3_z_up r 8 2)
    (cut10_8_z_up r 8 3)

theorem seed14670 (r : Model) : Yes (asgn r) (seeds 14670) :=
  moveClause r 14670 (sparseMask 0x8b034a034c034e0350035203860388038a038e03e20452045404560458045a048e04900492049604ea061b064c064e06500654066406660668066c06d00928092a092c092e093409360938093a093c09500952095409560a6d0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq554 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1173 r) rfl
  let h10 := pos h (eq1174 r) rfl
  let h11 := pos h (eq1175 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq807 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq422 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq819 r) rfl
  let h28 := pos h (eq820 r) rfl
  let h29 := pos h (eq821 r) rfl
  let h30 := pos h (eq823 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq452 r) rfl
  let h35 := pos h (eq453 r) rfl
  let h36 := pos h (eq454 r) rfl
  let h37 := pos h (eq456 r) rfl
  let h38 := pos h (eq584 r) rfl
  let h39 := pos h (eq585 r) rfl
  let h40 := pos h (eq586 r) rfl
  let h41 := pos h (eq588 r) rfl
  let h42 := pos h (eq1193 r) rfl
  let h43 := pos h (eq1194 r) rfl
  let h44 := pos h (eq1195 r) rfl
  let h45 := pos h (eq1196 r) rfl
  fourTest r.q 2 3 9 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_5_up r 3 h9 h10 h11 h12)
    (cut2_5_z_9p r 5 h13 h14 h15 h16)
    (cut3_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_5_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 3 5 h31)
    (cut9_3_z_up r 3 2 h32)
    (cut9_5_z_up r 3 9 h33)
    (cut5_2_9_up r 5 h34 h35 h36 h37)
    (cut5_3_9_up r 2 h38 h39 h40 h41)
    (cut5_9_z_up r 9 3 h42 h43 h44 h45)

theorem seed14671 (r : Model) : Yes (asgn r) (seeds 14671) :=
  moveClause r 14671 (sparseMask 0x8f0348034c034e0350035203a003a203a603e20450045404560458045a04a804aa04ae04ea06f907260728072a072e073c073e07400744079e0926092a092c092e093409360938093a093c095c095e09600a6d0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1174 r) rfl
  let h11 := pos h (eq1175 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq927 r) rfl
  let h28 := pos h (eq928 r) rfl
  let h29 := pos h (eq929 r) rfl
  let h30 := pos h (eq931 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq468 r) rfl
  let h37 := pos h (eq597 r) rfl
  let h38 := pos h (eq598 r) rfl
  let h39 := pos h (eq600 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 2 3 9 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_6_up r 3 h9 h10 h11 h12)
    (cut2_6_z_9p r 6 h13 h14 h15 h16)
    (cut3_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_6_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 3 6 h31)
    (cut9_3_z_up r 3 2 h32)
    (cut9_6_z_up r 3 9 h33)
    (cut6_2_9_up r 6 h34 h35 h36)
    (cut6_3_9_up r 2 h37 h38 h39)
    (cut6_9_z_up r 9 3 h40 h41 h42)

theorem seed14672 (r : Model) : Yes (asgn r) (seeds 14672) :=
  moveClause r 14672 (sparseMask 0x930348034a034e0350035203b803bc03e20450045204560458045a04c004c404ea07c107ea07ec07ee07f207fe080008020806085609260928092c092e093409360938093a093c096609680a6d0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1173 r) rfl
  let h11 := pos h (eq1175 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1015 r) rfl
  let h15 := pos h (eq1016 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq1024 r) rfl
  let h28 := pos h (eq1025 r) rfl
  let h29 := pos h (eq1026 r) rfl
  let h30 := pos h (eq1028 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq477 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq609 r) rfl
  let h37 := pos h (eq611 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 2 3 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_7_up r 3 h9 h10 h11 h12)
    (cut2_7_z_9p r 7 h13 h14 h15 h16)
    (cut3_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_7_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 3 7 h31)
    (cut9_3_z_up r 3 2 h32)
    (cut9_7_z_up r 3 9 h33)
    (cut7_2_9_up r 7 h34 h35)
    (cut7_3_9_up r 2 h36 h37)
    (cut7_9_z_up r 9 3 h38 h39)

theorem seed14673 (r : Model) : Yes (asgn r) (seeds 14673) :=
  moveClause r 14673 (sparseMask 0x970348034a034c0350035203d003e20450045204540458045a04d804ea08730898089a089c08a008aa08ac08ae08b208f609260928092a092e093409360938093a093c096e0a6d0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1173 r) rfl
  let h11 := pos h (eq1174 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1102 r) rfl
  let h15 := pos h (eq1103 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1112 r) rfl
  let h30 := pos h (eq1114 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq621 r) rfl
  let h36 := pos h (eq1208 r) rfl
  fourTest r.q 2 3 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_8_up r 3 h9 h10 h11 h12)
    (cut2_8_z_9p r 8 h13 h14 h15 h16)
    (cut3_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_8_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 3 8 h31)
    (cut9_3_z_up r 3 2 h32)
    (cut9_8_z_up r 3 9 h33)
    (cut8_2_9_up r 8 h34)
    (cut8_3_9_up r 2 h35)
    (cut8_9_z_up r 9 3 h36)

theorem seed14674 (r : Model) : Yes (asgn r) (seeds 14674) :=
  moveClause r 14674 (sparseMask 0x9f0348034a034c034e03500450045204540456045804ea09260928092a092c093409360938093a093c0981099409960998099a09a009a209a409a60a6d0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq556 r) rfl
  let h8 := pos h (eq557 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1173 r) rfl
  let h11 := pos h (eq1174 r) rfl
  let h12 := pos h (eq1175 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1230 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq424 r) rfl
  let h21 := pos h (eq425 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1234 r) rfl
  let h29 := pos h (eq1235 r) rfl
  let h30 := pos h (eq1236 r) rfl
  let h31 := pos h (eq630 r) rfl
  fourTest r.q 2 3 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_3_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_10_up r 3 h9 h10 h11 h12)
    (cut2_10_z_9p r 10 h13 h14 h15 h16)
    (cut3_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_10_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_10p r 3)
    (cut9_3_z_up r 3 2 h31)
    (cut9_10_z_up r 3 9)
    (cut10_2_z_up r 9 10)
    (cut10_3_z_up r 9 2)
    (cut10_9_z_up r 9 3)

theorem seed14675 (r : Model) : Yes (asgn r) (seeds 14675) :=
  moveClause r 14675 (sparseMask 0x8b034a034c034e0350035203860388038a038c0452045404560458045a048e0490049204940621064c064e06500652066406660668066a09960998099a099c09a009a209a409a609a809b809ba09bc09be0a6d0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq554 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1228 r) rfl
  let h10 := pos h (eq1229 r) rfl
  let h11 := pos h (eq1230 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq807 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq422 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  let h26 := pos h (eq1237 r) rfl
  let h27 := pos h (eq819 r) rfl
  let h28 := pos h (eq820 r) rfl
  let h29 := pos h (eq821 r) rfl
  let h30 := pos h (eq822 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq453 r) rfl
  let h33 := pos h (eq454 r) rfl
  let h34 := pos h (eq455 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq1245 r) rfl
  let h40 := pos h (eq1246 r) rfl
  let h41 := pos h (eq1247 r) rfl
  let h42 := pos h (eq1248 r) rfl
  fourTest r.q 2 3 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_5_up r 3 h9 h10 h11 h12)
    (cut2_5_z_10p r 5 h13 h14 h15 h16)
    (cut3_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut3_10_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_5_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 3 5)
    (cut10_3_z_up r 3 2)
    (cut10_5_z_up r 3 10)
    (cut5_2_10_up r 5 h31 h32 h33 h34)
    (cut5_3_10_up r 2 h35 h36 h37 h38)
    (cut5_10_z_up r 10 3 h39 h40 h41 h42)

theorem seed14676 (r : Model) : Yes (asgn r) (seeds 14676) :=
  moveClause r 14676 (sparseMask 0x8f0348034c034e0350035203a003a203a40450045404560458045a04a804aa04ac06ff07260728072a072c073c073e0740074209940998099a099c09a009a209a409a609a809c209c409c60a6d0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq555 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1229 r) rfl
  let h11 := pos h (eq1230 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq919 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq423 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  let h26 := pos h (eq1237 r) rfl
  let h27 := pos h (eq927 r) rfl
  let h28 := pos h (eq928 r) rfl
  let h29 := pos h (eq929 r) rfl
  let h30 := pos h (eq930 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq467 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 2 3 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_6_up r 3 h9 h10 h11 h12)
    (cut2_6_z_10p r 6 h13 h14 h15 h16)
    (cut3_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut3_10_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_6_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 3 6)
    (cut10_3_z_up r 3 2)
    (cut10_6_z_up r 3 10)
    (cut6_2_10_up r 6 h31 h32 h33)
    (cut6_3_10_up r 2 h34 h35 h36)
    (cut6_10_z_up r 10 3 h37 h38 h39)

theorem seed14677 (r : Model) : Yes (asgn r) (seeds 14677) :=
  moveClause r 14677 (sparseMask 0x930348034a034e0350035203b803ba0450045204560458045a04c004c207c707ea07ec07ee07f007fe08000802080409940996099a099c09a009a209a409a609a809ca09cc0a6d0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq556 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1228 r) rfl
  let h11 := pos h (eq1230 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1015 r) rfl
  let h15 := pos h (eq1016 r) rfl
  let h16 := pos h (eq1017 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq424 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  let h26 := pos h (eq1237 r) rfl
  let h27 := pos h (eq1024 r) rfl
  let h28 := pos h (eq1025 r) rfl
  let h29 := pos h (eq1026 r) rfl
  let h30 := pos h (eq1027 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 2 3 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_7_up r 3 h9 h10 h11 h12)
    (cut2_7_z_10p r 7 h13 h14 h15 h16)
    (cut3_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut3_10_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_7_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 3 7)
    (cut10_3_z_up r 3 2)
    (cut10_7_z_up r 3 10)
    (cut7_2_10_up r 7 h31 h32)
    (cut7_3_10_up r 2 h33 h34)
    (cut7_10_z_up r 10 3 h35 h36)

theorem seed14678 (r : Model) : Yes (asgn r) (seeds 14678) :=
  moveClause r 14678 (sparseMask 0x970348034a034c0350035203ce0450045204540458045a04d608790898089a089c089e08aa08ac08ae08b0099409960998099c09a009a209a409a609a809d00a6d0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq557 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1228 r) rfl
  let h11 := pos h (eq1229 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1102 r) rfl
  let h15 := pos h (eq1103 r) rfl
  let h16 := pos h (eq1104 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq425 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  let h26 := pos h (eq1237 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1112 r) rfl
  let h30 := pos h (eq1113 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq620 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 2 3 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_8_up r 3 h9 h10 h11 h12)
    (cut2_8_z_10p r 8 h13 h14 h15 h16)
    (cut3_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut3_10_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_8_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 3 8)
    (cut10_3_z_up r 3 2)
    (cut10_8_z_up r 3 10)
    (cut8_2_10_up r 8 h31)
    (cut8_3_10_up r 2 h32)
    (cut8_10_z_up r 10 3 h33)

theorem seed14679 (r : Model) : Yes (asgn r) (seeds 14679) :=
  moveClause r 14679 (sparseMask 0x9b0348034a034c034e03520450045204540456045a090f09260928092a092c093409360938093a099409960998099a09a009a209a409a609a80a6d0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1336 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq553 r) rfl
  let h5 := pos h (eq554 r) rfl
  let h6 := pos h (eq555 r) rfl
  let h7 := pos h (eq556 r) rfl
  let h8 := pos h (eq558 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1228 r) rfl
  let h11 := pos h (eq1229 r) rfl
  let h12 := pos h (eq1230 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1173 r) rfl
  let h15 := pos h (eq1174 r) rfl
  let h16 := pos h (eq1175 r) rfl
  let h17 := pos h (eq421 r) rfl
  let h18 := pos h (eq422 r) rfl
  let h19 := pos h (eq423 r) rfl
  let h20 := pos h (eq424 r) rfl
  let h21 := pos h (eq426 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  let h26 := pos h (eq1237 r) rfl
  let h27 := pos h (eq1179 r) rfl
  let h28 := pos h (eq1180 r) rfl
  let h29 := pos h (eq1181 r) rfl
  let h30 := pos h (eq1182 r) rfl
  fourTest r.q 2 3 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_3_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_9_up r 3 h9 h10 h11 h12)
    (cut2_9_z_10p r 9 h13 h14 h15 h16)
    (cut3_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut3_10_z_up r 2 3 h22 h23 h24 h25 h26)
    (cut3_9_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 3 9)
    (cut10_3_z_up r 3 2)
    (cut10_9_z_up r 3 10)
    (cut9_2_10_up r 9)
    (cut9_3_10_up r 2)
    (cut9_10_z_up r 10 3)

theorem seed14680 (r : Model) : Yes (asgn r) (seeds 14680) :=
  moveClause r 14680 (sparseMask 0x8b00920096009a009e00a201020106010a010e0112011601340138013c0140014402fc03020308030e0314036c036e03700372037403860388038a038c038e050c05120518051e0524052a055a055c055e0560056205900592059405960598060c06120618061e0624064c064e065006520654067c067e06800682068409fd0a7d0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq686 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq76 r) rfl
  let h11 := pos h (eq78 r) rfl
  let h12 := pos h (eq80 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq810 r) rfl
  let h18 := pos h (eq811 r) rfl
  let h19 := pos h (eq439 r) rfl
  let h20 := pos h (eq440 r) rfl
  let h21 := pos h (eq441 r) rfl
  let h22 := pos h (eq442 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq130 r) rfl
  let h25 := pos h (eq132 r) rfl
  let h26 := pos h (eq134 r) rfl
  let h27 := pos h (eq136 r) rfl
  let h28 := pos h (eq138 r) rfl
  let h29 := pos h (eq140 r) rfl
  let h30 := pos h (eq831 r) rfl
  let h31 := pos h (eq832 r) rfl
  let h32 := pos h (eq833 r) rfl
  let h33 := pos h (eq834 r) rfl
  let h34 := pos h (eq835 r) rfl
  let h35 := pos h (eq383 r) rfl
  let h36 := pos h (eq386 r) rfl
  let h37 := pos h (eq389 r) rfl
  let h38 := pos h (eq392 r) rfl
  let h39 := pos h (eq395 r) rfl
  let h40 := pos h (eq647 r) rfl
  let h41 := pos h (eq650 r) rfl
  let h42 := pos h (eq653 r) rfl
  let h43 := pos h (eq656 r) rfl
  let h44 := pos h (eq659 r) rfl
  let h45 := pos h (eq662 r) rfl
  let h46 := pos h (eq775 r) rfl
  let h47 := pos h (eq778 r) rfl
  let h48 := pos h (eq781 r) rfl
  let h49 := pos h (eq784 r) rfl
  let h50 := pos h (eq787 r) rfl
  let h51 := pos h (eq452 r) rfl
  let h52 := pos h (eq453 r) rfl
  let h53 := pos h (eq454 r) rfl
  let h54 := pos h (eq455 r) rfl
  let h55 := pos h (eq456 r) rfl
  let h56 := pos h (eq713 r) rfl
  let h57 := pos h (eq714 r) rfl
  let h58 := pos h (eq715 r) rfl
  let h59 := pos h (eq716 r) rfl
  let h60 := pos h (eq717 r) rfl
  let h61 := pos h (eq155 r) rfl
  let h62 := pos h (eq157 r) rfl
  let h63 := pos h (eq159 r) rfl
  let h64 := pos h (eq161 r) rfl
  let h65 := pos h (eq163 r) rfl
  fourTest r.q 2 4 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_5_up r 4 h9 h10 h11 h12 h13)
    (cut2_5_z_up r 5 0 h14 h15 h16 h17 h18)
    (cut4_2_z_5p r 2 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_5_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_5p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut0_5_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut5_2_z_up r 0 5 h51 h52 h53 h54 h55)
    (cut5_4_z_up r 0 2 h56 h57 h58 h59 h60)
    (cut5_0_z_up r 0 4 h61 h62 h63 h64 h65)

theorem seed14681 (r : Model) : Yes (asgn r) (seeds 14681) :=
  moveClause r 14681 (sparseMask 0x8e008f0096009a009e00a201020106010a010e01120116016001640168016c02f603020308030e0314036a036e03700372037403a003a203a403a6050c05120518051e0524052a0558055c055e0560056205aa05ac05ae05b006ea06f006f606fc070207260728072a072c072e0752075407560758075a09fd0a7d0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq76 r) rfl
  let h11 := pos h (eq78 r) rfl
  let h12 := pos h (eq80 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq916 r) rfl
  let h15 := pos h (eq917 r) rfl
  let h16 := pos h (eq918 r) rfl
  let h17 := pos h (eq919 r) rfl
  let h18 := pos h (eq920 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq440 r) rfl
  let h21 := pos h (eq441 r) rfl
  let h22 := pos h (eq442 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq130 r) rfl
  let h25 := pos h (eq132 r) rfl
  let h26 := pos h (eq134 r) rfl
  let h27 := pos h (eq136 r) rfl
  let h28 := pos h (eq138 r) rfl
  let h29 := pos h (eq140 r) rfl
  let h30 := pos h (eq938 r) rfl
  let h31 := pos h (eq939 r) rfl
  let h32 := pos h (eq940 r) rfl
  let h33 := pos h (eq941 r) rfl
  let h34 := pos h (eq942 r) rfl
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq386 r) rfl
  let h37 := pos h (eq389 r) rfl
  let h38 := pos h (eq392 r) rfl
  let h39 := pos h (eq395 r) rfl
  let h40 := pos h (eq647 r) rfl
  let h41 := pos h (eq650 r) rfl
  let h42 := pos h (eq653 r) rfl
  let h43 := pos h (eq656 r) rfl
  let h44 := pos h (eq659 r) rfl
  let h45 := pos h (eq662 r) rfl
  let h46 := pos h (eq886 r) rfl
  let h47 := pos h (eq889 r) rfl
  let h48 := pos h (eq892 r) rfl
  let h49 := pos h (eq895 r) rfl
  let h50 := pos h (eq898 r) rfl
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  let h55 := pos h (eq726 r) rfl
  let h56 := pos h (eq727 r) rfl
  let h57 := pos h (eq728 r) rfl
  let h58 := pos h (eq729 r) rfl
  let h59 := pos h (eq177 r) rfl
  let h60 := pos h (eq179 r) rfl
  let h61 := pos h (eq181 r) rfl
  let h62 := pos h (eq183 r) rfl
  fourTest r.q 2 4 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_6_up r 4 h9 h10 h11 h12 h13)
    (cut2_6_z_up r 6 0 h14 h15 h16 h17 h18)
    (cut4_2_z_6p r 2 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_6_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_6p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut0_6_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut6_2_z_up r 0 6 h51 h52 h53 h54)
    (cut6_4_z_up r 0 2 h55 h56 h57 h58)
    (cut6_0_z_up r 0 4 h59 h60 h61 h62)

theorem seed14682 (r : Model) : Yes (asgn r) (seeds 14682) :=
  moveClause r 14682 (sparseMask 0x8e00920093009a009e00a201020106010a010e011201160186018a018e02f602fc0308030e0314036a036c03700372037403b803ba03bc050c05120518051e0524052a0558055a055e0560056205c205c405c607b407b807be07c407ca07ea07ec07ee07f007f20812081408160818081a09fd0a7d0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq74 r) rfl
  let h11 := pos h (eq78 r) rfl
  let h12 := pos h (eq80 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq1014 r) rfl
  let h15 := pos h (eq1015 r) rfl
  let h16 := pos h (eq1016 r) rfl
  let h17 := pos h (eq1017 r) rfl
  let h18 := pos h (eq1018 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq439 r) rfl
  let h21 := pos h (eq441 r) rfl
  let h22 := pos h (eq442 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq130 r) rfl
  let h25 := pos h (eq132 r) rfl
  let h26 := pos h (eq134 r) rfl
  let h27 := pos h (eq136 r) rfl
  let h28 := pos h (eq138 r) rfl
  let h29 := pos h (eq140 r) rfl
  let h30 := pos h (eq1034 r) rfl
  let h31 := pos h (eq1035 r) rfl
  let h32 := pos h (eq1036 r) rfl
  let h33 := pos h (eq1037 r) rfl
  let h34 := pos h (eq1038 r) rfl
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq383 r) rfl
  let h37 := pos h (eq389 r) rfl
  let h38 := pos h (eq392 r) rfl
  let h39 := pos h (eq395 r) rfl
  let h40 := pos h (eq647 r) rfl
  let h41 := pos h (eq650 r) rfl
  let h42 := pos h (eq653 r) rfl
  let h43 := pos h (eq656 r) rfl
  let h44 := pos h (eq659 r) rfl
  let h45 := pos h (eq662 r) rfl
  let h46 := pos h (eq987 r) rfl
  let h47 := pos h (eq989 r) rfl
  let h48 := pos h (eq992 r) rfl
  let h49 := pos h (eq995 r) rfl
  let h50 := pos h (eq998 r) rfl
  let h51 := pos h (eq477 r) rfl
  let h52 := pos h (eq478 r) rfl
  let h53 := pos h (eq479 r) rfl
  let h54 := pos h (eq738 r) rfl
  let h55 := pos h (eq739 r) rfl
  let h56 := pos h (eq740 r) rfl
  let h57 := pos h (eq196 r) rfl
  let h58 := pos h (eq198 r) rfl
  let h59 := pos h (eq200 r) rfl
  fourTest r.q 2 4 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_7_up r 4 h9 h10 h11 h12 h13)
    (cut2_7_z_up r 7 0 h14 h15 h16 h17 h18)
    (cut4_2_z_7p r 2 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_7_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_7p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut0_7_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut7_2_z_up r 0 7 h51 h52 h53)
    (cut7_4_z_up r 0 2 h54 h55 h56)
    (cut7_0_z_up r 0 4 h57 h58 h59)

theorem seed14683 (r : Model) : Yes (asgn r) (seeds 14683) :=
  moveClause r 14683 (sparseMask 0x8e009200960097009e00a201020106010a010e0112011601a601aa02f602fc0302030e0314036a036c036e0372037403ce03d0050c05120518051e0524052a0558055a055c0560056205d805da0868086c08700876087c0898089a089c089e08a008bc08be08c008c208c409fd0a7d0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq74 r) rfl
  let h11 := pos h (eq76 r) rfl
  let h12 := pos h (eq80 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq1101 r) rfl
  let h15 := pos h (eq1102 r) rfl
  let h16 := pos h (eq1103 r) rfl
  let h17 := pos h (eq1104 r) rfl
  let h18 := pos h (eq1105 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq439 r) rfl
  let h21 := pos h (eq440 r) rfl
  let h22 := pos h (eq442 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq130 r) rfl
  let h25 := pos h (eq132 r) rfl
  let h26 := pos h (eq134 r) rfl
  let h27 := pos h (eq136 r) rfl
  let h28 := pos h (eq138 r) rfl
  let h29 := pos h (eq140 r) rfl
  let h30 := pos h (eq1119 r) rfl
  let h31 := pos h (eq1120 r) rfl
  let h32 := pos h (eq1121 r) rfl
  let h33 := pos h (eq1122 r) rfl
  let h34 := pos h (eq1123 r) rfl
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq383 r) rfl
  let h37 := pos h (eq386 r) rfl
  let h38 := pos h (eq392 r) rfl
  let h39 := pos h (eq395 r) rfl
  let h40 := pos h (eq647 r) rfl
  let h41 := pos h (eq650 r) rfl
  let h42 := pos h (eq653 r) rfl
  let h43 := pos h (eq656 r) rfl
  let h44 := pos h (eq659 r) rfl
  let h45 := pos h (eq662 r) rfl
  let h46 := pos h (eq1077 r) rfl
  let h47 := pos h (eq1079 r) rfl
  let h48 := pos h (eq1081 r) rfl
  let h49 := pos h (eq1084 r) rfl
  let h50 := pos h (eq1087 r) rfl
  let h51 := pos h (eq488 r) rfl
  let h52 := pos h (eq489 r) rfl
  let h53 := pos h (eq749 r) rfl
  let h54 := pos h (eq750 r) rfl
  let h55 := pos h (eq212 r) rfl
  let h56 := pos h (eq214 r) rfl
  fourTest r.q 2 4 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_8_up r 4 h9 h10 h11 h12 h13)
    (cut2_8_z_up r 8 0 h14 h15 h16 h17 h18)
    (cut4_2_z_8p r 2 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_8_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_8p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut0_8_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut8_2_z_up r 0 8 h51 h52)
    (cut8_4_z_up r 0 2 h53 h54)
    (cut8_0_z_up r 0 4 h55 h56)

theorem seed14684 (r : Model) : Yes (asgn r) (seeds 14684) :=
  moveClause r 14684 (sparseMask 0x8e00920096009a009b00a201020106010a010e0112011601c002f602fc030203080314036a036c036e0370037403e2050c05120518051e0524052a0558055a055c055e056205ec090009040908090c091209260928092a092c092e0942094409460948094a09fd0a7d0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq688 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq74 r) rfl
  let h11 := pos h (eq76 r) rfl
  let h12 := pos h (eq78 r) rfl
  let h13 := pos h (eq82 r) rfl
  let h14 := pos h (eq1172 r) rfl
  let h15 := pos h (eq1173 r) rfl
  let h16 := pos h (eq1174 r) rfl
  let h17 := pos h (eq1175 r) rfl
  let h18 := pos h (eq1176 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq439 r) rfl
  let h21 := pos h (eq440 r) rfl
  let h22 := pos h (eq441 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq130 r) rfl
  let h25 := pos h (eq132 r) rfl
  let h26 := pos h (eq134 r) rfl
  let h27 := pos h (eq136 r) rfl
  let h28 := pos h (eq138 r) rfl
  let h29 := pos h (eq140 r) rfl
  let h30 := pos h (eq1186 r) rfl
  let h31 := pos h (eq1187 r) rfl
  let h32 := pos h (eq1188 r) rfl
  let h33 := pos h (eq1189 r) rfl
  let h34 := pos h (eq1190 r) rfl
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq383 r) rfl
  let h37 := pos h (eq386 r) rfl
  let h38 := pos h (eq389 r) rfl
  let h39 := pos h (eq395 r) rfl
  let h40 := pos h (eq647 r) rfl
  let h41 := pos h (eq650 r) rfl
  let h42 := pos h (eq653 r) rfl
  let h43 := pos h (eq656 r) rfl
  let h44 := pos h (eq659 r) rfl
  let h45 := pos h (eq662 r) rfl
  let h46 := pos h (eq1153 r) rfl
  let h47 := pos h (eq1155 r) rfl
  let h48 := pos h (eq1157 r) rfl
  let h49 := pos h (eq1159 r) rfl
  let h50 := pos h (eq1162 r) rfl
  let h51 := pos h (eq498 r) rfl
  let h52 := pos h (eq759 r) rfl
  let h53 := pos h (eq225 r) rfl
  fourTest r.q 2 4 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_9_up r 4 h9 h10 h11 h12 h13)
    (cut2_9_z_up r 9 0 h14 h15 h16 h17 h18)
    (cut4_2_z_9p r 2 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_9_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_9p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut0_9_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut9_2_z_up r 0 9 h51)
    (cut9_4_z_up r 0 2 h52)
    (cut9_0_z_up r 0 4 h53)

theorem seed14685 (r : Model) : Yes (asgn r) (seeds 14685) :=
  moveClause r 14685 (sparseMask 0x8e00920096009a009e009f01020106010a010e0112011602f602fc03020308030e036a036c036e03700372050c05120518051e0524052a0558055a055c055e056009740978097c09800984099409960998099a099c09ac09ae09b009b209b409fd0a7d0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq688 r) rfl
  let h8 := pos h (eq689 r) rfl
  let h9 := pos h (eq72 r) rfl
  let h10 := pos h (eq74 r) rfl
  let h11 := pos h (eq76 r) rfl
  let h12 := pos h (eq78 r) rfl
  let h13 := pos h (eq80 r) rfl
  let h14 := pos h (eq1227 r) rfl
  let h15 := pos h (eq1228 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1230 r) rfl
  let h18 := pos h (eq1231 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq439 r) rfl
  let h21 := pos h (eq440 r) rfl
  let h22 := pos h (eq441 r) rfl
  let h23 := pos h (eq442 r) rfl
  let h24 := pos h (eq130 r) rfl
  let h25 := pos h (eq132 r) rfl
  let h26 := pos h (eq134 r) rfl
  let h27 := pos h (eq136 r) rfl
  let h28 := pos h (eq138 r) rfl
  let h29 := pos h (eq140 r) rfl
  let h30 := pos h (eq1239 r) rfl
  let h31 := pos h (eq1240 r) rfl
  let h32 := pos h (eq1241 r) rfl
  let h33 := pos h (eq1242 r) rfl
  let h34 := pos h (eq1243 r) rfl
  let h35 := pos h (eq380 r) rfl
  let h36 := pos h (eq383 r) rfl
  let h37 := pos h (eq386 r) rfl
  let h38 := pos h (eq389 r) rfl
  let h39 := pos h (eq392 r) rfl
  let h40 := pos h (eq647 r) rfl
  let h41 := pos h (eq650 r) rfl
  let h42 := pos h (eq653 r) rfl
  let h43 := pos h (eq656 r) rfl
  let h44 := pos h (eq659 r) rfl
  let h45 := pos h (eq662 r) rfl
  let h46 := pos h (eq1211 r) rfl
  let h47 := pos h (eq1213 r) rfl
  let h48 := pos h (eq1215 r) rfl
  let h49 := pos h (eq1217 r) rfl
  let h50 := pos h (eq1219 r) rfl
  fourTest r.q 2 4 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_0_10_up r 4 h9 h10 h11 h12 h13)
    (cut2_10_z_up r 10 0 h14 h15 h16 h17 h18)
    (cut4_2_z_10p r 2 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_10_z_up r 2 0 h30 h31 h32 h33 h34)
    (cut0_2_z_10p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut0_10_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut10_2_z_up r 0 10)
    (cut10_4_z_up r 0 2)
    (cut10_0_z_up r 0 4)

theorem seed14686 (r : Model) : Yes (asgn r) (seeds 14686) :=
  moveClause r 14686 (sparseMask 0x8b021a021c021e02200222025c025e02600262026402660278027a027c027e02800328032a032c032e0330036c036e03700372037403860388038a038c038e053c053e0540054205440546055a055c055e0560056205900592059405960598063406360638063a063c064c064e065006520654067c067e0680068206840a1d0a7d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq686 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq270 r) rfl
  let h10 := pos h (eq271 r) rfl
  let h11 := pos h (eq272 r) rfl
  let h12 := pos h (eq273 r) rfl
  let h13 := pos h (eq274 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq810 r) rfl
  let h18 := pos h (eq811 r) rfl
  let h19 := pos h (eq439 r) rfl
  let h20 := pos h (eq440 r) rfl
  let h21 := pos h (eq441 r) rfl
  let h22 := pos h (eq442 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq303 r) rfl
  let h25 := pos h (eq304 r) rfl
  let h26 := pos h (eq305 r) rfl
  let h27 := pos h (eq306 r) rfl
  let h28 := pos h (eq307 r) rfl
  let h29 := pos h (eq308 r) rfl
  let h30 := pos h (eq831 r) rfl
  let h31 := pos h (eq832 r) rfl
  let h32 := pos h (eq833 r) rfl
  let h33 := pos h (eq834 r) rfl
  let h34 := pos h (eq835 r) rfl
  let h35 := pos h (eq405 r) rfl
  let h36 := pos h (eq406 r) rfl
  let h37 := pos h (eq407 r) rfl
  let h38 := pos h (eq408 r) rfl
  let h39 := pos h (eq409 r) rfl
  let h40 := pos h (eq671 r) rfl
  let h41 := pos h (eq672 r) rfl
  let h42 := pos h (eq673 r) rfl
  let h43 := pos h (eq674 r) rfl
  let h44 := pos h (eq675 r) rfl
  let h45 := pos h (eq676 r) rfl
  let h46 := pos h (eq795 r) rfl
  let h47 := pos h (eq796 r) rfl
  let h48 := pos h (eq797 r) rfl
  let h49 := pos h (eq798 r) rfl
  let h50 := pos h (eq799 r) rfl
  let h51 := pos h (eq452 r) rfl
  let h52 := pos h (eq453 r) rfl
  let h53 := pos h (eq454 r) rfl
  let h54 := pos h (eq455 r) rfl
  let h55 := pos h (eq456 r) rfl
  let h56 := pos h (eq713 r) rfl
  let h57 := pos h (eq714 r) rfl
  let h58 := pos h (eq715 r) rfl
  let h59 := pos h (eq716 r) rfl
  let h60 := pos h (eq717 r) rfl
  let h61 := pos h (eq317 r) rfl
  let h62 := pos h (eq318 r) rfl
  let h63 := pos h (eq319 r) rfl
  let h64 := pos h (eq320 r) rfl
  let h65 := pos h (eq321 r) rfl
  fourTest r.q 2 4 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_5_up r 4 h9 h10 h11 h12 h13)
    (cut2_5_z_up r 5 1 h14 h15 h16 h17 h18)
    (cut4_2_z_5p r 2 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_5_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_5p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut1_5_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut5_2_z_up r 1 5 h51 h52 h53 h54 h55)
    (cut5_4_z_up r 1 2 h56 h57 h58 h59 h60)
    (cut5_1_z_up r 1 4 h61 h62 h63 h64 h65)

theorem seed14687 (r : Model) : Yes (asgn r) (seeds 14687) :=
  moveClause r 14687 (sparseMask 0x8f0218021c021e02200222025c025e026002620264026602920294029602980326032a032c032e0330036a036e03700372037403a003a203a403a6053c053e05400542054405460558055c055e0560056205aa05ac05ae05b00710071207140716071807260728072a072c072e0752075407560758075a0a2b0a7d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq269 r) rfl
  let h10 := pos h (eq271 r) rfl
  let h11 := pos h (eq272 r) rfl
  let h12 := pos h (eq273 r) rfl
  let h13 := pos h (eq274 r) rfl
  let h14 := pos h (eq916 r) rfl
  let h15 := pos h (eq917 r) rfl
  let h16 := pos h (eq918 r) rfl
  let h17 := pos h (eq919 r) rfl
  let h18 := pos h (eq920 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq440 r) rfl
  let h21 := pos h (eq441 r) rfl
  let h22 := pos h (eq442 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq303 r) rfl
  let h25 := pos h (eq304 r) rfl
  let h26 := pos h (eq305 r) rfl
  let h27 := pos h (eq306 r) rfl
  let h28 := pos h (eq307 r) rfl
  let h29 := pos h (eq308 r) rfl
  let h30 := pos h (eq938 r) rfl
  let h31 := pos h (eq939 r) rfl
  let h32 := pos h (eq940 r) rfl
  let h33 := pos h (eq941 r) rfl
  let h34 := pos h (eq942 r) rfl
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq406 r) rfl
  let h37 := pos h (eq407 r) rfl
  let h38 := pos h (eq408 r) rfl
  let h39 := pos h (eq409 r) rfl
  let h40 := pos h (eq671 r) rfl
  let h41 := pos h (eq672 r) rfl
  let h42 := pos h (eq673 r) rfl
  let h43 := pos h (eq674 r) rfl
  let h44 := pos h (eq675 r) rfl
  let h45 := pos h (eq676 r) rfl
  let h46 := pos h (eq905 r) rfl
  let h47 := pos h (eq906 r) rfl
  let h48 := pos h (eq907 r) rfl
  let h49 := pos h (eq908 r) rfl
  let h50 := pos h (eq909 r) rfl
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  let h55 := pos h (eq726 r) rfl
  let h56 := pos h (eq727 r) rfl
  let h57 := pos h (eq728 r) rfl
  let h58 := pos h (eq729 r) rfl
  let h59 := pos h (eq330 r) rfl
  let h60 := pos h (eq331 r) rfl
  let h61 := pos h (eq332 r) rfl
  let h62 := pos h (eq333 r) rfl
  fourTest r.q 2 4 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_6_up r 4 h9 h10 h11 h12 h13)
    (cut2_6_z_up r 6 1 h14 h15 h16 h17 h18)
    (cut4_2_z_6p r 2 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_6_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_6p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut1_6_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut6_2_z_up r 1 6 h51 h52 h53 h54)
    (cut6_4_z_up r 1 2 h55 h56 h57 h58)
    (cut6_1_z_up r 1 4 h59 h60 h61 h62)

theorem seed14688 (r : Model) : Yes (asgn r) (seeds 14688) :=
  moveClause r 14688 (sparseMask 0x930218021a021e02200222025c025e026002620264026602aa02ac02ae03260328032c032e0330036a036c03700372037403b803ba03bc053c053e05400542054405460558055a055e0560056205c205c405c607d607d807da07dc07de07ea07ec07ee07f007f20812081408160818081a0a370a7d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq269 r) rfl
  let h10 := pos h (eq270 r) rfl
  let h11 := pos h (eq272 r) rfl
  let h12 := pos h (eq273 r) rfl
  let h13 := pos h (eq274 r) rfl
  let h14 := pos h (eq1014 r) rfl
  let h15 := pos h (eq1015 r) rfl
  let h16 := pos h (eq1016 r) rfl
  let h17 := pos h (eq1017 r) rfl
  let h18 := pos h (eq1018 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq439 r) rfl
  let h21 := pos h (eq441 r) rfl
  let h22 := pos h (eq442 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq303 r) rfl
  let h25 := pos h (eq304 r) rfl
  let h26 := pos h (eq305 r) rfl
  let h27 := pos h (eq306 r) rfl
  let h28 := pos h (eq307 r) rfl
  let h29 := pos h (eq308 r) rfl
  let h30 := pos h (eq1034 r) rfl
  let h31 := pos h (eq1035 r) rfl
  let h32 := pos h (eq1036 r) rfl
  let h33 := pos h (eq1037 r) rfl
  let h34 := pos h (eq1038 r) rfl
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq405 r) rfl
  let h37 := pos h (eq407 r) rfl
  let h38 := pos h (eq408 r) rfl
  let h39 := pos h (eq409 r) rfl
  let h40 := pos h (eq671 r) rfl
  let h41 := pos h (eq672 r) rfl
  let h42 := pos h (eq673 r) rfl
  let h43 := pos h (eq674 r) rfl
  let h44 := pos h (eq675 r) rfl
  let h45 := pos h (eq676 r) rfl
  let h46 := pos h (eq1004 r) rfl
  let h47 := pos h (eq1005 r) rfl
  let h48 := pos h (eq1006 r) rfl
  let h49 := pos h (eq1007 r) rfl
  let h50 := pos h (eq1008 r) rfl
  let h51 := pos h (eq477 r) rfl
  let h52 := pos h (eq478 r) rfl
  let h53 := pos h (eq479 r) rfl
  let h54 := pos h (eq738 r) rfl
  let h55 := pos h (eq739 r) rfl
  let h56 := pos h (eq740 r) rfl
  let h57 := pos h (eq342 r) rfl
  let h58 := pos h (eq343 r) rfl
  let h59 := pos h (eq344 r) rfl
  fourTest r.q 2 4 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_7_up r 4 h9 h10 h11 h12 h13)
    (cut2_7_z_up r 7 1 h14 h15 h16 h17 h18)
    (cut4_2_z_7p r 2 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_7_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_7p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut1_7_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut7_2_z_up r 1 7 h51 h52 h53)
    (cut7_4_z_up r 1 2 h54 h55 h56)
    (cut7_1_z_up r 1 4 h57 h58 h59)

theorem seed14689 (r : Model) : Yes (asgn r) (seeds 14689) :=
  moveClause r 14689 (sparseMask 0x970218021a021c02200222025c025e026002620264026602c002c203260328032a032e0330036a036c036e0372037403ce03d0053c053e05400542054405460558055a055c0560056205d805da08860888088a088c088e0898089a089c089e08a008bc08be08c008c208c40a410a7d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq269 r) rfl
  let h10 := pos h (eq270 r) rfl
  let h11 := pos h (eq271 r) rfl
  let h12 := pos h (eq273 r) rfl
  let h13 := pos h (eq274 r) rfl
  let h14 := pos h (eq1101 r) rfl
  let h15 := pos h (eq1102 r) rfl
  let h16 := pos h (eq1103 r) rfl
  let h17 := pos h (eq1104 r) rfl
  let h18 := pos h (eq1105 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq439 r) rfl
  let h21 := pos h (eq440 r) rfl
  let h22 := pos h (eq442 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq303 r) rfl
  let h25 := pos h (eq304 r) rfl
  let h26 := pos h (eq305 r) rfl
  let h27 := pos h (eq306 r) rfl
  let h28 := pos h (eq307 r) rfl
  let h29 := pos h (eq308 r) rfl
  let h30 := pos h (eq1119 r) rfl
  let h31 := pos h (eq1120 r) rfl
  let h32 := pos h (eq1121 r) rfl
  let h33 := pos h (eq1122 r) rfl
  let h34 := pos h (eq1123 r) rfl
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq405 r) rfl
  let h37 := pos h (eq406 r) rfl
  let h38 := pos h (eq408 r) rfl
  let h39 := pos h (eq409 r) rfl
  let h40 := pos h (eq671 r) rfl
  let h41 := pos h (eq672 r) rfl
  let h42 := pos h (eq673 r) rfl
  let h43 := pos h (eq674 r) rfl
  let h44 := pos h (eq675 r) rfl
  let h45 := pos h (eq676 r) rfl
  let h46 := pos h (eq1092 r) rfl
  let h47 := pos h (eq1093 r) rfl
  let h48 := pos h (eq1094 r) rfl
  let h49 := pos h (eq1095 r) rfl
  let h50 := pos h (eq1096 r) rfl
  let h51 := pos h (eq488 r) rfl
  let h52 := pos h (eq489 r) rfl
  let h53 := pos h (eq749 r) rfl
  let h54 := pos h (eq750 r) rfl
  let h55 := pos h (eq353 r) rfl
  let h56 := pos h (eq354 r) rfl
  fourTest r.q 2 4 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_8_up r 4 h9 h10 h11 h12 h13)
    (cut2_8_z_up r 8 1 h14 h15 h16 h17 h18)
    (cut4_2_z_8p r 2 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_8_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_8p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut1_8_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut8_2_z_up r 1 8 h51 h52)
    (cut8_4_z_up r 1 2 h53 h54)
    (cut8_1_z_up r 1 4 h55 h56)

theorem seed14690 (r : Model) : Yes (asgn r) (seeds 14690) :=
  moveClause r 14690 (sparseMask 0x9b0218021a021c021e0222025c025e026002620264026602d403260328032a032c0330036a036c036e0370037403e2053c053e05400542054405460558055a055c055e056205ec0918091a091c091e092009260928092a092c092e0942094409460948094a0a490a7d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq688 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq269 r) rfl
  let h10 := pos h (eq270 r) rfl
  let h11 := pos h (eq271 r) rfl
  let h12 := pos h (eq272 r) rfl
  let h13 := pos h (eq274 r) rfl
  let h14 := pos h (eq1172 r) rfl
  let h15 := pos h (eq1173 r) rfl
  let h16 := pos h (eq1174 r) rfl
  let h17 := pos h (eq1175 r) rfl
  let h18 := pos h (eq1176 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq439 r) rfl
  let h21 := pos h (eq440 r) rfl
  let h22 := pos h (eq441 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq303 r) rfl
  let h25 := pos h (eq304 r) rfl
  let h26 := pos h (eq305 r) rfl
  let h27 := pos h (eq306 r) rfl
  let h28 := pos h (eq307 r) rfl
  let h29 := pos h (eq308 r) rfl
  let h30 := pos h (eq1186 r) rfl
  let h31 := pos h (eq1187 r) rfl
  let h32 := pos h (eq1188 r) rfl
  let h33 := pos h (eq1189 r) rfl
  let h34 := pos h (eq1190 r) rfl
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq405 r) rfl
  let h37 := pos h (eq406 r) rfl
  let h38 := pos h (eq407 r) rfl
  let h39 := pos h (eq409 r) rfl
  let h40 := pos h (eq671 r) rfl
  let h41 := pos h (eq672 r) rfl
  let h42 := pos h (eq673 r) rfl
  let h43 := pos h (eq674 r) rfl
  let h44 := pos h (eq675 r) rfl
  let h45 := pos h (eq676 r) rfl
  let h46 := pos h (eq1165 r) rfl
  let h47 := pos h (eq1166 r) rfl
  let h48 := pos h (eq1167 r) rfl
  let h49 := pos h (eq1168 r) rfl
  let h50 := pos h (eq1169 r) rfl
  let h51 := pos h (eq498 r) rfl
  let h52 := pos h (eq759 r) rfl
  let h53 := pos h (eq363 r) rfl
  fourTest r.q 2 4 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_9_up r 4 h9 h10 h11 h12 h13)
    (cut2_9_z_up r 9 1 h14 h15 h16 h17 h18)
    (cut4_2_z_9p r 2 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_9_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_9p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut1_9_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut9_2_z_up r 1 9 h51)
    (cut9_4_z_up r 1 2 h52)
    (cut9_1_z_up r 1 4 h53)

theorem seed14691 (r : Model) : Yes (asgn r) (seeds 14691) :=
  moveClause r 14691 (sparseMask 0x9f0218021a021c021e0220025c025e026002620264026603260328032a032c032e036a036c036e03700372053c053e05400542054405460558055a055c055e05600988098a098c098e0990099409960998099a099c09ac09ae09b009b209b40a4d0a7d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq688 r) rfl
  let h8 := pos h (eq689 r) rfl
  let h9 := pos h (eq269 r) rfl
  let h10 := pos h (eq270 r) rfl
  let h11 := pos h (eq271 r) rfl
  let h12 := pos h (eq272 r) rfl
  let h13 := pos h (eq273 r) rfl
  let h14 := pos h (eq1227 r) rfl
  let h15 := pos h (eq1228 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1230 r) rfl
  let h18 := pos h (eq1231 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq439 r) rfl
  let h21 := pos h (eq440 r) rfl
  let h22 := pos h (eq441 r) rfl
  let h23 := pos h (eq442 r) rfl
  let h24 := pos h (eq303 r) rfl
  let h25 := pos h (eq304 r) rfl
  let h26 := pos h (eq305 r) rfl
  let h27 := pos h (eq306 r) rfl
  let h28 := pos h (eq307 r) rfl
  let h29 := pos h (eq308 r) rfl
  let h30 := pos h (eq1239 r) rfl
  let h31 := pos h (eq1240 r) rfl
  let h32 := pos h (eq1241 r) rfl
  let h33 := pos h (eq1242 r) rfl
  let h34 := pos h (eq1243 r) rfl
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq405 r) rfl
  let h37 := pos h (eq406 r) rfl
  let h38 := pos h (eq407 r) rfl
  let h39 := pos h (eq408 r) rfl
  let h40 := pos h (eq671 r) rfl
  let h41 := pos h (eq672 r) rfl
  let h42 := pos h (eq673 r) rfl
  let h43 := pos h (eq674 r) rfl
  let h44 := pos h (eq675 r) rfl
  let h45 := pos h (eq676 r) rfl
  let h46 := pos h (eq1221 r) rfl
  let h47 := pos h (eq1222 r) rfl
  let h48 := pos h (eq1223 r) rfl
  let h49 := pos h (eq1224 r) rfl
  let h50 := pos h (eq1225 r) rfl
  fourTest r.q 2 4 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_10_up r 4 h9 h10 h11 h12 h13)
    (cut2_10_z_up r 10 1 h14 h15 h16 h17 h18)
    (cut4_2_z_10p r 2 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_10_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_10p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut1_10_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut10_2_z_up r 1 10)
    (cut10_4_z_up r 1 2)
    (cut10_1_z_up r 1 4)

theorem seed14692 (r : Model) : Yes (asgn r) (seeds 14692) :=
  moveClause r 14692 (sparseMask 0x8b034a034c034e03500352036c036e03700372037403860388038a038c038e0452045404560458045a0472047404760478047a047c048e0490049204940496055a055c055e05600562057405760578057a057c057e05900592059405960598064c064e065006520654066406660668066a066c067c067e0680068206840a7d0aed0b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq686 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq554 r) rfl
  let h10 := pos h (eq555 r) rfl
  let h11 := pos h (eq556 r) rfl
  let h12 := pos h (eq557 r) rfl
  let h13 := pos h (eq558 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq810 r) rfl
  let h18 := pos h (eq811 r) rfl
  let h19 := pos h (eq439 r) rfl
  let h20 := pos h (eq440 r) rfl
  let h21 := pos h (eq441 r) rfl
  let h22 := pos h (eq442 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq570 r) rfl
  let h25 := pos h (eq571 r) rfl
  let h26 := pos h (eq572 r) rfl
  let h27 := pos h (eq573 r) rfl
  let h28 := pos h (eq574 r) rfl
  let h29 := pos h (eq575 r) rfl
  let h30 := pos h (eq831 r) rfl
  let h31 := pos h (eq832 r) rfl
  let h32 := pos h (eq833 r) rfl
  let h33 := pos h (eq834 r) rfl
  let h34 := pos h (eq835 r) rfl
  let h35 := pos h (eq422 r) rfl
  let h36 := pos h (eq423 r) rfl
  let h37 := pos h (eq424 r) rfl
  let h38 := pos h (eq425 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq699 r) rfl
  let h41 := pos h (eq700 r) rfl
  let h42 := pos h (eq701 r) rfl
  let h43 := pos h (eq702 r) rfl
  let h44 := pos h (eq703 r) rfl
  let h45 := pos h (eq704 r) rfl
  let h46 := pos h (eq819 r) rfl
  let h47 := pos h (eq820 r) rfl
  let h48 := pos h (eq821 r) rfl
  let h49 := pos h (eq822 r) rfl
  let h50 := pos h (eq823 r) rfl
  let h51 := pos h (eq452 r) rfl
  let h52 := pos h (eq453 r) rfl
  let h53 := pos h (eq454 r) rfl
  let h54 := pos h (eq455 r) rfl
  let h55 := pos h (eq456 r) rfl
  let h56 := pos h (eq713 r) rfl
  let h57 := pos h (eq714 r) rfl
  let h58 := pos h (eq715 r) rfl
  let h59 := pos h (eq716 r) rfl
  let h60 := pos h (eq717 r) rfl
  let h61 := pos h (eq584 r) rfl
  let h62 := pos h (eq585 r) rfl
  let h63 := pos h (eq586 r) rfl
  let h64 := pos h (eq587 r) rfl
  let h65 := pos h (eq588 r) rfl
  fourTest r.q 2 4 3 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_5_up r 4 h9 h10 h11 h12 h13)
    (cut2_5_z_up r 5 3 h14 h15 h16 h17 h18)
    (cut4_2_z_5p r 2 h19 h20 h21 h22 h23)
    (cut4_3_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_5_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_5p r 4 h35 h36 h37 h38 h39)
    (cut3_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut3_5_z_up r 4 3 h46 h47 h48 h49 h50)
    (cut5_2_z_up r 3 5 h51 h52 h53 h54 h55)
    (cut5_4_z_up r 3 2 h56 h57 h58 h59 h60)
    (cut5_3_z_up r 3 4 h61 h62 h63 h64 h65)

theorem seed14693 (r : Model) : Yes (asgn r) (seeds 14693) :=
  moveClause r 14693 (sparseMask 0x8f0348034c034e03500352036a036e03700372037403a003a203a403a60450045404560458045a0472047404760478047a047c04a804aa04ac04ae0558055c055e05600562057405760578057a057c057e05aa05ac05ae05b007260728072a072c072e073c073e0740074207440752075407560758075a0a7d0af90b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq553 r) rfl
  let h10 := pos h (eq555 r) rfl
  let h11 := pos h (eq556 r) rfl
  let h12 := pos h (eq557 r) rfl
  let h13 := pos h (eq558 r) rfl
  let h14 := pos h (eq916 r) rfl
  let h15 := pos h (eq917 r) rfl
  let h16 := pos h (eq918 r) rfl
  let h17 := pos h (eq919 r) rfl
  let h18 := pos h (eq920 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq440 r) rfl
  let h21 := pos h (eq441 r) rfl
  let h22 := pos h (eq442 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq570 r) rfl
  let h25 := pos h (eq571 r) rfl
  let h26 := pos h (eq572 r) rfl
  let h27 := pos h (eq573 r) rfl
  let h28 := pos h (eq574 r) rfl
  let h29 := pos h (eq575 r) rfl
  let h30 := pos h (eq938 r) rfl
  let h31 := pos h (eq939 r) rfl
  let h32 := pos h (eq940 r) rfl
  let h33 := pos h (eq941 r) rfl
  let h34 := pos h (eq942 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq423 r) rfl
  let h37 := pos h (eq424 r) rfl
  let h38 := pos h (eq425 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq699 r) rfl
  let h41 := pos h (eq700 r) rfl
  let h42 := pos h (eq701 r) rfl
  let h43 := pos h (eq702 r) rfl
  let h44 := pos h (eq703 r) rfl
  let h45 := pos h (eq704 r) rfl
  let h46 := pos h (eq927 r) rfl
  let h47 := pos h (eq928 r) rfl
  let h48 := pos h (eq929 r) rfl
  let h49 := pos h (eq930 r) rfl
  let h50 := pos h (eq931 r) rfl
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  let h55 := pos h (eq726 r) rfl
  let h56 := pos h (eq727 r) rfl
  let h57 := pos h (eq728 r) rfl
  let h58 := pos h (eq729 r) rfl
  let h59 := pos h (eq597 r) rfl
  let h60 := pos h (eq598 r) rfl
  let h61 := pos h (eq599 r) rfl
  let h62 := pos h (eq600 r) rfl
  fourTest r.q 2 4 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_6_up r 4 h9 h10 h11 h12 h13)
    (cut2_6_z_up r 6 3 h14 h15 h16 h17 h18)
    (cut4_2_z_6p r 2 h19 h20 h21 h22 h23)
    (cut4_3_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_6_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_6p r 4 h35 h36 h37 h38 h39)
    (cut3_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut3_6_z_up r 4 3 h46 h47 h48 h49 h50)
    (cut6_2_z_up r 3 6 h51 h52 h53 h54)
    (cut6_4_z_up r 3 2 h55 h56 h57 h58)
    (cut6_3_z_up r 3 4 h59 h60 h61 h62)

theorem seed14694 (r : Model) : Yes (asgn r) (seeds 14694) :=
  moveClause r 14694 (sparseMask 0x930348034a034e03500352036a036c03700372037403b803ba03bc0450045204560458045a0472047404760478047a047c04c004c204c40558055a055e05600562057405760578057a057c057e05c205c405c607ea07ec07ee07f007f207fe08000802080408060812081408160818081a0a7d0b030b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq553 r) rfl
  let h10 := pos h (eq554 r) rfl
  let h11 := pos h (eq556 r) rfl
  let h12 := pos h (eq557 r) rfl
  let h13 := pos h (eq558 r) rfl
  let h14 := pos h (eq1014 r) rfl
  let h15 := pos h (eq1015 r) rfl
  let h16 := pos h (eq1016 r) rfl
  let h17 := pos h (eq1017 r) rfl
  let h18 := pos h (eq1018 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq439 r) rfl
  let h21 := pos h (eq441 r) rfl
  let h22 := pos h (eq442 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq570 r) rfl
  let h25 := pos h (eq571 r) rfl
  let h26 := pos h (eq572 r) rfl
  let h27 := pos h (eq573 r) rfl
  let h28 := pos h (eq574 r) rfl
  let h29 := pos h (eq575 r) rfl
  let h30 := pos h (eq1034 r) rfl
  let h31 := pos h (eq1035 r) rfl
  let h32 := pos h (eq1036 r) rfl
  let h33 := pos h (eq1037 r) rfl
  let h34 := pos h (eq1038 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq422 r) rfl
  let h37 := pos h (eq424 r) rfl
  let h38 := pos h (eq425 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq699 r) rfl
  let h41 := pos h (eq700 r) rfl
  let h42 := pos h (eq701 r) rfl
  let h43 := pos h (eq702 r) rfl
  let h44 := pos h (eq703 r) rfl
  let h45 := pos h (eq704 r) rfl
  let h46 := pos h (eq1024 r) rfl
  let h47 := pos h (eq1025 r) rfl
  let h48 := pos h (eq1026 r) rfl
  let h49 := pos h (eq1027 r) rfl
  let h50 := pos h (eq1028 r) rfl
  let h51 := pos h (eq477 r) rfl
  let h52 := pos h (eq478 r) rfl
  let h53 := pos h (eq479 r) rfl
  let h54 := pos h (eq738 r) rfl
  let h55 := pos h (eq739 r) rfl
  let h56 := pos h (eq740 r) rfl
  let h57 := pos h (eq609 r) rfl
  let h58 := pos h (eq610 r) rfl
  let h59 := pos h (eq611 r) rfl
  fourTest r.q 2 4 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_7_up r 4 h9 h10 h11 h12 h13)
    (cut2_7_z_up r 7 3 h14 h15 h16 h17 h18)
    (cut4_2_z_7p r 2 h19 h20 h21 h22 h23)
    (cut4_3_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_7_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_7p r 4 h35 h36 h37 h38 h39)
    (cut3_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut3_7_z_up r 4 3 h46 h47 h48 h49 h50)
    (cut7_2_z_up r 3 7 h51 h52 h53)
    (cut7_4_z_up r 3 2 h54 h55 h56)
    (cut7_3_z_up r 3 4 h57 h58 h59)

theorem seed14695 (r : Model) : Yes (asgn r) (seeds 14695) :=
  moveClause r 14695 (sparseMask 0x970348034a034c03500352036a036c036e0372037403ce03d00450045204540458045a0472047404760478047a047c04d604d80558055a055c05600562057405760578057a057c057e05d805da0898089a089c089e08a008aa08ac08ae08b008b208bc08be08c008c208c40a7d0b0b0b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq553 r) rfl
  let h10 := pos h (eq554 r) rfl
  let h11 := pos h (eq555 r) rfl
  let h12 := pos h (eq557 r) rfl
  let h13 := pos h (eq558 r) rfl
  let h14 := pos h (eq1101 r) rfl
  let h15 := pos h (eq1102 r) rfl
  let h16 := pos h (eq1103 r) rfl
  let h17 := pos h (eq1104 r) rfl
  let h18 := pos h (eq1105 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq439 r) rfl
  let h21 := pos h (eq440 r) rfl
  let h22 := pos h (eq442 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq570 r) rfl
  let h25 := pos h (eq571 r) rfl
  let h26 := pos h (eq572 r) rfl
  let h27 := pos h (eq573 r) rfl
  let h28 := pos h (eq574 r) rfl
  let h29 := pos h (eq575 r) rfl
  let h30 := pos h (eq1119 r) rfl
  let h31 := pos h (eq1120 r) rfl
  let h32 := pos h (eq1121 r) rfl
  let h33 := pos h (eq1122 r) rfl
  let h34 := pos h (eq1123 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq422 r) rfl
  let h37 := pos h (eq423 r) rfl
  let h38 := pos h (eq425 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq699 r) rfl
  let h41 := pos h (eq700 r) rfl
  let h42 := pos h (eq701 r) rfl
  let h43 := pos h (eq702 r) rfl
  let h44 := pos h (eq703 r) rfl
  let h45 := pos h (eq704 r) rfl
  let h46 := pos h (eq1110 r) rfl
  let h47 := pos h (eq1111 r) rfl
  let h48 := pos h (eq1112 r) rfl
  let h49 := pos h (eq1113 r) rfl
  let h50 := pos h (eq1114 r) rfl
  let h51 := pos h (eq488 r) rfl
  let h52 := pos h (eq489 r) rfl
  let h53 := pos h (eq749 r) rfl
  let h54 := pos h (eq750 r) rfl
  let h55 := pos h (eq620 r) rfl
  let h56 := pos h (eq621 r) rfl
  fourTest r.q 2 4 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_8_up r 4 h9 h10 h11 h12 h13)
    (cut2_8_z_up r 8 3 h14 h15 h16 h17 h18)
    (cut4_2_z_8p r 2 h19 h20 h21 h22 h23)
    (cut4_3_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_8_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_8p r 4 h35 h36 h37 h38 h39)
    (cut3_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut3_8_z_up r 4 3 h46 h47 h48 h49 h50)
    (cut8_2_z_up r 3 8 h51 h52)
    (cut8_4_z_up r 3 2 h53 h54)
    (cut8_3_z_up r 3 4 h55 h56)

theorem seed14696 (r : Model) : Yes (asgn r) (seeds 14696) :=
  moveClause r 14696 (sparseMask 0x9b0348034a034c034e0352036a036c036e0370037403e20450045204540456045a0472047404760478047a047c04ea0558055a055c055e0562057405760578057a057c057e05ec09260928092a092c092e093409360938093a093c0942094409460948094a0a7d0b110b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq688 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq553 r) rfl
  let h10 := pos h (eq554 r) rfl
  let h11 := pos h (eq555 r) rfl
  let h12 := pos h (eq556 r) rfl
  let h13 := pos h (eq558 r) rfl
  let h14 := pos h (eq1172 r) rfl
  let h15 := pos h (eq1173 r) rfl
  let h16 := pos h (eq1174 r) rfl
  let h17 := pos h (eq1175 r) rfl
  let h18 := pos h (eq1176 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq439 r) rfl
  let h21 := pos h (eq440 r) rfl
  let h22 := pos h (eq441 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq570 r) rfl
  let h25 := pos h (eq571 r) rfl
  let h26 := pos h (eq572 r) rfl
  let h27 := pos h (eq573 r) rfl
  let h28 := pos h (eq574 r) rfl
  let h29 := pos h (eq575 r) rfl
  let h30 := pos h (eq1186 r) rfl
  let h31 := pos h (eq1187 r) rfl
  let h32 := pos h (eq1188 r) rfl
  let h33 := pos h (eq1189 r) rfl
  let h34 := pos h (eq1190 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq422 r) rfl
  let h37 := pos h (eq423 r) rfl
  let h38 := pos h (eq424 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq699 r) rfl
  let h41 := pos h (eq700 r) rfl
  let h42 := pos h (eq701 r) rfl
  let h43 := pos h (eq702 r) rfl
  let h44 := pos h (eq703 r) rfl
  let h45 := pos h (eq704 r) rfl
  let h46 := pos h (eq1179 r) rfl
  let h47 := pos h (eq1180 r) rfl
  let h48 := pos h (eq1181 r) rfl
  let h49 := pos h (eq1182 r) rfl
  let h50 := pos h (eq1183 r) rfl
  let h51 := pos h (eq498 r) rfl
  let h52 := pos h (eq759 r) rfl
  let h53 := pos h (eq630 r) rfl
  fourTest r.q 2 4 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_9_up r 4 h9 h10 h11 h12 h13)
    (cut2_9_z_up r 9 3 h14 h15 h16 h17 h18)
    (cut4_2_z_9p r 2 h19 h20 h21 h22 h23)
    (cut4_3_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_9_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_9p r 4 h35 h36 h37 h38 h39)
    (cut3_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut3_9_z_up r 4 3 h46 h47 h48 h49 h50)
    (cut9_2_z_up r 3 9 h51)
    (cut9_4_z_up r 3 2 h52)
    (cut9_3_z_up r 3 4 h53)

theorem seed14697 (r : Model) : Yes (asgn r) (seeds 14697) :=
  moveClause r 14697 (sparseMask 0x9f0348034a034c034e0350036a036c036e03700372045004520454045604580472047404760478047a047c0558055a055c055e0560057405760578057a057c057e099409960998099a099c09a009a209a409a609a809ac09ae09b009b209b40a7d0b150b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq688 r) rfl
  let h8 := pos h (eq689 r) rfl
  let h9 := pos h (eq553 r) rfl
  let h10 := pos h (eq554 r) rfl
  let h11 := pos h (eq555 r) rfl
  let h12 := pos h (eq556 r) rfl
  let h13 := pos h (eq557 r) rfl
  let h14 := pos h (eq1227 r) rfl
  let h15 := pos h (eq1228 r) rfl
  let h16 := pos h (eq1229 r) rfl
  let h17 := pos h (eq1230 r) rfl
  let h18 := pos h (eq1231 r) rfl
  let h19 := pos h (eq438 r) rfl
  let h20 := pos h (eq439 r) rfl
  let h21 := pos h (eq440 r) rfl
  let h22 := pos h (eq441 r) rfl
  let h23 := pos h (eq442 r) rfl
  let h24 := pos h (eq570 r) rfl
  let h25 := pos h (eq571 r) rfl
  let h26 := pos h (eq572 r) rfl
  let h27 := pos h (eq573 r) rfl
  let h28 := pos h (eq574 r) rfl
  let h29 := pos h (eq575 r) rfl
  let h30 := pos h (eq1239 r) rfl
  let h31 := pos h (eq1240 r) rfl
  let h32 := pos h (eq1241 r) rfl
  let h33 := pos h (eq1242 r) rfl
  let h34 := pos h (eq1243 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq422 r) rfl
  let h37 := pos h (eq423 r) rfl
  let h38 := pos h (eq424 r) rfl
  let h39 := pos h (eq425 r) rfl
  let h40 := pos h (eq699 r) rfl
  let h41 := pos h (eq700 r) rfl
  let h42 := pos h (eq701 r) rfl
  let h43 := pos h (eq702 r) rfl
  let h44 := pos h (eq703 r) rfl
  let h45 := pos h (eq704 r) rfl
  let h46 := pos h (eq1233 r) rfl
  let h47 := pos h (eq1234 r) rfl
  let h48 := pos h (eq1235 r) rfl
  let h49 := pos h (eq1236 r) rfl
  let h50 := pos h (eq1237 r) rfl
  fourTest r.q 2 4 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_10_up r 4 h9 h10 h11 h12 h13)
    (cut2_10_z_up r 10 3 h14 h15 h16 h17 h18)
    (cut4_2_z_10p r 2 h19 h20 h21 h22 h23)
    (cut4_3_z_up r 2 4 h24 h25 h26 h27 h28 h29)
    (cut4_10_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_10p r 4 h35 h36 h37 h38 h39)
    (cut3_4_z_up r 4 2 h40 h41 h42 h43 h44 h45)
    (cut3_10_z_up r 4 3 h46 h47 h48 h49 h50)
    (cut10_2_z_up r 3 10)
    (cut10_4_z_up r 3 2)
    (cut10_3_z_up r 3 4)

theorem seed14698 (r : Model) : Yes (asgn r) (seeds 14698) :=
  moveClause r 14698 (sparseMask 0x8b036c036e0370037203740388038a038c038e03a003a203a403a6055a055c055e05600562059205940596059805aa05ac05ae05b00609064e065006520654067e068006820684069406960698069a0728072a072c072e0752075407560758075a0768076a076c076e0a7d0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq686 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq917 r) rfl
  let h10 := pos h (eq918 r) rfl
  let h11 := pos h (eq919 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq439 r) rfl
  let h18 := pos h (eq440 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq938 r) rfl
  let h23 := pos h (eq939 r) rfl
  let h24 := pos h (eq940 r) rfl
  let h25 := pos h (eq941 r) rfl
  let h26 := pos h (eq942 r) rfl
  let h27 := pos h (eq832 r) rfl
  let h28 := pos h (eq833 r) rfl
  let h29 := pos h (eq834 r) rfl
  let h30 := pos h (eq835 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq467 r) rfl
  let h34 := pos h (eq468 r) rfl
  let h35 := pos h (eq726 r) rfl
  let h36 := pos h (eq727 r) rfl
  let h37 := pos h (eq728 r) rfl
  let h38 := pos h (eq729 r) rfl
  let h39 := pos h (eq843 r) rfl
  let h40 := pos h (eq844 r) rfl
  let h41 := pos h (eq845 r) rfl
  let h42 := pos h (eq846 r) rfl
  let h43 := pos h (eq453 r) rfl
  let h44 := pos h (eq454 r) rfl
  let h45 := pos h (eq455 r) rfl
  let h46 := pos h (eq456 r) rfl
  let h47 := pos h (eq714 r) rfl
  let h48 := pos h (eq715 r) rfl
  let h49 := pos h (eq716 r) rfl
  let h50 := pos h (eq717 r) rfl
  let h51 := pos h (eq949 r) rfl
  let h52 := pos h (eq950 r) rfl
  let h53 := pos h (eq951 r) rfl
  let h54 := pos h (eq952 r) rfl
  fourTest r.q 2 4 6 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_5_up r 4 h9 h10 h11 h12)
    (cut2_5_z_6p r 5 h13 h14 h15 h16)
    (cut4_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut4_6_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_5_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_up r 4 5 h31 h32 h33 h34)
    (cut6_4_z_up r 4 2 h35 h36 h37 h38)
    (cut6_5_z_up r 4 6 h39 h40 h41 h42)
    (cut5_2_6_up r 5 h43 h44 h45 h46)
    (cut5_4_6_up r 2 h47 h48 h49 h50)
    (cut5_6_z_up r 6 4 h51 h52 h53 h54)

theorem seed14699 (r : Model) : Yes (asgn r) (seeds 14699) :=
  moveClause r 14699 (sparseMask 0x93036a036c03700372037403a203a403a603b803ba03bc0558055a055e0560056205aa05ac05ae05b005c205c405c60726072a072c072e0752075407560758075a077c077e078007b507ea07ee07f007f2081208160818081a0838083a083c0a7d0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq918 r) rfl
  let h11 := pos h (eq919 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq938 r) rfl
  let h23 := pos h (eq939 r) rfl
  let h24 := pos h (eq940 r) rfl
  let h25 := pos h (eq941 r) rfl
  let h26 := pos h (eq942 r) rfl
  let h27 := pos h (eq1034 r) rfl
  let h28 := pos h (eq1036 r) rfl
  let h29 := pos h (eq1037 r) rfl
  let h30 := pos h (eq1038 r) rfl
  let h31 := pos h (eq466 r) rfl
  let h32 := pos h (eq467 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq728 r) rfl
  let h37 := pos h (eq729 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq477 r) rfl
  let h42 := pos h (eq478 r) rfl
  let h43 := pos h (eq479 r) rfl
  let h44 := pos h (eq738 r) rfl
  let h45 := pos h (eq739 r) rfl
  let h46 := pos h (eq740 r) rfl
  let h47 := pos h (eq959 r) rfl
  let h48 := pos h (eq960 r) rfl
  let h49 := pos h (eq961 r) rfl
  fourTest r.q 2 4 6 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_7_up r 4 h9 h10 h11 h12)
    (cut2_7_z_6p r 7 h13 h14 h15 h16)
    (cut4_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut4_6_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_7_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_7p r 4 h31 h32 h33)
    (cut6_4_z_up r 4 2 h34 h35 h36 h37)
    (cut6_7_z_up r 4 6 h38 h39 h40)
    (cut7_2_z_up r 6 7 h41 h42 h43)
    (cut7_4_z_up r 6 2 h44 h45 h46)
    (cut7_6_z_up r 6 4 h47 h48 h49)

theorem seed14700 (r : Model) : Yes (asgn r) (seeds 14700) :=
  moveClause r 14700 (sparseMask 0x97036a036c036e0372037403a003a403a603ce03d00558055a055c0560056205aa05ac05ae05b005d805da07260728072c072e0752075407560758075a078e079008690898089c089e08a008bc08c008c208c408de08e008e20a7d0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq917 r) rfl
  let h11 := pos h (eq919 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq440 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq938 r) rfl
  let h23 := pos h (eq939 r) rfl
  let h24 := pos h (eq940 r) rfl
  let h25 := pos h (eq941 r) rfl
  let h26 := pos h (eq942 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1121 r) rfl
  let h29 := pos h (eq1122 r) rfl
  let h30 := pos h (eq1123 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq467 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq728 r) rfl
  let h37 := pos h (eq729 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq488 r) rfl
  let h42 := pos h (eq489 r) rfl
  let h43 := pos h (eq749 r) rfl
  let h44 := pos h (eq750 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 2 4 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_8_up r 4 h9 h10 h11 h12)
    (cut2_8_z_6p r 8 h13 h14 h15 h16)
    (cut4_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut4_6_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_8_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_8p r 4 h31 h32 h33)
    (cut6_4_z_up r 4 2 h34 h35 h36 h37)
    (cut6_8_z_up r 4 6 h38 h39 h40)
    (cut8_2_z_up r 6 8 h41 h42)
    (cut8_4_z_up r 6 2 h43 h44)
    (cut8_6_z_up r 6 4 h45 h46)

theorem seed14701 (r : Model) : Yes (asgn r) (seeds 14701) :=
  moveClause r 14701 (sparseMask 0x9b036a036c036e0370037403a003a203a603e20558055a055c055e056205aa05ac05ae05b005ec07260728072a072e0752075407560758075a079e09010926092a092c092e094209460948094a095c095e09600a7d0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq688 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq917 r) rfl
  let h11 := pos h (eq918 r) rfl
  let h12 := pos h (eq920 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq440 r) rfl
  let h20 := pos h (eq441 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq938 r) rfl
  let h23 := pos h (eq939 r) rfl
  let h24 := pos h (eq940 r) rfl
  let h25 := pos h (eq941 r) rfl
  let h26 := pos h (eq942 r) rfl
  let h27 := pos h (eq1186 r) rfl
  let h28 := pos h (eq1188 r) rfl
  let h29 := pos h (eq1189 r) rfl
  let h30 := pos h (eq1190 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq728 r) rfl
  let h37 := pos h (eq729 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq498 r) rfl
  let h42 := pos h (eq759 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 2 4 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_9_up r 4 h9 h10 h11 h12)
    (cut2_9_z_6p r 9 h13 h14 h15 h16)
    (cut4_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut4_6_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_9_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_9p r 4 h31 h32 h33)
    (cut6_4_z_up r 4 2 h34 h35 h36 h37)
    (cut6_9_z_up r 4 6 h38 h39 h40)
    (cut9_2_z_up r 6 9 h41)
    (cut9_4_z_up r 6 2 h42)
    (cut9_6_z_up r 6 4 h43)

theorem seed14702 (r : Model) : Yes (asgn r) (seeds 14702) :=
  moveClause r 14702 (sparseMask 0x9f036a036c036e0370037203a003a203a40558055a055c055e056005aa05ac05ae05b007260728072a072c0752075407560758075a097509940998099a099c09ac09b009b209b409c209c409c60a7d0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq688 r) rfl
  let h8 := pos h (eq689 r) rfl
  let h9 := pos h (eq916 r) rfl
  let h10 := pos h (eq917 r) rfl
  let h11 := pos h (eq918 r) rfl
  let h12 := pos h (eq919 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq440 r) rfl
  let h20 := pos h (eq441 r) rfl
  let h21 := pos h (eq442 r) rfl
  let h22 := pos h (eq938 r) rfl
  let h23 := pos h (eq939 r) rfl
  let h24 := pos h (eq940 r) rfl
  let h25 := pos h (eq941 r) rfl
  let h26 := pos h (eq942 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1241 r) rfl
  let h29 := pos h (eq1242 r) rfl
  let h30 := pos h (eq1243 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq467 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq728 r) rfl
  let h37 := pos h (eq729 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 2 4 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_6_10_up r 4 h9 h10 h11 h12)
    (cut2_10_z_6p r 10 h13 h14 h15 h16)
    (cut4_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut4_6_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_10_z_6p r 2 h27 h28 h29 h30)
    (cut6_2_z_10p r 4 h31 h32 h33)
    (cut6_4_z_up r 4 2 h34 h35 h36 h37)
    (cut6_10_z_up r 4 6 h38 h39 h40)
    (cut10_2_z_up r 6 10)
    (cut10_4_z_up r 6 2)
    (cut10_6_z_up r 6 4)

theorem seed14703 (r : Model) : Yes (asgn r) (seeds 14703) :=
  moveClause r 14703 (sparseMask 0x8b036c036e0370037203740386038a038c038e03b803ba03bc055a055c055e05600562059005940596059805c205c405c6060f064c065006520654067c06800682068406aa06ac06ae07ec07ee07f007f20812081408160818081a08260828082a082c0a7d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq686 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1015 r) rfl
  let h10 := pos h (eq1016 r) rfl
  let h11 := pos h (eq1017 r) rfl
  let h12 := pos h (eq1018 r) rfl
  let h13 := pos h (eq807 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq439 r) rfl
  let h18 := pos h (eq440 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq831 r) rfl
  let h28 := pos h (eq833 r) rfl
  let h29 := pos h (eq834 r) rfl
  let h30 := pos h (eq835 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq479 r) rfl
  let h34 := pos h (eq738 r) rfl
  let h35 := pos h (eq739 r) rfl
  let h36 := pos h (eq740 r) rfl
  let h37 := pos h (eq854 r) rfl
  let h38 := pos h (eq855 r) rfl
  let h39 := pos h (eq856 r) rfl
  let h40 := pos h (eq452 r) rfl
  let h41 := pos h (eq454 r) rfl
  let h42 := pos h (eq455 r) rfl
  let h43 := pos h (eq456 r) rfl
  let h44 := pos h (eq713 r) rfl
  let h45 := pos h (eq715 r) rfl
  let h46 := pos h (eq716 r) rfl
  let h47 := pos h (eq717 r) rfl
  let h48 := pos h (eq1044 r) rfl
  let h49 := pos h (eq1045 r) rfl
  let h50 := pos h (eq1046 r) rfl
  let h51 := pos h (eq1047 r) rfl
  fourTest r.q 2 4 7 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_5_up r 4 h9 h10 h11 h12)
    (cut2_5_z_7p r 5 h13 h14 h15 h16)
    (cut4_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_5_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_up r 4 5 h31 h32 h33)
    (cut7_4_z_up r 4 2 h34 h35 h36)
    (cut7_5_z_up r 4 7 h37 h38 h39)
    (cut5_2_7_up r 5 h40 h41 h42 h43)
    (cut5_4_7_up r 2 h44 h45 h46 h47)
    (cut5_7_z_up r 7 4 h48 h49 h50 h51)

theorem seed14704 (r : Model) : Yes (asgn r) (seeds 14704) :=
  moveClause r 14704 (sparseMask 0x8f036a036e03700372037403a203a403a603b803ba03bc0558055c055e0560056205ac05ae05b005c205c405c606ed0726072a072c072e075207560758075a077c077e078007ea07ee07f007f20812081408160818081a0838083a083c0a7d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1014 r) rfl
  let h10 := pos h (eq1016 r) rfl
  let h11 := pos h (eq1017 r) rfl
  let h12 := pos h (eq1018 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq440 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq938 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq942 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq479 r) rfl
  let h34 := pos h (eq738 r) rfl
  let h35 := pos h (eq739 r) rfl
  let h36 := pos h (eq740 r) rfl
  let h37 := pos h (eq959 r) rfl
  let h38 := pos h (eq960 r) rfl
  let h39 := pos h (eq961 r) rfl
  let h40 := pos h (eq466 r) rfl
  let h41 := pos h (eq467 r) rfl
  let h42 := pos h (eq468 r) rfl
  let h43 := pos h (eq727 r) rfl
  let h44 := pos h (eq728 r) rfl
  let h45 := pos h (eq729 r) rfl
  let h46 := pos h (eq1053 r) rfl
  let h47 := pos h (eq1054 r) rfl
  let h48 := pos h (eq1055 r) rfl
  fourTest r.q 2 4 7 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_6_up r 4 h9 h10 h11 h12)
    (cut2_6_z_7p r 6 h13 h14 h15 h16)
    (cut4_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_6_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_up r 4 6 h31 h32 h33)
    (cut7_4_z_up r 4 2 h34 h35 h36)
    (cut7_6_z_up r 4 7 h37 h38 h39)
    (cut6_2_7_up r 6 h40 h41 h42)
    (cut6_4_7_up r 2 h43 h44 h45)
    (cut6_7_z_up r 7 4 h46 h47 h48)

theorem seed14705 (r : Model) : Yes (asgn r) (seeds 14705) :=
  moveClause r 14705 (sparseMask 0x97036a036c036e0372037403ba03bc03ce03d00558055a055c0560056205c205c405c605d805da07ea07ec07f007f20812081408160818081a0848084a086d0898089a089e08a008bc08be08c208c408ec08ee0a7d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1014 r) rfl
  let h10 := pos h (eq1015 r) rfl
  let h11 := pos h (eq1017 r) rfl
  let h12 := pos h (eq1018 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1102 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq440 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1122 r) rfl
  let h30 := pos h (eq1123 r) rfl
  let h31 := pos h (eq478 r) rfl
  let h32 := pos h (eq479 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq488 r) rfl
  let h39 := pos h (eq489 r) rfl
  let h40 := pos h (eq749 r) rfl
  let h41 := pos h (eq750 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 2 4 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_8_up r 4 h9 h10 h11 h12)
    (cut2_8_z_7p r 8 h13 h14 h15 h16)
    (cut4_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_8_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_8p r 4 h31 h32)
    (cut7_4_z_up r 4 2 h33 h34 h35)
    (cut7_8_z_up r 4 7 h36 h37)
    (cut8_2_z_up r 7 8 h38 h39)
    (cut8_4_z_up r 7 2 h40 h41)
    (cut8_7_z_up r 7 4 h42 h43)

theorem seed14706 (r : Model) : Yes (asgn r) (seeds 14706) :=
  moveClause r 14706 (sparseMask 0x9b036a036c036e0370037403b803bc03e20558055a055c055e056205c205c405c605ec07ea07ec07ee07f20812081408160818081a0856090509260928092c092e094209440948094a096609680a7d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq688 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1014 r) rfl
  let h10 := pos h (eq1015 r) rfl
  let h11 := pos h (eq1016 r) rfl
  let h12 := pos h (eq1018 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1173 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq440 r) rfl
  let h20 := pos h (eq441 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq1186 r) rfl
  let h28 := pos h (eq1187 r) rfl
  let h29 := pos h (eq1189 r) rfl
  let h30 := pos h (eq1190 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq479 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq498 r) rfl
  let h39 := pos h (eq759 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 2 4 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_9_up r 4 h9 h10 h11 h12)
    (cut2_9_z_7p r 9 h13 h14 h15 h16)
    (cut4_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_9_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_9p r 4 h31 h32)
    (cut7_4_z_up r 4 2 h33 h34 h35)
    (cut7_9_z_up r 4 7 h36 h37)
    (cut9_2_z_up r 7 9 h38)
    (cut9_4_z_up r 7 2 h39)
    (cut9_7_z_up r 7 4 h40)

theorem seed14707 (r : Model) : Yes (asgn r) (seeds 14707) :=
  moveClause r 14707 (sparseMask 0x9f036a036c036e0370037203b803ba0558055a055c055e056005c205c405c607ea07ec07ee07f00812081408160818081a097909940996099a099c09ac09ae09b209b409ca09cc0a7d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq688 r) rfl
  let h8 := pos h (eq689 r) rfl
  let h9 := pos h (eq1014 r) rfl
  let h10 := pos h (eq1015 r) rfl
  let h11 := pos h (eq1016 r) rfl
  let h12 := pos h (eq1017 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq440 r) rfl
  let h20 := pos h (eq441 r) rfl
  let h21 := pos h (eq442 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1240 r) rfl
  let h29 := pos h (eq1242 r) rfl
  let h30 := pos h (eq1243 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 2 4 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_7_10_up r 4 h9 h10 h11 h12)
    (cut2_10_z_7p r 10 h13 h14 h15 h16)
    (cut4_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_10_z_7p r 2 h27 h28 h29 h30)
    (cut7_2_z_10p r 4 h31 h32)
    (cut7_4_z_up r 4 2 h33 h34 h35)
    (cut7_10_z_up r 4 7 h36 h37)
    (cut10_2_z_up r 7 10)
    (cut10_4_z_up r 7 2)
    (cut10_7_z_up r 7 4)

theorem seed14708 (r : Model) : Yes (asgn r) (seeds 14708) :=
  moveClause r 14708 (sparseMask 0x8b036c036e03700372037403860388038c038e03ce03d0055a055c055e05600562059005920596059805d805da0615064c064e06520654067c067e0682068406be06c0089a089c089e08a008bc08be08c008c208c408ce08d008d208d40a7d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq686 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1102 r) rfl
  let h10 := pos h (eq1103 r) rfl
  let h11 := pos h (eq1104 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq807 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq439 r) rfl
  let h18 := pos h (eq440 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq831 r) rfl
  let h28 := pos h (eq832 r) rfl
  let h29 := pos h (eq834 r) rfl
  let h30 := pos h (eq835 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq489 r) rfl
  let h33 := pos h (eq749 r) rfl
  let h34 := pos h (eq750 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq452 r) rfl
  let h38 := pos h (eq453 r) rfl
  let h39 := pos h (eq455 r) rfl
  let h40 := pos h (eq456 r) rfl
  let h41 := pos h (eq713 r) rfl
  let h42 := pos h (eq714 r) rfl
  let h43 := pos h (eq716 r) rfl
  let h44 := pos h (eq717 r) rfl
  let h45 := pos h (eq1128 r) rfl
  let h46 := pos h (eq1129 r) rfl
  let h47 := pos h (eq1130 r) rfl
  let h48 := pos h (eq1131 r) rfl
  fourTest r.q 2 4 8 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_5_up r 4 h9 h10 h11 h12)
    (cut2_5_z_8p r 5 h13 h14 h15 h16)
    (cut4_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_5_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_up r 4 5 h31 h32)
    (cut8_4_z_up r 4 2 h33 h34)
    (cut8_5_z_up r 4 8 h35 h36)
    (cut5_2_8_up r 5 h37 h38 h39 h40)
    (cut5_4_8_up r 2 h41 h42 h43 h44)
    (cut5_8_z_up r 8 4 h45 h46 h47 h48)

theorem seed14709 (r : Model) : Yes (asgn r) (seeds 14709) :=
  moveClause r 14709 (sparseMask 0x8f036a036e03700372037403a003a403a603ce03d00558055c055e0560056205aa05ae05b005d805da06f307260728072c072e075207540758075a078e07900898089c089e08a008bc08be08c008c208c408de08e008e20a7d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1103 r) rfl
  let h11 := pos h (eq1104 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq440 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq938 r) rfl
  let h28 := pos h (eq939 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq942 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq489 r) rfl
  let h33 := pos h (eq749 r) rfl
  let h34 := pos h (eq750 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq465 r) rfl
  let h38 := pos h (eq467 r) rfl
  let h39 := pos h (eq468 r) rfl
  let h40 := pos h (eq726 r) rfl
  let h41 := pos h (eq728 r) rfl
  let h42 := pos h (eq729 r) rfl
  let h43 := pos h (eq1136 r) rfl
  let h44 := pos h (eq1137 r) rfl
  let h45 := pos h (eq1138 r) rfl
  fourTest r.q 2 4 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_6_up r 4 h9 h10 h11 h12)
    (cut2_6_z_8p r 6 h13 h14 h15 h16)
    (cut4_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_6_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_up r 4 6 h31 h32)
    (cut8_4_z_up r 4 2 h33 h34)
    (cut8_6_z_up r 4 8 h35 h36)
    (cut6_2_8_up r 6 h37 h38 h39)
    (cut6_4_8_up r 2 h40 h41 h42)
    (cut6_8_z_up r 8 4 h43 h44 h45)

theorem seed14710 (r : Model) : Yes (asgn r) (seeds 14710) :=
  moveClause r 14710 (sparseMask 0x93036a036c03700372037403ba03bc03ce03d00558055a055e0560056205c405c605d805da07bb07ea07ec07f007f2081208140818081a0848084a0898089a089e08a008bc08be08c008c208c408ec08ee0a7d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1102 r) rfl
  let h11 := pos h (eq1104 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1015 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq1034 r) rfl
  let h28 := pos h (eq1035 r) rfl
  let h29 := pos h (eq1037 r) rfl
  let h30 := pos h (eq1038 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq489 r) rfl
  let h33 := pos h (eq749 r) rfl
  let h34 := pos h (eq750 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq478 r) rfl
  let h38 := pos h (eq479 r) rfl
  let h39 := pos h (eq739 r) rfl
  let h40 := pos h (eq740 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 2 4 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_7_up r 4 h9 h10 h11 h12)
    (cut2_7_z_8p r 7 h13 h14 h15 h16)
    (cut4_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_7_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_up r 4 7 h31 h32)
    (cut8_4_z_up r 4 2 h33 h34)
    (cut8_7_z_up r 4 8 h35 h36)
    (cut7_2_8_up r 7 h37 h38)
    (cut7_4_8_up r 2 h39 h40)
    (cut7_8_z_up r 8 4 h41 h42)

theorem seed14711 (r : Model) : Yes (asgn r) (seeds 14711) :=
  moveClause r 14711 (sparseMask 0x9b036a036c036e0370037403d003e20558055a055c055e056205d805da05ec0898089a089c08a008bc08be08c008c208c408f6090909260928092a092e094209440946094a096e0a7d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq688 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1102 r) rfl
  let h11 := pos h (eq1103 r) rfl
  let h12 := pos h (eq1105 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1173 r) rfl
  let h15 := pos h (eq1174 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq440 r) rfl
  let h20 := pos h (eq441 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq1186 r) rfl
  let h28 := pos h (eq1187 r) rfl
  let h29 := pos h (eq1188 r) rfl
  let h30 := pos h (eq1190 r) rfl
  let h31 := pos h (eq489 r) rfl
  let h32 := pos h (eq749 r) rfl
  let h33 := pos h (eq750 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq498 r) rfl
  let h36 := pos h (eq759 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 2 4 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_9_up r 4 h9 h10 h11 h12)
    (cut2_9_z_8p r 9 h13 h14 h15 h16)
    (cut4_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_9_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_9p r 4 h31)
    (cut8_4_z_up r 4 2 h32 h33)
    (cut8_9_z_up r 4 8 h34)
    (cut9_2_z_up r 8 9 h35)
    (cut9_4_z_up r 8 2 h36)
    (cut9_8_z_up r 8 4 h37)

theorem seed14712 (r : Model) : Yes (asgn r) (seeds 14712) :=
  moveClause r 14712 (sparseMask 0x9f036a036c036e0370037203ce0558055a055c055e056005d805da0898089a089c089e08bc08be08c008c208c4097d099409960998099c09ac09ae09b009b409d00a7d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq688 r) rfl
  let h8 := pos h (eq689 r) rfl
  let h9 := pos h (eq1101 r) rfl
  let h10 := pos h (eq1102 r) rfl
  let h11 := pos h (eq1103 r) rfl
  let h12 := pos h (eq1104 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq440 r) rfl
  let h20 := pos h (eq441 r) rfl
  let h21 := pos h (eq442 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1240 r) rfl
  let h29 := pos h (eq1241 r) rfl
  let h30 := pos h (eq1243 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq749 r) rfl
  let h33 := pos h (eq750 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 2 4 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_8_10_up r 4 h9 h10 h11 h12)
    (cut2_10_z_8p r 10 h13 h14 h15 h16)
    (cut4_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_10_z_8p r 2 h27 h28 h29 h30)
    (cut8_2_z_10p r 4 h31)
    (cut8_4_z_up r 4 2 h32 h33)
    (cut8_10_z_up r 4 8 h34)
    (cut10_2_z_up r 8 10)
    (cut10_4_z_up r 8 2)
    (cut10_8_z_up r 8 4)

theorem seed14713 (r : Model) : Yes (asgn r) (seeds 14713) :=
  moveClause r 14713 (sparseMask 0x8b036c036e03700372037403860388038a038e03e2055a055c055e05600562059005920594059805ec061b064c064e06500654067c067e0680068406d00928092a092c092e0942094409460948094a09500952095409560a7d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq686 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1173 r) rfl
  let h10 := pos h (eq1174 r) rfl
  let h11 := pos h (eq1175 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq807 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq439 r) rfl
  let h18 := pos h (eq440 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq831 r) rfl
  let h28 := pos h (eq832 r) rfl
  let h29 := pos h (eq833 r) rfl
  let h30 := pos h (eq835 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq452 r) rfl
  let h35 := pos h (eq453 r) rfl
  let h36 := pos h (eq454 r) rfl
  let h37 := pos h (eq456 r) rfl
  let h38 := pos h (eq713 r) rfl
  let h39 := pos h (eq714 r) rfl
  let h40 := pos h (eq715 r) rfl
  let h41 := pos h (eq717 r) rfl
  let h42 := pos h (eq1193 r) rfl
  let h43 := pos h (eq1194 r) rfl
  let h44 := pos h (eq1195 r) rfl
  let h45 := pos h (eq1196 r) rfl
  fourTest r.q 2 4 9 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_5_up r 4 h9 h10 h11 h12)
    (cut2_5_z_9p r 5 h13 h14 h15 h16)
    (cut4_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_5_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 4 5 h31)
    (cut9_4_z_up r 4 2 h32)
    (cut9_5_z_up r 4 9 h33)
    (cut5_2_9_up r 5 h34 h35 h36 h37)
    (cut5_4_9_up r 2 h38 h39 h40 h41)
    (cut5_9_z_up r 9 4 h42 h43 h44 h45)

theorem seed14714 (r : Model) : Yes (asgn r) (seeds 14714) :=
  moveClause r 14714 (sparseMask 0x8f036a036e03700372037403a003a203a603e20558055c055e0560056205aa05ac05b005ec06f907260728072a072e075207540756075a079e0926092a092c092e0942094409460948094a095c095e09600a7d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1174 r) rfl
  let h11 := pos h (eq1175 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq440 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq938 r) rfl
  let h28 := pos h (eq939 r) rfl
  let h29 := pos h (eq940 r) rfl
  let h30 := pos h (eq942 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq468 r) rfl
  let h37 := pos h (eq726 r) rfl
  let h38 := pos h (eq727 r) rfl
  let h39 := pos h (eq729 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 2 4 9 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_6_up r 4 h9 h10 h11 h12)
    (cut2_6_z_9p r 6 h13 h14 h15 h16)
    (cut4_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_6_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 4 6 h31)
    (cut9_4_z_up r 4 2 h32)
    (cut9_6_z_up r 4 9 h33)
    (cut6_2_9_up r 6 h34 h35 h36)
    (cut6_4_9_up r 2 h37 h38 h39)
    (cut6_9_z_up r 9 4 h40 h41 h42)

theorem seed14715 (r : Model) : Yes (asgn r) (seeds 14715) :=
  moveClause r 14715 (sparseMask 0x93036a036c03700372037403b803bc03e20558055a055e0560056205c205c605ec07c107ea07ec07ee07f2081208140816081a085609260928092c092e0942094409460948094a096609680a7d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1173 r) rfl
  let h11 := pos h (eq1175 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1015 r) rfl
  let h15 := pos h (eq1016 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq1034 r) rfl
  let h28 := pos h (eq1035 r) rfl
  let h29 := pos h (eq1036 r) rfl
  let h30 := pos h (eq1038 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq477 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq738 r) rfl
  let h37 := pos h (eq740 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 2 4 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_7_up r 4 h9 h10 h11 h12)
    (cut2_7_z_9p r 7 h13 h14 h15 h16)
    (cut4_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_7_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 4 7 h31)
    (cut9_4_z_up r 4 2 h32)
    (cut9_7_z_up r 4 9 h33)
    (cut7_2_9_up r 7 h34 h35)
    (cut7_4_9_up r 2 h36 h37)
    (cut7_9_z_up r 9 4 h38 h39)

theorem seed14716 (r : Model) : Yes (asgn r) (seeds 14716) :=
  moveClause r 14716 (sparseMask 0x97036a036c036e0372037403d003e20558055a055c0560056205da05ec08730898089a089c08a008bc08be08c008c408f609260928092a092e0942094409460948094a096e0a7d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1173 r) rfl
  let h11 := pos h (eq1174 r) rfl
  let h12 := pos h (eq1176 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1102 r) rfl
  let h15 := pos h (eq1103 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq440 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1121 r) rfl
  let h30 := pos h (eq1123 r) rfl
  let h31 := pos h (eq498 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq750 r) rfl
  let h36 := pos h (eq1208 r) rfl
  fourTest r.q 2 4 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_8_up r 4 h9 h10 h11 h12)
    (cut2_8_z_9p r 8 h13 h14 h15 h16)
    (cut4_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_8_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_up r 4 8 h31)
    (cut9_4_z_up r 4 2 h32)
    (cut9_8_z_up r 4 9 h33)
    (cut8_2_9_up r 8 h34)
    (cut8_4_9_up r 2 h35)
    (cut8_9_z_up r 9 4 h36)

theorem seed14717 (r : Model) : Yes (asgn r) (seeds 14717) :=
  moveClause r 14717 (sparseMask 0x9f036a036c036e037003720558055a055c055e056005ec09260928092a092c0942094409460948094a0981099409960998099a09ac09ae09b009b20a7d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq688 r) rfl
  let h8 := pos h (eq689 r) rfl
  let h9 := pos h (eq1172 r) rfl
  let h10 := pos h (eq1173 r) rfl
  let h11 := pos h (eq1174 r) rfl
  let h12 := pos h (eq1175 r) rfl
  let h13 := pos h (eq1227 r) rfl
  let h14 := pos h (eq1228 r) rfl
  let h15 := pos h (eq1229 r) rfl
  let h16 := pos h (eq1230 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq440 r) rfl
  let h20 := pos h (eq441 r) rfl
  let h21 := pos h (eq442 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1240 r) rfl
  let h29 := pos h (eq1241 r) rfl
  let h30 := pos h (eq1242 r) rfl
  let h31 := pos h (eq759 r) rfl
  fourTest r.q 2 4 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_4_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_9_10_up r 4 h9 h10 h11 h12)
    (cut2_10_z_9p r 10 h13 h14 h15 h16)
    (cut4_2_z_10p r 2 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_10_z_9p r 2 h27 h28 h29 h30)
    (cut9_2_z_10p r 4)
    (cut9_4_z_up r 4 2 h31)
    (cut9_10_z_up r 4 9)
    (cut10_2_z_up r 9 10)
    (cut10_4_z_up r 9 2)
    (cut10_9_z_up r 9 4)

theorem seed14718 (r : Model) : Yes (asgn r) (seeds 14718) :=
  moveClause r 14718 (sparseMask 0x8b036c036e03700372037403860388038a038c055a055c055e0560056205900592059405960621064c064e06500652067c067e0680068209960998099a099c09ac09ae09b009b209b409b809ba09bc09be0a7d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq686 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1228 r) rfl
  let h10 := pos h (eq1229 r) rfl
  let h11 := pos h (eq1230 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq807 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq439 r) rfl
  let h18 := pos h (eq440 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  let h26 := pos h (eq1243 r) rfl
  let h27 := pos h (eq831 r) rfl
  let h28 := pos h (eq832 r) rfl
  let h29 := pos h (eq833 r) rfl
  let h30 := pos h (eq834 r) rfl
  let h31 := pos h (eq452 r) rfl
  let h32 := pos h (eq453 r) rfl
  let h33 := pos h (eq454 r) rfl
  let h34 := pos h (eq455 r) rfl
  let h35 := pos h (eq713 r) rfl
  let h36 := pos h (eq714 r) rfl
  let h37 := pos h (eq715 r) rfl
  let h38 := pos h (eq716 r) rfl
  let h39 := pos h (eq1245 r) rfl
  let h40 := pos h (eq1246 r) rfl
  let h41 := pos h (eq1247 r) rfl
  let h42 := pos h (eq1248 r) rfl
  fourTest r.q 2 4 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_5_up r 4 h9 h10 h11 h12)
    (cut2_5_z_10p r 5 h13 h14 h15 h16)
    (cut4_2_z_5p r 2 h17 h18 h19 h20 h21)
    (cut4_10_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_5_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 4 5)
    (cut10_4_z_up r 4 2)
    (cut10_5_z_up r 4 10)
    (cut5_2_10_up r 5 h31 h32 h33 h34)
    (cut5_4_10_up r 2 h35 h36 h37 h38)
    (cut5_10_z_up r 10 4 h39 h40 h41 h42)

theorem seed14719 (r : Model) : Yes (asgn r) (seeds 14719) :=
  moveClause r 14719 (sparseMask 0x8f036a036e03700372037403a003a203a40558055c055e0560056205aa05ac05ae06ff07260728072a072c075207540756075809940998099a099c09ac09ae09b009b209b409c209c409c60a7d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq687 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1229 r) rfl
  let h11 := pos h (eq1230 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq917 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq919 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq440 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  let h26 := pos h (eq1243 r) rfl
  let h27 := pos h (eq938 r) rfl
  let h28 := pos h (eq939 r) rfl
  let h29 := pos h (eq940 r) rfl
  let h30 := pos h (eq941 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq467 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq728 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 2 4 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_6_up r 4 h9 h10 h11 h12)
    (cut2_6_z_10p r 6 h13 h14 h15 h16)
    (cut4_2_z_6p r 2 h17 h18 h19 h20 h21)
    (cut4_10_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_6_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 4 6)
    (cut10_4_z_up r 4 2)
    (cut10_6_z_up r 4 10)
    (cut6_2_10_up r 6 h31 h32 h33)
    (cut6_4_10_up r 2 h34 h35 h36)
    (cut6_10_z_up r 10 4 h37 h38 h39)

end ElevenFiveSAT
