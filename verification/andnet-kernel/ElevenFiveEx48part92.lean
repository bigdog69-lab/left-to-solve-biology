import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed14720 (r : Model) : Yes (asgn r) (seeds 14720) :=
  moveClause r 14720 (sparseMask 0x93036a036c03700372037403b803ba0558055a055e0560056205c205c407c707ea07ec07ee07f0081208140816081809940996099a099c09ac09ae09b009b209b409ca09cc0a7d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq688 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1228 r) rfl
  let h11 := pos h (eq1230 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq1014 r) rfl
  let h14 := pos h (eq1015 r) rfl
  let h15 := pos h (eq1016 r) rfl
  let h16 := pos h (eq1017 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq441 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  let h26 := pos h (eq1243 r) rfl
  let h27 := pos h (eq1034 r) rfl
  let h28 := pos h (eq1035 r) rfl
  let h29 := pos h (eq1036 r) rfl
  let h30 := pos h (eq1037 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 2 4 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_7_up r 4 h9 h10 h11 h12)
    (cut2_7_z_10p r 7 h13 h14 h15 h16)
    (cut4_2_z_7p r 2 h17 h18 h19 h20 h21)
    (cut4_10_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_7_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 4 7)
    (cut10_4_z_up r 4 2)
    (cut10_7_z_up r 4 10)
    (cut7_2_10_up r 7 h31 h32)
    (cut7_4_10_up r 2 h33 h34)
    (cut7_10_z_up r 10 4 h35 h36)

theorem seed14721 (r : Model) : Yes (asgn r) (seeds 14721) :=
  moveClause r 14721 (sparseMask 0x97036a036c036e0372037403ce0558055a055c0560056205d808790898089a089c089e08bc08be08c008c2099409960998099c09ac09ae09b009b209b409d00a7d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq689 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1228 r) rfl
  let h11 := pos h (eq1229 r) rfl
  let h12 := pos h (eq1231 r) rfl
  let h13 := pos h (eq1101 r) rfl
  let h14 := pos h (eq1102 r) rfl
  let h15 := pos h (eq1103 r) rfl
  let h16 := pos h (eq1104 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq440 r) rfl
  let h20 := pos h (eq442 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  let h26 := pos h (eq1243 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1121 r) rfl
  let h30 := pos h (eq1122 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq749 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 2 4 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_8_up r 4 h9 h10 h11 h12)
    (cut2_8_z_10p r 8 h13 h14 h15 h16)
    (cut4_2_z_8p r 2 h17 h18 h19 h20 h21)
    (cut4_10_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_8_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 4 8)
    (cut10_4_z_up r 4 2)
    (cut10_8_z_up r 4 10)
    (cut8_2_10_up r 8 h31)
    (cut8_4_10_up r 2 h32)
    (cut8_10_z_up r 10 4 h33)

theorem seed14722 (r : Model) : Yes (asgn r) (seeds 14722) :=
  moveClause r 14722 (sparseMask 0x9b036a036c036e037003740558055a055c055e0562090f09260928092a092c0942094409460948099409960998099a09ac09ae09b009b209b40a7d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1344 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq685 r) rfl
  let h5 := pos h (eq686 r) rfl
  let h6 := pos h (eq687 r) rfl
  let h7 := pos h (eq688 r) rfl
  let h8 := pos h (eq690 r) rfl
  let h9 := pos h (eq1227 r) rfl
  let h10 := pos h (eq1228 r) rfl
  let h11 := pos h (eq1229 r) rfl
  let h12 := pos h (eq1230 r) rfl
  let h13 := pos h (eq1172 r) rfl
  let h14 := pos h (eq1173 r) rfl
  let h15 := pos h (eq1174 r) rfl
  let h16 := pos h (eq1175 r) rfl
  let h17 := pos h (eq438 r) rfl
  let h18 := pos h (eq439 r) rfl
  let h19 := pos h (eq440 r) rfl
  let h20 := pos h (eq441 r) rfl
  let h21 := pos h (eq443 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  let h26 := pos h (eq1243 r) rfl
  let h27 := pos h (eq1186 r) rfl
  let h28 := pos h (eq1187 r) rfl
  let h29 := pos h (eq1188 r) rfl
  let h30 := pos h (eq1189 r) rfl
  fourTest r.q 2 4 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_4_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_10_9_up r 4 h9 h10 h11 h12)
    (cut2_9_z_10p r 9 h13 h14 h15 h16)
    (cut4_2_z_9p r 2 h17 h18 h19 h20 h21)
    (cut4_10_z_up r 2 4 h22 h23 h24 h25 h26)
    (cut4_9_z_10p r 2 h27 h28 h29 h30)
    (cut10_2_z_up r 4 9)
    (cut10_4_z_up r 4 2)
    (cut10_9_z_up r 4 10)
    (cut9_2_10_up r 9)
    (cut9_4_10_up r 2)
    (cut9_10_z_up r 10 4)

theorem seed14723 (r : Model) : Yes (asgn r) (seeds 14723) :=
  moveClause r 14723 (sparseMask 0x33008f0096009a009e00a201340138013c01400144016001640168016c03020308030e03140388038a038c038e03a003a203a403a6060c06120618061e0624064e065006520654069406960698069a06f006f606fc070207260728072a072c072e0768076a076c076e0a8b0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq808 r) rfl
  let h5 := pos h (eq809 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq76 r) rfl
  let h9 := pos h (eq78 r) rfl
  let h10 := pos h (eq80 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq453 r) rfl
  let h18 := pos h (eq454 r) rfl
  let h19 := pos h (eq455 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq949 r) rfl
  let h27 := pos h (eq950 r) rfl
  let h28 := pos h (eq951 r) rfl
  let h29 := pos h (eq952 r) rfl
  let h30 := pos h (eq386 r) rfl
  let h31 := pos h (eq389 r) rfl
  let h32 := pos h (eq392 r) rfl
  let h33 := pos h (eq395 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq889 r) rfl
  let h40 := pos h (eq892 r) rfl
  let h41 := pos h (eq895 r) rfl
  let h42 := pos h (eq898 r) rfl
  let h43 := pos h (eq465 r) rfl
  let h44 := pos h (eq466 r) rfl
  let h45 := pos h (eq467 r) rfl
  let h46 := pos h (eq468 r) rfl
  let h47 := pos h (eq843 r) rfl
  let h48 := pos h (eq844 r) rfl
  let h49 := pos h (eq845 r) rfl
  let h50 := pos h (eq846 r) rfl
  let h51 := pos h (eq177 r) rfl
  let h52 := pos h (eq179 r) rfl
  let h53 := pos h (eq181 r) rfl
  let h54 := pos h (eq183 r) rfl
  fourTest r.q 2 5 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_6_up r 2 h4 h5 h6 h7)
    (cut2_0_6_5p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut5_2_z_6p r 2 h17 h18 h19 h20)
    (cut5_0_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_6_z_up r 2 0 h26 h27 h28 h29)
    (cut0_2_5_6p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut0_6_5_up r 0 h39 h40 h41 h42)
    (cut6_2_z_up r 0 6 h43 h44 h45 h46)
    (cut6_5_z_up r 0 2 h47 h48 h49 h50)
    (cut6_0_z_up r 0 5 h51 h52 h53 h54)

theorem seed14724 (r : Model) : Yes (asgn r) (seeds 14724) :=
  moveClause r 14724 (sparseMask 0x3300920093009a009e00a201340138013c014001440186018a018e02fc0308030e03140386038a038c038e03b803ba03bc060c06120618061e0624064c06500652065406aa06ac06ae07b807be07c407ca07ea07ec07ee07f007f208260828082a082c0a8b0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq809 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq74 r) rfl
  let h9 := pos h (eq78 r) rfl
  let h10 := pos h (eq80 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq452 r) rfl
  let h18 := pos h (eq454 r) rfl
  let h19 := pos h (eq455 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq1044 r) rfl
  let h27 := pos h (eq1045 r) rfl
  let h28 := pos h (eq1046 r) rfl
  let h29 := pos h (eq1047 r) rfl
  let h30 := pos h (eq383 r) rfl
  let h31 := pos h (eq389 r) rfl
  let h32 := pos h (eq392 r) rfl
  let h33 := pos h (eq395 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq989 r) rfl
  let h40 := pos h (eq992 r) rfl
  let h41 := pos h (eq995 r) rfl
  let h42 := pos h (eq998 r) rfl
  let h43 := pos h (eq477 r) rfl
  let h44 := pos h (eq478 r) rfl
  let h45 := pos h (eq479 r) rfl
  let h46 := pos h (eq854 r) rfl
  let h47 := pos h (eq855 r) rfl
  let h48 := pos h (eq856 r) rfl
  let h49 := pos h (eq196 r) rfl
  let h50 := pos h (eq198 r) rfl
  let h51 := pos h (eq200 r) rfl
  fourTest r.q 2 5 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_7_up r 2 h4 h5 h6 h7)
    (cut2_0_7_5p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut5_2_z_7p r 2 h17 h18 h19 h20)
    (cut5_0_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_7_z_up r 2 0 h26 h27 h28 h29)
    (cut0_2_5_7p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut0_7_5_up r 0 h39 h40 h41 h42)
    (cut7_2_z_up r 0 7 h43 h44 h45)
    (cut7_5_z_up r 0 2 h46 h47 h48)
    (cut7_0_z_up r 0 5 h49 h50 h51)

theorem seed14725 (r : Model) : Yes (asgn r) (seeds 14725) :=
  moveClause r 14725 (sparseMask 0x33009200960097009e00a201340138013c0140014401a601aa02fc0302030e031403860388038c038e03ce03d0060c06120618061e0624064c064e0652065406be06c0086c08700876087c0898089a089c089e08a008ce08d008d208d40a8b0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq74 r) rfl
  let h9 := pos h (eq76 r) rfl
  let h10 := pos h (eq80 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq452 r) rfl
  let h18 := pos h (eq453 r) rfl
  let h19 := pos h (eq455 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1130 r) rfl
  let h29 := pos h (eq1131 r) rfl
  let h30 := pos h (eq383 r) rfl
  let h31 := pos h (eq386 r) rfl
  let h32 := pos h (eq392 r) rfl
  let h33 := pos h (eq395 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq1079 r) rfl
  let h40 := pos h (eq1081 r) rfl
  let h41 := pos h (eq1084 r) rfl
  let h42 := pos h (eq1087 r) rfl
  let h43 := pos h (eq488 r) rfl
  let h44 := pos h (eq489 r) rfl
  let h45 := pos h (eq864 r) rfl
  let h46 := pos h (eq865 r) rfl
  let h47 := pos h (eq212 r) rfl
  let h48 := pos h (eq214 r) rfl
  fourTest r.q 2 5 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_8_up r 2 h4 h5 h6 h7)
    (cut2_0_8_5p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 0 h12 h13 h14 h15 h16)
    (cut5_2_z_8p r 2 h17 h18 h19 h20)
    (cut5_0_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_8_z_up r 2 0 h26 h27 h28 h29)
    (cut0_2_5_8p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut0_8_5_up r 0 h39 h40 h41 h42)
    (cut8_2_z_up r 0 8 h43 h44)
    (cut8_5_z_up r 0 2 h45 h46)
    (cut8_0_z_up r 0 5 h47 h48)

theorem seed14726 (r : Model) : Yes (asgn r) (seeds 14726) :=
  moveClause r 14726 (sparseMask 0x3300920096009a009b00a201340138013c0140014401c002fc03020308031403860388038a038e03e2060c06120618061e0624064c064e0650065406d009040908090c091209260928092a092c092e09500952095409560a8b0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq809 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq74 r) rfl
  let h9 := pos h (eq76 r) rfl
  let h10 := pos h (eq78 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq452 r) rfl
  let h18 := pos h (eq453 r) rfl
  let h19 := pos h (eq454 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1195 r) rfl
  let h29 := pos h (eq1196 r) rfl
  let h30 := pos h (eq383 r) rfl
  let h31 := pos h (eq386 r) rfl
  let h32 := pos h (eq389 r) rfl
  let h33 := pos h (eq395 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq1155 r) rfl
  let h40 := pos h (eq1157 r) rfl
  let h41 := pos h (eq1159 r) rfl
  let h42 := pos h (eq1162 r) rfl
  let h43 := pos h (eq498 r) rfl
  let h44 := pos h (eq873 r) rfl
  let h45 := pos h (eq225 r) rfl
  fourTest r.q 2 5 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_9_up r 2 h4 h5 h6 h7)
    (cut2_0_9_5p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut5_2_z_9p r 2 h17 h18 h19 h20)
    (cut5_0_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_9_z_up r 2 0 h26 h27 h28 h29)
    (cut0_2_5_9p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut0_9_5_up r 0 h39 h40 h41 h42)
    (cut9_2_z_up r 0 9 h43)
    (cut9_5_z_up r 0 2 h44)
    (cut9_0_z_up r 0 5 h45)

theorem seed14727 (r : Model) : Yes (asgn r) (seeds 14727) :=
  moveClause r 14727 (sparseMask 0x3300920096009a009e009f01340138013c0140014402fc03020308030e03860388038a038c060c06120618061e0624064c064e065006520978097c09800984099409960998099a099c09b809ba09bc09be0a8b0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq809 r) rfl
  let h7 := pos h (eq810 r) rfl
  let h8 := pos h (eq74 r) rfl
  let h9 := pos h (eq76 r) rfl
  let h10 := pos h (eq78 r) rfl
  let h11 := pos h (eq80 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq452 r) rfl
  let h18 := pos h (eq453 r) rfl
  let h19 := pos h (eq454 r) rfl
  let h20 := pos h (eq455 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1247 r) rfl
  let h29 := pos h (eq1248 r) rfl
  let h30 := pos h (eq383 r) rfl
  let h31 := pos h (eq386 r) rfl
  let h32 := pos h (eq389 r) rfl
  let h33 := pos h (eq392 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq1213 r) rfl
  let h40 := pos h (eq1215 r) rfl
  let h41 := pos h (eq1217 r) rfl
  let h42 := pos h (eq1219 r) rfl
  fourTest r.q 2 5 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_10_up r 2 h4 h5 h6 h7)
    (cut2_0_10_5p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 0 h12 h13 h14 h15 h16)
    (cut5_2_z_10p r 2 h17 h18 h19 h20)
    (cut5_0_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_10_z_up r 2 0 h26 h27 h28 h29)
    (cut0_2_5_10p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut0_10_5_up r 0 h39 h40 h41 h42)
    (cut10_2_z_up r 0 10)
    (cut10_5_z_up r 0 2)
    (cut10_0_z_up r 0 5)

theorem seed14728 (r : Model) : Yes (asgn r) (seeds 14728) :=
  moveClause r 14728 (sparseMask 0x8f01df021c021e022002220278027a027c027e02800292029402960298032a032c032e03300388038a038c038e03a003a203a403a6063406360638063a063c064e065006520654069406960698069a071207140716071807260728072a072c072e0768076a076c076e0a2b0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq808 r) rfl
  let h5 := pos h (eq809 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq271 r) rfl
  let h9 := pos h (eq272 r) rfl
  let h10 := pos h (eq273 r) rfl
  let h11 := pos h (eq274 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq453 r) rfl
  let h18 := pos h (eq454 r) rfl
  let h19 := pos h (eq455 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq321 r) rfl
  let h26 := pos h (eq949 r) rfl
  let h27 := pos h (eq950 r) rfl
  let h28 := pos h (eq951 r) rfl
  let h29 := pos h (eq952 r) rfl
  let h30 := pos h (eq406 r) rfl
  let h31 := pos h (eq407 r) rfl
  let h32 := pos h (eq408 r) rfl
  let h33 := pos h (eq409 r) rfl
  let h34 := pos h (eq795 r) rfl
  let h35 := pos h (eq796 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq906 r) rfl
  let h40 := pos h (eq907 r) rfl
  let h41 := pos h (eq908 r) rfl
  let h42 := pos h (eq909 r) rfl
  let h43 := pos h (eq465 r) rfl
  let h44 := pos h (eq466 r) rfl
  let h45 := pos h (eq467 r) rfl
  let h46 := pos h (eq468 r) rfl
  let h47 := pos h (eq843 r) rfl
  let h48 := pos h (eq844 r) rfl
  let h49 := pos h (eq845 r) rfl
  let h50 := pos h (eq846 r) rfl
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  fourTest r.q 2 5 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_6_up r 2 h4 h5 h6 h7)
    (cut2_1_6_5p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 1 h12 h13 h14 h15 h16)
    (cut5_2_z_6p r 2 h17 h18 h19 h20)
    (cut5_1_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_6_z_up r 2 1 h26 h27 h28 h29)
    (cut1_2_5_6p r h30 h31 h32 h33)
    (cut1_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut1_6_5_up r 1 h39 h40 h41 h42)
    (cut6_2_z_up r 1 6 h43 h44 h45 h46)
    (cut6_5_z_up r 1 2 h47 h48 h49 h50)
    (cut6_1_z_up r 1 5 h51 h52 h53 h54)

theorem seed14729 (r : Model) : Yes (asgn r) (seeds 14729) :=
  moveClause r 14729 (sparseMask 0x9301df021a021e022002220278027a027c027e028002aa02ac02ae0328032c032e03300386038a038c038e03b803ba03bc063406360638063a063c064c06500652065406aa06ac06ae07d807da07dc07de07ea07ec07ee07f007f208260828082a082c0a370a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq809 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq270 r) rfl
  let h9 := pos h (eq272 r) rfl
  let h10 := pos h (eq273 r) rfl
  let h11 := pos h (eq274 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq452 r) rfl
  let h18 := pos h (eq454 r) rfl
  let h19 := pos h (eq455 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq321 r) rfl
  let h26 := pos h (eq1044 r) rfl
  let h27 := pos h (eq1045 r) rfl
  let h28 := pos h (eq1046 r) rfl
  let h29 := pos h (eq1047 r) rfl
  let h30 := pos h (eq405 r) rfl
  let h31 := pos h (eq407 r) rfl
  let h32 := pos h (eq408 r) rfl
  let h33 := pos h (eq409 r) rfl
  let h34 := pos h (eq795 r) rfl
  let h35 := pos h (eq796 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq1005 r) rfl
  let h40 := pos h (eq1006 r) rfl
  let h41 := pos h (eq1007 r) rfl
  let h42 := pos h (eq1008 r) rfl
  let h43 := pos h (eq477 r) rfl
  let h44 := pos h (eq478 r) rfl
  let h45 := pos h (eq479 r) rfl
  let h46 := pos h (eq854 r) rfl
  let h47 := pos h (eq855 r) rfl
  let h48 := pos h (eq856 r) rfl
  let h49 := pos h (eq342 r) rfl
  let h50 := pos h (eq343 r) rfl
  let h51 := pos h (eq344 r) rfl
  fourTest r.q 2 5 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_7_up r 2 h4 h5 h6 h7)
    (cut2_1_7_5p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 1 h12 h13 h14 h15 h16)
    (cut5_2_z_7p r 2 h17 h18 h19 h20)
    (cut5_1_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_7_z_up r 2 1 h26 h27 h28 h29)
    (cut1_2_5_7p r h30 h31 h32 h33)
    (cut1_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut1_7_5_up r 1 h39 h40 h41 h42)
    (cut7_2_z_up r 1 7 h43 h44 h45)
    (cut7_5_z_up r 1 2 h46 h47 h48)
    (cut7_1_z_up r 1 5 h49 h50 h51)

theorem seed14730 (r : Model) : Yes (asgn r) (seeds 14730) :=
  moveClause r 14730 (sparseMask 0x9701df021a021c022002220278027a027c027e028002c002c20328032a032e033003860388038c038e03ce03d0063406360638063a063c064c064e0652065406be06c00888088a088c088e0898089a089c089e08a008ce08d008d208d40a410a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq270 r) rfl
  let h9 := pos h (eq271 r) rfl
  let h10 := pos h (eq273 r) rfl
  let h11 := pos h (eq274 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq452 r) rfl
  let h18 := pos h (eq453 r) rfl
  let h19 := pos h (eq455 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq321 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1130 r) rfl
  let h29 := pos h (eq1131 r) rfl
  let h30 := pos h (eq405 r) rfl
  let h31 := pos h (eq406 r) rfl
  let h32 := pos h (eq408 r) rfl
  let h33 := pos h (eq409 r) rfl
  let h34 := pos h (eq795 r) rfl
  let h35 := pos h (eq796 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq1093 r) rfl
  let h40 := pos h (eq1094 r) rfl
  let h41 := pos h (eq1095 r) rfl
  let h42 := pos h (eq1096 r) rfl
  let h43 := pos h (eq488 r) rfl
  let h44 := pos h (eq489 r) rfl
  let h45 := pos h (eq864 r) rfl
  let h46 := pos h (eq865 r) rfl
  let h47 := pos h (eq353 r) rfl
  let h48 := pos h (eq354 r) rfl
  fourTest r.q 2 5 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_8_up r 2 h4 h5 h6 h7)
    (cut2_1_8_5p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 1 h12 h13 h14 h15 h16)
    (cut5_2_z_8p r 2 h17 h18 h19 h20)
    (cut5_1_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_8_z_up r 2 1 h26 h27 h28 h29)
    (cut1_2_5_8p r h30 h31 h32 h33)
    (cut1_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut1_8_5_up r 1 h39 h40 h41 h42)
    (cut8_2_z_up r 1 8 h43 h44)
    (cut8_5_z_up r 1 2 h45 h46)
    (cut8_1_z_up r 1 5 h47 h48)

theorem seed14731 (r : Model) : Yes (asgn r) (seeds 14731) :=
  moveClause r 14731 (sparseMask 0x9b01df021a021c021e02220278027a027c027e028002d40328032a032c033003860388038a038e03e2063406360638063a063c064c064e0650065406d0091a091c091e092009260928092a092c092e09500952095409560a490a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq809 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq270 r) rfl
  let h9 := pos h (eq271 r) rfl
  let h10 := pos h (eq272 r) rfl
  let h11 := pos h (eq274 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq452 r) rfl
  let h18 := pos h (eq453 r) rfl
  let h19 := pos h (eq454 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq321 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1195 r) rfl
  let h29 := pos h (eq1196 r) rfl
  let h30 := pos h (eq405 r) rfl
  let h31 := pos h (eq406 r) rfl
  let h32 := pos h (eq407 r) rfl
  let h33 := pos h (eq409 r) rfl
  let h34 := pos h (eq795 r) rfl
  let h35 := pos h (eq796 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq1166 r) rfl
  let h40 := pos h (eq1167 r) rfl
  let h41 := pos h (eq1168 r) rfl
  let h42 := pos h (eq1169 r) rfl
  let h43 := pos h (eq498 r) rfl
  let h44 := pos h (eq873 r) rfl
  let h45 := pos h (eq363 r) rfl
  fourTest r.q 2 5 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_9_up r 2 h4 h5 h6 h7)
    (cut2_1_9_5p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 1 h12 h13 h14 h15 h16)
    (cut5_2_z_9p r 2 h17 h18 h19 h20)
    (cut5_1_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_9_z_up r 2 1 h26 h27 h28 h29)
    (cut1_2_5_9p r h30 h31 h32 h33)
    (cut1_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut1_9_5_up r 1 h39 h40 h41 h42)
    (cut9_2_z_up r 1 9 h43)
    (cut9_5_z_up r 1 2 h44)
    (cut9_1_z_up r 1 5 h45)

theorem seed14732 (r : Model) : Yes (asgn r) (seeds 14732) :=
  moveClause r 14732 (sparseMask 0x9f01df021a021c021e02200278027a027c027e02800328032a032c032e03860388038a038c063406360638063a063c064c064e06500652098a098c098e0990099409960998099a099c09b809ba09bc09be0a4d0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq809 r) rfl
  let h7 := pos h (eq810 r) rfl
  let h8 := pos h (eq270 r) rfl
  let h9 := pos h (eq271 r) rfl
  let h10 := pos h (eq272 r) rfl
  let h11 := pos h (eq273 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq452 r) rfl
  let h18 := pos h (eq453 r) rfl
  let h19 := pos h (eq454 r) rfl
  let h20 := pos h (eq455 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq321 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1247 r) rfl
  let h29 := pos h (eq1248 r) rfl
  let h30 := pos h (eq405 r) rfl
  let h31 := pos h (eq406 r) rfl
  let h32 := pos h (eq407 r) rfl
  let h33 := pos h (eq408 r) rfl
  let h34 := pos h (eq795 r) rfl
  let h35 := pos h (eq796 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq1222 r) rfl
  let h40 := pos h (eq1223 r) rfl
  let h41 := pos h (eq1224 r) rfl
  let h42 := pos h (eq1225 r) rfl
  fourTest r.q 2 5 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_10_up r 2 h4 h5 h6 h7)
    (cut2_1_10_5p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 1 h12 h13 h14 h15 h16)
    (cut5_2_z_10p r 2 h17 h18 h19 h20)
    (cut5_1_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_10_z_up r 2 1 h26 h27 h28 h29)
    (cut1_2_5_10p r h30 h31 h32 h33)
    (cut1_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut1_10_5_up r 1 h39 h40 h41 h42)
    (cut10_2_z_up r 1 10)
    (cut10_5_z_up r 1 2)
    (cut10_1_z_up r 1 5)

theorem seed14733 (r : Model) : Yes (asgn r) (seeds 14733) :=
  moveClause r 14733 (sparseMask 0x8f034c034e035003520388038a038c038e03a003a203a403a60401045404560458045a048e049004920494049604a804aa04ac04ae064e065006520654066406660668066a066c069406960698069a07260728072a072c072e073e0740074207440768076a076c076e0a8b0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq808 r) rfl
  let h5 := pos h (eq809 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq555 r) rfl
  let h9 := pos h (eq556 r) rfl
  let h10 := pos h (eq557 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq453 r) rfl
  let h18 := pos h (eq454 r) rfl
  let h19 := pos h (eq455 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq587 r) rfl
  let h25 := pos h (eq588 r) rfl
  let h26 := pos h (eq949 r) rfl
  let h27 := pos h (eq950 r) rfl
  let h28 := pos h (eq951 r) rfl
  let h29 := pos h (eq952 r) rfl
  let h30 := pos h (eq423 r) rfl
  let h31 := pos h (eq424 r) rfl
  let h32 := pos h (eq425 r) rfl
  let h33 := pos h (eq426 r) rfl
  let h34 := pos h (eq819 r) rfl
  let h35 := pos h (eq820 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq928 r) rfl
  let h40 := pos h (eq929 r) rfl
  let h41 := pos h (eq930 r) rfl
  let h42 := pos h (eq931 r) rfl
  let h43 := pos h (eq465 r) rfl
  let h44 := pos h (eq466 r) rfl
  let h45 := pos h (eq467 r) rfl
  let h46 := pos h (eq468 r) rfl
  let h47 := pos h (eq843 r) rfl
  let h48 := pos h (eq844 r) rfl
  let h49 := pos h (eq845 r) rfl
  let h50 := pos h (eq846 r) rfl
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  fourTest r.q 2 5 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_6_up r 2 h4 h5 h6 h7)
    (cut2_3_6_5p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 3 h12 h13 h14 h15 h16)
    (cut5_2_z_6p r 2 h17 h18 h19 h20)
    (cut5_3_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_6_z_up r 2 3 h26 h27 h28 h29)
    (cut3_2_5_6p r h30 h31 h32 h33)
    (cut3_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut3_6_5_up r 3 h39 h40 h41 h42)
    (cut6_2_z_up r 3 6 h43 h44 h45 h46)
    (cut6_5_z_up r 3 2 h47 h48 h49 h50)
    (cut6_3_z_up r 3 5 h51 h52 h53 h54)

theorem seed14734 (r : Model) : Yes (asgn r) (seeds 14734) :=
  moveClause r 14734 (sparseMask 0x93034a034e035003520386038a038c038e03b803ba03bc0401045204560458045a048e049004920494049604c004c204c4064c065006520654066406660668066a066c06aa06ac06ae07ea07ec07ee07f007f2080008020804080608260828082a082c0a8b0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq809 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq554 r) rfl
  let h9 := pos h (eq556 r) rfl
  let h10 := pos h (eq557 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq452 r) rfl
  let h18 := pos h (eq454 r) rfl
  let h19 := pos h (eq455 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq587 r) rfl
  let h25 := pos h (eq588 r) rfl
  let h26 := pos h (eq1044 r) rfl
  let h27 := pos h (eq1045 r) rfl
  let h28 := pos h (eq1046 r) rfl
  let h29 := pos h (eq1047 r) rfl
  let h30 := pos h (eq422 r) rfl
  let h31 := pos h (eq424 r) rfl
  let h32 := pos h (eq425 r) rfl
  let h33 := pos h (eq426 r) rfl
  let h34 := pos h (eq819 r) rfl
  let h35 := pos h (eq820 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq1025 r) rfl
  let h40 := pos h (eq1026 r) rfl
  let h41 := pos h (eq1027 r) rfl
  let h42 := pos h (eq1028 r) rfl
  let h43 := pos h (eq477 r) rfl
  let h44 := pos h (eq478 r) rfl
  let h45 := pos h (eq479 r) rfl
  let h46 := pos h (eq854 r) rfl
  let h47 := pos h (eq855 r) rfl
  let h48 := pos h (eq856 r) rfl
  let h49 := pos h (eq609 r) rfl
  let h50 := pos h (eq610 r) rfl
  let h51 := pos h (eq611 r) rfl
  fourTest r.q 2 5 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_7_up r 2 h4 h5 h6 h7)
    (cut2_3_7_5p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 3 h12 h13 h14 h15 h16)
    (cut5_2_z_7p r 2 h17 h18 h19 h20)
    (cut5_3_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_7_z_up r 2 3 h26 h27 h28 h29)
    (cut3_2_5_7p r h30 h31 h32 h33)
    (cut3_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut3_7_5_up r 3 h39 h40 h41 h42)
    (cut7_2_z_up r 3 7 h43 h44 h45)
    (cut7_5_z_up r 3 2 h46 h47 h48)
    (cut7_3_z_up r 3 5 h49 h50 h51)

theorem seed14735 (r : Model) : Yes (asgn r) (seeds 14735) :=
  moveClause r 14735 (sparseMask 0x97034a034c0350035203860388038c038e03ce03d00401045204540458045a048e049004920494049604d604d8064c064e06520654066406660668066a066c06be06c00898089a089c089e08a008ac08ae08b008b208ce08d008d208d40a8b0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq554 r) rfl
  let h9 := pos h (eq555 r) rfl
  let h10 := pos h (eq557 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq452 r) rfl
  let h18 := pos h (eq453 r) rfl
  let h19 := pos h (eq455 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq587 r) rfl
  let h25 := pos h (eq588 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1130 r) rfl
  let h29 := pos h (eq1131 r) rfl
  let h30 := pos h (eq422 r) rfl
  let h31 := pos h (eq423 r) rfl
  let h32 := pos h (eq425 r) rfl
  let h33 := pos h (eq426 r) rfl
  let h34 := pos h (eq819 r) rfl
  let h35 := pos h (eq820 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq1111 r) rfl
  let h40 := pos h (eq1112 r) rfl
  let h41 := pos h (eq1113 r) rfl
  let h42 := pos h (eq1114 r) rfl
  let h43 := pos h (eq488 r) rfl
  let h44 := pos h (eq489 r) rfl
  let h45 := pos h (eq864 r) rfl
  let h46 := pos h (eq865 r) rfl
  let h47 := pos h (eq620 r) rfl
  let h48 := pos h (eq621 r) rfl
  fourTest r.q 2 5 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_8_up r 2 h4 h5 h6 h7)
    (cut2_3_8_5p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut5_2_z_8p r 2 h17 h18 h19 h20)
    (cut5_3_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_8_z_up r 2 3 h26 h27 h28 h29)
    (cut3_2_5_8p r h30 h31 h32 h33)
    (cut3_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut3_8_5_up r 3 h39 h40 h41 h42)
    (cut8_2_z_up r 3 8 h43 h44)
    (cut8_5_z_up r 3 2 h45 h46)
    (cut8_3_z_up r 3 5 h47 h48)

theorem seed14736 (r : Model) : Yes (asgn r) (seeds 14736) :=
  moveClause r 14736 (sparseMask 0x9b034a034c034e035203860388038a038e03e20401045204540456045a048e049004920494049604ea064c064e06500654066406660668066a066c06d009260928092a092c092e09360938093a093c09500952095409560a8b0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq809 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq554 r) rfl
  let h9 := pos h (eq555 r) rfl
  let h10 := pos h (eq556 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq452 r) rfl
  let h18 := pos h (eq453 r) rfl
  let h19 := pos h (eq454 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq587 r) rfl
  let h25 := pos h (eq588 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1195 r) rfl
  let h29 := pos h (eq1196 r) rfl
  let h30 := pos h (eq422 r) rfl
  let h31 := pos h (eq423 r) rfl
  let h32 := pos h (eq424 r) rfl
  let h33 := pos h (eq426 r) rfl
  let h34 := pos h (eq819 r) rfl
  let h35 := pos h (eq820 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq1180 r) rfl
  let h40 := pos h (eq1181 r) rfl
  let h41 := pos h (eq1182 r) rfl
  let h42 := pos h (eq1183 r) rfl
  let h43 := pos h (eq498 r) rfl
  let h44 := pos h (eq873 r) rfl
  let h45 := pos h (eq630 r) rfl
  fourTest r.q 2 5 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_9_up r 2 h4 h5 h6 h7)
    (cut2_3_9_5p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut5_2_z_9p r 2 h17 h18 h19 h20)
    (cut5_3_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_9_z_up r 2 3 h26 h27 h28 h29)
    (cut3_2_5_9p r h30 h31 h32 h33)
    (cut3_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut3_9_5_up r 3 h39 h40 h41 h42)
    (cut9_2_z_up r 3 9 h43)
    (cut9_5_z_up r 3 2 h44)
    (cut9_3_z_up r 3 5 h45)

theorem seed14737 (r : Model) : Yes (asgn r) (seeds 14737) :=
  moveClause r 14737 (sparseMask 0x9f034a034c034e035003860388038a038c04010452045404560458048e0490049204940496064c064e06500652066406660668066a066c099409960998099a099c09a209a409a609a809b809ba09bc09be0a8b0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq809 r) rfl
  let h7 := pos h (eq810 r) rfl
  let h8 := pos h (eq554 r) rfl
  let h9 := pos h (eq555 r) rfl
  let h10 := pos h (eq556 r) rfl
  let h11 := pos h (eq557 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq452 r) rfl
  let h18 := pos h (eq453 r) rfl
  let h19 := pos h (eq454 r) rfl
  let h20 := pos h (eq455 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq587 r) rfl
  let h25 := pos h (eq588 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1247 r) rfl
  let h29 := pos h (eq1248 r) rfl
  let h30 := pos h (eq422 r) rfl
  let h31 := pos h (eq423 r) rfl
  let h32 := pos h (eq424 r) rfl
  let h33 := pos h (eq425 r) rfl
  let h34 := pos h (eq819 r) rfl
  let h35 := pos h (eq820 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq1234 r) rfl
  let h40 := pos h (eq1235 r) rfl
  let h41 := pos h (eq1236 r) rfl
  let h42 := pos h (eq1237 r) rfl
  fourTest r.q 2 5 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_10_up r 2 h4 h5 h6 h7)
    (cut2_3_10_5p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 3 h12 h13 h14 h15 h16)
    (cut5_2_z_10p r 2 h17 h18 h19 h20)
    (cut5_3_z_up r 2 5 h21 h22 h23 h24 h25)
    (cut5_10_z_up r 2 3 h26 h27 h28 h29)
    (cut3_2_5_10p r h30 h31 h32 h33)
    (cut3_5_z_up r 5 2 h34 h35 h36 h37 h38)
    (cut3_10_5_up r 3 h39 h40 h41 h42)
    (cut10_2_z_up r 3 10)
    (cut10_5_z_up r 3 2)
    (cut10_3_z_up r 3 5)

theorem seed14738 (r : Model) : Yes (asgn r) (seeds 14738) :=
  moveClause r 14738 (sparseMask 0x930386038a038c038e03a203a403a603b803ba03bc064c065006520654069406960698069a06aa06ac06ae06e7072a072c072e0768076a076c076e077c077e078007b507ea07ee07f007f20828082a082c0838083a083c0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq809 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq918 r) rfl
  let h9 := pos h (eq919 r) rfl
  let h10 := pos h (eq920 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq454 r) rfl
  let h17 := pos h (eq455 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq949 r) rfl
  let h20 := pos h (eq950 r) rfl
  let h21 := pos h (eq951 r) rfl
  let h22 := pos h (eq952 r) rfl
  let h23 := pos h (eq1045 r) rfl
  let h24 := pos h (eq1046 r) rfl
  let h25 := pos h (eq1047 r) rfl
  let h26 := pos h (eq466 r) rfl
  let h27 := pos h (eq467 r) rfl
  let h28 := pos h (eq468 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq846 r) rfl
  let h33 := pos h (eq1053 r) rfl
  let h34 := pos h (eq1054 r) rfl
  let h35 := pos h (eq1055 r) rfl
  let h36 := pos h (eq477 r) rfl
  let h37 := pos h (eq478 r) rfl
  let h38 := pos h (eq479 r) rfl
  let h39 := pos h (eq854 r) rfl
  let h40 := pos h (eq855 r) rfl
  let h41 := pos h (eq856 r) rfl
  let h42 := pos h (eq959 r) rfl
  let h43 := pos h (eq960 r) rfl
  let h44 := pos h (eq961 r) rfl
  fourTest r.q 2 5 6 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_7_up r 2 h4 h5 h6 h7)
    (cut2_6_7_5p r h8 h9 h10)
    (cut2_7_z_6p r 7 h11 h12 h13 h14)
    (cut5_2_z_7p r 2 h15 h16 h17 h18)
    (cut5_6_z_up r 2 5 h19 h20 h21 h22)
    (cut5_7_z_6p r 2 h23 h24 h25)
    (cut6_2_z_7p r 5 h26 h27 h28)
    (cut6_5_z_up r 5 2 h29 h30 h31 h32)
    (cut6_7_z_up r 5 6 h33 h34 h35)
    (cut7_2_z_up r 6 7 h36 h37 h38)
    (cut7_5_z_up r 6 2 h39 h40 h41)
    (cut7_6_z_up r 6 5 h42 h43 h44)

theorem seed14739 (r : Model) : Yes (asgn r) (seeds 14739) :=
  moveClause r 14739 (sparseMask 0x9703860388038c038e03a003a403a603ce03d0064c064e06520654069406960698069a06be06c006e70728072c072e0768076a076c076e078e079008690898089c089e08a008d008d208d408de08e008e20a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq917 r) rfl
  let h9 := pos h (eq919 r) rfl
  let h10 := pos h (eq920 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1103 r) rfl
  let h13 := pos h (eq1104 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq455 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq949 r) rfl
  let h20 := pos h (eq950 r) rfl
  let h21 := pos h (eq951 r) rfl
  let h22 := pos h (eq952 r) rfl
  let h23 := pos h (eq1129 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq465 r) rfl
  let h27 := pos h (eq467 r) rfl
  let h28 := pos h (eq468 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq846 r) rfl
  let h33 := pos h (eq1136 r) rfl
  let h34 := pos h (eq1137 r) rfl
  let h35 := pos h (eq1138 r) rfl
  let h36 := pos h (eq488 r) rfl
  let h37 := pos h (eq489 r) rfl
  let h38 := pos h (eq864 r) rfl
  let h39 := pos h (eq865 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  fourTest r.q 2 5 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_8_up r 2 h4 h5 h6 h7)
    (cut2_6_8_5p r h8 h9 h10)
    (cut2_8_z_6p r 8 h11 h12 h13 h14)
    (cut5_2_z_8p r 2 h15 h16 h17 h18)
    (cut5_6_z_up r 2 5 h19 h20 h21 h22)
    (cut5_8_z_6p r 2 h23 h24 h25)
    (cut6_2_z_8p r 5 h26 h27 h28)
    (cut6_5_z_up r 5 2 h29 h30 h31 h32)
    (cut6_8_z_up r 5 6 h33 h34 h35)
    (cut8_2_z_up r 6 8 h36 h37)
    (cut8_5_z_up r 6 2 h38 h39)
    (cut8_6_z_up r 6 5 h40 h41)

theorem seed14740 (r : Model) : Yes (asgn r) (seeds 14740) :=
  moveClause r 14740 (sparseMask 0x9b03860388038a038e03a003a203a603e2064c064e06500654069406960698069a06d006e70728072a072e0768076a076c076e079e09010926092a092c092e095209540956095c095e09600a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq809 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq917 r) rfl
  let h9 := pos h (eq918 r) rfl
  let h10 := pos h (eq920 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1174 r) rfl
  let h13 := pos h (eq1175 r) rfl
  let h14 := pos h (eq1176 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq454 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq949 r) rfl
  let h20 := pos h (eq950 r) rfl
  let h21 := pos h (eq951 r) rfl
  let h22 := pos h (eq952 r) rfl
  let h23 := pos h (eq1194 r) rfl
  let h24 := pos h (eq1195 r) rfl
  let h25 := pos h (eq1196 r) rfl
  let h26 := pos h (eq465 r) rfl
  let h27 := pos h (eq466 r) rfl
  let h28 := pos h (eq468 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq846 r) rfl
  let h33 := pos h (eq1199 r) rfl
  let h34 := pos h (eq1200 r) rfl
  let h35 := pos h (eq1201 r) rfl
  let h36 := pos h (eq498 r) rfl
  let h37 := pos h (eq873 r) rfl
  let h38 := pos h (eq976 r) rfl
  fourTest r.q 2 5 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_9_up r 2 h4 h5 h6 h7)
    (cut2_6_9_5p r h8 h9 h10)
    (cut2_9_z_6p r 9 h11 h12 h13 h14)
    (cut5_2_z_9p r 2 h15 h16 h17 h18)
    (cut5_6_z_up r 2 5 h19 h20 h21 h22)
    (cut5_9_z_6p r 2 h23 h24 h25)
    (cut6_2_z_9p r 5 h26 h27 h28)
    (cut6_5_z_up r 5 2 h29 h30 h31 h32)
    (cut6_9_z_up r 5 6 h33 h34 h35)
    (cut9_2_z_up r 6 9 h36)
    (cut9_5_z_up r 6 2 h37)
    (cut9_6_z_up r 6 5 h38)

theorem seed14741 (r : Model) : Yes (asgn r) (seeds 14741) :=
  moveClause r 14741 (sparseMask 0x9f03860388038a038c03a003a203a4064c064e06500652069406960698069a06e70728072a072c0768076a076c076e097509940998099a099c09ba09bc09be09c209c409c60a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq809 r) rfl
  let h7 := pos h (eq810 r) rfl
  let h8 := pos h (eq917 r) rfl
  let h9 := pos h (eq918 r) rfl
  let h10 := pos h (eq919 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1229 r) rfl
  let h13 := pos h (eq1230 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq454 r) rfl
  let h18 := pos h (eq455 r) rfl
  let h19 := pos h (eq949 r) rfl
  let h20 := pos h (eq950 r) rfl
  let h21 := pos h (eq951 r) rfl
  let h22 := pos h (eq952 r) rfl
  let h23 := pos h (eq1246 r) rfl
  let h24 := pos h (eq1247 r) rfl
  let h25 := pos h (eq1248 r) rfl
  let h26 := pos h (eq465 r) rfl
  let h27 := pos h (eq466 r) rfl
  let h28 := pos h (eq467 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq846 r) rfl
  let h33 := pos h (eq1250 r) rfl
  let h34 := pos h (eq1251 r) rfl
  let h35 := pos h (eq1252 r) rfl
  fourTest r.q 2 5 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_10_up r 2 h4 h5 h6 h7)
    (cut2_6_10_5p r h8 h9 h10)
    (cut2_10_z_6p r 10 h11 h12 h13 h14)
    (cut5_2_z_10p r 2 h15 h16 h17 h18)
    (cut5_6_z_up r 2 5 h19 h20 h21 h22)
    (cut5_10_z_6p r 2 h23 h24 h25)
    (cut6_2_z_10p r 5 h26 h27 h28)
    (cut6_5_z_up r 5 2 h29 h30 h31 h32)
    (cut6_10_z_up r 5 6 h33 h34 h35)
    (cut10_2_z_up r 6 10)
    (cut10_5_z_up r 6 2)
    (cut10_6_z_up r 6 5)

theorem seed14742 (r : Model) : Yes (asgn r) (seeds 14742) :=
  moveClause r 14742 (sparseMask 0x8f0388038a038c038e03a203a403a603b803ba03bc064e06500652065406960698069a06aa06ac06ae06ed0726072a072c072e076a076c076e077c077e078007b107ee07f007f208260828082a082c0838083a083c0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq808 r) rfl
  let h5 := pos h (eq809 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq1016 r) rfl
  let h9 := pos h (eq1017 r) rfl
  let h10 := pos h (eq1018 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq918 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq453 r) rfl
  let h16 := pos h (eq454 r) rfl
  let h17 := pos h (eq455 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq1044 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq950 r) rfl
  let h24 := pos h (eq951 r) rfl
  let h25 := pos h (eq952 r) rfl
  let h26 := pos h (eq477 r) rfl
  let h27 := pos h (eq478 r) rfl
  let h28 := pos h (eq479 r) rfl
  let h29 := pos h (eq854 r) rfl
  let h30 := pos h (eq855 r) rfl
  let h31 := pos h (eq856 r) rfl
  let h32 := pos h (eq959 r) rfl
  let h33 := pos h (eq960 r) rfl
  let h34 := pos h (eq961 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq844 r) rfl
  let h39 := pos h (eq845 r) rfl
  let h40 := pos h (eq846 r) rfl
  let h41 := pos h (eq1053 r) rfl
  let h42 := pos h (eq1054 r) rfl
  let h43 := pos h (eq1055 r) rfl
  fourTest r.q 2 5 7 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_5_6_up r 2 h4 h5 h6 h7)
    (cut2_7_6_5p r h8 h9 h10)
    (cut2_6_z_7p r 6 h11 h12 h13 h14)
    (cut5_2_z_6p r 2 h15 h16 h17 h18)
    (cut5_7_z_up r 2 5 h19 h20 h21 h22)
    (cut5_6_z_7p r 2 h23 h24 h25)
    (cut7_2_z_up r 5 6 h26 h27 h28)
    (cut7_5_z_up r 5 2 h29 h30 h31)
    (cut7_6_z_up r 5 7 h32 h33 h34)
    (cut6_2_7_up r 6 h35 h36 h37)
    (cut6_5_7_up r 2 h38 h39 h40)
    (cut6_7_z_up r 7 5 h41 h42 h43)

theorem seed14743 (r : Model) : Yes (asgn r) (seeds 14743) :=
  moveClause r 14743 (sparseMask 0x9703860388038c038e03ba03bc03ce03d0064c064e0652065406aa06ac06ae06be06c007b107ec07f007f208260828082a082c0848084a086d0898089a089e08a008ce08d208d408ec08ee0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq1015 r) rfl
  let h9 := pos h (eq1017 r) rfl
  let h10 := pos h (eq1018 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1102 r) rfl
  let h13 := pos h (eq1104 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq455 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq1044 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq1128 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq478 r) rfl
  let h27 := pos h (eq479 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq856 r) rfl
  let h31 := pos h (eq1143 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq488 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  fourTest r.q 2 5 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_8_up r 2 h4 h5 h6 h7)
    (cut2_7_8_5p r h8 h9 h10)
    (cut2_8_z_7p r 8 h11 h12 h13 h14)
    (cut5_2_z_8p r 2 h15 h16 h17 h18)
    (cut5_7_z_up r 2 5 h19 h20 h21 h22)
    (cut5_8_z_7p r 2 h23 h24 h25)
    (cut7_2_z_8p r 5 h26 h27)
    (cut7_5_z_up r 5 2 h28 h29 h30)
    (cut7_8_z_up r 5 7 h31 h32)
    (cut8_2_z_up r 7 8 h33 h34)
    (cut8_5_z_up r 7 2 h35 h36)
    (cut8_7_z_up r 7 5 h37 h38)

theorem seed14744 (r : Model) : Yes (asgn r) (seeds 14744) :=
  moveClause r 14744 (sparseMask 0x9b03860388038a038e03b803bc03e2064c064e0650065406aa06ac06ae06d007b107ec07ee07f208260828082a082c0856090509260928092c092e095009540956096609680a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq809 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq1015 r) rfl
  let h9 := pos h (eq1016 r) rfl
  let h10 := pos h (eq1018 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1173 r) rfl
  let h13 := pos h (eq1175 r) rfl
  let h14 := pos h (eq1176 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq454 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq1044 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq1193 r) rfl
  let h24 := pos h (eq1195 r) rfl
  let h25 := pos h (eq1196 r) rfl
  let h26 := pos h (eq477 r) rfl
  let h27 := pos h (eq479 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq856 r) rfl
  let h31 := pos h (eq1204 r) rfl
  let h32 := pos h (eq1205 r) rfl
  let h33 := pos h (eq498 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  fourTest r.q 2 5 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_9_up r 2 h4 h5 h6 h7)
    (cut2_7_9_5p r h8 h9 h10)
    (cut2_9_z_7p r 9 h11 h12 h13 h14)
    (cut5_2_z_9p r 2 h15 h16 h17 h18)
    (cut5_7_z_up r 2 5 h19 h20 h21 h22)
    (cut5_9_z_7p r 2 h23 h24 h25)
    (cut7_2_z_9p r 5 h26 h27)
    (cut7_5_z_up r 5 2 h28 h29 h30)
    (cut7_9_z_up r 5 7 h31 h32)
    (cut9_2_z_up r 7 9 h33)
    (cut9_5_z_up r 7 2 h34)
    (cut9_7_z_up r 7 5 h35)

theorem seed14745 (r : Model) : Yes (asgn r) (seeds 14745) :=
  moveClause r 14745 (sparseMask 0x9f03860388038a038c03b803ba064c064e0650065206aa06ac06ae07b107ec07ee07f008260828082a082c097909940996099a099c09b809bc09be09ca09cc0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq809 r) rfl
  let h7 := pos h (eq810 r) rfl
  let h8 := pos h (eq1015 r) rfl
  let h9 := pos h (eq1016 r) rfl
  let h10 := pos h (eq1017 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1228 r) rfl
  let h13 := pos h (eq1230 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq454 r) rfl
  let h18 := pos h (eq455 r) rfl
  let h19 := pos h (eq1044 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1247 r) rfl
  let h25 := pos h (eq1248 r) rfl
  let h26 := pos h (eq477 r) rfl
  let h27 := pos h (eq478 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq856 r) rfl
  let h31 := pos h (eq1254 r) rfl
  let h32 := pos h (eq1255 r) rfl
  fourTest r.q 2 5 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_10_up r 2 h4 h5 h6 h7)
    (cut2_7_10_5p r h8 h9 h10)
    (cut2_10_z_7p r 10 h11 h12 h13 h14)
    (cut5_2_z_10p r 2 h15 h16 h17 h18)
    (cut5_7_z_up r 2 5 h19 h20 h21 h22)
    (cut5_10_z_7p r 2 h23 h24 h25)
    (cut7_2_z_10p r 5 h26 h27)
    (cut7_5_z_up r 5 2 h28 h29 h30)
    (cut7_10_z_up r 5 7 h31 h32)
    (cut10_2_z_up r 7 10)
    (cut10_5_z_up r 7 2)
    (cut10_7_z_up r 7 5)

theorem seed14746 (r : Model) : Yes (asgn r) (seeds 14746) :=
  moveClause r 14746 (sparseMask 0x8f0388038a038c038e03a003a403a603ce03d0064e06500652065406940698069a06be06c006f307260728072c072e0768076c076e078e07900865089c089e08a008ce08d008d208d408de08e008e20a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq808 r) rfl
  let h5 := pos h (eq809 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq1103 r) rfl
  let h9 := pos h (eq1104 r) rfl
  let h10 := pos h (eq1105 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq453 r) rfl
  let h16 := pos h (eq454 r) rfl
  let h17 := pos h (eq455 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq1128 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq949 r) rfl
  let h24 := pos h (eq951 r) rfl
  let h25 := pos h (eq952 r) rfl
  let h26 := pos h (eq488 r) rfl
  let h27 := pos h (eq489 r) rfl
  let h28 := pos h (eq864 r) rfl
  let h29 := pos h (eq865 r) rfl
  let h30 := pos h (eq968 r) rfl
  let h31 := pos h (eq969 r) rfl
  let h32 := pos h (eq465 r) rfl
  let h33 := pos h (eq467 r) rfl
  let h34 := pos h (eq468 r) rfl
  let h35 := pos h (eq843 r) rfl
  let h36 := pos h (eq845 r) rfl
  let h37 := pos h (eq846 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  fourTest r.q 2 5 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_5_6_up r 2 h4 h5 h6 h7)
    (cut2_8_6_5p r h8 h9 h10)
    (cut2_6_z_8p r 6 h11 h12 h13 h14)
    (cut5_2_z_6p r 2 h15 h16 h17 h18)
    (cut5_8_z_up r 2 5 h19 h20 h21 h22)
    (cut5_6_z_8p r 2 h23 h24 h25)
    (cut8_2_z_up r 5 6 h26 h27)
    (cut8_5_z_up r 5 2 h28 h29)
    (cut8_6_z_up r 5 8 h30 h31)
    (cut6_2_8_up r 6 h32 h33 h34)
    (cut6_5_8_up r 2 h35 h36 h37)
    (cut6_8_z_up r 8 5 h38 h39 h40)

theorem seed14747 (r : Model) : Yes (asgn r) (seeds 14747) :=
  moveClause r 14747 (sparseMask 0x930386038a038c038e03ba03bc03ce03d0064c06500652065406ac06ae06be06c007bb07ea07ec07f007f20826082a082c0848084a0865089a089e08a008ce08d008d208d408ec08ee0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq809 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1104 r) rfl
  let h10 := pos h (eq1105 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1015 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq454 r) rfl
  let h17 := pos h (eq455 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq1128 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq1044 r) rfl
  let h24 := pos h (eq1046 r) rfl
  let h25 := pos h (eq1047 r) rfl
  let h26 := pos h (eq488 r) rfl
  let h27 := pos h (eq489 r) rfl
  let h28 := pos h (eq864 r) rfl
  let h29 := pos h (eq865 r) rfl
  let h30 := pos h (eq1061 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq479 r) rfl
  let h34 := pos h (eq855 r) rfl
  let h35 := pos h (eq856 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  fourTest r.q 2 5 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_5_7_up r 2 h4 h5 h6 h7)
    (cut2_8_7_5p r h8 h9 h10)
    (cut2_7_z_8p r 7 h11 h12 h13 h14)
    (cut5_2_z_7p r 2 h15 h16 h17 h18)
    (cut5_8_z_up r 2 5 h19 h20 h21 h22)
    (cut5_7_z_8p r 2 h23 h24 h25)
    (cut8_2_z_up r 5 7 h26 h27)
    (cut8_5_z_up r 5 2 h28 h29)
    (cut8_7_z_up r 5 8 h30 h31)
    (cut7_2_8_up r 7 h32 h33)
    (cut7_5_8_up r 2 h34 h35)
    (cut7_8_z_up r 8 5 h36 h37)

theorem seed14748 (r : Model) : Yes (asgn r) (seeds 14748) :=
  moveClause r 14748 (sparseMask 0x9b03860388038a038e03d003e2064c064e0650065406be06c006d00865089a089c08a008ce08d008d208d408f6090909260928092a092e095009520956096e0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq809 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1105 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1173 r) rfl
  let h13 := pos h (eq1174 r) rfl
  let h14 := pos h (eq1176 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq454 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq1128 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq1193 r) rfl
  let h24 := pos h (eq1194 r) rfl
  let h25 := pos h (eq1196 r) rfl
  let h26 := pos h (eq489 r) rfl
  let h27 := pos h (eq864 r) rfl
  let h28 := pos h (eq865 r) rfl
  let h29 := pos h (eq1208 r) rfl
  let h30 := pos h (eq498 r) rfl
  let h31 := pos h (eq873 r) rfl
  let h32 := pos h (eq1148 r) rfl
  fourTest r.q 2 5 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_9_up r 2 h4 h5 h6 h7)
    (cut2_8_9_5p r h8 h9 h10)
    (cut2_9_z_8p r 9 h11 h12 h13 h14)
    (cut5_2_z_9p r 2 h15 h16 h17 h18)
    (cut5_8_z_up r 2 5 h19 h20 h21 h22)
    (cut5_9_z_8p r 2 h23 h24 h25)
    (cut8_2_z_9p r 5 h26)
    (cut8_5_z_up r 5 2 h27 h28)
    (cut8_9_z_up r 5 8 h29)
    (cut9_2_z_up r 8 9 h30)
    (cut9_5_z_up r 8 2 h31)
    (cut9_8_z_up r 8 5 h32)

theorem seed14749 (r : Model) : Yes (asgn r) (seeds 14749) :=
  moveClause r 14749 (sparseMask 0x9f03860388038a038c03ce064c064e0650065206be06c00865089a089c089e08ce08d008d208d4097d099409960998099c09b809ba09be09d00a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq809 r) rfl
  let h7 := pos h (eq810 r) rfl
  let h8 := pos h (eq1102 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1104 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1228 r) rfl
  let h13 := pos h (eq1229 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq454 r) rfl
  let h18 := pos h (eq455 r) rfl
  let h19 := pos h (eq1128 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1248 r) rfl
  let h26 := pos h (eq488 r) rfl
  let h27 := pos h (eq864 r) rfl
  let h28 := pos h (eq865 r) rfl
  let h29 := pos h (eq1257 r) rfl
  fourTest r.q 2 5 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_10_up r 2 h4 h5 h6 h7)
    (cut2_8_10_5p r h8 h9 h10)
    (cut2_10_z_8p r 10 h11 h12 h13 h14)
    (cut5_2_z_10p r 2 h15 h16 h17 h18)
    (cut5_8_z_up r 2 5 h19 h20 h21 h22)
    (cut5_10_z_8p r 2 h23 h24 h25)
    (cut8_2_z_10p r 5 h26)
    (cut8_5_z_up r 5 2 h27 h28)
    (cut8_10_z_up r 5 8 h29)
    (cut10_2_z_up r 8 10)
    (cut10_5_z_up r 8 2)
    (cut10_8_z_up r 8 5)

theorem seed14750 (r : Model) : Yes (asgn r) (seeds 14750) :=
  moveClause r 14750 (sparseMask 0x930386038a038c038e03b803bc03e2064c06500652065406aa06ae06d007c107ea07ec07ee07f208260828082c085608fd0928092c092e0950095209540956096609680a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq809 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq1173 r) rfl
  let h9 := pos h (eq1175 r) rfl
  let h10 := pos h (eq1176 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1015 r) rfl
  let h13 := pos h (eq1016 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq454 r) rfl
  let h17 := pos h (eq455 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq1044 r) rfl
  let h24 := pos h (eq1045 r) rfl
  let h25 := pos h (eq1047 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq873 r) rfl
  let h28 := pos h (eq1068 r) rfl
  let h29 := pos h (eq477 r) rfl
  let h30 := pos h (eq479 r) rfl
  let h31 := pos h (eq854 r) rfl
  let h32 := pos h (eq856 r) rfl
  let h33 := pos h (eq1204 r) rfl
  let h34 := pos h (eq1205 r) rfl
  fourTest r.q 2 5 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_5_7_up r 2 h4 h5 h6 h7)
    (cut2_9_7_5p r h8 h9 h10)
    (cut2_7_z_9p r 7 h11 h12 h13 h14)
    (cut5_2_z_7p r 2 h15 h16 h17 h18)
    (cut5_9_z_up r 2 5 h19 h20 h21 h22)
    (cut5_7_z_9p r 2 h23 h24 h25)
    (cut9_2_z_up r 5 7 h26)
    (cut9_5_z_up r 5 2 h27)
    (cut9_7_z_up r 5 9 h28)
    (cut7_2_9_up r 7 h29 h30)
    (cut7_5_9_up r 2 h31 h32)
    (cut7_9_z_up r 9 5 h33 h34)

theorem seed14751 (r : Model) : Yes (asgn r) (seeds 14751) :=
  moveClause r 14751 (sparseMask 0x9703860388038c038e03d003e2064c064e0652065406c006d008730898089a089c08a008ce08d008d408f608fd0928092a092e0950095209540956096e0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq1173 r) rfl
  let h9 := pos h (eq1174 r) rfl
  let h10 := pos h (eq1176 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1102 r) rfl
  let h13 := pos h (eq1103 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq455 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq1128 r) rfl
  let h24 := pos h (eq1129 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq873 r) rfl
  let h28 := pos h (eq1148 r) rfl
  let h29 := pos h (eq489 r) rfl
  let h30 := pos h (eq865 r) rfl
  let h31 := pos h (eq1208 r) rfl
  fourTest r.q 2 5 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_5_8_up r 2 h4 h5 h6 h7)
    (cut2_9_8_5p r h8 h9 h10)
    (cut2_8_z_9p r 8 h11 h12 h13 h14)
    (cut5_2_z_8p r 2 h15 h16 h17 h18)
    (cut5_9_z_up r 2 5 h19 h20 h21 h22)
    (cut5_8_z_9p r 2 h23 h24 h25)
    (cut9_2_z_up r 5 8 h26)
    (cut9_5_z_up r 5 2 h27)
    (cut9_8_z_up r 5 9 h28)
    (cut8_2_9_up r 8 h29)
    (cut8_5_9_up r 2 h30)
    (cut8_9_z_up r 9 5 h31)

theorem seed14752 (r : Model) : Yes (asgn r) (seeds 14752) :=
  moveClause r 14752 (sparseMask 0x9f03860388038a038c064c064e0650065206d008fd0928092a092c09500952095409560981099409960998099a09b809ba09bc0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq809 r) rfl
  let h7 := pos h (eq810 r) rfl
  let h8 := pos h (eq1173 r) rfl
  let h9 := pos h (eq1174 r) rfl
  let h10 := pos h (eq1175 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1228 r) rfl
  let h13 := pos h (eq1229 r) rfl
  let h14 := pos h (eq1230 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq454 r) rfl
  let h18 := pos h (eq455 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1247 r) rfl
  let h26 := pos h (eq873 r) rfl
  fourTest r.q 2 5 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_5_10_up r 2 h4 h5 h6 h7)
    (cut2_9_10_5p r h8 h9 h10)
    (cut2_10_z_9p r 10 h11 h12 h13 h14)
    (cut5_2_z_10p r 2 h15 h16 h17 h18)
    (cut5_9_z_up r 2 5 h19 h20 h21 h22)
    (cut5_10_z_9p r 2 h23 h24 h25)
    (cut9_2_z_10p r 5)
    (cut9_5_z_up r 5 2 h26)
    (cut9_10_z_up r 5 9)
    (cut10_2_z_up r 9 10)
    (cut10_5_z_up r 9 2)
    (cut10_9_z_up r 9 5)

theorem seed14753 (r : Model) : Yes (asgn r) (seeds 14753) :=
  moveClause r 14753 (sparseMask 0x8f0388038a038c038e03a003a203a4064e06500652065406940696069806ff07260728072a072c0768076a076c09710998099a099c09b809ba09bc09be09c209c409c60a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq808 r) rfl
  let h5 := pos h (eq809 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq1229 r) rfl
  let h9 := pos h (eq1230 r) rfl
  let h10 := pos h (eq1231 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq918 r) rfl
  let h14 := pos h (eq919 r) rfl
  let h15 := pos h (eq453 r) rfl
  let h16 := pos h (eq454 r) rfl
  let h17 := pos h (eq455 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1248 r) rfl
  let h23 := pos h (eq949 r) rfl
  let h24 := pos h (eq950 r) rfl
  let h25 := pos h (eq951 r) rfl
  let h26 := pos h (eq465 r) rfl
  let h27 := pos h (eq466 r) rfl
  let h28 := pos h (eq467 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq1250 r) rfl
  let h33 := pos h (eq1251 r) rfl
  let h34 := pos h (eq1252 r) rfl
  fourTest r.q 2 5 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_5_6_up r 2 h4 h5 h6 h7)
    (cut2_10_6_5p r h8 h9 h10)
    (cut2_6_z_10p r 6 h11 h12 h13 h14)
    (cut5_2_z_6p r 2 h15 h16 h17 h18)
    (cut5_10_z_up r 2 5 h19 h20 h21 h22)
    (cut5_6_z_10p r 2 h23 h24 h25)
    (cut10_2_z_up r 5 6)
    (cut10_5_z_up r 5 2)
    (cut10_6_z_up r 5 10)
    (cut6_2_10_up r 6 h26 h27 h28)
    (cut6_5_10_up r 2 h29 h30 h31)
    (cut6_10_z_up r 10 5 h32 h33 h34)

theorem seed14754 (r : Model) : Yes (asgn r) (seeds 14754) :=
  moveClause r 14754 (sparseMask 0x930386038a038c038e03b803ba064c06500652065406aa06ac07c707ea07ec07ee07f008260828082a09710996099a099c09b809ba09bc09be09ca09cc0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq809 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq1228 r) rfl
  let h9 := pos h (eq1230 r) rfl
  let h10 := pos h (eq1231 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1015 r) rfl
  let h13 := pos h (eq1016 r) rfl
  let h14 := pos h (eq1017 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq454 r) rfl
  let h17 := pos h (eq455 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1248 r) rfl
  let h23 := pos h (eq1044 r) rfl
  let h24 := pos h (eq1045 r) rfl
  let h25 := pos h (eq1046 r) rfl
  let h26 := pos h (eq477 r) rfl
  let h27 := pos h (eq478 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq1254 r) rfl
  let h31 := pos h (eq1255 r) rfl
  fourTest r.q 2 5 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_5_7_up r 2 h4 h5 h6 h7)
    (cut2_10_7_5p r h8 h9 h10)
    (cut2_7_z_10p r 7 h11 h12 h13 h14)
    (cut5_2_z_7p r 2 h15 h16 h17 h18)
    (cut5_10_z_up r 2 5 h19 h20 h21 h22)
    (cut5_7_z_10p r 2 h23 h24 h25)
    (cut10_2_z_up r 5 7)
    (cut10_5_z_up r 5 2)
    (cut10_7_z_up r 5 10)
    (cut7_2_10_up r 7 h26 h27)
    (cut7_5_10_up r 2 h28 h29)
    (cut7_10_z_up r 10 5 h30 h31)

theorem seed14755 (r : Model) : Yes (asgn r) (seeds 14755) :=
  moveClause r 14755 (sparseMask 0x9703860388038c038e03ce064c064e0652065406be08790898089a089c089e08ce08d008d2097109960998099c09b809ba09bc09be09d00a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq810 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq1228 r) rfl
  let h9 := pos h (eq1229 r) rfl
  let h10 := pos h (eq1231 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1102 r) rfl
  let h13 := pos h (eq1103 r) rfl
  let h14 := pos h (eq1104 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq455 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1248 r) rfl
  let h23 := pos h (eq1128 r) rfl
  let h24 := pos h (eq1129 r) rfl
  let h25 := pos h (eq1130 r) rfl
  let h26 := pos h (eq488 r) rfl
  let h27 := pos h (eq864 r) rfl
  let h28 := pos h (eq1257 r) rfl
  fourTest r.q 2 5 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_5_8_up r 2 h4 h5 h6 h7)
    (cut2_10_8_5p r h8 h9 h10)
    (cut2_8_z_10p r 8 h11 h12 h13 h14)
    (cut5_2_z_8p r 2 h15 h16 h17 h18)
    (cut5_10_z_up r 2 5 h19 h20 h21 h22)
    (cut5_8_z_10p r 2 h23 h24 h25)
    (cut10_2_z_up r 5 8)
    (cut10_5_z_up r 5 2)
    (cut10_8_z_up r 5 10)
    (cut8_2_10_up r 8 h26)
    (cut8_5_10_up r 2 h27)
    (cut8_10_z_up r 10 5 h28)

theorem seed14756 (r : Model) : Yes (asgn r) (seeds 14756) :=
  moveClause r 14756 (sparseMask 0x9b03860388038a038e064c064e06500654090f09260928092a092c095009520954097109960998099a09b809ba09bc09be0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1351 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq807 r) rfl
  let h5 := pos h (eq808 r) rfl
  let h6 := pos h (eq809 r) rfl
  let h7 := pos h (eq811 r) rfl
  let h8 := pos h (eq1228 r) rfl
  let h9 := pos h (eq1229 r) rfl
  let h10 := pos h (eq1230 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1173 r) rfl
  let h13 := pos h (eq1174 r) rfl
  let h14 := pos h (eq1175 r) rfl
  let h15 := pos h (eq452 r) rfl
  let h16 := pos h (eq453 r) rfl
  let h17 := pos h (eq454 r) rfl
  let h18 := pos h (eq456 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1248 r) rfl
  let h23 := pos h (eq1193 r) rfl
  let h24 := pos h (eq1194 r) rfl
  let h25 := pos h (eq1195 r) rfl
  fourTest r.q 2 5 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_5_9_up r 2 h4 h5 h6 h7)
    (cut2_10_9_5p r h8 h9 h10)
    (cut2_9_z_10p r 9 h11 h12 h13 h14)
    (cut5_2_z_9p r 2 h15 h16 h17 h18)
    (cut5_10_z_up r 2 5 h19 h20 h21 h22)
    (cut5_9_z_10p r 2 h23 h24 h25)
    (cut10_2_z_up r 5 9)
    (cut10_5_z_up r 5 2)
    (cut10_9_z_up r 5 10)
    (cut9_2_10_up r 9)
    (cut9_5_10_up r 2)
    (cut9_10_z_up r 10 5)

theorem seed14757 (r : Model) : Yes (asgn r) (seeds 14757) :=
  moveClause r 14757 (sparseMask 0x3d008b0096009a009e00a20138013c01400144016001640168016c03020308030e031403860388038a038c038e03a003a203a403a606120618061e0624064c064e065006520654069406960698069a06ea06f006f606fc07020728072a072c072e0768076a076c076e0a970b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq917 r) rfl
  let h5 := pos h (eq918 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq76 r) rfl
  let h9 := pos h (eq78 r) rfl
  let h10 := pos h (eq80 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq466 r) rfl
  let h19 := pos h (eq467 r) rfl
  let h20 := pos h (eq468 r) rfl
  let h21 := pos h (eq177 r) rfl
  let h22 := pos h (eq179 r) rfl
  let h23 := pos h (eq181 r) rfl
  let h24 := pos h (eq183 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq846 r) rfl
  let h29 := pos h (eq386 r) rfl
  let h30 := pos h (eq389 r) rfl
  let h31 := pos h (eq392 r) rfl
  let h32 := pos h (eq395 r) rfl
  let h33 := pos h (eq886 r) rfl
  let h34 := pos h (eq889 r) rfl
  let h35 := pos h (eq892 r) rfl
  let h36 := pos h (eq895 r) rfl
  let h37 := pos h (eq898 r) rfl
  let h38 := pos h (eq778 r) rfl
  let h39 := pos h (eq781 r) rfl
  let h40 := pos h (eq784 r) rfl
  let h41 := pos h (eq787 r) rfl
  let h42 := pos h (eq452 r) rfl
  let h43 := pos h (eq453 r) rfl
  let h44 := pos h (eq454 r) rfl
  let h45 := pos h (eq455 r) rfl
  let h46 := pos h (eq456 r) rfl
  let h47 := pos h (eq949 r) rfl
  let h48 := pos h (eq950 r) rfl
  let h49 := pos h (eq951 r) rfl
  let h50 := pos h (eq952 r) rfl
  let h51 := pos h (eq157 r) rfl
  let h52 := pos h (eq159 r) rfl
  let h53 := pos h (eq161 r) rfl
  let h54 := pos h (eq163 r) rfl
  fourTest r.q 2 6 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_5_up r 2 h4 h5 h6 h7)
    (cut2_0_5_6p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 0 h12 h13 h14 h15 h16)
    (cut6_2_z_up r 2 5 h17 h18 h19 h20)
    (cut6_0_z_up r 2 6 h21 h22 h23 h24)
    (cut6_5_z_up r 2 0 h25 h26 h27 h28)
    (cut0_2_6_5p r h29 h30 h31 h32)
    (cut0_6_z_up r 6 2 h33 h34 h35 h36 h37)
    (cut0_5_6_up r 0 h38 h39 h40 h41)
    (cut5_2_z_up r 0 5 h42 h43 h44 h45 h46)
    (cut5_6_z_up r 0 2 h47 h48 h49 h50)
    (cut5_0_z_6p r 0 h51 h52 h53 h54)

theorem seed14758 (r : Model) : Yes (asgn r) (seeds 14758) :=
  moveClause r 14758 (sparseMask 0x3d008e0093009a009e00a2016001640168016c0186018a018e02f60308030e031403a203a403a603b803ba03bc06ea06f006f606fc07020726072a072c072e077c077e078007b407be07c407ca07ea07ec07ee07f007f20838083a083c0a970c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq918 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq78 r) rfl
  let h10 := pos h (eq80 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq466 r) rfl
  let h18 := pos h (eq467 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq179 r) rfl
  let h22 := pos h (eq181 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq380 r) rfl
  let h28 := pos h (eq389 r) rfl
  let h29 := pos h (eq392 r) rfl
  let h30 := pos h (eq395 r) rfl
  let h31 := pos h (eq886 r) rfl
  let h32 := pos h (eq889 r) rfl
  let h33 := pos h (eq892 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq987 r) rfl
  let h37 := pos h (eq992 r) rfl
  let h38 := pos h (eq995 r) rfl
  let h39 := pos h (eq998 r) rfl
  let h40 := pos h (eq477 r) rfl
  let h41 := pos h (eq478 r) rfl
  let h42 := pos h (eq479 r) rfl
  let h43 := pos h (eq959 r) rfl
  let h44 := pos h (eq960 r) rfl
  let h45 := pos h (eq961 r) rfl
  let h46 := pos h (eq196 r) rfl
  let h47 := pos h (eq198 r) rfl
  let h48 := pos h (eq200 r) rfl
  fourTest r.q 2 6 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_7_up r 2 h4 h5 h6 h7)
    (cut2_0_7_6p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut6_2_z_7p r 2 h17 h18 h19)
    (cut6_0_z_up r 2 6 h20 h21 h22 h23)
    (cut6_7_z_up r 2 0 h24 h25 h26)
    (cut0_2_6_7p r h27 h28 h29 h30)
    (cut0_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut0_7_6_up r 0 h36 h37 h38 h39)
    (cut7_2_z_up r 0 7 h40 h41 h42)
    (cut7_6_z_up r 0 2 h43 h44 h45)
    (cut7_0_z_up r 0 6 h46 h47 h48)

theorem seed14759 (r : Model) : Yes (asgn r) (seeds 14759) :=
  moveClause r 14759 (sparseMask 0x3d008e00960097009e00a2016001640168016c01a601aa02f60302030e031403a003a403a603ce03d006ea06f006f606fc070207260728072c072e078e0790086808700876087c0898089a089c089e08a008de08e008e20a970c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq76 r) rfl
  let h10 := pos h (eq80 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq467 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq179 r) rfl
  let h22 := pos h (eq181 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq380 r) rfl
  let h28 := pos h (eq386 r) rfl
  let h29 := pos h (eq392 r) rfl
  let h30 := pos h (eq395 r) rfl
  let h31 := pos h (eq886 r) rfl
  let h32 := pos h (eq889 r) rfl
  let h33 := pos h (eq892 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq1077 r) rfl
  let h37 := pos h (eq1081 r) rfl
  let h38 := pos h (eq1084 r) rfl
  let h39 := pos h (eq1087 r) rfl
  let h40 := pos h (eq488 r) rfl
  let h41 := pos h (eq489 r) rfl
  let h42 := pos h (eq968 r) rfl
  let h43 := pos h (eq969 r) rfl
  let h44 := pos h (eq212 r) rfl
  let h45 := pos h (eq214 r) rfl
  fourTest r.q 2 6 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_8_up r 2 h4 h5 h6 h7)
    (cut2_0_8_6p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 0 h12 h13 h14 h15 h16)
    (cut6_2_z_8p r 2 h17 h18 h19)
    (cut6_0_z_up r 2 6 h20 h21 h22 h23)
    (cut6_8_z_up r 2 0 h24 h25 h26)
    (cut0_2_6_8p r h27 h28 h29 h30)
    (cut0_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut0_8_6_up r 0 h36 h37 h38 h39)
    (cut8_2_z_up r 0 8 h40 h41)
    (cut8_6_z_up r 0 2 h42 h43)
    (cut8_0_z_up r 0 6 h44 h45)

theorem seed14760 (r : Model) : Yes (asgn r) (seeds 14760) :=
  moveClause r 14760 (sparseMask 0x3d008e0096009a009b00a2016001640168016c01c002f603020308031403a003a203a603e206ea06f006f606fc070207260728072a072e079e09000908090c091209260928092a092c092e095c095e09600a970c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq76 r) rfl
  let h10 := pos h (eq78 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq466 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq179 r) rfl
  let h22 := pos h (eq181 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1200 r) rfl
  let h26 := pos h (eq1201 r) rfl
  let h27 := pos h (eq380 r) rfl
  let h28 := pos h (eq386 r) rfl
  let h29 := pos h (eq389 r) rfl
  let h30 := pos h (eq395 r) rfl
  let h31 := pos h (eq886 r) rfl
  let h32 := pos h (eq889 r) rfl
  let h33 := pos h (eq892 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq1153 r) rfl
  let h37 := pos h (eq1157 r) rfl
  let h38 := pos h (eq1159 r) rfl
  let h39 := pos h (eq1162 r) rfl
  let h40 := pos h (eq498 r) rfl
  let h41 := pos h (eq976 r) rfl
  let h42 := pos h (eq225 r) rfl
  fourTest r.q 2 6 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_9_up r 2 h4 h5 h6 h7)
    (cut2_0_9_6p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut6_2_z_9p r 2 h17 h18 h19)
    (cut6_0_z_up r 2 6 h20 h21 h22 h23)
    (cut6_9_z_up r 2 0 h24 h25 h26)
    (cut0_2_6_9p r h27 h28 h29 h30)
    (cut0_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut0_9_6_up r 0 h36 h37 h38 h39)
    (cut9_2_z_up r 0 9 h40)
    (cut9_6_z_up r 0 2 h41)
    (cut9_0_z_up r 0 6 h42)

theorem seed14761 (r : Model) : Yes (asgn r) (seeds 14761) :=
  moveClause r 14761 (sparseMask 0x3d008e0096009a009e009f016001640168016c02f603020308030e03a003a203a406ea06f006f606fc070207260728072a072c0974097c09800984099409960998099a099c09c209c409c60a970ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq919 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq76 r) rfl
  let h10 := pos h (eq78 r) rfl
  let h11 := pos h (eq80 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq466 r) rfl
  let h19 := pos h (eq467 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq179 r) rfl
  let h22 := pos h (eq181 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1251 r) rfl
  let h26 := pos h (eq1252 r) rfl
  let h27 := pos h (eq380 r) rfl
  let h28 := pos h (eq386 r) rfl
  let h29 := pos h (eq389 r) rfl
  let h30 := pos h (eq392 r) rfl
  let h31 := pos h (eq886 r) rfl
  let h32 := pos h (eq889 r) rfl
  let h33 := pos h (eq892 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq1211 r) rfl
  let h37 := pos h (eq1215 r) rfl
  let h38 := pos h (eq1217 r) rfl
  let h39 := pos h (eq1219 r) rfl
  fourTest r.q 2 6 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_10_up r 2 h4 h5 h6 h7)
    (cut2_0_10_6p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 0 h12 h13 h14 h15 h16)
    (cut6_2_z_10p r 2 h17 h18 h19)
    (cut6_0_z_up r 2 6 h20 h21 h22 h23)
    (cut6_10_z_up r 2 0 h24 h25 h26)
    (cut0_2_6_10p r h27 h28 h29 h30)
    (cut0_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut0_10_6_up r 0 h36 h37 h38 h39)
    (cut10_2_z_up r 0 10)
    (cut10_6_z_up r 0 2)
    (cut10_0_z_up r 0 6)

theorem seed14762 (r : Model) : Yes (asgn r) (seeds 14762) :=
  moveClause r 14762 (sparseMask 0x9301e50218021e02200222029202940296029802aa02ac02ae0326032c032e033003a203a403a603b803ba03bc071007120714071607180726072a072c072e077c077e078007d607da07dc07de07ea07ec07ee07f007f20838083a083c0a370a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq918 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq272 r) rfl
  let h10 := pos h (eq273 r) rfl
  let h11 := pos h (eq274 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq466 r) rfl
  let h18 := pos h (eq467 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq330 r) rfl
  let h21 := pos h (eq331 r) rfl
  let h22 := pos h (eq332 r) rfl
  let h23 := pos h (eq333 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq404 r) rfl
  let h28 := pos h (eq407 r) rfl
  let h29 := pos h (eq408 r) rfl
  let h30 := pos h (eq409 r) rfl
  let h31 := pos h (eq905 r) rfl
  let h32 := pos h (eq906 r) rfl
  let h33 := pos h (eq907 r) rfl
  let h34 := pos h (eq908 r) rfl
  let h35 := pos h (eq909 r) rfl
  let h36 := pos h (eq1004 r) rfl
  let h37 := pos h (eq1006 r) rfl
  let h38 := pos h (eq1007 r) rfl
  let h39 := pos h (eq1008 r) rfl
  let h40 := pos h (eq477 r) rfl
  let h41 := pos h (eq478 r) rfl
  let h42 := pos h (eq479 r) rfl
  let h43 := pos h (eq959 r) rfl
  let h44 := pos h (eq960 r) rfl
  let h45 := pos h (eq961 r) rfl
  let h46 := pos h (eq342 r) rfl
  let h47 := pos h (eq343 r) rfl
  let h48 := pos h (eq344 r) rfl
  fourTest r.q 2 6 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_7_up r 2 h4 h5 h6 h7)
    (cut2_1_7_6p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 1 h12 h13 h14 h15 h16)
    (cut6_2_z_7p r 2 h17 h18 h19)
    (cut6_1_z_up r 2 6 h20 h21 h22 h23)
    (cut6_7_z_up r 2 1 h24 h25 h26)
    (cut1_2_6_7p r h27 h28 h29 h30)
    (cut1_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut1_7_6_up r 1 h36 h37 h38 h39)
    (cut7_2_z_up r 1 7 h40 h41 h42)
    (cut7_6_z_up r 1 2 h43 h44 h45)
    (cut7_1_z_up r 1 6 h46 h47 h48)

theorem seed14763 (r : Model) : Yes (asgn r) (seeds 14763) :=
  moveClause r 14763 (sparseMask 0x9701e50218021c02200222029202940296029802c002c20326032a032e033003a003a403a603ce03d00710071207140716071807260728072c072e078e07900886088a088c088e0898089a089c089e08a008de08e008e20a410a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq271 r) rfl
  let h10 := pos h (eq273 r) rfl
  let h11 := pos h (eq274 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq467 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq330 r) rfl
  let h21 := pos h (eq331 r) rfl
  let h22 := pos h (eq332 r) rfl
  let h23 := pos h (eq333 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq404 r) rfl
  let h28 := pos h (eq406 r) rfl
  let h29 := pos h (eq408 r) rfl
  let h30 := pos h (eq409 r) rfl
  let h31 := pos h (eq905 r) rfl
  let h32 := pos h (eq906 r) rfl
  let h33 := pos h (eq907 r) rfl
  let h34 := pos h (eq908 r) rfl
  let h35 := pos h (eq909 r) rfl
  let h36 := pos h (eq1092 r) rfl
  let h37 := pos h (eq1094 r) rfl
  let h38 := pos h (eq1095 r) rfl
  let h39 := pos h (eq1096 r) rfl
  let h40 := pos h (eq488 r) rfl
  let h41 := pos h (eq489 r) rfl
  let h42 := pos h (eq968 r) rfl
  let h43 := pos h (eq969 r) rfl
  let h44 := pos h (eq353 r) rfl
  let h45 := pos h (eq354 r) rfl
  fourTest r.q 2 6 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_8_up r 2 h4 h5 h6 h7)
    (cut2_1_8_6p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 1 h12 h13 h14 h15 h16)
    (cut6_2_z_8p r 2 h17 h18 h19)
    (cut6_1_z_up r 2 6 h20 h21 h22 h23)
    (cut6_8_z_up r 2 1 h24 h25 h26)
    (cut1_2_6_8p r h27 h28 h29 h30)
    (cut1_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut1_8_6_up r 1 h36 h37 h38 h39)
    (cut8_2_z_up r 1 8 h40 h41)
    (cut8_6_z_up r 1 2 h42 h43)
    (cut8_1_z_up r 1 6 h44 h45)

theorem seed14764 (r : Model) : Yes (asgn r) (seeds 14764) :=
  moveClause r 14764 (sparseMask 0x9b01e50218021c021e0222029202940296029802d40326032a032c033003a003a203a603e20710071207140716071807260728072a072e079e0918091c091e092009260928092a092c092e095c095e09600a490a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq271 r) rfl
  let h10 := pos h (eq272 r) rfl
  let h11 := pos h (eq274 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq466 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq330 r) rfl
  let h21 := pos h (eq331 r) rfl
  let h22 := pos h (eq332 r) rfl
  let h23 := pos h (eq333 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1200 r) rfl
  let h26 := pos h (eq1201 r) rfl
  let h27 := pos h (eq404 r) rfl
  let h28 := pos h (eq406 r) rfl
  let h29 := pos h (eq407 r) rfl
  let h30 := pos h (eq409 r) rfl
  let h31 := pos h (eq905 r) rfl
  let h32 := pos h (eq906 r) rfl
  let h33 := pos h (eq907 r) rfl
  let h34 := pos h (eq908 r) rfl
  let h35 := pos h (eq909 r) rfl
  let h36 := pos h (eq1165 r) rfl
  let h37 := pos h (eq1167 r) rfl
  let h38 := pos h (eq1168 r) rfl
  let h39 := pos h (eq1169 r) rfl
  let h40 := pos h (eq498 r) rfl
  let h41 := pos h (eq976 r) rfl
  let h42 := pos h (eq363 r) rfl
  fourTest r.q 2 6 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_9_up r 2 h4 h5 h6 h7)
    (cut2_1_9_6p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 1 h12 h13 h14 h15 h16)
    (cut6_2_z_9p r 2 h17 h18 h19)
    (cut6_1_z_up r 2 6 h20 h21 h22 h23)
    (cut6_9_z_up r 2 1 h24 h25 h26)
    (cut1_2_6_9p r h27 h28 h29 h30)
    (cut1_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut1_9_6_up r 1 h36 h37 h38 h39)
    (cut9_2_z_up r 1 9 h40)
    (cut9_6_z_up r 1 2 h41)
    (cut9_1_z_up r 1 6 h42)

theorem seed14765 (r : Model) : Yes (asgn r) (seeds 14765) :=
  moveClause r 14765 (sparseMask 0x9f01e50218021c021e022002920294029602980326032a032c032e03a003a203a40710071207140716071807260728072a072c0988098c098e0990099409960998099a099c09c209c409c60a4d0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq919 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq271 r) rfl
  let h10 := pos h (eq272 r) rfl
  let h11 := pos h (eq273 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq466 r) rfl
  let h19 := pos h (eq467 r) rfl
  let h20 := pos h (eq330 r) rfl
  let h21 := pos h (eq331 r) rfl
  let h22 := pos h (eq332 r) rfl
  let h23 := pos h (eq333 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1251 r) rfl
  let h26 := pos h (eq1252 r) rfl
  let h27 := pos h (eq404 r) rfl
  let h28 := pos h (eq406 r) rfl
  let h29 := pos h (eq407 r) rfl
  let h30 := pos h (eq408 r) rfl
  let h31 := pos h (eq905 r) rfl
  let h32 := pos h (eq906 r) rfl
  let h33 := pos h (eq907 r) rfl
  let h34 := pos h (eq908 r) rfl
  let h35 := pos h (eq909 r) rfl
  let h36 := pos h (eq1221 r) rfl
  let h37 := pos h (eq1223 r) rfl
  let h38 := pos h (eq1224 r) rfl
  let h39 := pos h (eq1225 r) rfl
  fourTest r.q 2 6 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_10_up r 2 h4 h5 h6 h7)
    (cut2_1_10_6p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 1 h12 h13 h14 h15 h16)
    (cut6_2_z_10p r 2 h17 h18 h19)
    (cut6_1_z_up r 2 6 h20 h21 h22 h23)
    (cut6_10_z_up r 2 1 h24 h25 h26)
    (cut1_2_6_10p r h27 h28 h29 h30)
    (cut1_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut1_10_6_up r 1 h36 h37 h38 h39)
    (cut10_2_z_up r 1 10)
    (cut10_6_z_up r 1 2)
    (cut10_1_z_up r 1 6)

theorem seed14766 (r : Model) : Yes (asgn r) (seeds 14766) :=
  moveClause r 14766 (sparseMask 0x930348034e0350035203a203a403a603b803ba03bc0407045004560458045a04a804aa04ac04ae04c004c204c40726072a072c072e073c073e074007420744077c077e078007ea07ec07ee07f007f207fe0802080408060838083a083c0a970b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq918 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq556 r) rfl
  let h10 := pos h (eq557 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq466 r) rfl
  let h18 := pos h (eq467 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq597 r) rfl
  let h21 := pos h (eq598 r) rfl
  let h22 := pos h (eq599 r) rfl
  let h23 := pos h (eq600 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq421 r) rfl
  let h28 := pos h (eq424 r) rfl
  let h29 := pos h (eq425 r) rfl
  let h30 := pos h (eq426 r) rfl
  let h31 := pos h (eq927 r) rfl
  let h32 := pos h (eq928 r) rfl
  let h33 := pos h (eq929 r) rfl
  let h34 := pos h (eq930 r) rfl
  let h35 := pos h (eq931 r) rfl
  let h36 := pos h (eq1024 r) rfl
  let h37 := pos h (eq1026 r) rfl
  let h38 := pos h (eq1027 r) rfl
  let h39 := pos h (eq1028 r) rfl
  let h40 := pos h (eq477 r) rfl
  let h41 := pos h (eq478 r) rfl
  let h42 := pos h (eq479 r) rfl
  let h43 := pos h (eq959 r) rfl
  let h44 := pos h (eq960 r) rfl
  let h45 := pos h (eq961 r) rfl
  let h46 := pos h (eq609 r) rfl
  let h47 := pos h (eq610 r) rfl
  let h48 := pos h (eq611 r) rfl
  fourTest r.q 2 6 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_7_up r 2 h4 h5 h6 h7)
    (cut2_3_7_6p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 3 h12 h13 h14 h15 h16)
    (cut6_2_z_7p r 2 h17 h18 h19)
    (cut6_3_z_up r 2 6 h20 h21 h22 h23)
    (cut6_7_z_up r 2 3 h24 h25 h26)
    (cut3_2_6_7p r h27 h28 h29 h30)
    (cut3_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut3_7_6_up r 3 h36 h37 h38 h39)
    (cut7_2_z_up r 3 7 h40 h41 h42)
    (cut7_6_z_up r 3 2 h43 h44 h45)
    (cut7_3_z_up r 3 6 h46 h47 h48)

theorem seed14767 (r : Model) : Yes (asgn r) (seeds 14767) :=
  moveClause r 14767 (sparseMask 0x970348034c0350035203a003a403a603ce03d00407045004540458045a04a804aa04ac04ae04d604d807260728072c072e073c073e074007420744078e07900898089a089c089e08a008aa08ae08b008b208de08e008e20a970b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq555 r) rfl
  let h10 := pos h (eq557 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq467 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq597 r) rfl
  let h21 := pos h (eq598 r) rfl
  let h22 := pos h (eq599 r) rfl
  let h23 := pos h (eq600 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq421 r) rfl
  let h28 := pos h (eq423 r) rfl
  let h29 := pos h (eq425 r) rfl
  let h30 := pos h (eq426 r) rfl
  let h31 := pos h (eq927 r) rfl
  let h32 := pos h (eq928 r) rfl
  let h33 := pos h (eq929 r) rfl
  let h34 := pos h (eq930 r) rfl
  let h35 := pos h (eq931 r) rfl
  let h36 := pos h (eq1110 r) rfl
  let h37 := pos h (eq1112 r) rfl
  let h38 := pos h (eq1113 r) rfl
  let h39 := pos h (eq1114 r) rfl
  let h40 := pos h (eq488 r) rfl
  let h41 := pos h (eq489 r) rfl
  let h42 := pos h (eq968 r) rfl
  let h43 := pos h (eq969 r) rfl
  let h44 := pos h (eq620 r) rfl
  let h45 := pos h (eq621 r) rfl
  fourTest r.q 2 6 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_8_up r 2 h4 h5 h6 h7)
    (cut2_3_8_6p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut6_2_z_8p r 2 h17 h18 h19)
    (cut6_3_z_up r 2 6 h20 h21 h22 h23)
    (cut6_8_z_up r 2 3 h24 h25 h26)
    (cut3_2_6_8p r h27 h28 h29 h30)
    (cut3_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut3_8_6_up r 3 h36 h37 h38 h39)
    (cut8_2_z_up r 3 8 h40 h41)
    (cut8_6_z_up r 3 2 h42 h43)
    (cut8_3_z_up r 3 6 h44 h45)

theorem seed14768 (r : Model) : Yes (asgn r) (seeds 14768) :=
  moveClause r 14768 (sparseMask 0x9b0348034c034e035203a003a203a603e20407045004540456045a04a804aa04ac04ae04ea07260728072a072e073c073e074007420744079e09260928092a092c092e09340938093a093c095c095e09600a970b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq555 r) rfl
  let h10 := pos h (eq556 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq466 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq597 r) rfl
  let h21 := pos h (eq598 r) rfl
  let h22 := pos h (eq599 r) rfl
  let h23 := pos h (eq600 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1200 r) rfl
  let h26 := pos h (eq1201 r) rfl
  let h27 := pos h (eq421 r) rfl
  let h28 := pos h (eq423 r) rfl
  let h29 := pos h (eq424 r) rfl
  let h30 := pos h (eq426 r) rfl
  let h31 := pos h (eq927 r) rfl
  let h32 := pos h (eq928 r) rfl
  let h33 := pos h (eq929 r) rfl
  let h34 := pos h (eq930 r) rfl
  let h35 := pos h (eq931 r) rfl
  let h36 := pos h (eq1179 r) rfl
  let h37 := pos h (eq1181 r) rfl
  let h38 := pos h (eq1182 r) rfl
  let h39 := pos h (eq1183 r) rfl
  let h40 := pos h (eq498 r) rfl
  let h41 := pos h (eq976 r) rfl
  let h42 := pos h (eq630 r) rfl
  fourTest r.q 2 6 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_9_up r 2 h4 h5 h6 h7)
    (cut2_3_9_6p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut6_2_z_9p r 2 h17 h18 h19)
    (cut6_3_z_up r 2 6 h20 h21 h22 h23)
    (cut6_9_z_up r 2 3 h24 h25 h26)
    (cut3_2_6_9p r h27 h28 h29 h30)
    (cut3_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut3_9_6_up r 3 h36 h37 h38 h39)
    (cut9_2_z_up r 3 9 h40)
    (cut9_6_z_up r 3 2 h41)
    (cut9_3_z_up r 3 6 h42)

theorem seed14769 (r : Model) : Yes (asgn r) (seeds 14769) :=
  moveClause r 14769 (sparseMask 0x8b036e03700372037403860388038a038c038e03a003a203a403a6050f055c055e05600562059205940596059805aa05ac05ae05b0064c064e065006520654067e068006820684069406960698069a0728072a072c072e0752075407560758075a0768076a076c076e0a970b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq917 r) rfl
  let h5 := pos h (eq918 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq687 r) rfl
  let h9 := pos h (eq688 r) rfl
  let h10 := pos h (eq689 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq466 r) rfl
  let h19 := pos h (eq467 r) rfl
  let h20 := pos h (eq468 r) rfl
  let h21 := pos h (eq726 r) rfl
  let h22 := pos h (eq727 r) rfl
  let h23 := pos h (eq728 r) rfl
  let h24 := pos h (eq729 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq846 r) rfl
  let h29 := pos h (eq440 r) rfl
  let h30 := pos h (eq441 r) rfl
  let h31 := pos h (eq442 r) rfl
  let h32 := pos h (eq443 r) rfl
  let h33 := pos h (eq938 r) rfl
  let h34 := pos h (eq939 r) rfl
  let h35 := pos h (eq940 r) rfl
  let h36 := pos h (eq941 r) rfl
  let h37 := pos h (eq942 r) rfl
  let h38 := pos h (eq832 r) rfl
  let h39 := pos h (eq833 r) rfl
  let h40 := pos h (eq834 r) rfl
  let h41 := pos h (eq835 r) rfl
  let h42 := pos h (eq452 r) rfl
  let h43 := pos h (eq453 r) rfl
  let h44 := pos h (eq454 r) rfl
  let h45 := pos h (eq455 r) rfl
  let h46 := pos h (eq456 r) rfl
  let h47 := pos h (eq949 r) rfl
  let h48 := pos h (eq950 r) rfl
  let h49 := pos h (eq951 r) rfl
  let h50 := pos h (eq952 r) rfl
  let h51 := pos h (eq714 r) rfl
  let h52 := pos h (eq715 r) rfl
  let h53 := pos h (eq716 r) rfl
  let h54 := pos h (eq717 r) rfl
  fourTest r.q 2 6 4 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_5_up r 2 h4 h5 h6 h7)
    (cut2_4_5_6p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 4 h12 h13 h14 h15 h16)
    (cut6_2_z_up r 2 5 h17 h18 h19 h20)
    (cut6_4_z_up r 2 6 h21 h22 h23 h24)
    (cut6_5_z_up r 2 4 h25 h26 h27 h28)
    (cut4_2_6_5p r h29 h30 h31 h32)
    (cut4_6_z_up r 6 2 h33 h34 h35 h36 h37)
    (cut4_5_6_up r 4 h38 h39 h40 h41)
    (cut5_2_z_up r 4 5 h42 h43 h44 h45 h46)
    (cut5_6_z_up r 4 2 h47 h48 h49 h50)
    (cut5_4_z_6p r 4 h51 h52 h53 h54)

theorem seed14770 (r : Model) : Yes (asgn r) (seeds 14770) :=
  moveClause r 14770 (sparseMask 0x93036a03700372037403a203a403a603b803ba03bc050f0558055e0560056205aa05ac05ae05b005c205c405c60726072a072c072e0752075407560758075a077c077e078007ea07ec07ee07f007f2081208160818081a0838083a083c0a970b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq918 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq688 r) rfl
  let h10 := pos h (eq689 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq466 r) rfl
  let h18 := pos h (eq467 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq727 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq438 r) rfl
  let h28 := pos h (eq441 r) rfl
  let h29 := pos h (eq442 r) rfl
  let h30 := pos h (eq443 r) rfl
  let h31 := pos h (eq938 r) rfl
  let h32 := pos h (eq939 r) rfl
  let h33 := pos h (eq940 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq1034 r) rfl
  let h37 := pos h (eq1036 r) rfl
  let h38 := pos h (eq1037 r) rfl
  let h39 := pos h (eq1038 r) rfl
  let h40 := pos h (eq477 r) rfl
  let h41 := pos h (eq478 r) rfl
  let h42 := pos h (eq479 r) rfl
  let h43 := pos h (eq959 r) rfl
  let h44 := pos h (eq960 r) rfl
  let h45 := pos h (eq961 r) rfl
  let h46 := pos h (eq738 r) rfl
  let h47 := pos h (eq739 r) rfl
  let h48 := pos h (eq740 r) rfl
  fourTest r.q 2 6 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_7_up r 2 h4 h5 h6 h7)
    (cut2_4_7_6p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 4 h12 h13 h14 h15 h16)
    (cut6_2_z_7p r 2 h17 h18 h19)
    (cut6_4_z_up r 2 6 h20 h21 h22 h23)
    (cut6_7_z_up r 2 4 h24 h25 h26)
    (cut4_2_6_7p r h27 h28 h29 h30)
    (cut4_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut4_7_6_up r 4 h36 h37 h38 h39)
    (cut7_2_z_up r 4 7 h40 h41 h42)
    (cut7_6_z_up r 4 2 h43 h44 h45)
    (cut7_4_z_up r 4 6 h46 h47 h48)

theorem seed14771 (r : Model) : Yes (asgn r) (seeds 14771) :=
  moveClause r 14771 (sparseMask 0x97036a036e0372037403a003a403a603ce03d0050f0558055c0560056205aa05ac05ae05b005d805da07260728072c072e0752075407560758075a078e07900898089a089c089e08a008bc08c008c208c408de08e008e20a970b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq687 r) rfl
  let h10 := pos h (eq689 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq467 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq727 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq438 r) rfl
  let h28 := pos h (eq440 r) rfl
  let h29 := pos h (eq442 r) rfl
  let h30 := pos h (eq443 r) rfl
  let h31 := pos h (eq938 r) rfl
  let h32 := pos h (eq939 r) rfl
  let h33 := pos h (eq940 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq1119 r) rfl
  let h37 := pos h (eq1121 r) rfl
  let h38 := pos h (eq1122 r) rfl
  let h39 := pos h (eq1123 r) rfl
  let h40 := pos h (eq488 r) rfl
  let h41 := pos h (eq489 r) rfl
  let h42 := pos h (eq968 r) rfl
  let h43 := pos h (eq969 r) rfl
  let h44 := pos h (eq749 r) rfl
  let h45 := pos h (eq750 r) rfl
  fourTest r.q 2 6 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_8_up r 2 h4 h5 h6 h7)
    (cut2_4_8_6p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut6_2_z_8p r 2 h17 h18 h19)
    (cut6_4_z_up r 2 6 h20 h21 h22 h23)
    (cut6_8_z_up r 2 4 h24 h25 h26)
    (cut4_2_6_8p r h27 h28 h29 h30)
    (cut4_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut4_8_6_up r 4 h36 h37 h38 h39)
    (cut8_2_z_up r 4 8 h40 h41)
    (cut8_6_z_up r 4 2 h42 h43)
    (cut8_4_z_up r 4 6 h44 h45)

theorem seed14772 (r : Model) : Yes (asgn r) (seeds 14772) :=
  moveClause r 14772 (sparseMask 0x9b036a036e0370037403a003a203a603e2050f0558055c055e056205aa05ac05ae05b005ec07260728072a072e0752075407560758075a079e09260928092a092c092e094209460948094a095c095e09600a970b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq687 r) rfl
  let h10 := pos h (eq688 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq466 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq727 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1200 r) rfl
  let h26 := pos h (eq1201 r) rfl
  let h27 := pos h (eq438 r) rfl
  let h28 := pos h (eq440 r) rfl
  let h29 := pos h (eq441 r) rfl
  let h30 := pos h (eq443 r) rfl
  let h31 := pos h (eq938 r) rfl
  let h32 := pos h (eq939 r) rfl
  let h33 := pos h (eq940 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq1186 r) rfl
  let h37 := pos h (eq1188 r) rfl
  let h38 := pos h (eq1189 r) rfl
  let h39 := pos h (eq1190 r) rfl
  let h40 := pos h (eq498 r) rfl
  let h41 := pos h (eq976 r) rfl
  let h42 := pos h (eq759 r) rfl
  fourTest r.q 2 6 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_9_up r 2 h4 h5 h6 h7)
    (cut2_4_9_6p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut6_2_z_9p r 2 h17 h18 h19)
    (cut6_4_z_up r 2 6 h20 h21 h22 h23)
    (cut6_9_z_up r 2 4 h24 h25 h26)
    (cut4_2_6_9p r h27 h28 h29 h30)
    (cut4_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut4_9_6_up r 4 h36 h37 h38 h39)
    (cut9_2_z_up r 4 9 h40)
    (cut9_6_z_up r 4 2 h41)
    (cut9_4_z_up r 4 6 h42)

theorem seed14773 (r : Model) : Yes (asgn r) (seeds 14773) :=
  moveClause r 14773 (sparseMask 0x9f036a036e0370037203a003a203a4050f0558055c055e056005aa05ac05ae05b007260728072a072c0752075407560758075a099409960998099a099c09ac09b009b209b409c209c409c60a970b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq919 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq687 r) rfl
  let h10 := pos h (eq688 r) rfl
  let h11 := pos h (eq689 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq466 r) rfl
  let h19 := pos h (eq467 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq727 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1251 r) rfl
  let h26 := pos h (eq1252 r) rfl
  let h27 := pos h (eq438 r) rfl
  let h28 := pos h (eq440 r) rfl
  let h29 := pos h (eq441 r) rfl
  let h30 := pos h (eq442 r) rfl
  let h31 := pos h (eq938 r) rfl
  let h32 := pos h (eq939 r) rfl
  let h33 := pos h (eq940 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq1239 r) rfl
  let h37 := pos h (eq1241 r) rfl
  let h38 := pos h (eq1242 r) rfl
  let h39 := pos h (eq1243 r) rfl
  fourTest r.q 2 6 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_10_up r 2 h4 h5 h6 h7)
    (cut2_4_10_6p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut6_2_z_10p r 2 h17 h18 h19)
    (cut6_4_z_up r 2 6 h20 h21 h22 h23)
    (cut6_10_z_up r 2 4 h24 h25 h26)
    (cut4_2_6_10p r h27 h28 h29 h30)
    (cut4_6_z_up r 6 2 h31 h32 h33 h34 h35)
    (cut4_10_6_up r 4 h36 h37 h38 h39)
    (cut10_2_z_up r 4 10)
    (cut10_6_z_up r 4 2)
    (cut10_4_z_up r 4 6)

theorem seed14774 (r : Model) : Yes (asgn r) (seeds 14774) :=
  moveClause r 14774 (sparseMask 0x93038a038c038e03a203a403a603b803ba03bc0609065006520654069406960698069a06aa06ac06ae0726072a072c072e0768076a076c076e077c077e078007b107ec07ee07f007f20828082a082c0838083a083c0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq918 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq809 r) rfl
  let h9 := pos h (eq810 r) rfl
  let h10 := pos h (eq811 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq466 r) rfl
  let h16 := pos h (eq467 r) rfl
  let h17 := pos h (eq468 r) rfl
  let h18 := pos h (eq843 r) rfl
  let h19 := pos h (eq844 r) rfl
  let h20 := pos h (eq845 r) rfl
  let h21 := pos h (eq846 r) rfl
  let h22 := pos h (eq1053 r) rfl
  let h23 := pos h (eq1054 r) rfl
  let h24 := pos h (eq1055 r) rfl
  let h25 := pos h (eq454 r) rfl
  let h26 := pos h (eq455 r) rfl
  let h27 := pos h (eq456 r) rfl
  let h28 := pos h (eq949 r) rfl
  let h29 := pos h (eq950 r) rfl
  let h30 := pos h (eq951 r) rfl
  let h31 := pos h (eq952 r) rfl
  let h32 := pos h (eq1045 r) rfl
  let h33 := pos h (eq1046 r) rfl
  let h34 := pos h (eq1047 r) rfl
  let h35 := pos h (eq477 r) rfl
  let h36 := pos h (eq478 r) rfl
  let h37 := pos h (eq479 r) rfl
  let h38 := pos h (eq959 r) rfl
  let h39 := pos h (eq960 r) rfl
  let h40 := pos h (eq961 r) rfl
  let h41 := pos h (eq854 r) rfl
  let h42 := pos h (eq855 r) rfl
  let h43 := pos h (eq856 r) rfl
  fourTest r.q 2 6 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_7_up r 2 h4 h5 h6 h7)
    (cut2_5_7_6p r h8 h9 h10)
    (cut2_7_z_5p r 7 h11 h12 h13 h14)
    (cut6_2_z_7p r 2 h15 h16 h17)
    (cut6_5_z_up r 2 6 h18 h19 h20 h21)
    (cut6_7_z_up r 2 5 h22 h23 h24)
    (cut5_2_6_7p r h25 h26 h27)
    (cut5_6_z_up r 6 2 h28 h29 h30 h31)
    (cut5_7_6_up r 5 h32 h33 h34)
    (cut7_2_z_up r 5 7 h35 h36 h37)
    (cut7_6_z_up r 5 2 h38 h39 h40)
    (cut7_5_z_up r 5 6 h41 h42 h43)

theorem seed14775 (r : Model) : Yes (asgn r) (seeds 14775) :=
  moveClause r 14775 (sparseMask 0x970388038c038e03a003a403a603ce03d00609064e06520654069406960698069a06be06c007260728072c072e0768076a076c076e078e07900865089a089c089e08a008d008d208d408de08e008e20a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq808 r) rfl
  let h9 := pos h (eq810 r) rfl
  let h10 := pos h (eq811 r) rfl
  let h11 := pos h (eq1102 r) rfl
  let h12 := pos h (eq1103 r) rfl
  let h13 := pos h (eq1104 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq467 r) rfl
  let h17 := pos h (eq468 r) rfl
  let h18 := pos h (eq843 r) rfl
  let h19 := pos h (eq844 r) rfl
  let h20 := pos h (eq845 r) rfl
  let h21 := pos h (eq846 r) rfl
  let h22 := pos h (eq1136 r) rfl
  let h23 := pos h (eq1137 r) rfl
  let h24 := pos h (eq1138 r) rfl
  let h25 := pos h (eq453 r) rfl
  let h26 := pos h (eq455 r) rfl
  let h27 := pos h (eq456 r) rfl
  let h28 := pos h (eq949 r) rfl
  let h29 := pos h (eq950 r) rfl
  let h30 := pos h (eq951 r) rfl
  let h31 := pos h (eq952 r) rfl
  let h32 := pos h (eq1129 r) rfl
  let h33 := pos h (eq1130 r) rfl
  let h34 := pos h (eq1131 r) rfl
  let h35 := pos h (eq488 r) rfl
  let h36 := pos h (eq489 r) rfl
  let h37 := pos h (eq968 r) rfl
  let h38 := pos h (eq969 r) rfl
  let h39 := pos h (eq864 r) rfl
  let h40 := pos h (eq865 r) rfl
  fourTest r.q 2 6 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_8_up r 2 h4 h5 h6 h7)
    (cut2_5_8_6p r h8 h9 h10)
    (cut2_8_z_5p r 8 h11 h12 h13 h14)
    (cut6_2_z_8p r 2 h15 h16 h17)
    (cut6_5_z_up r 2 6 h18 h19 h20 h21)
    (cut6_8_z_up r 2 5 h22 h23 h24)
    (cut5_2_6_8p r h25 h26 h27)
    (cut5_6_z_up r 6 2 h28 h29 h30 h31)
    (cut5_8_6_up r 5 h32 h33 h34)
    (cut8_2_z_up r 5 8 h35 h36)
    (cut8_6_z_up r 5 2 h37 h38)
    (cut8_5_z_up r 5 6 h39 h40)

theorem seed14776 (r : Model) : Yes (asgn r) (seeds 14776) :=
  moveClause r 14776 (sparseMask 0x9b0388038a038e03a003a203a603e20609064e06500654069406960698069a06d007260728072a072e0768076a076c076e079e08fd0928092a092c092e095209540956095c095e09600a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq808 r) rfl
  let h9 := pos h (eq809 r) rfl
  let h10 := pos h (eq811 r) rfl
  let h11 := pos h (eq1173 r) rfl
  let h12 := pos h (eq1174 r) rfl
  let h13 := pos h (eq1175 r) rfl
  let h14 := pos h (eq1176 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq466 r) rfl
  let h17 := pos h (eq468 r) rfl
  let h18 := pos h (eq843 r) rfl
  let h19 := pos h (eq844 r) rfl
  let h20 := pos h (eq845 r) rfl
  let h21 := pos h (eq846 r) rfl
  let h22 := pos h (eq1199 r) rfl
  let h23 := pos h (eq1200 r) rfl
  let h24 := pos h (eq1201 r) rfl
  let h25 := pos h (eq453 r) rfl
  let h26 := pos h (eq454 r) rfl
  let h27 := pos h (eq456 r) rfl
  let h28 := pos h (eq949 r) rfl
  let h29 := pos h (eq950 r) rfl
  let h30 := pos h (eq951 r) rfl
  let h31 := pos h (eq952 r) rfl
  let h32 := pos h (eq1194 r) rfl
  let h33 := pos h (eq1195 r) rfl
  let h34 := pos h (eq1196 r) rfl
  let h35 := pos h (eq498 r) rfl
  let h36 := pos h (eq976 r) rfl
  let h37 := pos h (eq873 r) rfl
  fourTest r.q 2 6 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_9_up r 2 h4 h5 h6 h7)
    (cut2_5_9_6p r h8 h9 h10)
    (cut2_9_z_5p r 9 h11 h12 h13 h14)
    (cut6_2_z_9p r 2 h15 h16 h17)
    (cut6_5_z_up r 2 6 h18 h19 h20 h21)
    (cut6_9_z_up r 2 5 h22 h23 h24)
    (cut5_2_6_9p r h25 h26 h27)
    (cut5_6_z_up r 6 2 h28 h29 h30 h31)
    (cut5_9_6_up r 5 h32 h33 h34)
    (cut9_2_z_up r 5 9 h35)
    (cut9_6_z_up r 5 2 h36)
    (cut9_5_z_up r 5 6 h37)

theorem seed14777 (r : Model) : Yes (asgn r) (seeds 14777) :=
  moveClause r 14777 (sparseMask 0x9f0388038a038c03a003a203a40609064e06500652069406960698069a07260728072a072c0768076a076c076e097109960998099a099c09ba09bc09be09c209c409c60a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq919 r) rfl
  let h8 := pos h (eq808 r) rfl
  let h9 := pos h (eq809 r) rfl
  let h10 := pos h (eq810 r) rfl
  let h11 := pos h (eq1228 r) rfl
  let h12 := pos h (eq1229 r) rfl
  let h13 := pos h (eq1230 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq466 r) rfl
  let h17 := pos h (eq467 r) rfl
  let h18 := pos h (eq843 r) rfl
  let h19 := pos h (eq844 r) rfl
  let h20 := pos h (eq845 r) rfl
  let h21 := pos h (eq846 r) rfl
  let h22 := pos h (eq1250 r) rfl
  let h23 := pos h (eq1251 r) rfl
  let h24 := pos h (eq1252 r) rfl
  let h25 := pos h (eq453 r) rfl
  let h26 := pos h (eq454 r) rfl
  let h27 := pos h (eq455 r) rfl
  let h28 := pos h (eq949 r) rfl
  let h29 := pos h (eq950 r) rfl
  let h30 := pos h (eq951 r) rfl
  let h31 := pos h (eq952 r) rfl
  let h32 := pos h (eq1246 r) rfl
  let h33 := pos h (eq1247 r) rfl
  let h34 := pos h (eq1248 r) rfl
  fourTest r.q 2 6 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_10_up r 2 h4 h5 h6 h7)
    (cut2_5_10_6p r h8 h9 h10)
    (cut2_10_z_5p r 10 h11 h12 h13 h14)
    (cut6_2_z_10p r 2 h15 h16 h17)
    (cut6_5_z_up r 2 6 h18 h19 h20 h21)
    (cut6_10_z_up r 2 5 h22 h23 h24)
    (cut5_2_6_10p r h25 h26 h27)
    (cut5_6_z_up r 6 2 h28 h29 h30 h31)
    (cut5_10_6_up r 5 h32 h33 h34)
    (cut10_2_z_up r 5 10)
    (cut10_6_z_up r 5 2)
    (cut10_5_z_up r 5 6)

theorem seed14778 (r : Model) : Yes (asgn r) (seeds 14778) :=
  moveClause r 14778 (sparseMask 0x9703a003a403a603ba03bc03ce03d007260728072c072e077c077e0780078e079007b507ea07f007f20838083a083c0848084a086d0898089a089e08a008e008e208ec08ee0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1017 r) rfl
  let h10 := pos h (eq1018 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1102 r) rfl
  let h13 := pos h (eq1104 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq467 r) rfl
  let h17 := pos h (eq468 r) rfl
  let h18 := pos h (eq1053 r) rfl
  let h19 := pos h (eq1054 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1137 r) rfl
  let h22 := pos h (eq1138 r) rfl
  let h23 := pos h (eq478 r) rfl
  let h24 := pos h (eq479 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1143 r) rfl
  let h29 := pos h (eq1144 r) rfl
  let h30 := pos h (eq488 r) rfl
  let h31 := pos h (eq489 r) rfl
  let h32 := pos h (eq968 r) rfl
  let h33 := pos h (eq969 r) rfl
  let h34 := pos h (eq1061 r) rfl
  let h35 := pos h (eq1062 r) rfl
  fourTest r.q 2 6 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_8_up r 2 h4 h5 h6 h7)
    (cut2_7_8_6p r h8 h9 h10)
    (cut2_8_z_7p r 8 h11 h12 h13 h14)
    (cut6_2_z_8p r 2 h15 h16 h17)
    (cut6_7_z_up r 2 6 h18 h19 h20)
    (cut6_8_z_7p r 2 h21 h22)
    (cut7_2_z_8p r 6 h23 h24)
    (cut7_6_z_up r 6 2 h25 h26 h27)
    (cut7_8_z_up r 6 7 h28 h29)
    (cut8_2_z_up r 7 8 h30 h31)
    (cut8_6_z_up r 7 2 h32 h33)
    (cut8_7_z_up r 7 6 h34 h35)

theorem seed14779 (r : Model) : Yes (asgn r) (seeds 14779) :=
  moveClause r 14779 (sparseMask 0x9b03a003a203a603b803bc03e207260728072a072e077c077e0780079e07b507ea07ee07f20838083a083c0856090509260928092c092e095e0960096609680a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1016 r) rfl
  let h10 := pos h (eq1018 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1173 r) rfl
  let h13 := pos h (eq1175 r) rfl
  let h14 := pos h (eq1176 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq466 r) rfl
  let h17 := pos h (eq468 r) rfl
  let h18 := pos h (eq1053 r) rfl
  let h19 := pos h (eq1054 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1200 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq477 r) rfl
  let h24 := pos h (eq479 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1204 r) rfl
  let h29 := pos h (eq1205 r) rfl
  let h30 := pos h (eq498 r) rfl
  let h31 := pos h (eq976 r) rfl
  let h32 := pos h (eq1068 r) rfl
  fourTest r.q 2 6 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_9_up r 2 h4 h5 h6 h7)
    (cut2_7_9_6p r h8 h9 h10)
    (cut2_9_z_7p r 9 h11 h12 h13 h14)
    (cut6_2_z_9p r 2 h15 h16 h17)
    (cut6_7_z_up r 2 6 h18 h19 h20)
    (cut6_9_z_7p r 2 h21 h22)
    (cut7_2_z_9p r 6 h23 h24)
    (cut7_6_z_up r 6 2 h25 h26 h27)
    (cut7_9_z_up r 6 7 h28 h29)
    (cut9_2_z_up r 7 9 h30)
    (cut9_6_z_up r 7 2 h31)
    (cut9_7_z_up r 7 6 h32)

theorem seed14780 (r : Model) : Yes (asgn r) (seeds 14780) :=
  moveClause r 14780 (sparseMask 0x9f03a003a203a403b803ba07260728072a072c077c077e078007b507ea07ee07f00838083a083c097909940996099a099c09c409c609ca09cc0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq919 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1016 r) rfl
  let h10 := pos h (eq1017 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1228 r) rfl
  let h13 := pos h (eq1230 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq466 r) rfl
  let h17 := pos h (eq467 r) rfl
  let h18 := pos h (eq1053 r) rfl
  let h19 := pos h (eq1054 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1251 r) rfl
  let h22 := pos h (eq1252 r) rfl
  let h23 := pos h (eq477 r) rfl
  let h24 := pos h (eq478 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1254 r) rfl
  let h29 := pos h (eq1255 r) rfl
  fourTest r.q 2 6 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_10_up r 2 h4 h5 h6 h7)
    (cut2_7_10_6p r h8 h9 h10)
    (cut2_10_z_7p r 10 h11 h12 h13 h14)
    (cut6_2_z_10p r 2 h15 h16 h17)
    (cut6_7_z_up r 2 6 h18 h19 h20)
    (cut6_10_z_7p r 2 h21 h22)
    (cut7_2_z_10p r 6 h23 h24)
    (cut7_6_z_up r 6 2 h25 h26 h27)
    (cut7_10_z_up r 6 7 h28 h29)
    (cut10_2_z_up r 7 10)
    (cut10_6_z_up r 7 2)
    (cut10_7_z_up r 7 6)

theorem seed14781 (r : Model) : Yes (asgn r) (seeds 14781) :=
  moveClause r 14781 (sparseMask 0x9303a203a403a603ba03bc03ce03d00726072a072c072e077e0780078e079007bb07ea07ec07f007f2083a083c0848084a08690898089e08a008de08e008e208ec08ee0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq918 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq1101 r) rfl
  let h9 := pos h (eq1104 r) rfl
  let h10 := pos h (eq1105 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1015 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq466 r) rfl
  let h16 := pos h (eq467 r) rfl
  let h17 := pos h (eq468 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1054 r) rfl
  let h22 := pos h (eq1055 r) rfl
  let h23 := pos h (eq488 r) rfl
  let h24 := pos h (eq489 r) rfl
  let h25 := pos h (eq968 r) rfl
  let h26 := pos h (eq969 r) rfl
  let h27 := pos h (eq1061 r) rfl
  let h28 := pos h (eq1062 r) rfl
  let h29 := pos h (eq478 r) rfl
  let h30 := pos h (eq479 r) rfl
  let h31 := pos h (eq960 r) rfl
  let h32 := pos h (eq961 r) rfl
  let h33 := pos h (eq1143 r) rfl
  let h34 := pos h (eq1144 r) rfl
  fourTest r.q 2 6 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_6_7_up r 2 h4 h5 h6 h7)
    (cut2_8_7_6p r h8 h9 h10)
    (cut2_7_z_8p r 7 h11 h12 h13 h14)
    (cut6_2_z_7p r 2 h15 h16 h17)
    (cut6_8_z_up r 2 6 h18 h19 h20)
    (cut6_7_z_8p r 2 h21 h22)
    (cut8_2_z_up r 6 7 h23 h24)
    (cut8_6_z_up r 6 2 h25 h26)
    (cut8_7_z_up r 6 8 h27 h28)
    (cut7_2_8_up r 7 h29 h30)
    (cut7_6_8_up r 2 h31 h32)
    (cut7_8_z_up r 8 6 h33 h34)

theorem seed14782 (r : Model) : Yes (asgn r) (seeds 14782) :=
  moveClause r 14782 (sparseMask 0x9b03a003a203a603d003e207260728072a072e078e0790079e08690898089c08a008de08e008e208f6090909260928092a092e095c0960096e0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq1101 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1105 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1173 r) rfl
  let h13 := pos h (eq1174 r) rfl
  let h14 := pos h (eq1176 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq466 r) rfl
  let h17 := pos h (eq468 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1199 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq489 r) rfl
  let h24 := pos h (eq968 r) rfl
  let h25 := pos h (eq969 r) rfl
  let h26 := pos h (eq1208 r) rfl
  let h27 := pos h (eq498 r) rfl
  let h28 := pos h (eq976 r) rfl
  let h29 := pos h (eq1148 r) rfl
  fourTest r.q 2 6 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_9_up r 2 h4 h5 h6 h7)
    (cut2_8_9_6p r h8 h9 h10)
    (cut2_9_z_8p r 9 h11 h12 h13 h14)
    (cut6_2_z_9p r 2 h15 h16 h17)
    (cut6_8_z_up r 2 6 h18 h19 h20)
    (cut6_9_z_8p r 2 h21 h22)
    (cut8_2_z_9p r 6 h23)
    (cut8_6_z_up r 6 2 h24 h25)
    (cut8_9_z_up r 6 8 h26)
    (cut9_2_z_up r 8 9 h27)
    (cut9_6_z_up r 8 2 h28)
    (cut9_8_z_up r 8 6 h29)

theorem seed14783 (r : Model) : Yes (asgn r) (seeds 14783) :=
  moveClause r 14783 (sparseMask 0x9f03a003a203a403ce07260728072a072c078e079008690898089c089e08de08e008e2097d099409960998099c09c209c609d00a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq919 r) rfl
  let h8 := pos h (eq1101 r) rfl
  let h9 := pos h (eq1103 r) rfl
  let h10 := pos h (eq1104 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1228 r) rfl
  let h13 := pos h (eq1229 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq466 r) rfl
  let h17 := pos h (eq467 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1252 r) rfl
  let h23 := pos h (eq488 r) rfl
  let h24 := pos h (eq968 r) rfl
  let h25 := pos h (eq969 r) rfl
  let h26 := pos h (eq1257 r) rfl
  fourTest r.q 2 6 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_10_up r 2 h4 h5 h6 h7)
    (cut2_8_10_6p r h8 h9 h10)
    (cut2_10_z_8p r 10 h11 h12 h13 h14)
    (cut6_2_z_10p r 2 h15 h16 h17)
    (cut6_8_z_up r 2 6 h18 h19 h20)
    (cut6_10_z_8p r 2 h21 h22)
    (cut8_2_z_10p r 6 h23)
    (cut8_6_z_up r 6 2 h24 h25)
    (cut8_10_z_up r 6 8 h26)
    (cut10_2_z_up r 8 10)
    (cut10_6_z_up r 8 2)
    (cut10_8_z_up r 8 6)

theorem seed14784 (r : Model) : Yes (asgn r) (seeds 14784) :=
  moveClause r 14784 (sparseMask 0x8b03860388038a038e03a003a203a403a603e2061b064c064e0650065406940696069a06d00728072a072c072e0768076a076e079e0901092a092c092e095209540956095c095e09600a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq917 r) rfl
  let h5 := pos h (eq918 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq1174 r) rfl
  let h9 := pos h (eq1175 r) rfl
  let h10 := pos h (eq1176 r) rfl
  let h11 := pos h (eq807 r) rfl
  let h12 := pos h (eq808 r) rfl
  let h13 := pos h (eq809 r) rfl
  let h14 := pos h (eq811 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq466 r) rfl
  let h17 := pos h (eq467 r) rfl
  let h18 := pos h (eq468 r) rfl
  let h19 := pos h (eq1199 r) rfl
  let h20 := pos h (eq1200 r) rfl
  let h21 := pos h (eq1201 r) rfl
  let h22 := pos h (eq843 r) rfl
  let h23 := pos h (eq844 r) rfl
  let h24 := pos h (eq846 r) rfl
  let h25 := pos h (eq498 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq873 r) rfl
  let h28 := pos h (eq452 r) rfl
  let h29 := pos h (eq453 r) rfl
  let h30 := pos h (eq454 r) rfl
  let h31 := pos h (eq456 r) rfl
  let h32 := pos h (eq949 r) rfl
  let h33 := pos h (eq950 r) rfl
  let h34 := pos h (eq952 r) rfl
  let h35 := pos h (eq1194 r) rfl
  let h36 := pos h (eq1195 r) rfl
  let h37 := pos h (eq1196 r) rfl
  fourTest r.q 2 6 9 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_6_5_up r 2 h4 h5 h6 h7)
    (cut2_9_5_6p r h8 h9 h10)
    (cut2_5_z_9p r 5 h11 h12 h13 h14)
    (cut6_2_z_up r 2 5 h15 h16 h17 h18)
    (cut6_9_z_up r 2 6 h19 h20 h21)
    (cut6_5_z_9p r 2 h22 h23 h24)
    (cut9_2_z_up r 6 5 h25)
    (cut9_6_z_up r 6 2 h26)
    (cut9_5_z_up r 6 9 h27)
    (cut5_2_9_up r 5 h28 h29 h30 h31)
    (cut5_6_9_up r 2 h32 h33 h34)
    (cut5_9_z_6p r 9 h35 h36 h37)

theorem seed14785 (r : Model) : Yes (asgn r) (seeds 14785) :=
  moveClause r 14785 (sparseMask 0x9303a203a403a603b803bc03e20726072a072c072e077c0780079e07c107ea07ec07ee07f20838083c085609010926092c092e095c095e0960096609680a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq918 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq1172 r) rfl
  let h9 := pos h (eq1175 r) rfl
  let h10 := pos h (eq1176 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1015 r) rfl
  let h13 := pos h (eq1016 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq466 r) rfl
  let h16 := pos h (eq467 r) rfl
  let h17 := pos h (eq468 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1055 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq976 r) rfl
  let h25 := pos h (eq1068 r) rfl
  let h26 := pos h (eq477 r) rfl
  let h27 := pos h (eq479 r) rfl
  let h28 := pos h (eq959 r) rfl
  let h29 := pos h (eq961 r) rfl
  let h30 := pos h (eq1204 r) rfl
  let h31 := pos h (eq1205 r) rfl
  fourTest r.q 2 6 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_6_7_up r 2 h4 h5 h6 h7)
    (cut2_9_7_6p r h8 h9 h10)
    (cut2_7_z_9p r 7 h11 h12 h13 h14)
    (cut6_2_z_7p r 2 h15 h16 h17)
    (cut6_9_z_up r 2 6 h18 h19 h20)
    (cut6_7_z_9p r 2 h21 h22)
    (cut9_2_z_up r 6 7 h23)
    (cut9_6_z_up r 6 2 h24)
    (cut9_7_z_up r 6 9 h25)
    (cut7_2_9_up r 7 h26 h27)
    (cut7_6_9_up r 2 h28 h29)
    (cut7_9_z_up r 9 6 h30 h31)

theorem seed14786 (r : Model) : Yes (asgn r) (seeds 14786) :=
  moveClause r 14786 (sparseMask 0x9703a003a403a603d003e207260728072c072e0790079e08730898089a089c08a008de08e208f609010926092a092e095c095e0960096e0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq1172 r) rfl
  let h9 := pos h (eq1174 r) rfl
  let h10 := pos h (eq1176 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1102 r) rfl
  let h13 := pos h (eq1103 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq467 r) rfl
  let h17 := pos h (eq468 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1138 r) rfl
  let h23 := pos h (eq498 r) rfl
  let h24 := pos h (eq976 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq489 r) rfl
  let h27 := pos h (eq969 r) rfl
  let h28 := pos h (eq1208 r) rfl
  fourTest r.q 2 6 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_6_8_up r 2 h4 h5 h6 h7)
    (cut2_9_8_6p r h8 h9 h10)
    (cut2_8_z_9p r 8 h11 h12 h13 h14)
    (cut6_2_z_8p r 2 h15 h16 h17)
    (cut6_9_z_up r 2 6 h18 h19 h20)
    (cut6_8_z_9p r 2 h21 h22)
    (cut9_2_z_up r 6 8 h23)
    (cut9_6_z_up r 6 2 h24)
    (cut9_8_z_up r 6 9 h25)
    (cut8_2_9_up r 8 h26)
    (cut8_6_9_up r 2 h27)
    (cut8_9_z_up r 9 6 h28)

theorem seed14787 (r : Model) : Yes (asgn r) (seeds 14787) :=
  moveClause r 14787 (sparseMask 0x9f03a003a203a407260728072a072c079e09010926092a092c095c095e09600981099409960998099a09c209c40a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq919 r) rfl
  let h8 := pos h (eq1172 r) rfl
  let h9 := pos h (eq1174 r) rfl
  let h10 := pos h (eq1175 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1228 r) rfl
  let h13 := pos h (eq1229 r) rfl
  let h14 := pos h (eq1230 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq466 r) rfl
  let h17 := pos h (eq467 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1251 r) rfl
  let h23 := pos h (eq976 r) rfl
  fourTest r.q 2 6 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_6_10_up r 2 h4 h5 h6 h7)
    (cut2_9_10_6p r h8 h9 h10)
    (cut2_10_z_9p r 10 h11 h12 h13 h14)
    (cut6_2_z_10p r 2 h15 h16 h17)
    (cut6_9_z_up r 2 6 h18 h19 h20)
    (cut6_10_z_9p r 2 h21 h22)
    (cut9_2_z_10p r 6)
    (cut9_6_z_up r 6 2 h23)
    (cut9_10_z_up r 6 9)
    (cut10_2_z_up r 9 10)
    (cut10_6_z_up r 9 2)
    (cut10_9_z_up r 9 6)

theorem seed14788 (r : Model) : Yes (asgn r) (seeds 14788) :=
  moveClause r 14788 (sparseMask 0x8b03860388038a038c03a003a203a403a60621064c064e065006520694069606980728072a072c072e0768076a076c09750998099a099c09ba09bc09be09c209c409c60a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq917 r) rfl
  let h5 := pos h (eq918 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq1229 r) rfl
  let h9 := pos h (eq1230 r) rfl
  let h10 := pos h (eq1231 r) rfl
  let h11 := pos h (eq807 r) rfl
  let h12 := pos h (eq808 r) rfl
  let h13 := pos h (eq809 r) rfl
  let h14 := pos h (eq810 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq466 r) rfl
  let h17 := pos h (eq467 r) rfl
  let h18 := pos h (eq468 r) rfl
  let h19 := pos h (eq1250 r) rfl
  let h20 := pos h (eq1251 r) rfl
  let h21 := pos h (eq1252 r) rfl
  let h22 := pos h (eq843 r) rfl
  let h23 := pos h (eq844 r) rfl
  let h24 := pos h (eq845 r) rfl
  let h25 := pos h (eq452 r) rfl
  let h26 := pos h (eq453 r) rfl
  let h27 := pos h (eq454 r) rfl
  let h28 := pos h (eq455 r) rfl
  let h29 := pos h (eq949 r) rfl
  let h30 := pos h (eq950 r) rfl
  let h31 := pos h (eq951 r) rfl
  let h32 := pos h (eq1246 r) rfl
  let h33 := pos h (eq1247 r) rfl
  let h34 := pos h (eq1248 r) rfl
  fourTest r.q 2 6 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_6_5_up r 2 h4 h5 h6 h7)
    (cut2_10_5_6p r h8 h9 h10)
    (cut2_5_z_10p r 5 h11 h12 h13 h14)
    (cut6_2_z_up r 2 5 h15 h16 h17 h18)
    (cut6_10_z_up r 2 6 h19 h20 h21)
    (cut6_5_z_10p r 2 h22 h23 h24)
    (cut10_2_z_up r 6 5)
    (cut10_6_z_up r 6 2)
    (cut10_5_z_up r 6 10)
    (cut5_2_10_up r 5 h25 h26 h27 h28)
    (cut5_6_10_up r 2 h29 h30 h31)
    (cut5_10_z_6p r 10 h32 h33 h34)

theorem seed14789 (r : Model) : Yes (asgn r) (seeds 14789) :=
  moveClause r 14789 (sparseMask 0x9303a203a403a603b803ba0726072a072c072e077c077e07c707ea07ec07ee07f00838083a09750994099a099c09c209c409c609ca09cc0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq918 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq1227 r) rfl
  let h9 := pos h (eq1230 r) rfl
  let h10 := pos h (eq1231 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1015 r) rfl
  let h13 := pos h (eq1016 r) rfl
  let h14 := pos h (eq1017 r) rfl
  let h15 := pos h (eq466 r) rfl
  let h16 := pos h (eq467 r) rfl
  let h17 := pos h (eq468 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1252 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1054 r) rfl
  let h23 := pos h (eq477 r) rfl
  let h24 := pos h (eq478 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq1254 r) rfl
  let h28 := pos h (eq1255 r) rfl
  fourTest r.q 2 6 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_6_7_up r 2 h4 h5 h6 h7)
    (cut2_10_7_6p r h8 h9 h10)
    (cut2_7_z_10p r 7 h11 h12 h13 h14)
    (cut6_2_z_7p r 2 h15 h16 h17)
    (cut6_10_z_up r 2 6 h18 h19 h20)
    (cut6_7_z_10p r 2 h21 h22)
    (cut10_2_z_up r 6 7)
    (cut10_6_z_up r 6 2)
    (cut10_7_z_up r 6 10)
    (cut7_2_10_up r 7 h23 h24)
    (cut7_6_10_up r 2 h25 h26)
    (cut7_10_z_up r 10 6 h27 h28)

theorem seed14790 (r : Model) : Yes (asgn r) (seeds 14790) :=
  moveClause r 14790 (sparseMask 0x9703a003a403a603ce07260728072c072e078e08790898089a089c089e08de08e0097509940998099c09c209c409c609d00a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq919 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq1227 r) rfl
  let h9 := pos h (eq1229 r) rfl
  let h10 := pos h (eq1231 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1102 r) rfl
  let h13 := pos h (eq1103 r) rfl
  let h14 := pos h (eq1104 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq467 r) rfl
  let h17 := pos h (eq468 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1252 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1137 r) rfl
  let h23 := pos h (eq488 r) rfl
  let h24 := pos h (eq968 r) rfl
  let h25 := pos h (eq1257 r) rfl
  fourTest r.q 2 6 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_6_8_up r 2 h4 h5 h6 h7)
    (cut2_10_8_6p r h8 h9 h10)
    (cut2_8_z_10p r 8 h11 h12 h13 h14)
    (cut6_2_z_8p r 2 h15 h16 h17)
    (cut6_10_z_up r 2 6 h18 h19 h20)
    (cut6_8_z_10p r 2 h21 h22)
    (cut10_2_z_up r 6 8)
    (cut10_6_z_up r 6 2)
    (cut10_8_z_up r 6 10)
    (cut8_2_10_up r 8 h23)
    (cut8_6_10_up r 2 h24)
    (cut8_10_z_up r 10 6 h25)

theorem seed14791 (r : Model) : Yes (asgn r) (seeds 14791) :=
  moveClause r 14791 (sparseMask 0x9b03a003a203a607260728072a072e090f09260928092a092c095c095e097509940998099a09c209c409c60a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1357 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq916 r) rfl
  let h5 := pos h (eq917 r) rfl
  let h6 := pos h (eq918 r) rfl
  let h7 := pos h (eq920 r) rfl
  let h8 := pos h (eq1227 r) rfl
  let h9 := pos h (eq1229 r) rfl
  let h10 := pos h (eq1230 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1173 r) rfl
  let h13 := pos h (eq1174 r) rfl
  let h14 := pos h (eq1175 r) rfl
  let h15 := pos h (eq465 r) rfl
  let h16 := pos h (eq466 r) rfl
  let h17 := pos h (eq468 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1252 r) rfl
  let h21 := pos h (eq1199 r) rfl
  let h22 := pos h (eq1200 r) rfl
  fourTest r.q 2 6 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_6_9_up r 2 h4 h5 h6 h7)
    (cut2_10_9_6p r h8 h9 h10)
    (cut2_9_z_10p r 9 h11 h12 h13 h14)
    (cut6_2_z_9p r 2 h15 h16 h17)
    (cut6_10_z_up r 2 6 h18 h19 h20)
    (cut6_9_z_10p r 2 h21 h22)
    (cut10_2_z_up r 6 9)
    (cut10_6_z_up r 6 2)
    (cut10_9_z_up r 6 10)
    (cut9_2_10_up r 9)
    (cut9_6_10_up r 2)
    (cut9_10_z_up r 10 6)

theorem seed14792 (r : Model) : Yes (asgn r) (seeds 14792) :=
  moveClause r 14792 (sparseMask 0x47008b0092009a009e00a20134013c014001440186018a018e02fc0308030e031403860388038a038c038e03b803ba03bc060c0618061e0624064c064e06500652065406aa06ac06ae07b407b807be07c407ca07ec07ee07f007f208260828082a082c0aa10b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq1015 r) rfl
  let h5 := pos h (eq1016 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq74 r) rfl
  let h9 := pos h (eq78 r) rfl
  let h10 := pos h (eq80 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq477 r) rfl
  let h18 := pos h (eq478 r) rfl
  let h19 := pos h (eq479 r) rfl
  let h20 := pos h (eq196 r) rfl
  let h21 := pos h (eq198 r) rfl
  let h22 := pos h (eq200 r) rfl
  let h23 := pos h (eq854 r) rfl
  let h24 := pos h (eq855 r) rfl
  let h25 := pos h (eq856 r) rfl
  let h26 := pos h (eq383 r) rfl
  let h27 := pos h (eq389 r) rfl
  let h28 := pos h (eq392 r) rfl
  let h29 := pos h (eq395 r) rfl
  let h30 := pos h (eq987 r) rfl
  let h31 := pos h (eq989 r) rfl
  let h32 := pos h (eq992 r) rfl
  let h33 := pos h (eq995 r) rfl
  let h34 := pos h (eq998 r) rfl
  let h35 := pos h (eq775 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq452 r) rfl
  let h40 := pos h (eq453 r) rfl
  let h41 := pos h (eq454 r) rfl
  let h42 := pos h (eq455 r) rfl
  let h43 := pos h (eq456 r) rfl
  let h44 := pos h (eq1044 r) rfl
  let h45 := pos h (eq1045 r) rfl
  let h46 := pos h (eq1046 r) rfl
  let h47 := pos h (eq1047 r) rfl
  let h48 := pos h (eq155 r) rfl
  let h49 := pos h (eq159 r) rfl
  let h50 := pos h (eq161 r) rfl
  let h51 := pos h (eq163 r) rfl
  fourTest r.q 2 7 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_5_up r 2 h4 h5 h6 h7)
    (cut2_0_5_7p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 0 h12 h13 h14 h15 h16)
    (cut7_2_z_up r 2 5 h17 h18 h19)
    (cut7_0_z_up r 2 7 h20 h21 h22)
    (cut7_5_z_up r 2 0 h23 h24 h25)
    (cut0_2_7_5p r h26 h27 h28 h29)
    (cut0_7_z_up r 7 2 h30 h31 h32 h33 h34)
    (cut0_5_7_up r 0 h35 h36 h37 h38)
    (cut5_2_z_up r 0 5 h39 h40 h41 h42 h43)
    (cut5_7_z_up r 0 2 h44 h45 h46 h47)
    (cut5_0_z_7p r 0 h48 h49 h50 h51)

theorem seed14793 (r : Model) : Yes (asgn r) (seeds 14793) :=
  moveClause r 14793 (sparseMask 0x47008e008f009a009e00a201640168016c0186018a018e02f60308030e031403a003a203a403a603b803ba03bc06ea06f606fc070207260728072a072c072e077c077e078007b407b807be07c407ca07ea07ee07f007f20838083a083c0aa10bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1016 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq78 r) rfl
  let h10 := pos h (eq80 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq477 r) rfl
  let h18 := pos h (eq478 r) rfl
  let h19 := pos h (eq479 r) rfl
  let h20 := pos h (eq196 r) rfl
  let h21 := pos h (eq198 r) rfl
  let h22 := pos h (eq200 r) rfl
  let h23 := pos h (eq959 r) rfl
  let h24 := pos h (eq960 r) rfl
  let h25 := pos h (eq961 r) rfl
  let h26 := pos h (eq380 r) rfl
  let h27 := pos h (eq389 r) rfl
  let h28 := pos h (eq392 r) rfl
  let h29 := pos h (eq395 r) rfl
  let h30 := pos h (eq987 r) rfl
  let h31 := pos h (eq989 r) rfl
  let h32 := pos h (eq992 r) rfl
  let h33 := pos h (eq995 r) rfl
  let h34 := pos h (eq998 r) rfl
  let h35 := pos h (eq886 r) rfl
  let h36 := pos h (eq892 r) rfl
  let h37 := pos h (eq895 r) rfl
  let h38 := pos h (eq898 r) rfl
  let h39 := pos h (eq465 r) rfl
  let h40 := pos h (eq466 r) rfl
  let h41 := pos h (eq467 r) rfl
  let h42 := pos h (eq468 r) rfl
  let h43 := pos h (eq1053 r) rfl
  let h44 := pos h (eq1054 r) rfl
  let h45 := pos h (eq1055 r) rfl
  let h46 := pos h (eq179 r) rfl
  let h47 := pos h (eq181 r) rfl
  let h48 := pos h (eq183 r) rfl
  fourTest r.q 2 7 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_6_up r 2 h4 h5 h6 h7)
    (cut2_0_6_7p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut7_2_z_up r 2 6 h17 h18 h19)
    (cut7_0_z_up r 2 7 h20 h21 h22)
    (cut7_6_z_up r 2 0 h23 h24 h25)
    (cut0_2_7_6p r h26 h27 h28 h29)
    (cut0_7_z_up r 7 2 h30 h31 h32 h33 h34)
    (cut0_6_7_up r 0 h35 h36 h37 h38)
    (cut6_2_z_up r 0 6 h39 h40 h41 h42)
    (cut6_7_z_up r 0 2 h43 h44 h45)
    (cut6_0_z_7p r 0 h46 h47 h48)

theorem seed14794 (r : Model) : Yes (asgn r) (seeds 14794) :=
  moveClause r 14794 (sparseMask 0x47008e00920097009e00a20186018a018e01a601aa02f602fc030e031403ba03bc03ce03d007b407b807be07c407ca07ea07ec07f007f20848084a0868086c0876087c0898089a089c089e08a008ec08ee0aa10c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq80 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq479 r) rfl
  let h19 := pos h (eq196 r) rfl
  let h20 := pos h (eq198 r) rfl
  let h21 := pos h (eq200 r) rfl
  let h22 := pos h (eq1143 r) rfl
  let h23 := pos h (eq1144 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq392 r) rfl
  let h27 := pos h (eq395 r) rfl
  let h28 := pos h (eq987 r) rfl
  let h29 := pos h (eq989 r) rfl
  let h30 := pos h (eq992 r) rfl
  let h31 := pos h (eq995 r) rfl
  let h32 := pos h (eq998 r) rfl
  let h33 := pos h (eq1077 r) rfl
  let h34 := pos h (eq1079 r) rfl
  let h35 := pos h (eq1084 r) rfl
  let h36 := pos h (eq1087 r) rfl
  let h37 := pos h (eq488 r) rfl
  let h38 := pos h (eq489 r) rfl
  let h39 := pos h (eq1061 r) rfl
  let h40 := pos h (eq1062 r) rfl
  let h41 := pos h (eq212 r) rfl
  let h42 := pos h (eq214 r) rfl
  fourTest r.q 2 7 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_8_up r 2 h4 h5 h6 h7)
    (cut2_0_8_7p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 0 h12 h13 h14 h15 h16)
    (cut7_2_z_8p r 2 h17 h18)
    (cut7_0_z_up r 2 7 h19 h20 h21)
    (cut7_8_z_up r 2 0 h22 h23)
    (cut0_2_7_8p r h24 h25 h26 h27)
    (cut0_7_z_up r 7 2 h28 h29 h30 h31 h32)
    (cut0_8_7_up r 0 h33 h34 h35 h36)
    (cut8_2_z_up r 0 8 h37 h38)
    (cut8_7_z_up r 0 2 h39 h40)
    (cut8_0_z_up r 0 7 h41 h42)

theorem seed14795 (r : Model) : Yes (asgn r) (seeds 14795) :=
  moveClause r 14795 (sparseMask 0x47008e0092009a009b00a20186018a018e01c002f602fc0308031403b803bc03e207b407b807be07c407ca07ea07ec07ee07f2085609000904090c091209260928092a092c092e096609680aa10c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1016 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq78 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq477 r) rfl
  let h18 := pos h (eq479 r) rfl
  let h19 := pos h (eq196 r) rfl
  let h20 := pos h (eq198 r) rfl
  let h21 := pos h (eq200 r) rfl
  let h22 := pos h (eq1204 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq389 r) rfl
  let h27 := pos h (eq395 r) rfl
  let h28 := pos h (eq987 r) rfl
  let h29 := pos h (eq989 r) rfl
  let h30 := pos h (eq992 r) rfl
  let h31 := pos h (eq995 r) rfl
  let h32 := pos h (eq998 r) rfl
  let h33 := pos h (eq1153 r) rfl
  let h34 := pos h (eq1155 r) rfl
  let h35 := pos h (eq1159 r) rfl
  let h36 := pos h (eq1162 r) rfl
  let h37 := pos h (eq498 r) rfl
  let h38 := pos h (eq1068 r) rfl
  let h39 := pos h (eq225 r) rfl
  fourTest r.q 2 7 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_9_up r 2 h4 h5 h6 h7)
    (cut2_0_9_7p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut7_2_z_9p r 2 h17 h18)
    (cut7_0_z_up r 2 7 h19 h20 h21)
    (cut7_9_z_up r 2 0 h22 h23)
    (cut0_2_7_9p r h24 h25 h26 h27)
    (cut0_7_z_up r 7 2 h28 h29 h30 h31 h32)
    (cut0_9_7_up r 0 h33 h34 h35 h36)
    (cut9_2_z_up r 0 9 h37)
    (cut9_7_z_up r 0 2 h38)
    (cut9_0_z_up r 0 7 h39)

theorem seed14796 (r : Model) : Yes (asgn r) (seeds 14796) :=
  moveClause r 14796 (sparseMask 0x47008e0092009a009e009f0186018a018e02f602fc0308030e03b803ba07b407b807be07c407ca07ea07ec07ee07f00974097809800984099409960998099a099c09ca09cc0aa10ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1016 r) rfl
  let h7 := pos h (eq1017 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq78 r) rfl
  let h11 := pos h (eq80 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq477 r) rfl
  let h18 := pos h (eq478 r) rfl
  let h19 := pos h (eq196 r) rfl
  let h20 := pos h (eq198 r) rfl
  let h21 := pos h (eq200 r) rfl
  let h22 := pos h (eq1254 r) rfl
  let h23 := pos h (eq1255 r) rfl
  let h24 := pos h (eq380 r) rfl
  let h25 := pos h (eq383 r) rfl
  let h26 := pos h (eq389 r) rfl
  let h27 := pos h (eq392 r) rfl
  let h28 := pos h (eq987 r) rfl
  let h29 := pos h (eq989 r) rfl
  let h30 := pos h (eq992 r) rfl
  let h31 := pos h (eq995 r) rfl
  let h32 := pos h (eq998 r) rfl
  let h33 := pos h (eq1211 r) rfl
  let h34 := pos h (eq1213 r) rfl
  let h35 := pos h (eq1217 r) rfl
  let h36 := pos h (eq1219 r) rfl
  fourTest r.q 2 7 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_10_up r 2 h4 h5 h6 h7)
    (cut2_0_10_7p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 0 h12 h13 h14 h15 h16)
    (cut7_2_z_10p r 2 h17 h18)
    (cut7_0_z_up r 2 7 h19 h20 h21)
    (cut7_10_z_up r 2 0 h22 h23)
    (cut0_2_7_10p r h24 h25 h26 h27)
    (cut0_7_z_up r 7 2 h28 h29 h30 h31 h32)
    (cut0_10_7_up r 0 h33 h34 h35 h36)
    (cut10_2_z_up r 0 10)
    (cut10_7_z_up r 0 2)
    (cut10_0_z_up r 0 7)

theorem seed14797 (r : Model) : Yes (asgn r) (seeds 14797) :=
  moveClause r 14797 (sparseMask 0x9701eb0218021a0220022202aa02ac02ae02c002c203260328032e033003ba03bc03ce03d007d607d807da07dc07de07ea07ec07f007f20848084a08860888088c088e0898089a089c089e08a008ec08ee0a410aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq270 r) rfl
  let h10 := pos h (eq273 r) rfl
  let h11 := pos h (eq274 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq479 r) rfl
  let h19 := pos h (eq342 r) rfl
  let h20 := pos h (eq343 r) rfl
  let h21 := pos h (eq344 r) rfl
  let h22 := pos h (eq1143 r) rfl
  let h23 := pos h (eq1144 r) rfl
  let h24 := pos h (eq404 r) rfl
  let h25 := pos h (eq405 r) rfl
  let h26 := pos h (eq408 r) rfl
  let h27 := pos h (eq409 r) rfl
  let h28 := pos h (eq1004 r) rfl
  let h29 := pos h (eq1005 r) rfl
  let h30 := pos h (eq1006 r) rfl
  let h31 := pos h (eq1007 r) rfl
  let h32 := pos h (eq1008 r) rfl
  let h33 := pos h (eq1092 r) rfl
  let h34 := pos h (eq1093 r) rfl
  let h35 := pos h (eq1095 r) rfl
  let h36 := pos h (eq1096 r) rfl
  let h37 := pos h (eq488 r) rfl
  let h38 := pos h (eq489 r) rfl
  let h39 := pos h (eq1061 r) rfl
  let h40 := pos h (eq1062 r) rfl
  let h41 := pos h (eq353 r) rfl
  let h42 := pos h (eq354 r) rfl
  fourTest r.q 2 7 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_8_up r 2 h4 h5 h6 h7)
    (cut2_1_8_7p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 1 h12 h13 h14 h15 h16)
    (cut7_2_z_8p r 2 h17 h18)
    (cut7_1_z_up r 2 7 h19 h20 h21)
    (cut7_8_z_up r 2 1 h22 h23)
    (cut1_2_7_8p r h24 h25 h26 h27)
    (cut1_7_z_up r 7 2 h28 h29 h30 h31 h32)
    (cut1_8_7_up r 1 h33 h34 h35 h36)
    (cut8_2_z_up r 1 8 h37 h38)
    (cut8_7_z_up r 1 2 h39 h40)
    (cut8_1_z_up r 1 7 h41 h42)

theorem seed14798 (r : Model) : Yes (asgn r) (seeds 14798) :=
  moveClause r 14798 (sparseMask 0x9b01eb0218021a021e022202aa02ac02ae02d403260328032c033003b803bc03e207d607d807da07dc07de07ea07ec07ee07f208560918091a091e092009260928092a092c092e096609680a490aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1016 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq270 r) rfl
  let h10 := pos h (eq272 r) rfl
  let h11 := pos h (eq274 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq477 r) rfl
  let h18 := pos h (eq479 r) rfl
  let h19 := pos h (eq342 r) rfl
  let h20 := pos h (eq343 r) rfl
  let h21 := pos h (eq344 r) rfl
  let h22 := pos h (eq1204 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq404 r) rfl
  let h25 := pos h (eq405 r) rfl
  let h26 := pos h (eq407 r) rfl
  let h27 := pos h (eq409 r) rfl
  let h28 := pos h (eq1004 r) rfl
  let h29 := pos h (eq1005 r) rfl
  let h30 := pos h (eq1006 r) rfl
  let h31 := pos h (eq1007 r) rfl
  let h32 := pos h (eq1008 r) rfl
  let h33 := pos h (eq1165 r) rfl
  let h34 := pos h (eq1166 r) rfl
  let h35 := pos h (eq1168 r) rfl
  let h36 := pos h (eq1169 r) rfl
  let h37 := pos h (eq498 r) rfl
  let h38 := pos h (eq1068 r) rfl
  let h39 := pos h (eq363 r) rfl
  fourTest r.q 2 7 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_9_up r 2 h4 h5 h6 h7)
    (cut2_1_9_7p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 1 h12 h13 h14 h15 h16)
    (cut7_2_z_9p r 2 h17 h18)
    (cut7_1_z_up r 2 7 h19 h20 h21)
    (cut7_9_z_up r 2 1 h22 h23)
    (cut1_2_7_9p r h24 h25 h26 h27)
    (cut1_7_z_up r 7 2 h28 h29 h30 h31 h32)
    (cut1_9_7_up r 1 h33 h34 h35 h36)
    (cut9_2_z_up r 1 9 h37)
    (cut9_7_z_up r 1 2 h38)
    (cut9_1_z_up r 1 7 h39)

theorem seed14799 (r : Model) : Yes (asgn r) (seeds 14799) :=
  moveClause r 14799 (sparseMask 0x9f01eb0218021a021e022002aa02ac02ae03260328032c032e03b803ba07d607d807da07dc07de07ea07ec07ee07f00988098a098e0990099409960998099a099c09ca09cc0a4d0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1016 r) rfl
  let h7 := pos h (eq1017 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq270 r) rfl
  let h10 := pos h (eq272 r) rfl
  let h11 := pos h (eq273 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq477 r) rfl
  let h18 := pos h (eq478 r) rfl
  let h19 := pos h (eq342 r) rfl
  let h20 := pos h (eq343 r) rfl
  let h21 := pos h (eq344 r) rfl
  let h22 := pos h (eq1254 r) rfl
  let h23 := pos h (eq1255 r) rfl
  let h24 := pos h (eq404 r) rfl
  let h25 := pos h (eq405 r) rfl
  let h26 := pos h (eq407 r) rfl
  let h27 := pos h (eq408 r) rfl
  let h28 := pos h (eq1004 r) rfl
  let h29 := pos h (eq1005 r) rfl
  let h30 := pos h (eq1006 r) rfl
  let h31 := pos h (eq1007 r) rfl
  let h32 := pos h (eq1008 r) rfl
  let h33 := pos h (eq1221 r) rfl
  let h34 := pos h (eq1222 r) rfl
  let h35 := pos h (eq1224 r) rfl
  let h36 := pos h (eq1225 r) rfl
  fourTest r.q 2 7 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_10_up r 2 h4 h5 h6 h7)
    (cut2_1_10_7p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 1 h12 h13 h14 h15 h16)
    (cut7_2_z_10p r 2 h17 h18)
    (cut7_1_z_up r 2 7 h19 h20 h21)
    (cut7_10_z_up r 2 1 h22 h23)
    (cut1_2_7_10p r h24 h25 h26 h27)
    (cut1_7_z_up r 7 2 h28 h29 h30 h31 h32)
    (cut1_10_7_up r 1 h33 h34 h35 h36)
    (cut10_2_z_up r 1 10)
    (cut10_7_z_up r 1 2)
    (cut10_1_z_up r 1 7)

theorem seed14800 (r : Model) : Yes (asgn r) (seeds 14800) :=
  moveClause r 14800 (sparseMask 0x8b034a034e0350035203860388038a038c038e03b803ba03bc040d045204560458045a048e04920494049604c004c204c4064c064e06500652065406640668066a066c06aa06ac06ae07ec07ee07f007f207fe080008020804080608260828082a082c0aa10aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq1015 r) rfl
  let h5 := pos h (eq1016 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq554 r) rfl
  let h9 := pos h (eq556 r) rfl
  let h10 := pos h (eq557 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq477 r) rfl
  let h18 := pos h (eq478 r) rfl
  let h19 := pos h (eq479 r) rfl
  let h20 := pos h (eq609 r) rfl
  let h21 := pos h (eq610 r) rfl
  let h22 := pos h (eq611 r) rfl
  let h23 := pos h (eq854 r) rfl
  let h24 := pos h (eq855 r) rfl
  let h25 := pos h (eq856 r) rfl
  let h26 := pos h (eq422 r) rfl
  let h27 := pos h (eq424 r) rfl
  let h28 := pos h (eq425 r) rfl
  let h29 := pos h (eq426 r) rfl
  let h30 := pos h (eq1024 r) rfl
  let h31 := pos h (eq1025 r) rfl
  let h32 := pos h (eq1026 r) rfl
  let h33 := pos h (eq1027 r) rfl
  let h34 := pos h (eq1028 r) rfl
  let h35 := pos h (eq819 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq452 r) rfl
  let h40 := pos h (eq453 r) rfl
  let h41 := pos h (eq454 r) rfl
  let h42 := pos h (eq455 r) rfl
  let h43 := pos h (eq456 r) rfl
  let h44 := pos h (eq1044 r) rfl
  let h45 := pos h (eq1045 r) rfl
  let h46 := pos h (eq1046 r) rfl
  let h47 := pos h (eq1047 r) rfl
  let h48 := pos h (eq584 r) rfl
  let h49 := pos h (eq586 r) rfl
  let h50 := pos h (eq587 r) rfl
  let h51 := pos h (eq588 r) rfl
  fourTest r.q 2 7 3 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_5_up r 2 h4 h5 h6 h7)
    (cut2_3_5_7p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 3 h12 h13 h14 h15 h16)
    (cut7_2_z_up r 2 5 h17 h18 h19)
    (cut7_3_z_up r 2 7 h20 h21 h22)
    (cut7_5_z_up r 2 3 h23 h24 h25)
    (cut3_2_7_5p r h26 h27 h28 h29)
    (cut3_7_z_up r 7 2 h30 h31 h32 h33 h34)
    (cut3_5_7_up r 3 h35 h36 h37 h38)
    (cut5_2_z_up r 3 5 h39 h40 h41 h42 h43)
    (cut5_7_z_up r 3 2 h44 h45 h46 h47)
    (cut5_3_z_7p r 3 h48 h49 h50 h51)

theorem seed14801 (r : Model) : Yes (asgn r) (seeds 14801) :=
  moveClause r 14801 (sparseMask 0x8f0348034e0350035203a003a203a403a603b803ba03bc040d045004560458045a04aa04ac04ae04c004c204c407260728072a072c072e073c074007420744077c077e078007ea07ee07f007f207fe08000802080408060838083a083c0aa10af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1016 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq556 r) rfl
  let h10 := pos h (eq557 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq477 r) rfl
  let h18 := pos h (eq478 r) rfl
  let h19 := pos h (eq479 r) rfl
  let h20 := pos h (eq609 r) rfl
  let h21 := pos h (eq610 r) rfl
  let h22 := pos h (eq611 r) rfl
  let h23 := pos h (eq959 r) rfl
  let h24 := pos h (eq960 r) rfl
  let h25 := pos h (eq961 r) rfl
  let h26 := pos h (eq421 r) rfl
  let h27 := pos h (eq424 r) rfl
  let h28 := pos h (eq425 r) rfl
  let h29 := pos h (eq426 r) rfl
  let h30 := pos h (eq1024 r) rfl
  let h31 := pos h (eq1025 r) rfl
  let h32 := pos h (eq1026 r) rfl
  let h33 := pos h (eq1027 r) rfl
  let h34 := pos h (eq1028 r) rfl
  let h35 := pos h (eq927 r) rfl
  let h36 := pos h (eq929 r) rfl
  let h37 := pos h (eq930 r) rfl
  let h38 := pos h (eq931 r) rfl
  let h39 := pos h (eq465 r) rfl
  let h40 := pos h (eq466 r) rfl
  let h41 := pos h (eq467 r) rfl
  let h42 := pos h (eq468 r) rfl
  let h43 := pos h (eq1053 r) rfl
  let h44 := pos h (eq1054 r) rfl
  let h45 := pos h (eq1055 r) rfl
  let h46 := pos h (eq598 r) rfl
  let h47 := pos h (eq599 r) rfl
  let h48 := pos h (eq600 r) rfl
  fourTest r.q 2 7 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_6_up r 2 h4 h5 h6 h7)
    (cut2_3_6_7p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 3 h12 h13 h14 h15 h16)
    (cut7_2_z_up r 2 6 h17 h18 h19)
    (cut7_3_z_up r 2 7 h20 h21 h22)
    (cut7_6_z_up r 2 3 h23 h24 h25)
    (cut3_2_7_6p r h26 h27 h28 h29)
    (cut3_7_z_up r 7 2 h30 h31 h32 h33 h34)
    (cut3_6_7_up r 3 h35 h36 h37 h38)
    (cut6_2_z_up r 3 6 h39 h40 h41 h42)
    (cut6_7_z_up r 3 2 h43 h44 h45)
    (cut6_3_z_7p r 3 h46 h47 h48)

theorem seed14802 (r : Model) : Yes (asgn r) (seeds 14802) :=
  moveClause r 14802 (sparseMask 0x970348034a0350035203ba03bc03ce03d0040d045004520458045a04c004c204c404d604d807ea07ec07f007f207fe08000802080408060848084a0898089a089c089e08a008aa08ac08b008b208ec08ee0aa10b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq554 r) rfl
  let h10 := pos h (eq557 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq479 r) rfl
  let h19 := pos h (eq609 r) rfl
  let h20 := pos h (eq610 r) rfl
  let h21 := pos h (eq611 r) rfl
  let h22 := pos h (eq1143 r) rfl
  let h23 := pos h (eq1144 r) rfl
  let h24 := pos h (eq421 r) rfl
  let h25 := pos h (eq422 r) rfl
  let h26 := pos h (eq425 r) rfl
  let h27 := pos h (eq426 r) rfl
  let h28 := pos h (eq1024 r) rfl
  let h29 := pos h (eq1025 r) rfl
  let h30 := pos h (eq1026 r) rfl
  let h31 := pos h (eq1027 r) rfl
  let h32 := pos h (eq1028 r) rfl
  let h33 := pos h (eq1110 r) rfl
  let h34 := pos h (eq1111 r) rfl
  let h35 := pos h (eq1113 r) rfl
  let h36 := pos h (eq1114 r) rfl
  let h37 := pos h (eq488 r) rfl
  let h38 := pos h (eq489 r) rfl
  let h39 := pos h (eq1061 r) rfl
  let h40 := pos h (eq1062 r) rfl
  let h41 := pos h (eq620 r) rfl
  let h42 := pos h (eq621 r) rfl
  fourTest r.q 2 7 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_8_up r 2 h4 h5 h6 h7)
    (cut2_3_8_7p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut7_2_z_8p r 2 h17 h18)
    (cut7_3_z_up r 2 7 h19 h20 h21)
    (cut7_8_z_up r 2 3 h22 h23)
    (cut3_2_7_8p r h24 h25 h26 h27)
    (cut3_7_z_up r 7 2 h28 h29 h30 h31 h32)
    (cut3_8_7_up r 3 h33 h34 h35 h36)
    (cut8_2_z_up r 3 8 h37 h38)
    (cut8_7_z_up r 3 2 h39 h40)
    (cut8_3_z_up r 3 7 h41 h42)

theorem seed14803 (r : Model) : Yes (asgn r) (seeds 14803) :=
  moveClause r 14803 (sparseMask 0x8b036c03700372037403860388038a038c038e03b803ba03bc0515055a055e05600562059005940596059805c205c405c6064c064e065006520654067c06800682068406aa06ac06ae07ec07ee07f007f20812081408160818081a08260828082a082c0aa10b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq1015 r) rfl
  let h5 := pos h (eq1016 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq686 r) rfl
  let h9 := pos h (eq688 r) rfl
  let h10 := pos h (eq689 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq477 r) rfl
  let h18 := pos h (eq478 r) rfl
  let h19 := pos h (eq479 r) rfl
  let h20 := pos h (eq738 r) rfl
  let h21 := pos h (eq739 r) rfl
  let h22 := pos h (eq740 r) rfl
  let h23 := pos h (eq854 r) rfl
  let h24 := pos h (eq855 r) rfl
  let h25 := pos h (eq856 r) rfl
  let h26 := pos h (eq439 r) rfl
  let h27 := pos h (eq441 r) rfl
  let h28 := pos h (eq442 r) rfl
  let h29 := pos h (eq443 r) rfl
  let h30 := pos h (eq1034 r) rfl
  let h31 := pos h (eq1035 r) rfl
  let h32 := pos h (eq1036 r) rfl
  let h33 := pos h (eq1037 r) rfl
  let h34 := pos h (eq1038 r) rfl
  let h35 := pos h (eq831 r) rfl
  let h36 := pos h (eq833 r) rfl
  let h37 := pos h (eq834 r) rfl
  let h38 := pos h (eq835 r) rfl
  let h39 := pos h (eq452 r) rfl
  let h40 := pos h (eq453 r) rfl
  let h41 := pos h (eq454 r) rfl
  let h42 := pos h (eq455 r) rfl
  let h43 := pos h (eq456 r) rfl
  let h44 := pos h (eq1044 r) rfl
  let h45 := pos h (eq1045 r) rfl
  let h46 := pos h (eq1046 r) rfl
  let h47 := pos h (eq1047 r) rfl
  let h48 := pos h (eq713 r) rfl
  let h49 := pos h (eq715 r) rfl
  let h50 := pos h (eq716 r) rfl
  let h51 := pos h (eq717 r) rfl
  fourTest r.q 2 7 4 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_5_up r 2 h4 h5 h6 h7)
    (cut2_4_5_7p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 4 h12 h13 h14 h15 h16)
    (cut7_2_z_up r 2 5 h17 h18 h19)
    (cut7_4_z_up r 2 7 h20 h21 h22)
    (cut7_5_z_up r 2 4 h23 h24 h25)
    (cut4_2_7_5p r h26 h27 h28 h29)
    (cut4_7_z_up r 7 2 h30 h31 h32 h33 h34)
    (cut4_5_7_up r 4 h35 h36 h37 h38)
    (cut5_2_z_up r 4 5 h39 h40 h41 h42 h43)
    (cut5_7_z_up r 4 2 h44 h45 h46 h47)
    (cut5_4_z_7p r 4 h48 h49 h50 h51)

theorem seed14804 (r : Model) : Yes (asgn r) (seeds 14804) :=
  moveClause r 14804 (sparseMask 0x8f036a03700372037403a003a203a403a603b803ba03bc05150558055e0560056205ac05ae05b005c205c405c607260728072a072c072e075207560758075a077c077e078007ea07ee07f007f20812081408160818081a0838083a083c0aa10b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1016 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq688 r) rfl
  let h10 := pos h (eq689 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq477 r) rfl
  let h18 := pos h (eq478 r) rfl
  let h19 := pos h (eq479 r) rfl
  let h20 := pos h (eq738 r) rfl
  let h21 := pos h (eq739 r) rfl
  let h22 := pos h (eq740 r) rfl
  let h23 := pos h (eq959 r) rfl
  let h24 := pos h (eq960 r) rfl
  let h25 := pos h (eq961 r) rfl
  let h26 := pos h (eq438 r) rfl
  let h27 := pos h (eq441 r) rfl
  let h28 := pos h (eq442 r) rfl
  let h29 := pos h (eq443 r) rfl
  let h30 := pos h (eq1034 r) rfl
  let h31 := pos h (eq1035 r) rfl
  let h32 := pos h (eq1036 r) rfl
  let h33 := pos h (eq1037 r) rfl
  let h34 := pos h (eq1038 r) rfl
  let h35 := pos h (eq938 r) rfl
  let h36 := pos h (eq940 r) rfl
  let h37 := pos h (eq941 r) rfl
  let h38 := pos h (eq942 r) rfl
  let h39 := pos h (eq465 r) rfl
  let h40 := pos h (eq466 r) rfl
  let h41 := pos h (eq467 r) rfl
  let h42 := pos h (eq468 r) rfl
  let h43 := pos h (eq1053 r) rfl
  let h44 := pos h (eq1054 r) rfl
  let h45 := pos h (eq1055 r) rfl
  let h46 := pos h (eq727 r) rfl
  let h47 := pos h (eq728 r) rfl
  let h48 := pos h (eq729 r) rfl
  fourTest r.q 2 7 4 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_6_up r 2 h4 h5 h6 h7)
    (cut2_4_6_7p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 4 h12 h13 h14 h15 h16)
    (cut7_2_z_up r 2 6 h17 h18 h19)
    (cut7_4_z_up r 2 7 h20 h21 h22)
    (cut7_6_z_up r 2 4 h23 h24 h25)
    (cut4_2_7_6p r h26 h27 h28 h29)
    (cut4_7_z_up r 7 2 h30 h31 h32 h33 h34)
    (cut4_6_7_up r 4 h35 h36 h37 h38)
    (cut6_2_z_up r 4 6 h39 h40 h41 h42)
    (cut6_7_z_up r 4 2 h43 h44 h45)
    (cut6_4_z_7p r 4 h46 h47 h48)

theorem seed14805 (r : Model) : Yes (asgn r) (seeds 14805) :=
  moveClause r 14805 (sparseMask 0x97036a036c0372037403ba03bc03ce03d005150558055a0560056205c205c405c605d805da07ea07ec07f007f20812081408160818081a0848084a0898089a089c089e08a008bc08be08c208c408ec08ee0aa10b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq689 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq478 r) rfl
  let h18 := pos h (eq479 r) rfl
  let h19 := pos h (eq738 r) rfl
  let h20 := pos h (eq739 r) rfl
  let h21 := pos h (eq740 r) rfl
  let h22 := pos h (eq1143 r) rfl
  let h23 := pos h (eq1144 r) rfl
  let h24 := pos h (eq438 r) rfl
  let h25 := pos h (eq439 r) rfl
  let h26 := pos h (eq442 r) rfl
  let h27 := pos h (eq443 r) rfl
  let h28 := pos h (eq1034 r) rfl
  let h29 := pos h (eq1035 r) rfl
  let h30 := pos h (eq1036 r) rfl
  let h31 := pos h (eq1037 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq1119 r) rfl
  let h34 := pos h (eq1120 r) rfl
  let h35 := pos h (eq1122 r) rfl
  let h36 := pos h (eq1123 r) rfl
  let h37 := pos h (eq488 r) rfl
  let h38 := pos h (eq489 r) rfl
  let h39 := pos h (eq1061 r) rfl
  let h40 := pos h (eq1062 r) rfl
  let h41 := pos h (eq749 r) rfl
  let h42 := pos h (eq750 r) rfl
  fourTest r.q 2 7 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_8_up r 2 h4 h5 h6 h7)
    (cut2_4_8_7p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut7_2_z_8p r 2 h17 h18)
    (cut7_4_z_up r 2 7 h19 h20 h21)
    (cut7_8_z_up r 2 4 h22 h23)
    (cut4_2_7_8p r h24 h25 h26 h27)
    (cut4_7_z_up r 7 2 h28 h29 h30 h31 h32)
    (cut4_8_7_up r 4 h33 h34 h35 h36)
    (cut8_2_z_up r 4 8 h37 h38)
    (cut8_7_z_up r 4 2 h39 h40)
    (cut8_4_z_up r 4 7 h41 h42)

theorem seed14806 (r : Model) : Yes (asgn r) (seeds 14806) :=
  moveClause r 14806 (sparseMask 0x9b036a036c0370037403b803bc03e205150558055a055e056205c205c405c605ec07ea07ec07ee07f20812081408160818081a085609260928092a092c092e094209440948094a096609680aa10b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1016 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq688 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq477 r) rfl
  let h18 := pos h (eq479 r) rfl
  let h19 := pos h (eq738 r) rfl
  let h20 := pos h (eq739 r) rfl
  let h21 := pos h (eq740 r) rfl
  let h22 := pos h (eq1204 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq438 r) rfl
  let h25 := pos h (eq439 r) rfl
  let h26 := pos h (eq441 r) rfl
  let h27 := pos h (eq443 r) rfl
  let h28 := pos h (eq1034 r) rfl
  let h29 := pos h (eq1035 r) rfl
  let h30 := pos h (eq1036 r) rfl
  let h31 := pos h (eq1037 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq1186 r) rfl
  let h34 := pos h (eq1187 r) rfl
  let h35 := pos h (eq1189 r) rfl
  let h36 := pos h (eq1190 r) rfl
  let h37 := pos h (eq498 r) rfl
  let h38 := pos h (eq1068 r) rfl
  let h39 := pos h (eq759 r) rfl
  fourTest r.q 2 7 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_9_up r 2 h4 h5 h6 h7)
    (cut2_4_9_7p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut7_2_z_9p r 2 h17 h18)
    (cut7_4_z_up r 2 7 h19 h20 h21)
    (cut7_9_z_up r 2 4 h22 h23)
    (cut4_2_7_9p r h24 h25 h26 h27)
    (cut4_7_z_up r 7 2 h28 h29 h30 h31 h32)
    (cut4_9_7_up r 4 h33 h34 h35 h36)
    (cut9_2_z_up r 4 9 h37)
    (cut9_7_z_up r 4 2 h38)
    (cut9_4_z_up r 4 7 h39)

theorem seed14807 (r : Model) : Yes (asgn r) (seeds 14807) :=
  moveClause r 14807 (sparseMask 0x9f036a036c0370037203b803ba05150558055a055e056005c205c405c607ea07ec07ee07f00812081408160818081a099409960998099a099c09ac09ae09b209b409ca09cc0aa10b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1016 r) rfl
  let h7 := pos h (eq1017 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq688 r) rfl
  let h11 := pos h (eq689 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq477 r) rfl
  let h18 := pos h (eq478 r) rfl
  let h19 := pos h (eq738 r) rfl
  let h20 := pos h (eq739 r) rfl
  let h21 := pos h (eq740 r) rfl
  let h22 := pos h (eq1254 r) rfl
  let h23 := pos h (eq1255 r) rfl
  let h24 := pos h (eq438 r) rfl
  let h25 := pos h (eq439 r) rfl
  let h26 := pos h (eq441 r) rfl
  let h27 := pos h (eq442 r) rfl
  let h28 := pos h (eq1034 r) rfl
  let h29 := pos h (eq1035 r) rfl
  let h30 := pos h (eq1036 r) rfl
  let h31 := pos h (eq1037 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq1239 r) rfl
  let h34 := pos h (eq1240 r) rfl
  let h35 := pos h (eq1242 r) rfl
  let h36 := pos h (eq1243 r) rfl
  fourTest r.q 2 7 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_10_up r 2 h4 h5 h6 h7)
    (cut2_4_10_7p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut7_2_z_10p r 2 h17 h18)
    (cut7_4_z_up r 2 7 h19 h20 h21)
    (cut7_10_z_up r 2 4 h22 h23)
    (cut4_2_7_10p r h24 h25 h26 h27)
    (cut4_7_z_up r 7 2 h28 h29 h30 h31 h32)
    (cut4_10_7_up r 4 h33 h34 h35 h36)
    (cut10_2_z_up r 4 10)
    (cut10_7_z_up r 4 2)
    (cut10_4_z_up r 4 7)

theorem seed14808 (r : Model) : Yes (asgn r) (seeds 14808) :=
  moveClause r 14808 (sparseMask 0x8f038a038c038e03a003a203a403a603b803ba03bc060f06500652065406960698069a06aa06ac06ae06e70728072a072c072e076a076c076e077c077e078007ea07ee07f007f208260828082a082c0838083a083c0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1016 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq809 r) rfl
  let h9 := pos h (eq810 r) rfl
  let h10 := pos h (eq811 r) rfl
  let h11 := pos h (eq917 r) rfl
  let h12 := pos h (eq918 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq478 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq854 r) rfl
  let h19 := pos h (eq855 r) rfl
  let h20 := pos h (eq856 r) rfl
  let h21 := pos h (eq959 r) rfl
  let h22 := pos h (eq960 r) rfl
  let h23 := pos h (eq961 r) rfl
  let h24 := pos h (eq454 r) rfl
  let h25 := pos h (eq455 r) rfl
  let h26 := pos h (eq456 r) rfl
  let h27 := pos h (eq1044 r) rfl
  let h28 := pos h (eq1045 r) rfl
  let h29 := pos h (eq1046 r) rfl
  let h30 := pos h (eq1047 r) rfl
  let h31 := pos h (eq950 r) rfl
  let h32 := pos h (eq951 r) rfl
  let h33 := pos h (eq952 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq844 r) rfl
  let h42 := pos h (eq845 r) rfl
  let h43 := pos h (eq846 r) rfl
  fourTest r.q 2 7 5 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_6_up r 2 h4 h5 h6 h7)
    (cut2_5_6_7p r h8 h9 h10)
    (cut2_6_z_5p r 6 h11 h12 h13 h14)
    (cut7_2_z_up r 2 6 h15 h16 h17)
    (cut7_5_z_up r 2 7 h18 h19 h20)
    (cut7_6_z_up r 2 5 h21 h22 h23)
    (cut5_2_7_6p r h24 h25 h26)
    (cut5_7_z_up r 7 2 h27 h28 h29 h30)
    (cut5_6_7_up r 5 h31 h32 h33)
    (cut6_2_z_up r 5 6 h34 h35 h36 h37)
    (cut6_7_z_up r 5 2 h38 h39 h40)
    (cut6_5_z_7p r 5 h41 h42 h43)

theorem seed14809 (r : Model) : Yes (asgn r) (seeds 14809) :=
  moveClause r 14809 (sparseMask 0x970386038c038e03ba03bc03ce03d0060f064c0652065406aa06ac06ae06be06c007ea07ec07f007f208260828082a082c0848084a0865089a089c089e08a008ce08d208d408ec08ee0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq807 r) rfl
  let h9 := pos h (eq810 r) rfl
  let h10 := pos h (eq811 r) rfl
  let h11 := pos h (eq1102 r) rfl
  let h12 := pos h (eq1103 r) rfl
  let h13 := pos h (eq1104 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq478 r) rfl
  let h16 := pos h (eq479 r) rfl
  let h17 := pos h (eq854 r) rfl
  let h18 := pos h (eq855 r) rfl
  let h19 := pos h (eq856 r) rfl
  let h20 := pos h (eq1143 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq452 r) rfl
  let h23 := pos h (eq455 r) rfl
  let h24 := pos h (eq456 r) rfl
  let h25 := pos h (eq1044 r) rfl
  let h26 := pos h (eq1045 r) rfl
  let h27 := pos h (eq1046 r) rfl
  let h28 := pos h (eq1047 r) rfl
  let h29 := pos h (eq1128 r) rfl
  let h30 := pos h (eq1130 r) rfl
  let h31 := pos h (eq1131 r) rfl
  let h32 := pos h (eq488 r) rfl
  let h33 := pos h (eq489 r) rfl
  let h34 := pos h (eq1061 r) rfl
  let h35 := pos h (eq1062 r) rfl
  let h36 := pos h (eq864 r) rfl
  let h37 := pos h (eq865 r) rfl
  fourTest r.q 2 7 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_8_up r 2 h4 h5 h6 h7)
    (cut2_5_8_7p r h8 h9 h10)
    (cut2_8_z_5p r 8 h11 h12 h13 h14)
    (cut7_2_z_8p r 2 h15 h16)
    (cut7_5_z_up r 2 7 h17 h18 h19)
    (cut7_8_z_up r 2 5 h20 h21)
    (cut5_2_7_8p r h22 h23 h24)
    (cut5_7_z_up r 7 2 h25 h26 h27 h28)
    (cut5_8_7_up r 5 h29 h30 h31)
    (cut8_2_z_up r 5 8 h32 h33)
    (cut8_7_z_up r 5 2 h34 h35)
    (cut8_5_z_up r 5 7 h36 h37)

theorem seed14810 (r : Model) : Yes (asgn r) (seeds 14810) :=
  moveClause r 14810 (sparseMask 0x9b0386038a038e03b803bc03e2060f064c0650065406aa06ac06ae06d007ea07ec07ee07f208260828082a082c085608fd0928092a092c092e095009540956096609680aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1016 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq807 r) rfl
  let h9 := pos h (eq809 r) rfl
  let h10 := pos h (eq811 r) rfl
  let h11 := pos h (eq1173 r) rfl
  let h12 := pos h (eq1174 r) rfl
  let h13 := pos h (eq1175 r) rfl
  let h14 := pos h (eq1176 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq479 r) rfl
  let h17 := pos h (eq854 r) rfl
  let h18 := pos h (eq855 r) rfl
  let h19 := pos h (eq856 r) rfl
  let h20 := pos h (eq1204 r) rfl
  let h21 := pos h (eq1205 r) rfl
  let h22 := pos h (eq452 r) rfl
  let h23 := pos h (eq454 r) rfl
  let h24 := pos h (eq456 r) rfl
  let h25 := pos h (eq1044 r) rfl
  let h26 := pos h (eq1045 r) rfl
  let h27 := pos h (eq1046 r) rfl
  let h28 := pos h (eq1047 r) rfl
  let h29 := pos h (eq1193 r) rfl
  let h30 := pos h (eq1195 r) rfl
  let h31 := pos h (eq1196 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq873 r) rfl
  fourTest r.q 2 7 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_9_up r 2 h4 h5 h6 h7)
    (cut2_5_9_7p r h8 h9 h10)
    (cut2_9_z_5p r 9 h11 h12 h13 h14)
    (cut7_2_z_9p r 2 h15 h16)
    (cut7_5_z_up r 2 7 h17 h18 h19)
    (cut7_9_z_up r 2 5 h20 h21)
    (cut5_2_7_9p r h22 h23 h24)
    (cut5_7_z_up r 7 2 h25 h26 h27 h28)
    (cut5_9_7_up r 5 h29 h30 h31)
    (cut9_2_z_up r 5 9 h32)
    (cut9_7_z_up r 5 2 h33)
    (cut9_5_z_up r 5 7 h34)

theorem seed14811 (r : Model) : Yes (asgn r) (seeds 14811) :=
  moveClause r 14811 (sparseMask 0x9f0386038a038c03b803ba060f064c0650065206aa06ac06ae07ea07ec07ee07f008260828082a082c097109960998099a099c09b809bc09be09ca09cc0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1016 r) rfl
  let h7 := pos h (eq1017 r) rfl
  let h8 := pos h (eq807 r) rfl
  let h9 := pos h (eq809 r) rfl
  let h10 := pos h (eq810 r) rfl
  let h11 := pos h (eq1228 r) rfl
  let h12 := pos h (eq1229 r) rfl
  let h13 := pos h (eq1230 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq478 r) rfl
  let h17 := pos h (eq854 r) rfl
  let h18 := pos h (eq855 r) rfl
  let h19 := pos h (eq856 r) rfl
  let h20 := pos h (eq1254 r) rfl
  let h21 := pos h (eq1255 r) rfl
  let h22 := pos h (eq452 r) rfl
  let h23 := pos h (eq454 r) rfl
  let h24 := pos h (eq455 r) rfl
  let h25 := pos h (eq1044 r) rfl
  let h26 := pos h (eq1045 r) rfl
  let h27 := pos h (eq1046 r) rfl
  let h28 := pos h (eq1047 r) rfl
  let h29 := pos h (eq1245 r) rfl
  let h30 := pos h (eq1247 r) rfl
  let h31 := pos h (eq1248 r) rfl
  fourTest r.q 2 7 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_10_up r 2 h4 h5 h6 h7)
    (cut2_5_10_7p r h8 h9 h10)
    (cut2_10_z_5p r 10 h11 h12 h13 h14)
    (cut7_2_z_10p r 2 h15 h16)
    (cut7_5_z_up r 2 7 h17 h18 h19)
    (cut7_10_z_up r 2 5 h20 h21)
    (cut5_2_7_10p r h22 h23 h24)
    (cut5_7_z_up r 7 2 h25 h26 h27 h28)
    (cut5_10_7_up r 5 h29 h30 h31)
    (cut10_2_z_up r 5 10)
    (cut10_7_z_up r 5 2)
    (cut10_5_z_up r 5 7)

theorem seed14812 (r : Model) : Yes (asgn r) (seeds 14812) :=
  moveClause r 14812 (sparseMask 0x9703a403a603ba03bc03ce03d006ed0726072c072e077c077e0780078e079007ea07ec07f007f20838083a083c0848084a08690898089c089e08a008e008e208ec08ee0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq916 r) rfl
  let h9 := pos h (eq919 r) rfl
  let h10 := pos h (eq920 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1103 r) rfl
  let h13 := pos h (eq1104 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq478 r) rfl
  let h16 := pos h (eq479 r) rfl
  let h17 := pos h (eq959 r) rfl
  let h18 := pos h (eq960 r) rfl
  let h19 := pos h (eq961 r) rfl
  let h20 := pos h (eq1143 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq467 r) rfl
  let h23 := pos h (eq468 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq1137 r) rfl
  let h28 := pos h (eq1138 r) rfl
  let h29 := pos h (eq488 r) rfl
  let h30 := pos h (eq489 r) rfl
  let h31 := pos h (eq1061 r) rfl
  let h32 := pos h (eq1062 r) rfl
  let h33 := pos h (eq968 r) rfl
  let h34 := pos h (eq969 r) rfl
  fourTest r.q 2 7 6 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_8_up r 2 h4 h5 h6 h7)
    (cut2_6_8_7p r h8 h9 h10)
    (cut2_8_z_6p r 8 h11 h12 h13 h14)
    (cut7_2_z_8p r 2 h15 h16)
    (cut7_6_z_up r 2 7 h17 h18 h19)
    (cut7_8_z_up r 2 6 h20 h21)
    (cut6_2_7_8p r h22 h23)
    (cut6_7_z_up r 7 2 h24 h25 h26)
    (cut6_8_7_up r 6 h27 h28)
    (cut8_2_z_up r 6 8 h29 h30)
    (cut8_7_z_up r 6 2 h31 h32)
    (cut8_6_z_up r 6 7 h33 h34)

theorem seed14813 (r : Model) : Yes (asgn r) (seeds 14813) :=
  moveClause r 14813 (sparseMask 0x9b03a203a603b803bc03e206ed0726072a072e077c077e0780079e07ea07ec07ee07f20838083a083c085609010926092a092c092e095e0960096609680aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1016 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq916 r) rfl
  let h9 := pos h (eq918 r) rfl
  let h10 := pos h (eq920 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1174 r) rfl
  let h13 := pos h (eq1175 r) rfl
  let h14 := pos h (eq1176 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq479 r) rfl
  let h17 := pos h (eq959 r) rfl
  let h18 := pos h (eq960 r) rfl
  let h19 := pos h (eq961 r) rfl
  let h20 := pos h (eq1204 r) rfl
  let h21 := pos h (eq1205 r) rfl
  let h22 := pos h (eq466 r) rfl
  let h23 := pos h (eq468 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq1200 r) rfl
  let h28 := pos h (eq1201 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq1068 r) rfl
  let h31 := pos h (eq976 r) rfl
  fourTest r.q 2 7 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_9_up r 2 h4 h5 h6 h7)
    (cut2_6_9_7p r h8 h9 h10)
    (cut2_9_z_6p r 9 h11 h12 h13 h14)
    (cut7_2_z_9p r 2 h15 h16)
    (cut7_6_z_up r 2 7 h17 h18 h19)
    (cut7_9_z_up r 2 6 h20 h21)
    (cut6_2_7_9p r h22 h23)
    (cut6_7_z_up r 7 2 h24 h25 h26)
    (cut6_9_7_up r 6 h27 h28)
    (cut9_2_z_up r 6 9 h29)
    (cut9_7_z_up r 6 2 h30)
    (cut9_6_z_up r 6 7 h31)

theorem seed14814 (r : Model) : Yes (asgn r) (seeds 14814) :=
  moveClause r 14814 (sparseMask 0x9f03a203a403b803ba06ed0726072a072c077c077e078007ea07ec07ee07f00838083a083c097509940998099a099c09c409c609ca09cc0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1016 r) rfl
  let h7 := pos h (eq1017 r) rfl
  let h8 := pos h (eq916 r) rfl
  let h9 := pos h (eq918 r) rfl
  let h10 := pos h (eq919 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1229 r) rfl
  let h13 := pos h (eq1230 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq478 r) rfl
  let h17 := pos h (eq959 r) rfl
  let h18 := pos h (eq960 r) rfl
  let h19 := pos h (eq961 r) rfl
  let h20 := pos h (eq1254 r) rfl
  let h21 := pos h (eq1255 r) rfl
  let h22 := pos h (eq466 r) rfl
  let h23 := pos h (eq467 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq1251 r) rfl
  let h28 := pos h (eq1252 r) rfl
  fourTest r.q 2 7 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_10_up r 2 h4 h5 h6 h7)
    (cut2_6_10_7p r h8 h9 h10)
    (cut2_10_z_6p r 10 h11 h12 h13 h14)
    (cut7_2_z_10p r 2 h15 h16)
    (cut7_6_z_up r 2 7 h17 h18 h19)
    (cut7_10_z_up r 2 6 h20 h21)
    (cut6_2_7_10p r h22 h23)
    (cut6_7_z_up r 7 2 h24 h25 h26)
    (cut6_10_7_up r 6 h27 h28)
    (cut10_2_z_up r 6 10)
    (cut10_7_z_up r 6 2)
    (cut10_6_z_up r 6 7)

theorem seed14815 (r : Model) : Yes (asgn r) (seeds 14815) :=
  moveClause r 14815 (sparseMask 0x9f03b803ba03ce07ea07ec07ee07f00848084a086d0898089a089e08ec08ee097d099409960998099c09cc09d00aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1016 r) rfl
  let h7 := pos h (eq1017 r) rfl
  let h8 := pos h (eq1101 r) rfl
  let h9 := pos h (eq1102 r) rfl
  let h10 := pos h (eq1104 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1228 r) rfl
  let h13 := pos h (eq1229 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq478 r) rfl
  let h17 := pos h (eq1143 r) rfl
  let h18 := pos h (eq1144 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq488 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq1257 r) rfl
  fourTest r.q 2 7 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_10_up r 2 h4 h5 h6 h7)
    (cut2_8_10_7p r h8 h9 h10)
    (cut2_10_z_8p r 10 h11 h12 h13 h14)
    (cut7_2_z_10p r 2 h15 h16)
    (cut7_8_z_up r 2 7 h17 h18)
    (cut7_10_z_8p r 2 h19)
    (cut8_2_z_10p r 7 h20)
    (cut8_7_z_up r 7 2 h21 h22)
    (cut8_10_z_up r 7 8 h23)
    (cut10_2_z_up r 8 10)
    (cut10_7_z_up r 8 2)
    (cut10_8_z_up r 8 7)

theorem seed14816 (r : Model) : Yes (asgn r) (seeds 14816) :=
  moveClause r 14816 (sparseMask 0x8b03860388038a038e03b803ba03bc03e2061b064c064e0650065406aa06ae06d007ec07ee07f007f208260828082c085609050928092c092e095009540956096609680aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq1015 r) rfl
  let h5 := pos h (eq1016 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq1173 r) rfl
  let h9 := pos h (eq1175 r) rfl
  let h10 := pos h (eq1176 r) rfl
  let h11 := pos h (eq807 r) rfl
  let h12 := pos h (eq808 r) rfl
  let h13 := pos h (eq809 r) rfl
  let h14 := pos h (eq811 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq478 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq1204 r) rfl
  let h19 := pos h (eq1205 r) rfl
  let h20 := pos h (eq854 r) rfl
  let h21 := pos h (eq856 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq873 r) rfl
  let h25 := pos h (eq452 r) rfl
  let h26 := pos h (eq453 r) rfl
  let h27 := pos h (eq454 r) rfl
  let h28 := pos h (eq456 r) rfl
  let h29 := pos h (eq1044 r) rfl
  let h30 := pos h (eq1045 r) rfl
  let h31 := pos h (eq1047 r) rfl
  let h32 := pos h (eq1193 r) rfl
  let h33 := pos h (eq1195 r) rfl
  let h34 := pos h (eq1196 r) rfl
  fourTest r.q 2 7 9 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_7_5_up r 2 h4 h5 h6 h7)
    (cut2_9_5_7p r h8 h9 h10)
    (cut2_5_z_9p r 5 h11 h12 h13 h14)
    (cut7_2_z_up r 2 5 h15 h16 h17)
    (cut7_9_z_up r 2 7 h18 h19)
    (cut7_5_z_9p r 2 h20 h21)
    (cut9_2_z_up r 7 5 h22)
    (cut9_7_z_up r 7 2 h23)
    (cut9_5_z_up r 7 9 h24)
    (cut5_2_9_up r 5 h25 h26 h27 h28)
    (cut5_7_9_up r 2 h29 h30 h31)
    (cut5_9_z_7p r 9 h32 h33 h34)

theorem seed14817 (r : Model) : Yes (asgn r) (seeds 14817) :=
  moveClause r 14817 (sparseMask 0x9703ba03bc03d003e207ea07ec07f007f2084a085608730898089a089c08a008ee08f6090509260928092e09660968096e0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq1172 r) rfl
  let h9 := pos h (eq1173 r) rfl
  let h10 := pos h (eq1176 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1102 r) rfl
  let h13 := pos h (eq1103 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq478 r) rfl
  let h16 := pos h (eq479 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1205 r) rfl
  let h19 := pos h (eq1144 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq489 r) rfl
  let h24 := pos h (eq1062 r) rfl
  let h25 := pos h (eq1208 r) rfl
  fourTest r.q 2 7 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_7_8_up r 2 h4 h5 h6 h7)
    (cut2_9_8_7p r h8 h9 h10)
    (cut2_8_z_9p r 8 h11 h12 h13 h14)
    (cut7_2_z_8p r 2 h15 h16)
    (cut7_9_z_up r 2 7 h17 h18)
    (cut7_8_z_9p r 2 h19)
    (cut9_2_z_up r 7 8 h20)
    (cut9_7_z_up r 7 2 h21)
    (cut9_8_z_up r 7 9 h22)
    (cut8_2_9_up r 8 h23)
    (cut8_7_9_up r 2 h24)
    (cut8_9_z_up r 9 7 h25)

theorem seed14818 (r : Model) : Yes (asgn r) (seeds 14818) :=
  moveClause r 14818 (sparseMask 0x9f03b803ba07ea07ec07ee07f00856090509260928092c096609680981099409960998099a09ca0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1016 r) rfl
  let h7 := pos h (eq1017 r) rfl
  let h8 := pos h (eq1172 r) rfl
  let h9 := pos h (eq1173 r) rfl
  let h10 := pos h (eq1175 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1228 r) rfl
  let h13 := pos h (eq1229 r) rfl
  let h14 := pos h (eq1230 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq478 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1205 r) rfl
  let h19 := pos h (eq1254 r) rfl
  let h20 := pos h (eq1068 r) rfl
  fourTest r.q 2 7 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_7_10_up r 2 h4 h5 h6 h7)
    (cut2_9_10_7p r h8 h9 h10)
    (cut2_10_z_9p r 10 h11 h12 h13 h14)
    (cut7_2_z_10p r 2 h15 h16)
    (cut7_9_z_up r 2 7 h17 h18)
    (cut7_10_z_9p r 2 h19)
    (cut9_2_z_10p r 7)
    (cut9_7_z_up r 7 2 h20)
    (cut9_10_z_up r 7 9)
    (cut10_2_z_up r 9 10)
    (cut10_7_z_up r 9 2)
    (cut10_9_z_up r 9 7)

theorem seed14819 (r : Model) : Yes (asgn r) (seeds 14819) :=
  moveClause r 14819 (sparseMask 0x8b03860388038a038c03b803ba03bc0621064c064e0650065206aa06ac07ec07ee07f007f208260828082a09790996099a099c09b809bc09be09ca09cc0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq1015 r) rfl
  let h5 := pos h (eq1016 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq1228 r) rfl
  let h9 := pos h (eq1230 r) rfl
  let h10 := pos h (eq1231 r) rfl
  let h11 := pos h (eq807 r) rfl
  let h12 := pos h (eq808 r) rfl
  let h13 := pos h (eq809 r) rfl
  let h14 := pos h (eq810 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq478 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq1254 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq854 r) rfl
  let h21 := pos h (eq855 r) rfl
  let h22 := pos h (eq452 r) rfl
  let h23 := pos h (eq453 r) rfl
  let h24 := pos h (eq454 r) rfl
  let h25 := pos h (eq455 r) rfl
  let h26 := pos h (eq1044 r) rfl
  let h27 := pos h (eq1045 r) rfl
  let h28 := pos h (eq1046 r) rfl
  let h29 := pos h (eq1245 r) rfl
  let h30 := pos h (eq1247 r) rfl
  let h31 := pos h (eq1248 r) rfl
  fourTest r.q 2 7 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_7_5_up r 2 h4 h5 h6 h7)
    (cut2_10_5_7p r h8 h9 h10)
    (cut2_5_z_10p r 5 h11 h12 h13 h14)
    (cut7_2_z_up r 2 5 h15 h16 h17)
    (cut7_10_z_up r 2 7 h18 h19)
    (cut7_5_z_10p r 2 h20 h21)
    (cut10_2_z_up r 7 5)
    (cut10_7_z_up r 7 2)
    (cut10_5_z_up r 7 10)
    (cut5_2_10_up r 5 h22 h23 h24 h25)
    (cut5_7_10_up r 2 h26 h27 h28)
    (cut5_10_z_7p r 10 h29 h30 h31)

theorem seed14820 (r : Model) : Yes (asgn r) (seeds 14820) :=
  moveClause r 14820 (sparseMask 0x8f03a003a203a403b803ba03bc06ff07260728072a072c077c077e07ea07ee07f007f20838083a09790994099a099c09c409c609ca09cc0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1016 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq1227 r) rfl
  let h9 := pos h (eq1230 r) rfl
  let h10 := pos h (eq1231 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq918 r) rfl
  let h14 := pos h (eq919 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq478 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq1254 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq959 r) rfl
  let h21 := pos h (eq960 r) rfl
  let h22 := pos h (eq465 r) rfl
  let h23 := pos h (eq466 r) rfl
  let h24 := pos h (eq467 r) rfl
  let h25 := pos h (eq1053 r) rfl
  let h26 := pos h (eq1054 r) rfl
  let h27 := pos h (eq1251 r) rfl
  let h28 := pos h (eq1252 r) rfl
  fourTest r.q 2 7 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_7_6_up r 2 h4 h5 h6 h7)
    (cut2_10_6_7p r h8 h9 h10)
    (cut2_6_z_10p r 6 h11 h12 h13 h14)
    (cut7_2_z_up r 2 6 h15 h16 h17)
    (cut7_10_z_up r 2 7 h18 h19)
    (cut7_6_z_10p r 2 h20 h21)
    (cut10_2_z_up r 7 6)
    (cut10_7_z_up r 7 2)
    (cut10_6_z_up r 7 10)
    (cut6_2_10_up r 6 h22 h23 h24)
    (cut6_7_10_up r 2 h25 h26)
    (cut6_10_z_7p r 10 h27 h28)

theorem seed14821 (r : Model) : Yes (asgn r) (seeds 14821) :=
  moveClause r 14821 (sparseMask 0x9703ba03bc03ce07ea07ec07f007f2084808790898089a089c089e08ec097909940996099c09ca09cc09d00aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1017 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq1227 r) rfl
  let h9 := pos h (eq1228 r) rfl
  let h10 := pos h (eq1231 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1102 r) rfl
  let h13 := pos h (eq1103 r) rfl
  let h14 := pos h (eq1104 r) rfl
  let h15 := pos h (eq478 r) rfl
  let h16 := pos h (eq479 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq488 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1257 r) rfl
  fourTest r.q 2 7 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_7_8_up r 2 h4 h5 h6 h7)
    (cut2_10_8_7p r h8 h9 h10)
    (cut2_8_z_10p r 8 h11 h12 h13 h14)
    (cut7_2_z_8p r 2 h15 h16)
    (cut7_10_z_up r 2 7 h17 h18)
    (cut7_8_z_10p r 2 h19)
    (cut10_2_z_up r 7 8)
    (cut10_7_z_up r 7 2)
    (cut10_8_z_up r 7 10)
    (cut8_2_10_up r 8 h20)
    (cut8_7_10_up r 2 h21)
    (cut8_10_z_up r 10 7 h22)

theorem seed14822 (r : Model) : Yes (asgn r) (seeds 14822) :=
  moveClause r 14822 (sparseMask 0x9b03b803bc07ea07ec07ee07f2090f09260928092a092c0966097909940996099a09ca09cc0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1362 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq1014 r) rfl
  let h5 := pos h (eq1015 r) rfl
  let h6 := pos h (eq1016 r) rfl
  let h7 := pos h (eq1018 r) rfl
  let h8 := pos h (eq1227 r) rfl
  let h9 := pos h (eq1228 r) rfl
  let h10 := pos h (eq1230 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1173 r) rfl
  let h13 := pos h (eq1174 r) rfl
  let h14 := pos h (eq1175 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq479 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq1204 r) rfl
  fourTest r.q 2 7 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_7_9_up r 2 h4 h5 h6 h7)
    (cut2_10_9_7p r h8 h9 h10)
    (cut2_9_z_10p r 9 h11 h12 h13 h14)
    (cut7_2_z_9p r 2 h15 h16)
    (cut7_10_z_up r 2 7 h17 h18)
    (cut7_9_z_10p r 2 h19)
    (cut10_2_z_up r 7 9)
    (cut10_7_z_up r 7 2)
    (cut10_9_z_up r 7 10)
    (cut9_2_10_up r 9)
    (cut9_7_10_up r 2)
    (cut9_10_z_up r 10 7)

theorem seed14823 (r : Model) : Yes (asgn r) (seeds 14823) :=
  moveClause r 14823 (sparseMask 0x51008b00920096009e00a2013401380140014401a601aa02fc0302030e031403860388038a038c038e03ce03d0060c0612061e0624064c064e06500652065406be06c00868086c08700876087c089a089c089e08a008ce08d008d208d40aa90b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq1102 r) rfl
  let h5 := pos h (eq1103 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq74 r) rfl
  let h9 := pos h (eq76 r) rfl
  let h10 := pos h (eq80 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq214 r) rfl
  let h21 := pos h (eq864 r) rfl
  let h22 := pos h (eq865 r) rfl
  let h23 := pos h (eq383 r) rfl
  let h24 := pos h (eq386 r) rfl
  let h25 := pos h (eq392 r) rfl
  let h26 := pos h (eq395 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1084 r) rfl
  let h31 := pos h (eq1087 r) rfl
  let h32 := pos h (eq775 r) rfl
  let h33 := pos h (eq778 r) rfl
  let h34 := pos h (eq784 r) rfl
  let h35 := pos h (eq787 r) rfl
  let h36 := pos h (eq452 r) rfl
  let h37 := pos h (eq453 r) rfl
  let h38 := pos h (eq454 r) rfl
  let h39 := pos h (eq455 r) rfl
  let h40 := pos h (eq456 r) rfl
  let h41 := pos h (eq1128 r) rfl
  let h42 := pos h (eq1129 r) rfl
  let h43 := pos h (eq1130 r) rfl
  let h44 := pos h (eq1131 r) rfl
  let h45 := pos h (eq155 r) rfl
  let h46 := pos h (eq157 r) rfl
  let h47 := pos h (eq161 r) rfl
  let h48 := pos h (eq163 r) rfl
  fourTest r.q 2 8 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_5_up r 2 h4 h5 h6 h7)
    (cut2_0_5_8p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 0 h12 h13 h14 h15 h16)
    (cut8_2_z_up r 2 5 h17 h18)
    (cut8_0_z_up r 2 8 h19 h20)
    (cut8_5_z_up r 2 0 h21 h22)
    (cut0_2_8_5p r h23 h24 h25 h26)
    (cut0_8_z_up r 8 2 h27 h28 h29 h30 h31)
    (cut0_5_8_up r 0 h32 h33 h34 h35)
    (cut5_2_z_up r 0 5 h36 h37 h38 h39 h40)
    (cut5_8_z_up r 0 2 h41 h42 h43 h44)
    (cut5_0_z_8p r 0 h45 h46 h47 h48)

theorem seed14824 (r : Model) : Yes (asgn r) (seeds 14824) :=
  moveClause r 14824 (sparseMask 0x51008e008f0096009e00a201600168016c01a601aa02f60302030e031403a003a203a403a603ce03d006ea06f006fc070207260728072a072c072e078e07900868086c08700876087c0898089c089e08a008de08e008e20aa90bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1103 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq76 r) rfl
  let h10 := pos h (eq80 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq214 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq380 r) rfl
  let h24 := pos h (eq386 r) rfl
  let h25 := pos h (eq392 r) rfl
  let h26 := pos h (eq395 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1084 r) rfl
  let h31 := pos h (eq1087 r) rfl
  let h32 := pos h (eq886 r) rfl
  let h33 := pos h (eq889 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq465 r) rfl
  let h37 := pos h (eq466 r) rfl
  let h38 := pos h (eq467 r) rfl
  let h39 := pos h (eq468 r) rfl
  let h40 := pos h (eq1136 r) rfl
  let h41 := pos h (eq1137 r) rfl
  let h42 := pos h (eq1138 r) rfl
  let h43 := pos h (eq177 r) rfl
  let h44 := pos h (eq181 r) rfl
  let h45 := pos h (eq183 r) rfl
  fourTest r.q 2 8 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_6_up r 2 h4 h5 h6 h7)
    (cut2_0_6_8p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut8_2_z_up r 2 6 h17 h18)
    (cut8_0_z_up r 2 8 h19 h20)
    (cut8_6_z_up r 2 0 h21 h22)
    (cut0_2_8_6p r h23 h24 h25 h26)
    (cut0_8_z_up r 8 2 h27 h28 h29 h30 h31)
    (cut0_6_8_up r 0 h32 h33 h34 h35)
    (cut6_2_z_up r 0 6 h36 h37 h38 h39)
    (cut6_8_z_up r 0 2 h40 h41 h42)
    (cut6_0_z_8p r 0 h43 h44 h45)

theorem seed14825 (r : Model) : Yes (asgn r) (seeds 14825) :=
  moveClause r 14825 (sparseMask 0x51008e00920093009e00a2018a018e01a601aa02f602fc030e031403b803ba03bc03ce03d007b407b807c407ca07ea07ec07ee07f007f20848084a0868086c08700876087c0898089a089e08a008ec08ee0aa90c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq80 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq214 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq380 r) rfl
  let h24 := pos h (eq383 r) rfl
  let h25 := pos h (eq392 r) rfl
  let h26 := pos h (eq395 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1084 r) rfl
  let h31 := pos h (eq1087 r) rfl
  let h32 := pos h (eq987 r) rfl
  let h33 := pos h (eq989 r) rfl
  let h34 := pos h (eq995 r) rfl
  let h35 := pos h (eq998 r) rfl
  let h36 := pos h (eq477 r) rfl
  let h37 := pos h (eq478 r) rfl
  let h38 := pos h (eq479 r) rfl
  let h39 := pos h (eq1143 r) rfl
  let h40 := pos h (eq1144 r) rfl
  let h41 := pos h (eq198 r) rfl
  let h42 := pos h (eq200 r) rfl
  fourTest r.q 2 8 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_7_up r 2 h4 h5 h6 h7)
    (cut2_0_7_8p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut8_2_z_up r 2 7 h17 h18)
    (cut8_0_z_up r 2 8 h19 h20)
    (cut8_7_z_up r 2 0 h21 h22)
    (cut0_2_8_7p r h23 h24 h25 h26)
    (cut0_8_z_up r 8 2 h27 h28 h29 h30 h31)
    (cut0_7_8_up r 0 h32 h33 h34 h35)
    (cut7_2_z_up r 0 7 h36 h37 h38)
    (cut7_8_z_up r 0 2 h39 h40)
    (cut7_0_z_8p r 0 h41 h42)

theorem seed14826 (r : Model) : Yes (asgn r) (seeds 14826) :=
  moveClause r 14826 (sparseMask 0x51008e00920096009b00a201a601aa01c002f602fc0302031403d003e20868086c08700876087c0898089a089c08a008f6090009040908091209260928092a092c092e096e0aa90c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1103 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq76 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq380 r) rfl
  let h22 := pos h (eq383 r) rfl
  let h23 := pos h (eq386 r) rfl
  let h24 := pos h (eq395 r) rfl
  let h25 := pos h (eq1077 r) rfl
  let h26 := pos h (eq1079 r) rfl
  let h27 := pos h (eq1081 r) rfl
  let h28 := pos h (eq1084 r) rfl
  let h29 := pos h (eq1087 r) rfl
  let h30 := pos h (eq1153 r) rfl
  let h31 := pos h (eq1155 r) rfl
  let h32 := pos h (eq1157 r) rfl
  let h33 := pos h (eq1162 r) rfl
  let h34 := pos h (eq498 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq225 r) rfl
  fourTest r.q 2 8 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_9_up r 2 h4 h5 h6 h7)
    (cut2_0_9_8p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut8_2_z_9p r 2 h17)
    (cut8_0_z_up r 2 8 h18 h19)
    (cut8_9_z_up r 2 0 h20)
    (cut0_2_8_9p r h21 h22 h23 h24)
    (cut0_8_z_up r 8 2 h25 h26 h27 h28 h29)
    (cut0_9_8_up r 0 h30 h31 h32 h33)
    (cut9_2_z_up r 0 9 h34)
    (cut9_8_z_up r 0 2 h35)
    (cut9_0_z_up r 0 8 h36)

theorem seed14827 (r : Model) : Yes (asgn r) (seeds 14827) :=
  moveClause r 14827 (sparseMask 0x51008e00920096009e009f01a601aa02f602fc0302030e03ce0868086c08700876087c0898089a089c089e09740978097c0984099409960998099a099c09d00aa90ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1103 r) rfl
  let h7 := pos h (eq1104 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq76 r) rfl
  let h11 := pos h (eq80 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq380 r) rfl
  let h22 := pos h (eq383 r) rfl
  let h23 := pos h (eq386 r) rfl
  let h24 := pos h (eq392 r) rfl
  let h25 := pos h (eq1077 r) rfl
  let h26 := pos h (eq1079 r) rfl
  let h27 := pos h (eq1081 r) rfl
  let h28 := pos h (eq1084 r) rfl
  let h29 := pos h (eq1087 r) rfl
  let h30 := pos h (eq1211 r) rfl
  let h31 := pos h (eq1213 r) rfl
  let h32 := pos h (eq1215 r) rfl
  let h33 := pos h (eq1219 r) rfl
  fourTest r.q 2 8 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_10_up r 2 h4 h5 h6 h7)
    (cut2_0_10_8p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 0 h12 h13 h14 h15 h16)
    (cut8_2_z_10p r 2 h17)
    (cut8_0_z_up r 2 8 h18 h19)
    (cut8_10_z_up r 2 0 h20)
    (cut0_2_8_10p r h21 h22 h23 h24)
    (cut0_8_z_up r 8 2 h25 h26 h27 h28 h29)
    (cut0_10_8_up r 0 h30 h31 h32 h33)
    (cut10_2_z_up r 0 10)
    (cut10_8_z_up r 0 2)
    (cut10_0_z_up r 0 8)

theorem seed14828 (r : Model) : Yes (asgn r) (seeds 14828) :=
  moveClause r 14828 (sparseMask 0x8b01f1021a021c022002220278027a027e028002c002c20328032a032e033003860388038a038c038e03ce03d006340636063a063c064c064e06500652065406be06c008860888088a088c088e089a089c089e08a008ce08d008d208d40a1d0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq1102 r) rfl
  let h5 := pos h (eq1103 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq270 r) rfl
  let h9 := pos h (eq271 r) rfl
  let h10 := pos h (eq273 r) rfl
  let h11 := pos h (eq274 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq864 r) rfl
  let h22 := pos h (eq865 r) rfl
  let h23 := pos h (eq405 r) rfl
  let h24 := pos h (eq406 r) rfl
  let h25 := pos h (eq408 r) rfl
  let h26 := pos h (eq409 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1094 r) rfl
  let h30 := pos h (eq1095 r) rfl
  let h31 := pos h (eq1096 r) rfl
  let h32 := pos h (eq795 r) rfl
  let h33 := pos h (eq796 r) rfl
  let h34 := pos h (eq798 r) rfl
  let h35 := pos h (eq799 r) rfl
  let h36 := pos h (eq452 r) rfl
  let h37 := pos h (eq453 r) rfl
  let h38 := pos h (eq454 r) rfl
  let h39 := pos h (eq455 r) rfl
  let h40 := pos h (eq456 r) rfl
  let h41 := pos h (eq1128 r) rfl
  let h42 := pos h (eq1129 r) rfl
  let h43 := pos h (eq1130 r) rfl
  let h44 := pos h (eq1131 r) rfl
  let h45 := pos h (eq317 r) rfl
  let h46 := pos h (eq318 r) rfl
  let h47 := pos h (eq320 r) rfl
  let h48 := pos h (eq321 r) rfl
  fourTest r.q 2 8 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_5_up r 2 h4 h5 h6 h7)
    (cut2_1_5_8p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 1 h12 h13 h14 h15 h16)
    (cut8_2_z_up r 2 5 h17 h18)
    (cut8_1_z_up r 2 8 h19 h20)
    (cut8_5_z_up r 2 1 h21 h22)
    (cut1_2_8_5p r h23 h24 h25 h26)
    (cut1_8_z_up r 8 2 h27 h28 h29 h30 h31)
    (cut1_5_8_up r 1 h32 h33 h34 h35)
    (cut5_2_z_up r 1 5 h36 h37 h38 h39 h40)
    (cut5_8_z_up r 1 2 h41 h42 h43 h44)
    (cut5_1_z_8p r 1 h45 h46 h47 h48)

theorem seed14829 (r : Model) : Yes (asgn r) (seeds 14829) :=
  moveClause r 14829 (sparseMask 0x9b01f10218021a021c022202c002c202d403260328032a033003d003e208860888088a088c088e0898089a089c08a008f60918091a091c092009260928092a092c092e096e0a490aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1103 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq270 r) rfl
  let h10 := pos h (eq271 r) rfl
  let h11 := pos h (eq274 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq404 r) rfl
  let h22 := pos h (eq405 r) rfl
  let h23 := pos h (eq406 r) rfl
  let h24 := pos h (eq409 r) rfl
  let h25 := pos h (eq1092 r) rfl
  let h26 := pos h (eq1093 r) rfl
  let h27 := pos h (eq1094 r) rfl
  let h28 := pos h (eq1095 r) rfl
  let h29 := pos h (eq1096 r) rfl
  let h30 := pos h (eq1165 r) rfl
  let h31 := pos h (eq1166 r) rfl
  let h32 := pos h (eq1167 r) rfl
  let h33 := pos h (eq1169 r) rfl
  let h34 := pos h (eq498 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq363 r) rfl
  fourTest r.q 2 8 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_9_up r 2 h4 h5 h6 h7)
    (cut2_1_9_8p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 1 h12 h13 h14 h15 h16)
    (cut8_2_z_9p r 2 h17)
    (cut8_1_z_up r 2 8 h18 h19)
    (cut8_9_z_up r 2 1 h20)
    (cut1_2_8_9p r h21 h22 h23 h24)
    (cut1_8_z_up r 8 2 h25 h26 h27 h28 h29)
    (cut1_9_8_up r 1 h30 h31 h32 h33)
    (cut9_2_z_up r 1 9 h34)
    (cut9_8_z_up r 1 2 h35)
    (cut9_1_z_up r 1 8 h36)

theorem seed14830 (r : Model) : Yes (asgn r) (seeds 14830) :=
  moveClause r 14830 (sparseMask 0x9f01f10218021a021c022002c002c203260328032a032e03ce08860888088a088c088e0898089a089c089e0988098a098c0990099409960998099a099c09d00a4d0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1103 r) rfl
  let h7 := pos h (eq1104 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq270 r) rfl
  let h10 := pos h (eq271 r) rfl
  let h11 := pos h (eq273 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq404 r) rfl
  let h22 := pos h (eq405 r) rfl
  let h23 := pos h (eq406 r) rfl
  let h24 := pos h (eq408 r) rfl
  let h25 := pos h (eq1092 r) rfl
  let h26 := pos h (eq1093 r) rfl
  let h27 := pos h (eq1094 r) rfl
  let h28 := pos h (eq1095 r) rfl
  let h29 := pos h (eq1096 r) rfl
  let h30 := pos h (eq1221 r) rfl
  let h31 := pos h (eq1222 r) rfl
  let h32 := pos h (eq1223 r) rfl
  let h33 := pos h (eq1225 r) rfl
  fourTest r.q 2 8 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_10_up r 2 h4 h5 h6 h7)
    (cut2_1_10_8p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 1 h12 h13 h14 h15 h16)
    (cut8_2_z_10p r 2 h17)
    (cut8_1_z_up r 2 8 h18 h19)
    (cut8_10_z_up r 2 1 h20)
    (cut1_2_8_10p r h21 h22 h23 h24)
    (cut1_8_z_up r 8 2 h25 h26 h27 h28 h29)
    (cut1_10_8_up r 1 h30 h31 h32 h33)
    (cut10_2_z_up r 1 10)
    (cut10_8_z_up r 1 2)
    (cut10_1_z_up r 1 8)

theorem seed14831 (r : Model) : Yes (asgn r) (seeds 14831) :=
  moveClause r 14831 (sparseMask 0x8b034a034c0350035203860388038a038c038e03ce03d00413045204540458045a048e04900494049604d604d8064c064e06500652065406640666066a066c06be06c0089a089c089e08a008aa08ac08ae08b008b208ce08d008d208d40aa90aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq1102 r) rfl
  let h5 := pos h (eq1103 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq554 r) rfl
  let h9 := pos h (eq555 r) rfl
  let h10 := pos h (eq557 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq864 r) rfl
  let h22 := pos h (eq865 r) rfl
  let h23 := pos h (eq422 r) rfl
  let h24 := pos h (eq423 r) rfl
  let h25 := pos h (eq425 r) rfl
  let h26 := pos h (eq426 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1112 r) rfl
  let h30 := pos h (eq1113 r) rfl
  let h31 := pos h (eq1114 r) rfl
  let h32 := pos h (eq819 r) rfl
  let h33 := pos h (eq820 r) rfl
  let h34 := pos h (eq822 r) rfl
  let h35 := pos h (eq823 r) rfl
  let h36 := pos h (eq452 r) rfl
  let h37 := pos h (eq453 r) rfl
  let h38 := pos h (eq454 r) rfl
  let h39 := pos h (eq455 r) rfl
  let h40 := pos h (eq456 r) rfl
  let h41 := pos h (eq1128 r) rfl
  let h42 := pos h (eq1129 r) rfl
  let h43 := pos h (eq1130 r) rfl
  let h44 := pos h (eq1131 r) rfl
  let h45 := pos h (eq584 r) rfl
  let h46 := pos h (eq585 r) rfl
  let h47 := pos h (eq587 r) rfl
  let h48 := pos h (eq588 r) rfl
  fourTest r.q 2 8 3 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_5_up r 2 h4 h5 h6 h7)
    (cut2_3_5_8p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 3 h12 h13 h14 h15 h16)
    (cut8_2_z_up r 2 5 h17 h18)
    (cut8_3_z_up r 2 8 h19 h20)
    (cut8_5_z_up r 2 3 h21 h22)
    (cut3_2_8_5p r h23 h24 h25 h26)
    (cut3_8_z_up r 8 2 h27 h28 h29 h30 h31)
    (cut3_5_8_up r 3 h32 h33 h34 h35)
    (cut5_2_z_up r 3 5 h36 h37 h38 h39 h40)
    (cut5_8_z_up r 3 2 h41 h42 h43 h44)
    (cut5_3_z_8p r 3 h45 h46 h47 h48)

theorem seed14832 (r : Model) : Yes (asgn r) (seeds 14832) :=
  moveClause r 14832 (sparseMask 0x8f0348034c0350035203a003a203a403a603ce03d00413045004540458045a04a804ac04ae04d604d807260728072a072c072e073c073e07420744078e07900898089c089e08a008aa08ac08ae08b008b208de08e008e20aa90af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1103 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq555 r) rfl
  let h10 := pos h (eq557 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq421 r) rfl
  let h24 := pos h (eq423 r) rfl
  let h25 := pos h (eq425 r) rfl
  let h26 := pos h (eq426 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1112 r) rfl
  let h30 := pos h (eq1113 r) rfl
  let h31 := pos h (eq1114 r) rfl
  let h32 := pos h (eq927 r) rfl
  let h33 := pos h (eq928 r) rfl
  let h34 := pos h (eq930 r) rfl
  let h35 := pos h (eq931 r) rfl
  let h36 := pos h (eq465 r) rfl
  let h37 := pos h (eq466 r) rfl
  let h38 := pos h (eq467 r) rfl
  let h39 := pos h (eq468 r) rfl
  let h40 := pos h (eq1136 r) rfl
  let h41 := pos h (eq1137 r) rfl
  let h42 := pos h (eq1138 r) rfl
  let h43 := pos h (eq597 r) rfl
  let h44 := pos h (eq599 r) rfl
  let h45 := pos h (eq600 r) rfl
  fourTest r.q 2 8 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_6_up r 2 h4 h5 h6 h7)
    (cut2_3_6_8p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 3 h12 h13 h14 h15 h16)
    (cut8_2_z_up r 2 6 h17 h18)
    (cut8_3_z_up r 2 8 h19 h20)
    (cut8_6_z_up r 2 3 h21 h22)
    (cut3_2_8_6p r h23 h24 h25 h26)
    (cut3_8_z_up r 8 2 h27 h28 h29 h30 h31)
    (cut3_6_8_up r 3 h32 h33 h34 h35)
    (cut6_2_z_up r 3 6 h36 h37 h38 h39)
    (cut6_8_z_up r 3 2 h40 h41 h42)
    (cut6_3_z_8p r 3 h43 h44 h45)

theorem seed14833 (r : Model) : Yes (asgn r) (seeds 14833) :=
  moveClause r 14833 (sparseMask 0x930348034a0350035203b803ba03bc03ce03d00413045004520458045a04c204c404d604d807ea07ec07ee07f007f207fe0800080408060848084a0898089a089e08a008aa08ac08ae08b008b208ec08ee0aa90b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq554 r) rfl
  let h10 := pos h (eq557 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq421 r) rfl
  let h24 := pos h (eq422 r) rfl
  let h25 := pos h (eq425 r) rfl
  let h26 := pos h (eq426 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1112 r) rfl
  let h30 := pos h (eq1113 r) rfl
  let h31 := pos h (eq1114 r) rfl
  let h32 := pos h (eq1024 r) rfl
  let h33 := pos h (eq1025 r) rfl
  let h34 := pos h (eq1027 r) rfl
  let h35 := pos h (eq1028 r) rfl
  let h36 := pos h (eq477 r) rfl
  let h37 := pos h (eq478 r) rfl
  let h38 := pos h (eq479 r) rfl
  let h39 := pos h (eq1143 r) rfl
  let h40 := pos h (eq1144 r) rfl
  let h41 := pos h (eq610 r) rfl
  let h42 := pos h (eq611 r) rfl
  fourTest r.q 2 8 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_7_up r 2 h4 h5 h6 h7)
    (cut2_3_7_8p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 3 h12 h13 h14 h15 h16)
    (cut8_2_z_up r 2 7 h17 h18)
    (cut8_3_z_up r 2 8 h19 h20)
    (cut8_7_z_up r 2 3 h21 h22)
    (cut3_2_8_7p r h23 h24 h25 h26)
    (cut3_8_z_up r 8 2 h27 h28 h29 h30 h31)
    (cut3_7_8_up r 3 h32 h33 h34 h35)
    (cut7_2_z_up r 3 7 h36 h37 h38)
    (cut7_8_z_up r 3 2 h39 h40)
    (cut7_3_z_8p r 3 h41 h42)

theorem seed14834 (r : Model) : Yes (asgn r) (seeds 14834) :=
  moveClause r 14834 (sparseMask 0x9b0348034a034c035203d003e20413045004520454045a04d604d804ea0898089a089c08a008aa08ac08ae08b008b208f609260928092a092c092e093409360938093c096e0aa90b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1103 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq554 r) rfl
  let h10 := pos h (eq555 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq421 r) rfl
  let h22 := pos h (eq422 r) rfl
  let h23 := pos h (eq423 r) rfl
  let h24 := pos h (eq426 r) rfl
  let h25 := pos h (eq1110 r) rfl
  let h26 := pos h (eq1111 r) rfl
  let h27 := pos h (eq1112 r) rfl
  let h28 := pos h (eq1113 r) rfl
  let h29 := pos h (eq1114 r) rfl
  let h30 := pos h (eq1179 r) rfl
  let h31 := pos h (eq1180 r) rfl
  let h32 := pos h (eq1181 r) rfl
  let h33 := pos h (eq1183 r) rfl
  let h34 := pos h (eq498 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq630 r) rfl
  fourTest r.q 2 8 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_9_up r 2 h4 h5 h6 h7)
    (cut2_3_9_8p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut8_2_z_9p r 2 h17)
    (cut8_3_z_up r 2 8 h18 h19)
    (cut8_9_z_up r 2 3 h20)
    (cut3_2_8_9p r h21 h22 h23 h24)
    (cut3_8_z_up r 8 2 h25 h26 h27 h28 h29)
    (cut3_9_8_up r 3 h30 h31 h32 h33)
    (cut9_2_z_up r 3 9 h34)
    (cut9_8_z_up r 3 2 h35)
    (cut9_3_z_up r 3 8 h36)

theorem seed14835 (r : Model) : Yes (asgn r) (seeds 14835) :=
  moveClause r 14835 (sparseMask 0x9f0348034a034c035003ce0413045004520454045804d604d80898089a089c089e08aa08ac08ae08b008b2099409960998099a099c09a009a209a409a809d00aa90b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1103 r) rfl
  let h7 := pos h (eq1104 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq554 r) rfl
  let h10 := pos h (eq555 r) rfl
  let h11 := pos h (eq557 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq421 r) rfl
  let h22 := pos h (eq422 r) rfl
  let h23 := pos h (eq423 r) rfl
  let h24 := pos h (eq425 r) rfl
  let h25 := pos h (eq1110 r) rfl
  let h26 := pos h (eq1111 r) rfl
  let h27 := pos h (eq1112 r) rfl
  let h28 := pos h (eq1113 r) rfl
  let h29 := pos h (eq1114 r) rfl
  let h30 := pos h (eq1233 r) rfl
  let h31 := pos h (eq1234 r) rfl
  let h32 := pos h (eq1235 r) rfl
  let h33 := pos h (eq1237 r) rfl
  fourTest r.q 2 8 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_10_up r 2 h4 h5 h6 h7)
    (cut2_3_10_8p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 3 h12 h13 h14 h15 h16)
    (cut8_2_z_10p r 2 h17)
    (cut8_3_z_up r 2 8 h18 h19)
    (cut8_10_z_up r 2 3 h20)
    (cut3_2_8_10p r h21 h22 h23 h24)
    (cut3_8_z_up r 8 2 h25 h26 h27 h28 h29)
    (cut3_10_8_up r 3 h30 h31 h32 h33)
    (cut10_2_z_up r 3 10)
    (cut10_8_z_up r 3 2)
    (cut10_3_z_up r 3 8)

theorem seed14836 (r : Model) : Yes (asgn r) (seeds 14836) :=
  moveClause r 14836 (sparseMask 0x8b036c036e0372037403860388038a038c038e03ce03d0051b055a055c05600562059005920596059805d805da064c064e065006520654067c067e0682068406be06c0089a089c089e08a008bc08be08c008c208c408ce08d008d208d40aa90b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq1102 r) rfl
  let h5 := pos h (eq1103 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq686 r) rfl
  let h9 := pos h (eq687 r) rfl
  let h10 := pos h (eq689 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq864 r) rfl
  let h22 := pos h (eq865 r) rfl
  let h23 := pos h (eq439 r) rfl
  let h24 := pos h (eq440 r) rfl
  let h25 := pos h (eq442 r) rfl
  let h26 := pos h (eq443 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1121 r) rfl
  let h30 := pos h (eq1122 r) rfl
  let h31 := pos h (eq1123 r) rfl
  let h32 := pos h (eq831 r) rfl
  let h33 := pos h (eq832 r) rfl
  let h34 := pos h (eq834 r) rfl
  let h35 := pos h (eq835 r) rfl
  let h36 := pos h (eq452 r) rfl
  let h37 := pos h (eq453 r) rfl
  let h38 := pos h (eq454 r) rfl
  let h39 := pos h (eq455 r) rfl
  let h40 := pos h (eq456 r) rfl
  let h41 := pos h (eq1128 r) rfl
  let h42 := pos h (eq1129 r) rfl
  let h43 := pos h (eq1130 r) rfl
  let h44 := pos h (eq1131 r) rfl
  let h45 := pos h (eq713 r) rfl
  let h46 := pos h (eq714 r) rfl
  let h47 := pos h (eq716 r) rfl
  let h48 := pos h (eq717 r) rfl
  fourTest r.q 2 8 4 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_5_up r 2 h4 h5 h6 h7)
    (cut2_4_5_8p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 4 h12 h13 h14 h15 h16)
    (cut8_2_z_up r 2 5 h17 h18)
    (cut8_4_z_up r 2 8 h19 h20)
    (cut8_5_z_up r 2 4 h21 h22)
    (cut4_2_8_5p r h23 h24 h25 h26)
    (cut4_8_z_up r 8 2 h27 h28 h29 h30 h31)
    (cut4_5_8_up r 4 h32 h33 h34 h35)
    (cut5_2_z_up r 4 5 h36 h37 h38 h39 h40)
    (cut5_8_z_up r 4 2 h41 h42 h43 h44)
    (cut5_4_z_8p r 4 h45 h46 h47 h48)

theorem seed14837 (r : Model) : Yes (asgn r) (seeds 14837) :=
  moveClause r 14837 (sparseMask 0x8f036a036e0372037403a003a203a403a603ce03d0051b0558055c0560056205aa05ae05b005d805da07260728072a072c072e075207540758075a078e07900898089c089e08a008bc08be08c008c208c408de08e008e20aa90b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1103 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq687 r) rfl
  let h10 := pos h (eq689 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq438 r) rfl
  let h24 := pos h (eq440 r) rfl
  let h25 := pos h (eq442 r) rfl
  let h26 := pos h (eq443 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1121 r) rfl
  let h30 := pos h (eq1122 r) rfl
  let h31 := pos h (eq1123 r) rfl
  let h32 := pos h (eq938 r) rfl
  let h33 := pos h (eq939 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq465 r) rfl
  let h37 := pos h (eq466 r) rfl
  let h38 := pos h (eq467 r) rfl
  let h39 := pos h (eq468 r) rfl
  let h40 := pos h (eq1136 r) rfl
  let h41 := pos h (eq1137 r) rfl
  let h42 := pos h (eq1138 r) rfl
  let h43 := pos h (eq726 r) rfl
  let h44 := pos h (eq728 r) rfl
  let h45 := pos h (eq729 r) rfl
  fourTest r.q 2 8 4 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_6_up r 2 h4 h5 h6 h7)
    (cut2_4_6_8p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 4 h12 h13 h14 h15 h16)
    (cut8_2_z_up r 2 6 h17 h18)
    (cut8_4_z_up r 2 8 h19 h20)
    (cut8_6_z_up r 2 4 h21 h22)
    (cut4_2_8_6p r h23 h24 h25 h26)
    (cut4_8_z_up r 8 2 h27 h28 h29 h30 h31)
    (cut4_6_8_up r 4 h32 h33 h34 h35)
    (cut6_2_z_up r 4 6 h36 h37 h38 h39)
    (cut6_8_z_up r 4 2 h40 h41 h42)
    (cut6_4_z_8p r 4 h43 h44 h45)

theorem seed14838 (r : Model) : Yes (asgn r) (seeds 14838) :=
  moveClause r 14838 (sparseMask 0x93036a036c0372037403b803ba03bc03ce03d0051b0558055a0560056205c405c605d805da07ea07ec07ee07f007f2081208140818081a0848084a0898089a089e08a008bc08be08c008c208c408ec08ee0aa90b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq689 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq438 r) rfl
  let h24 := pos h (eq439 r) rfl
  let h25 := pos h (eq442 r) rfl
  let h26 := pos h (eq443 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1121 r) rfl
  let h30 := pos h (eq1122 r) rfl
  let h31 := pos h (eq1123 r) rfl
  let h32 := pos h (eq1034 r) rfl
  let h33 := pos h (eq1035 r) rfl
  let h34 := pos h (eq1037 r) rfl
  let h35 := pos h (eq1038 r) rfl
  let h36 := pos h (eq477 r) rfl
  let h37 := pos h (eq478 r) rfl
  let h38 := pos h (eq479 r) rfl
  let h39 := pos h (eq1143 r) rfl
  let h40 := pos h (eq1144 r) rfl
  let h41 := pos h (eq739 r) rfl
  let h42 := pos h (eq740 r) rfl
  fourTest r.q 2 8 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_7_up r 2 h4 h5 h6 h7)
    (cut2_4_7_8p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 4 h12 h13 h14 h15 h16)
    (cut8_2_z_up r 2 7 h17 h18)
    (cut8_4_z_up r 2 8 h19 h20)
    (cut8_7_z_up r 2 4 h21 h22)
    (cut4_2_8_7p r h23 h24 h25 h26)
    (cut4_8_z_up r 8 2 h27 h28 h29 h30 h31)
    (cut4_7_8_up r 4 h32 h33 h34 h35)
    (cut7_2_z_up r 4 7 h36 h37 h38)
    (cut7_8_z_up r 4 2 h39 h40)
    (cut7_4_z_8p r 4 h41 h42)

theorem seed14839 (r : Model) : Yes (asgn r) (seeds 14839) :=
  moveClause r 14839 (sparseMask 0x9b036a036c036e037403d003e2051b0558055a055c056205d805da05ec0898089a089c08a008bc08be08c008c208c408f609260928092a092c092e094209440946094a096e0aa90b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1103 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq687 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1174 r) rfl
  let h15 := pos h (eq1175 r) rfl
  let h16 := pos h (eq1176 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq438 r) rfl
  let h22 := pos h (eq439 r) rfl
  let h23 := pos h (eq440 r) rfl
  let h24 := pos h (eq443 r) rfl
  let h25 := pos h (eq1119 r) rfl
  let h26 := pos h (eq1120 r) rfl
  let h27 := pos h (eq1121 r) rfl
  let h28 := pos h (eq1122 r) rfl
  let h29 := pos h (eq1123 r) rfl
  let h30 := pos h (eq1186 r) rfl
  let h31 := pos h (eq1187 r) rfl
  let h32 := pos h (eq1188 r) rfl
  let h33 := pos h (eq1190 r) rfl
  let h34 := pos h (eq498 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq759 r) rfl
  fourTest r.q 2 8 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_9_up r 2 h4 h5 h6 h7)
    (cut2_4_9_8p r h8 h9 h10 h11)
    (cut2_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut8_2_z_9p r 2 h17)
    (cut8_4_z_up r 2 8 h18 h19)
    (cut8_9_z_up r 2 4 h20)
    (cut4_2_8_9p r h21 h22 h23 h24)
    (cut4_8_z_up r 8 2 h25 h26 h27 h28 h29)
    (cut4_9_8_up r 4 h30 h31 h32 h33)
    (cut9_2_z_up r 4 9 h34)
    (cut9_8_z_up r 4 2 h35)
    (cut9_4_z_up r 4 8 h36)

theorem seed14840 (r : Model) : Yes (asgn r) (seeds 14840) :=
  moveClause r 14840 (sparseMask 0x9f036a036c036e037203ce051b0558055a055c056005d805da0898089a089c089e08bc08be08c008c208c4099409960998099a099c09ac09ae09b009b409d00aa90b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1103 r) rfl
  let h7 := pos h (eq1104 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq687 r) rfl
  let h11 := pos h (eq689 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq438 r) rfl
  let h22 := pos h (eq439 r) rfl
  let h23 := pos h (eq440 r) rfl
  let h24 := pos h (eq442 r) rfl
  let h25 := pos h (eq1119 r) rfl
  let h26 := pos h (eq1120 r) rfl
  let h27 := pos h (eq1121 r) rfl
  let h28 := pos h (eq1122 r) rfl
  let h29 := pos h (eq1123 r) rfl
  let h30 := pos h (eq1239 r) rfl
  let h31 := pos h (eq1240 r) rfl
  let h32 := pos h (eq1241 r) rfl
  let h33 := pos h (eq1243 r) rfl
  fourTest r.q 2 8 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_10_up r 2 h4 h5 h6 h7)
    (cut2_4_10_8p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut8_2_z_10p r 2 h17)
    (cut8_4_z_up r 2 8 h18 h19)
    (cut8_10_z_up r 2 4 h20)
    (cut4_2_8_10p r h21 h22 h23 h24)
    (cut4_8_z_up r 8 2 h25 h26 h27 h28 h29)
    (cut4_10_8_up r 4 h30 h31 h32 h33)
    (cut10_2_z_up r 4 10)
    (cut10_8_z_up r 4 2)
    (cut10_4_z_up r 4 8)

theorem seed14841 (r : Model) : Yes (asgn r) (seeds 14841) :=
  moveClause r 14841 (sparseMask 0x8f0388038c038e03a003a203a403a603ce03d00615064e0652065406940698069a06be06c006e70728072a072c072e0768076c076e078e07900898089c089e08a008ce08d008d208d408de08e008e20aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1103 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq808 r) rfl
  let h9 := pos h (eq810 r) rfl
  let h10 := pos h (eq811 r) rfl
  let h11 := pos h (eq917 r) rfl
  let h12 := pos h (eq918 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq969 r) rfl
  let h21 := pos h (eq453 r) rfl
  let h22 := pos h (eq455 r) rfl
  let h23 := pos h (eq456 r) rfl
  let h24 := pos h (eq1128 r) rfl
  let h25 := pos h (eq1129 r) rfl
  let h26 := pos h (eq1130 r) rfl
  let h27 := pos h (eq1131 r) rfl
  let h28 := pos h (eq949 r) rfl
  let h29 := pos h (eq951 r) rfl
  let h30 := pos h (eq952 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq467 r) rfl
  let h34 := pos h (eq468 r) rfl
  let h35 := pos h (eq1136 r) rfl
  let h36 := pos h (eq1137 r) rfl
  let h37 := pos h (eq1138 r) rfl
  let h38 := pos h (eq843 r) rfl
  let h39 := pos h (eq845 r) rfl
  let h40 := pos h (eq846 r) rfl
  fourTest r.q 2 8 5 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_6_up r 2 h4 h5 h6 h7)
    (cut2_5_6_8p r h8 h9 h10)
    (cut2_6_z_5p r 6 h11 h12 h13 h14)
    (cut8_2_z_up r 2 6 h15 h16)
    (cut8_5_z_up r 2 8 h17 h18)
    (cut8_6_z_up r 2 5 h19 h20)
    (cut5_2_8_6p r h21 h22 h23)
    (cut5_8_z_up r 8 2 h24 h25 h26 h27)
    (cut5_6_8_up r 5 h28 h29 h30)
    (cut6_2_z_up r 5 6 h31 h32 h33 h34)
    (cut6_8_z_up r 5 2 h35 h36 h37)
    (cut6_5_z_8p r 5 h38 h39 h40)

theorem seed14842 (r : Model) : Yes (asgn r) (seeds 14842) :=
  moveClause r 14842 (sparseMask 0x930386038c038e03b803ba03bc03ce03d00615064c0652065406ac06ae06be06c007b107ec07ee07f007f20826082a082c0848084a0898089a089e08a008ce08d008d208d408ec08ee0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq807 r) rfl
  let h9 := pos h (eq810 r) rfl
  let h10 := pos h (eq811 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq455 r) rfl
  let h23 := pos h (eq456 r) rfl
  let h24 := pos h (eq1128 r) rfl
  let h25 := pos h (eq1129 r) rfl
  let h26 := pos h (eq1130 r) rfl
  let h27 := pos h (eq1131 r) rfl
  let h28 := pos h (eq1044 r) rfl
  let h29 := pos h (eq1046 r) rfl
  let h30 := pos h (eq1047 r) rfl
  let h31 := pos h (eq477 r) rfl
  let h32 := pos h (eq478 r) rfl
  let h33 := pos h (eq479 r) rfl
  let h34 := pos h (eq1143 r) rfl
  let h35 := pos h (eq1144 r) rfl
  let h36 := pos h (eq855 r) rfl
  let h37 := pos h (eq856 r) rfl
  fourTest r.q 2 8 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_7_up r 2 h4 h5 h6 h7)
    (cut2_5_7_8p r h8 h9 h10)
    (cut2_7_z_5p r 7 h11 h12 h13 h14)
    (cut8_2_z_up r 2 7 h15 h16)
    (cut8_5_z_up r 2 8 h17 h18)
    (cut8_7_z_up r 2 5 h19 h20)
    (cut5_2_8_7p r h21 h22 h23)
    (cut5_8_z_up r 8 2 h24 h25 h26 h27)
    (cut5_7_8_up r 5 h28 h29 h30)
    (cut7_2_z_up r 5 7 h31 h32 h33)
    (cut7_8_z_up r 5 2 h34 h35)
    (cut7_5_z_8p r 5 h36 h37)

theorem seed14843 (r : Model) : Yes (asgn r) (seeds 14843) :=
  moveClause r 14843 (sparseMask 0x9b03860388038e03d003e20615064c064e065406be06c006d00898089a089c08a008ce08d008d208d408f608fd0928092a092c092e095009520956096e0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1103 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq807 r) rfl
  let h9 := pos h (eq808 r) rfl
  let h10 := pos h (eq811 r) rfl
  let h11 := pos h (eq1173 r) rfl
  let h12 := pos h (eq1174 r) rfl
  let h13 := pos h (eq1175 r) rfl
  let h14 := pos h (eq1176 r) rfl
  let h15 := pos h (eq489 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq1208 r) rfl
  let h19 := pos h (eq452 r) rfl
  let h20 := pos h (eq453 r) rfl
  let h21 := pos h (eq456 r) rfl
  let h22 := pos h (eq1128 r) rfl
  let h23 := pos h (eq1129 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1196 r) rfl
  let h29 := pos h (eq498 r) rfl
  let h30 := pos h (eq1148 r) rfl
  let h31 := pos h (eq873 r) rfl
  fourTest r.q 2 8 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_9_up r 2 h4 h5 h6 h7)
    (cut2_5_9_8p r h8 h9 h10)
    (cut2_9_z_5p r 9 h11 h12 h13 h14)
    (cut8_2_z_9p r 2 h15)
    (cut8_5_z_up r 2 8 h16 h17)
    (cut8_9_z_up r 2 5 h18)
    (cut5_2_8_9p r h19 h20 h21)
    (cut5_8_z_up r 8 2 h22 h23 h24 h25)
    (cut5_9_8_up r 5 h26 h27 h28)
    (cut9_2_z_up r 5 9 h29)
    (cut9_8_z_up r 5 2 h30)
    (cut9_5_z_up r 5 8 h31)

theorem seed14844 (r : Model) : Yes (asgn r) (seeds 14844) :=
  moveClause r 14844 (sparseMask 0x9f03860388038c03ce0615064c064e065206be06c00898089a089c089e08ce08d008d208d4097109960998099a099c09b809ba09be09d00aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1103 r) rfl
  let h7 := pos h (eq1104 r) rfl
  let h8 := pos h (eq807 r) rfl
  let h9 := pos h (eq808 r) rfl
  let h10 := pos h (eq810 r) rfl
  let h11 := pos h (eq1228 r) rfl
  let h12 := pos h (eq1229 r) rfl
  let h13 := pos h (eq1230 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq1257 r) rfl
  let h19 := pos h (eq452 r) rfl
  let h20 := pos h (eq453 r) rfl
  let h21 := pos h (eq455 r) rfl
  let h22 := pos h (eq1128 r) rfl
  let h23 := pos h (eq1129 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1248 r) rfl
  fourTest r.q 2 8 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_10_up r 2 h4 h5 h6 h7)
    (cut2_5_10_8p r h8 h9 h10)
    (cut2_10_z_5p r 10 h11 h12 h13 h14)
    (cut8_2_z_10p r 2 h15)
    (cut8_5_z_up r 2 8 h16 h17)
    (cut8_10_z_up r 2 5 h18)
    (cut5_2_8_10p r h19 h20 h21)
    (cut5_8_z_up r 8 2 h22 h23 h24 h25)
    (cut5_10_8_up r 5 h26 h27 h28)
    (cut10_2_z_up r 5 10)
    (cut10_8_z_up r 5 2)
    (cut10_5_z_up r 5 8)

theorem seed14845 (r : Model) : Yes (asgn r) (seeds 14845) :=
  moveClause r 14845 (sparseMask 0x9303a403a603b803ba03bc03ce03d006f30726072c072e077e0780078e079007b507ea07ee07f007f2083a083c0848084a0898089a089e08a008de08e008e208ec08ee0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq916 r) rfl
  let h9 := pos h (eq919 r) rfl
  let h10 := pos h (eq920 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq467 r) rfl
  let h22 := pos h (eq468 r) rfl
  let h23 := pos h (eq1136 r) rfl
  let h24 := pos h (eq1137 r) rfl
  let h25 := pos h (eq1138 r) rfl
  let h26 := pos h (eq1054 r) rfl
  let h27 := pos h (eq1055 r) rfl
  let h28 := pos h (eq477 r) rfl
  let h29 := pos h (eq478 r) rfl
  let h30 := pos h (eq479 r) rfl
  let h31 := pos h (eq1143 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq960 r) rfl
  let h34 := pos h (eq961 r) rfl
  fourTest r.q 2 8 6 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_7_up r 2 h4 h5 h6 h7)
    (cut2_6_7_8p r h8 h9 h10)
    (cut2_7_z_6p r 7 h11 h12 h13 h14)
    (cut8_2_z_up r 2 7 h15 h16)
    (cut8_6_z_up r 2 8 h17 h18)
    (cut8_7_z_up r 2 6 h19 h20)
    (cut6_2_8_7p r h21 h22)
    (cut6_8_z_up r 8 2 h23 h24 h25)
    (cut6_7_8_up r 6 h26 h27)
    (cut7_2_z_up r 6 7 h28 h29 h30)
    (cut7_8_z_up r 6 2 h31 h32)
    (cut7_6_z_8p r 6 h33 h34)

theorem seed14846 (r : Model) : Yes (asgn r) (seeds 14846) :=
  moveClause r 14846 (sparseMask 0x9b03a003a603d003e206f307260728072e078e0790079e0898089a089c08a008de08e008e208f609010926092a092c092e095c0960096e0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1103 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq916 r) rfl
  let h9 := pos h (eq917 r) rfl
  let h10 := pos h (eq920 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1174 r) rfl
  let h13 := pos h (eq1175 r) rfl
  let h14 := pos h (eq1176 r) rfl
  let h15 := pos h (eq489 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq1208 r) rfl
  let h19 := pos h (eq465 r) rfl
  let h20 := pos h (eq468 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1137 r) rfl
  let h23 := pos h (eq1138 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1201 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq1148 r) rfl
  let h28 := pos h (eq976 r) rfl
  fourTest r.q 2 8 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_9_up r 2 h4 h5 h6 h7)
    (cut2_6_9_8p r h8 h9 h10)
    (cut2_9_z_6p r 9 h11 h12 h13 h14)
    (cut8_2_z_9p r 2 h15)
    (cut8_6_z_up r 2 8 h16 h17)
    (cut8_9_z_up r 2 6 h18)
    (cut6_2_8_9p r h19 h20)
    (cut6_8_z_up r 8 2 h21 h22 h23)
    (cut6_9_8_up r 6 h24 h25)
    (cut9_2_z_up r 6 9 h26)
    (cut9_8_z_up r 6 2 h27)
    (cut9_6_z_up r 6 8 h28)

theorem seed14847 (r : Model) : Yes (asgn r) (seeds 14847) :=
  moveClause r 14847 (sparseMask 0x9f03a003a403ce06f307260728072c078e07900898089a089c089e08de08e008e2097509940998099a099c09c209c609d00aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1103 r) rfl
  let h7 := pos h (eq1104 r) rfl
  let h8 := pos h (eq916 r) rfl
  let h9 := pos h (eq917 r) rfl
  let h10 := pos h (eq919 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1229 r) rfl
  let h13 := pos h (eq1230 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq1257 r) rfl
  let h19 := pos h (eq465 r) rfl
  let h20 := pos h (eq467 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1137 r) rfl
  let h23 := pos h (eq1138 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1252 r) rfl
  fourTest r.q 2 8 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_8_10_up r 2 h4 h5 h6 h7)
    (cut2_6_10_8p r h8 h9 h10)
    (cut2_10_z_6p r 10 h11 h12 h13 h14)
    (cut8_2_z_10p r 2 h15)
    (cut8_6_z_up r 2 8 h16 h17)
    (cut8_10_z_up r 2 6 h18)
    (cut6_2_8_10p r h19 h20)
    (cut6_8_z_up r 8 2 h21 h22 h23)
    (cut6_10_8_up r 6 h24 h25)
    (cut10_2_z_up r 6 10)
    (cut10_8_z_up r 6 2)
    (cut10_6_z_up r 6 8)

theorem seed14848 (r : Model) : Yes (asgn r) (seeds 14848) :=
  moveClause r 14848 (sparseMask 0x8f03a203a403a603ba03bc03ce03d006ed0726072a072c072e077e0780078e079007bb07ea07f007f2083a083c0848084a0898089c089e08a008e008e208ec08ee0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1103 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1017 r) rfl
  let h10 := pos h (eq1018 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq918 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq969 r) rfl
  let h21 := pos h (eq478 r) rfl
  let h22 := pos h (eq479 r) rfl
  let h23 := pos h (eq1143 r) rfl
  let h24 := pos h (eq1144 r) rfl
  let h25 := pos h (eq960 r) rfl
  let h26 := pos h (eq961 r) rfl
  let h27 := pos h (eq466 r) rfl
  let h28 := pos h (eq467 r) rfl
  let h29 := pos h (eq468 r) rfl
  let h30 := pos h (eq1137 r) rfl
  let h31 := pos h (eq1138 r) rfl
  let h32 := pos h (eq1054 r) rfl
  let h33 := pos h (eq1055 r) rfl
  fourTest r.q 2 8 7 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_8_6_up r 2 h4 h5 h6 h7)
    (cut2_7_6_8p r h8 h9 h10)
    (cut2_6_z_7p r 6 h11 h12 h13 h14)
    (cut8_2_z_up r 2 6 h15 h16)
    (cut8_7_z_up r 2 8 h17 h18)
    (cut8_6_z_up r 2 7 h19 h20)
    (cut7_2_8_up r 6 h21 h22)
    (cut7_8_z_up r 8 2 h23 h24)
    (cut7_6_8_up r 7 h25 h26)
    (cut6_2_7_up r 6 h27 h28 h29)
    (cut6_8_7_up r 2 h30 h31)
    (cut6_7_z_8p r 7 h32 h33)

theorem seed14849 (r : Model) : Yes (asgn r) (seeds 14849) :=
  moveClause r 14849 (sparseMask 0x8b03860388038a038e03ce03d003e2061b064c064e0650065406c006d0089a089c089e08a008ce08d008d408f609090928092a092e095009520956096e0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq1102 r) rfl
  let h5 := pos h (eq1103 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq1173 r) rfl
  let h9 := pos h (eq1174 r) rfl
  let h10 := pos h (eq1176 r) rfl
  let h11 := pos h (eq807 r) rfl
  let h12 := pos h (eq808 r) rfl
  let h13 := pos h (eq809 r) rfl
  let h14 := pos h (eq811 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq1148 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq452 r) rfl
  let h23 := pos h (eq453 r) rfl
  let h24 := pos h (eq454 r) rfl
  let h25 := pos h (eq456 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1131 r) rfl
  let h29 := pos h (eq1193 r) rfl
  let h30 := pos h (eq1194 r) rfl
  let h31 := pos h (eq1196 r) rfl
  fourTest r.q 2 8 9 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_8_5_up r 2 h4 h5 h6 h7)
    (cut2_9_5_8p r h8 h9 h10)
    (cut2_5_z_9p r 5 h11 h12 h13 h14)
    (cut8_2_z_up r 2 5 h15 h16)
    (cut8_9_z_up r 2 8 h17)
    (cut8_5_z_9p r 2 h18)
    (cut9_2_z_up r 8 5 h19)
    (cut9_8_z_up r 8 2 h20)
    (cut9_5_z_up r 8 9 h21)
    (cut5_2_9_up r 5 h22 h23 h24 h25)
    (cut5_8_9_up r 2 h26 h27 h28)
    (cut5_9_z_8p r 9 h29 h30 h31)

theorem seed14850 (r : Model) : Yes (asgn r) (seeds 14850) :=
  moveClause r 14850 (sparseMask 0x9303b803bc03ce03d003e207c107ea07ec07ee07f2084a08560898089a089e08a008ee08f6090909260928092e0968096e0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq1172 r) rfl
  let h9 := pos h (eq1173 r) rfl
  let h10 := pos h (eq1176 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1015 r) rfl
  let h13 := pos h (eq1016 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq1148 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq477 r) rfl
  let h23 := pos h (eq479 r) rfl
  let h24 := pos h (eq1144 r) rfl
  let h25 := pos h (eq1205 r) rfl
  fourTest r.q 2 8 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_8_7_up r 2 h4 h5 h6 h7)
    (cut2_9_7_8p r h8 h9 h10)
    (cut2_7_z_9p r 7 h11 h12 h13 h14)
    (cut8_2_z_up r 2 7 h15 h16)
    (cut8_9_z_up r 2 8 h17)
    (cut8_7_z_9p r 2 h18)
    (cut9_2_z_up r 8 7 h19)
    (cut9_8_z_up r 8 2 h20)
    (cut9_7_z_up r 8 9 h21)
    (cut7_2_9_up r 7 h22 h23)
    (cut7_8_9_up r 2 h24)
    (cut7_9_z_8p r 9 h25)

theorem seed14851 (r : Model) : Yes (asgn r) (seeds 14851) :=
  moveClause r 14851 (sparseMask 0x8b03860388038a038c03ce03d00621064c064e0650065206be089a089c089e08a008ce08d008d2097d09960998099c09b809ba09be09d00aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq1102 r) rfl
  let h5 := pos h (eq1103 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq1228 r) rfl
  let h9 := pos h (eq1229 r) rfl
  let h10 := pos h (eq1231 r) rfl
  let h11 := pos h (eq807 r) rfl
  let h12 := pos h (eq808 r) rfl
  let h13 := pos h (eq809 r) rfl
  let h14 := pos h (eq810 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq1257 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq452 r) rfl
  let h20 := pos h (eq453 r) rfl
  let h21 := pos h (eq454 r) rfl
  let h22 := pos h (eq455 r) rfl
  let h23 := pos h (eq1128 r) rfl
  let h24 := pos h (eq1129 r) rfl
  let h25 := pos h (eq1130 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1248 r) rfl
  fourTest r.q 2 8 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_8_5_up r 2 h4 h5 h6 h7)
    (cut2_10_5_8p r h8 h9 h10)
    (cut2_5_z_10p r 5 h11 h12 h13 h14)
    (cut8_2_z_up r 2 5 h15 h16)
    (cut8_10_z_up r 2 8 h17)
    (cut8_5_z_10p r 2 h18)
    (cut10_2_z_up r 8 5)
    (cut10_8_z_up r 8 2)
    (cut10_5_z_up r 8 10)
    (cut5_2_10_up r 5 h19 h20 h21 h22)
    (cut5_8_10_up r 2 h23 h24 h25)
    (cut5_10_z_8p r 10 h26 h27 h28)

theorem seed14852 (r : Model) : Yes (asgn r) (seeds 14852) :=
  moveClause r 14852 (sparseMask 0x8f03a003a203a403ce03d006ff07260728072a072c078e0898089c089e08a008de08e0097d09940998099c09c209c609d00aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1103 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq1227 r) rfl
  let h9 := pos h (eq1229 r) rfl
  let h10 := pos h (eq1231 r) rfl
  let h11 := pos h (eq916 r) rfl
  let h12 := pos h (eq917 r) rfl
  let h13 := pos h (eq918 r) rfl
  let h14 := pos h (eq919 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq1257 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq465 r) rfl
  let h20 := pos h (eq466 r) rfl
  let h21 := pos h (eq467 r) rfl
  let h22 := pos h (eq1136 r) rfl
  let h23 := pos h (eq1137 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1252 r) rfl
  fourTest r.q 2 8 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_8_6_up r 2 h4 h5 h6 h7)
    (cut2_10_6_8p r h8 h9 h10)
    (cut2_6_z_10p r 6 h11 h12 h13 h14)
    (cut8_2_z_up r 2 6 h15 h16)
    (cut8_10_z_up r 2 8 h17)
    (cut8_6_z_10p r 2 h18)
    (cut10_2_z_up r 8 6)
    (cut10_8_z_up r 8 2)
    (cut10_6_z_up r 8 10)
    (cut6_2_10_up r 6 h19 h20 h21)
    (cut6_8_10_up r 2 h22 h23)
    (cut6_10_z_8p r 10 h24 h25)

theorem seed14853 (r : Model) : Yes (asgn r) (seeds 14853) :=
  moveClause r 14853 (sparseMask 0x9303b803ba03ce03d007c707ea07ec07ee07f008480898089a089e08a008ec097d09940996099c09cc09d00aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1104 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq1227 r) rfl
  let h9 := pos h (eq1228 r) rfl
  let h10 := pos h (eq1231 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1015 r) rfl
  let h13 := pos h (eq1016 r) rfl
  let h14 := pos h (eq1017 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq1257 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq477 r) rfl
  let h20 := pos h (eq478 r) rfl
  let h21 := pos h (eq1143 r) rfl
  let h22 := pos h (eq1255 r) rfl
  fourTest r.q 2 8 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_8_7_up r 2 h4 h5 h6 h7)
    (cut2_10_7_8p r h8 h9 h10)
    (cut2_7_z_10p r 7 h11 h12 h13 h14)
    (cut8_2_z_up r 2 7 h15 h16)
    (cut8_10_z_up r 2 8 h17)
    (cut8_7_z_10p r 2 h18)
    (cut10_2_z_up r 8 7)
    (cut10_8_z_up r 8 2)
    (cut10_7_z_up r 8 10)
    (cut7_2_10_up r 7 h19 h20)
    (cut7_8_10_up r 2 h21)
    (cut7_10_z_8p r 10 h22)

theorem seed14854 (r : Model) : Yes (asgn r) (seeds 14854) :=
  moveClause r 14854 (sparseMask 0x9b03d00898089a089c08a0090f09260928092a092c097d09940996099809d00aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1366 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq1101 r) rfl
  let h5 := pos h (eq1102 r) rfl
  let h6 := pos h (eq1103 r) rfl
  let h7 := pos h (eq1105 r) rfl
  let h8 := pos h (eq1227 r) rfl
  let h9 := pos h (eq1228 r) rfl
  let h10 := pos h (eq1229 r) rfl
  let h11 := pos h (eq1172 r) rfl
  let h12 := pos h (eq1173 r) rfl
  let h13 := pos h (eq1174 r) rfl
  let h14 := pos h (eq1175 r) rfl
  let h15 := pos h (eq489 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fourTest r.q 2 8 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut2_8_9_up r 2 h4 h5 h6 h7)
    (cut2_10_9_8p r h8 h9 h10)
    (cut2_9_z_10p r 9 h11 h12 h13 h14)
    (cut8_2_z_9p r 2 h15)
    (cut8_10_z_up r 2 8 h16)
    (cut8_9_z_10p r 2)
    (cut10_2_z_up r 8 9)
    (cut10_8_z_up r 8 2)
    (cut10_9_z_up r 8 10)
    (cut9_2_10_up r 9)
    (cut9_8_10_up r 2)
    (cut9_10_z_up r 10 8)

theorem seed14855 (r : Model) : Yes (asgn r) (seeds 14855) :=
  moveClause r 14855 (sparseMask 0x5b008b00920096009a00a201340138013c014401c002fc03020308031403860388038a038c038e03e2060c061206180624064c064e06500652065406d0090009040908090c09120928092a092c092e09500952095409560aaf0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq1173 r) rfl
  let h5 := pos h (eq1174 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq74 r) rfl
  let h9 := pos h (eq76 r) rfl
  let h10 := pos h (eq78 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq389 r) rfl
  let h23 := pos h (eq395 r) rfl
  let h24 := pos h (eq1153 r) rfl
  let h25 := pos h (eq1155 r) rfl
  let h26 := pos h (eq1157 r) rfl
  let h27 := pos h (eq1159 r) rfl
  let h28 := pos h (eq1162 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq778 r) rfl
  let h31 := pos h (eq781 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq452 r) rfl
  let h34 := pos h (eq453 r) rfl
  let h35 := pos h (eq454 r) rfl
  let h36 := pos h (eq455 r) rfl
  let h37 := pos h (eq456 r) rfl
  let h38 := pos h (eq1193 r) rfl
  let h39 := pos h (eq1194 r) rfl
  let h40 := pos h (eq1195 r) rfl
  let h41 := pos h (eq1196 r) rfl
  let h42 := pos h (eq155 r) rfl
  let h43 := pos h (eq157 r) rfl
  let h44 := pos h (eq159 r) rfl
  let h45 := pos h (eq163 r) rfl
  fourTest r.q 2 9 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_5_up r 2 h4 h5 h6 h7)
    (cut2_0_5_9p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 0 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 5 h17)
    (cut9_0_z_up r 2 9 h18)
    (cut9_5_z_up r 2 0 h19)
    (cut0_2_9_5p r h20 h21 h22 h23)
    (cut0_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut0_5_9_up r 0 h29 h30 h31 h32)
    (cut5_2_z_up r 0 5 h33 h34 h35 h36 h37)
    (cut5_9_z_up r 0 2 h38 h39 h40 h41)
    (cut5_0_z_9p r 0 h42 h43 h44 h45)

theorem seed14856 (r : Model) : Yes (asgn r) (seeds 14856) :=
  moveClause r 14856 (sparseMask 0x5b008e008f0096009a00a201600164016c01c002f603020308031403a003a203a403a603e206ea06f006f6070207260728072a072c072e079e090009040908090c09120926092a092c092e095c095e09600aaf0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1174 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq76 r) rfl
  let h10 := pos h (eq78 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq380 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq389 r) rfl
  let h23 := pos h (eq395 r) rfl
  let h24 := pos h (eq1153 r) rfl
  let h25 := pos h (eq1155 r) rfl
  let h26 := pos h (eq1157 r) rfl
  let h27 := pos h (eq1159 r) rfl
  let h28 := pos h (eq1162 r) rfl
  let h29 := pos h (eq886 r) rfl
  let h30 := pos h (eq889 r) rfl
  let h31 := pos h (eq892 r) rfl
  let h32 := pos h (eq898 r) rfl
  let h33 := pos h (eq465 r) rfl
  let h34 := pos h (eq466 r) rfl
  let h35 := pos h (eq467 r) rfl
  let h36 := pos h (eq468 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq177 r) rfl
  let h41 := pos h (eq179 r) rfl
  let h42 := pos h (eq183 r) rfl
  fourTest r.q 2 9 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_6_up r 2 h4 h5 h6 h7)
    (cut2_0_6_9p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 6 h17)
    (cut9_0_z_up r 2 9 h18)
    (cut9_6_z_up r 2 0 h19)
    (cut0_2_9_6p r h20 h21 h22 h23)
    (cut0_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut0_6_9_up r 0 h29 h30 h31 h32)
    (cut6_2_z_up r 0 6 h33 h34 h35 h36)
    (cut6_9_z_up r 0 2 h37 h38 h39)
    (cut6_0_z_9p r 0 h40 h41 h42)

theorem seed14857 (r : Model) : Yes (asgn r) (seeds 14857) :=
  moveClause r 14857 (sparseMask 0x5b008e00920093009a00a20186018e01c002f602fc0308031403b803ba03bc03e207b407b807be07ca07ea07ec07ee07f007f20856090009040908090c091209260928092c092e096609680aaf0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq78 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq380 r) rfl
  let h21 := pos h (eq383 r) rfl
  let h22 := pos h (eq389 r) rfl
  let h23 := pos h (eq395 r) rfl
  let h24 := pos h (eq1153 r) rfl
  let h25 := pos h (eq1155 r) rfl
  let h26 := pos h (eq1157 r) rfl
  let h27 := pos h (eq1159 r) rfl
  let h28 := pos h (eq1162 r) rfl
  let h29 := pos h (eq987 r) rfl
  let h30 := pos h (eq989 r) rfl
  let h31 := pos h (eq992 r) rfl
  let h32 := pos h (eq998 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq196 r) rfl
  let h39 := pos h (eq200 r) rfl
  fourTest r.q 2 9 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_7_up r 2 h4 h5 h6 h7)
    (cut2_0_7_9p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 7 h17)
    (cut9_0_z_up r 2 9 h18)
    (cut9_7_z_up r 2 0 h19)
    (cut0_2_9_7p r h20 h21 h22 h23)
    (cut0_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut0_7_9_up r 0 h29 h30 h31 h32)
    (cut7_2_z_up r 0 7 h33 h34 h35)
    (cut7_9_z_up r 0 2 h36 h37)
    (cut7_0_z_9p r 0 h38 h39)

theorem seed14858 (r : Model) : Yes (asgn r) (seeds 14858) :=
  moveClause r 14858 (sparseMask 0x5b008e00920096009700a201aa01c002f602fc0302031403ce03d003e20868086c0870087c0898089a089c089e08a008f6090009040908090c091209260928092a092e096e0aaf0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq76 r) rfl
  let h11 := pos h (eq82 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq1148 r) rfl
  let h20 := pos h (eq380 r) rfl
  let h21 := pos h (eq383 r) rfl
  let h22 := pos h (eq386 r) rfl
  let h23 := pos h (eq395 r) rfl
  let h24 := pos h (eq1153 r) rfl
  let h25 := pos h (eq1155 r) rfl
  let h26 := pos h (eq1157 r) rfl
  let h27 := pos h (eq1159 r) rfl
  let h28 := pos h (eq1162 r) rfl
  let h29 := pos h (eq1077 r) rfl
  let h30 := pos h (eq1079 r) rfl
  let h31 := pos h (eq1081 r) rfl
  let h32 := pos h (eq1087 r) rfl
  let h33 := pos h (eq488 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq1208 r) rfl
  let h36 := pos h (eq214 r) rfl
  fourTest r.q 2 9 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_8_up r 2 h4 h5 h6 h7)
    (cut2_0_8_9p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 0 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 8 h17)
    (cut9_0_z_up r 2 9 h18)
    (cut9_8_z_up r 2 0 h19)
    (cut0_2_9_8p r h20 h21 h22 h23)
    (cut0_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut0_8_9_up r 0 h29 h30 h31 h32)
    (cut8_2_z_up r 0 8 h33 h34)
    (cut8_9_z_up r 0 2 h35)
    (cut8_0_z_9p r 0 h36)

theorem seed14859 (r : Model) : Yes (asgn r) (seeds 14859) :=
  moveClause r 14859 (sparseMask 0x5b008e00920096009a009f01c002f602fc03020308090009040908090c091209260928092a092c09740978097c0980099409960998099a099c0aaf0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq72 r) rfl
  let h9 := pos h (eq74 r) rfl
  let h10 := pos h (eq76 r) rfl
  let h11 := pos h (eq78 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq380 r) rfl
  let h19 := pos h (eq383 r) rfl
  let h20 := pos h (eq386 r) rfl
  let h21 := pos h (eq389 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1155 r) rfl
  let h24 := pos h (eq1157 r) rfl
  let h25 := pos h (eq1159 r) rfl
  let h26 := pos h (eq1162 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1213 r) rfl
  let h29 := pos h (eq1215 r) rfl
  let h30 := pos h (eq1217 r) rfl
  fourTest r.q 2 9 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_10_up r 2 h4 h5 h6 h7)
    (cut2_0_10_9p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 0 h12 h13 h14 h15 h16)
    (cut9_2_z_10p r 2)
    (cut9_0_z_up r 2 9 h17)
    (cut9_10_z_up r 2 0)
    (cut0_2_9_10p r h18 h19 h20 h21)
    (cut0_9_z_up r 9 2 h22 h23 h24 h25 h26)
    (cut0_10_9_up r 0 h27 h28 h29 h30)
    (cut10_2_z_up r 0 10)
    (cut10_9_z_up r 0 2)
    (cut10_0_z_up r 0 9)

theorem seed14860 (r : Model) : Yes (asgn r) (seeds 14860) :=
  moveClause r 14860 (sparseMask 0x8f01f70218021c021e022202920294029802d40326032a032c033003a003a203a403a603e2071007120714071807260728072a072c072e079e0918091a091c091e09200926092a092c092e095c095e09600a2b0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1174 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq271 r) rfl
  let h10 := pos h (eq272 r) rfl
  let h11 := pos h (eq274 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq404 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq407 r) rfl
  let h23 := pos h (eq409 r) rfl
  let h24 := pos h (eq1165 r) rfl
  let h25 := pos h (eq1166 r) rfl
  let h26 := pos h (eq1167 r) rfl
  let h27 := pos h (eq1168 r) rfl
  let h28 := pos h (eq1169 r) rfl
  let h29 := pos h (eq905 r) rfl
  let h30 := pos h (eq906 r) rfl
  let h31 := pos h (eq907 r) rfl
  let h32 := pos h (eq909 r) rfl
  let h33 := pos h (eq465 r) rfl
  let h34 := pos h (eq466 r) rfl
  let h35 := pos h (eq467 r) rfl
  let h36 := pos h (eq468 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq330 r) rfl
  let h41 := pos h (eq331 r) rfl
  let h42 := pos h (eq333 r) rfl
  fourTest r.q 2 9 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_6_up r 2 h4 h5 h6 h7)
    (cut2_1_6_9p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 1 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 6 h17)
    (cut9_1_z_up r 2 9 h18)
    (cut9_6_z_up r 2 1 h19)
    (cut1_2_9_6p r h20 h21 h22 h23)
    (cut1_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut1_6_9_up r 1 h29 h30 h31 h32)
    (cut6_2_z_up r 1 6 h33 h34 h35 h36)
    (cut6_9_z_up r 1 2 h37 h38 h39)
    (cut6_1_z_9p r 1 h40 h41 h42)

theorem seed14861 (r : Model) : Yes (asgn r) (seeds 14861) :=
  moveClause r 14861 (sparseMask 0x9301f70218021a021e022202aa02ae02d403260328032c033003b803ba03bc03e207d607d807da07de07ea07ec07ee07f007f208560918091a091c091e092009260928092c092e096609680a370aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq270 r) rfl
  let h10 := pos h (eq272 r) rfl
  let h11 := pos h (eq274 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq404 r) rfl
  let h21 := pos h (eq405 r) rfl
  let h22 := pos h (eq407 r) rfl
  let h23 := pos h (eq409 r) rfl
  let h24 := pos h (eq1165 r) rfl
  let h25 := pos h (eq1166 r) rfl
  let h26 := pos h (eq1167 r) rfl
  let h27 := pos h (eq1168 r) rfl
  let h28 := pos h (eq1169 r) rfl
  let h29 := pos h (eq1004 r) rfl
  let h30 := pos h (eq1005 r) rfl
  let h31 := pos h (eq1006 r) rfl
  let h32 := pos h (eq1008 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq342 r) rfl
  let h39 := pos h (eq344 r) rfl
  fourTest r.q 2 9 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_7_up r 2 h4 h5 h6 h7)
    (cut2_1_7_9p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 1 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 7 h17)
    (cut9_1_z_up r 2 9 h18)
    (cut9_7_z_up r 2 1 h19)
    (cut1_2_9_7p r h20 h21 h22 h23)
    (cut1_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut1_7_9_up r 1 h29 h30 h31 h32)
    (cut7_2_z_up r 1 7 h33 h34 h35)
    (cut7_9_z_up r 1 2 h36 h37)
    (cut7_1_z_9p r 1 h38 h39)

theorem seed14862 (r : Model) : Yes (asgn r) (seeds 14862) :=
  moveClause r 14862 (sparseMask 0x9701f70218021a021c022202c202d403260328032a033003ce03d003e208860888088a088e0898089a089c089e08a008f60918091a091c091e092009260928092a092e096e0a410aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq270 r) rfl
  let h10 := pos h (eq271 r) rfl
  let h11 := pos h (eq274 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq1148 r) rfl
  let h20 := pos h (eq404 r) rfl
  let h21 := pos h (eq405 r) rfl
  let h22 := pos h (eq406 r) rfl
  let h23 := pos h (eq409 r) rfl
  let h24 := pos h (eq1165 r) rfl
  let h25 := pos h (eq1166 r) rfl
  let h26 := pos h (eq1167 r) rfl
  let h27 := pos h (eq1168 r) rfl
  let h28 := pos h (eq1169 r) rfl
  let h29 := pos h (eq1092 r) rfl
  let h30 := pos h (eq1093 r) rfl
  let h31 := pos h (eq1094 r) rfl
  let h32 := pos h (eq1096 r) rfl
  let h33 := pos h (eq488 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq1208 r) rfl
  let h36 := pos h (eq354 r) rfl
  fourTest r.q 2 9 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_8_up r 2 h4 h5 h6 h7)
    (cut2_1_8_9p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 1 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 8 h17)
    (cut9_1_z_up r 2 9 h18)
    (cut9_8_z_up r 2 1 h19)
    (cut1_2_9_8p r h20 h21 h22 h23)
    (cut1_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut1_8_9_up r 1 h29 h30 h31 h32)
    (cut8_2_z_up r 1 8 h33 h34)
    (cut8_9_z_up r 1 2 h35)
    (cut8_1_z_9p r 1 h36)

theorem seed14863 (r : Model) : Yes (asgn r) (seeds 14863) :=
  moveClause r 14863 (sparseMask 0x9f01f70218021a021c021e02d403260328032a032c0918091a091c091e092009260928092a092c0988098a098c098e099409960998099a099c0a4d0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq269 r) rfl
  let h9 := pos h (eq270 r) rfl
  let h10 := pos h (eq271 r) rfl
  let h11 := pos h (eq272 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq404 r) rfl
  let h19 := pos h (eq405 r) rfl
  let h20 := pos h (eq406 r) rfl
  let h21 := pos h (eq407 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1222 r) rfl
  let h29 := pos h (eq1223 r) rfl
  let h30 := pos h (eq1224 r) rfl
  fourTest r.q 2 9 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_10_up r 2 h4 h5 h6 h7)
    (cut2_1_10_9p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 1 h12 h13 h14 h15 h16)
    (cut9_2_z_10p r 2)
    (cut9_1_z_up r 2 9 h17)
    (cut9_10_z_up r 2 1)
    (cut1_2_9_10p r h18 h19 h20 h21)
    (cut1_9_z_up r 9 2 h22 h23 h24 h25 h26)
    (cut1_10_9_up r 1 h27 h28 h29 h30)
    (cut10_2_z_up r 1 10)
    (cut10_9_z_up r 1 2)
    (cut10_1_z_up r 1 9)

theorem seed14864 (r : Model) : Yes (asgn r) (seeds 14864) :=
  moveClause r 14864 (sparseMask 0x8b034a034c034e035203860388038a038c038e03e20419045204540456045a048e04900492049604ea064c064e065006520654066406660668066c06d00928092a092c092e093409360938093a093c09500952095409560aaf0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq1173 r) rfl
  let h5 := pos h (eq1174 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq554 r) rfl
  let h9 := pos h (eq555 r) rfl
  let h10 := pos h (eq556 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq424 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq1179 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq819 r) rfl
  let h30 := pos h (eq820 r) rfl
  let h31 := pos h (eq821 r) rfl
  let h32 := pos h (eq823 r) rfl
  let h33 := pos h (eq452 r) rfl
  let h34 := pos h (eq453 r) rfl
  let h35 := pos h (eq454 r) rfl
  let h36 := pos h (eq455 r) rfl
  let h37 := pos h (eq456 r) rfl
  let h38 := pos h (eq1193 r) rfl
  let h39 := pos h (eq1194 r) rfl
  let h40 := pos h (eq1195 r) rfl
  let h41 := pos h (eq1196 r) rfl
  let h42 := pos h (eq584 r) rfl
  let h43 := pos h (eq585 r) rfl
  let h44 := pos h (eq586 r) rfl
  let h45 := pos h (eq588 r) rfl
  fourTest r.q 2 9 3 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_5_up r 2 h4 h5 h6 h7)
    (cut2_3_5_9p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 3 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 5 h17)
    (cut9_3_z_up r 2 9 h18)
    (cut9_5_z_up r 2 3 h19)
    (cut3_2_9_5p r h20 h21 h22 h23)
    (cut3_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut3_5_9_up r 3 h29 h30 h31 h32)
    (cut5_2_z_up r 3 5 h33 h34 h35 h36 h37)
    (cut5_9_z_up r 3 2 h38 h39 h40 h41)
    (cut5_3_z_9p r 3 h42 h43 h44 h45)

theorem seed14865 (r : Model) : Yes (asgn r) (seeds 14865) :=
  moveClause r 14865 (sparseMask 0x8f0348034c034e035203a003a203a403a603e20419045004540456045a04a804aa04ae04ea07260728072a072c072e073c073e07400744079e0926092a092c092e093409360938093a093c095c095e09600aaf0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1174 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq555 r) rfl
  let h10 := pos h (eq556 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq421 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq424 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq1179 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq927 r) rfl
  let h30 := pos h (eq928 r) rfl
  let h31 := pos h (eq929 r) rfl
  let h32 := pos h (eq931 r) rfl
  let h33 := pos h (eq465 r) rfl
  let h34 := pos h (eq466 r) rfl
  let h35 := pos h (eq467 r) rfl
  let h36 := pos h (eq468 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq597 r) rfl
  let h41 := pos h (eq598 r) rfl
  let h42 := pos h (eq600 r) rfl
  fourTest r.q 2 9 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_6_up r 2 h4 h5 h6 h7)
    (cut2_3_6_9p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 3 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 6 h17)
    (cut9_3_z_up r 2 9 h18)
    (cut9_6_z_up r 2 3 h19)
    (cut3_2_9_6p r h20 h21 h22 h23)
    (cut3_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut3_6_9_up r 3 h29 h30 h31 h32)
    (cut6_2_z_up r 3 6 h33 h34 h35 h36)
    (cut6_9_z_up r 3 2 h37 h38 h39)
    (cut6_3_z_9p r 3 h40 h41 h42)

theorem seed14866 (r : Model) : Yes (asgn r) (seeds 14866) :=
  moveClause r 14866 (sparseMask 0x930348034a034e035203b803ba03bc03e20419045004520456045a04c004c404ea07ea07ec07ee07f007f207fe080008020806085609260928092c092e093409360938093a093c096609680aaf0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq554 r) rfl
  let h10 := pos h (eq556 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq421 r) rfl
  let h21 := pos h (eq422 r) rfl
  let h22 := pos h (eq424 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq1179 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq1024 r) rfl
  let h30 := pos h (eq1025 r) rfl
  let h31 := pos h (eq1026 r) rfl
  let h32 := pos h (eq1028 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq609 r) rfl
  let h39 := pos h (eq611 r) rfl
  fourTest r.q 2 9 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_7_up r 2 h4 h5 h6 h7)
    (cut2_3_7_9p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 3 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 7 h17)
    (cut9_3_z_up r 2 9 h18)
    (cut9_7_z_up r 2 3 h19)
    (cut3_2_9_7p r h20 h21 h22 h23)
    (cut3_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut3_7_9_up r 3 h29 h30 h31 h32)
    (cut7_2_z_up r 3 7 h33 h34 h35)
    (cut7_9_z_up r 3 2 h36 h37)
    (cut7_3_z_9p r 3 h38 h39)

theorem seed14867 (r : Model) : Yes (asgn r) (seeds 14867) :=
  moveClause r 14867 (sparseMask 0x970348034a034c035203ce03d003e20419045004520454045a04d804ea0898089a089c089e08a008aa08ac08ae08b208f609260928092a092e093409360938093a093c096e0aaf0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq554 r) rfl
  let h10 := pos h (eq555 r) rfl
  let h11 := pos h (eq558 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq1148 r) rfl
  let h20 := pos h (eq421 r) rfl
  let h21 := pos h (eq422 r) rfl
  let h22 := pos h (eq423 r) rfl
  let h23 := pos h (eq426 r) rfl
  let h24 := pos h (eq1179 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq1110 r) rfl
  let h30 := pos h (eq1111 r) rfl
  let h31 := pos h (eq1112 r) rfl
  let h32 := pos h (eq1114 r) rfl
  let h33 := pos h (eq488 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq1208 r) rfl
  let h36 := pos h (eq621 r) rfl
  fourTest r.q 2 9 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_8_up r 2 h4 h5 h6 h7)
    (cut2_3_8_9p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 8 h17)
    (cut9_3_z_up r 2 9 h18)
    (cut9_8_z_up r 2 3 h19)
    (cut3_2_9_8p r h20 h21 h22 h23)
    (cut3_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut3_8_9_up r 3 h29 h30 h31 h32)
    (cut8_2_z_up r 3 8 h33 h34)
    (cut8_9_z_up r 3 2 h35)
    (cut8_3_z_9p r 3 h36)

theorem seed14868 (r : Model) : Yes (asgn r) (seeds 14868) :=
  moveClause r 14868 (sparseMask 0x9f0348034a034c034e0419045004520454045604ea09260928092a092c093409360938093a093c099409960998099a099c09a009a209a409a60aaf0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq553 r) rfl
  let h9 := pos h (eq554 r) rfl
  let h10 := pos h (eq555 r) rfl
  let h11 := pos h (eq556 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq421 r) rfl
  let h19 := pos h (eq422 r) rfl
  let h20 := pos h (eq423 r) rfl
  let h21 := pos h (eq424 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1234 r) rfl
  let h29 := pos h (eq1235 r) rfl
  let h30 := pos h (eq1236 r) rfl
  fourTest r.q 2 9 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_10_up r 2 h4 h5 h6 h7)
    (cut2_3_10_9p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 3 h12 h13 h14 h15 h16)
    (cut9_2_z_10p r 2)
    (cut9_3_z_up r 2 9 h17)
    (cut9_10_z_up r 2 3)
    (cut3_2_9_10p r h18 h19 h20 h21)
    (cut3_9_z_up r 9 2 h22 h23 h24 h25 h26)
    (cut3_10_9_up r 3 h27 h28 h29 h30)
    (cut10_2_z_up r 3 10)
    (cut10_9_z_up r 3 2)
    (cut10_3_z_up r 3 9)

theorem seed14869 (r : Model) : Yes (asgn r) (seeds 14869) :=
  moveClause r 14869 (sparseMask 0x8b036c036e0370037403860388038a038c038e03e20521055a055c055e0562059005920594059805ec064c064e065006520654067c067e0680068406d00928092a092c092e0942094409460948094a09500952095409560aaf0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq1173 r) rfl
  let h5 := pos h (eq1174 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq686 r) rfl
  let h9 := pos h (eq687 r) rfl
  let h10 := pos h (eq688 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq807 r) rfl
  let h13 := pos h (eq808 r) rfl
  let h14 := pos h (eq809 r) rfl
  let h15 := pos h (eq810 r) rfl
  let h16 := pos h (eq811 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq439 r) rfl
  let h21 := pos h (eq440 r) rfl
  let h22 := pos h (eq441 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq1186 r) rfl
  let h25 := pos h (eq1187 r) rfl
  let h26 := pos h (eq1188 r) rfl
  let h27 := pos h (eq1189 r) rfl
  let h28 := pos h (eq1190 r) rfl
  let h29 := pos h (eq831 r) rfl
  let h30 := pos h (eq832 r) rfl
  let h31 := pos h (eq833 r) rfl
  let h32 := pos h (eq835 r) rfl
  let h33 := pos h (eq452 r) rfl
  let h34 := pos h (eq453 r) rfl
  let h35 := pos h (eq454 r) rfl
  let h36 := pos h (eq455 r) rfl
  let h37 := pos h (eq456 r) rfl
  let h38 := pos h (eq1193 r) rfl
  let h39 := pos h (eq1194 r) rfl
  let h40 := pos h (eq1195 r) rfl
  let h41 := pos h (eq1196 r) rfl
  let h42 := pos h (eq713 r) rfl
  let h43 := pos h (eq714 r) rfl
  let h44 := pos h (eq715 r) rfl
  let h45 := pos h (eq717 r) rfl
  fourTest r.q 2 9 4 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_5_up r 2 h4 h5 h6 h7)
    (cut2_4_5_9p r h8 h9 h10 h11)
    (cut2_5_z_up r 5 4 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 5 h17)
    (cut9_4_z_up r 2 9 h18)
    (cut9_5_z_up r 2 4 h19)
    (cut4_2_9_5p r h20 h21 h22 h23)
    (cut4_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut4_5_9_up r 4 h29 h30 h31 h32)
    (cut5_2_z_up r 4 5 h33 h34 h35 h36 h37)
    (cut5_9_z_up r 4 2 h38 h39 h40 h41)
    (cut5_4_z_9p r 4 h42 h43 h44 h45)

theorem seed14870 (r : Model) : Yes (asgn r) (seeds 14870) :=
  moveClause r 14870 (sparseMask 0x8f036a036e0370037403a003a203a403a603e205210558055c055e056205aa05ac05b005ec07260728072a072c072e075207540756075a079e0926092a092c092e0942094409460948094a095c095e09600aaf0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1174 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq687 r) rfl
  let h10 := pos h (eq688 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq916 r) rfl
  let h13 := pos h (eq917 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq438 r) rfl
  let h21 := pos h (eq440 r) rfl
  let h22 := pos h (eq441 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq1186 r) rfl
  let h25 := pos h (eq1187 r) rfl
  let h26 := pos h (eq1188 r) rfl
  let h27 := pos h (eq1189 r) rfl
  let h28 := pos h (eq1190 r) rfl
  let h29 := pos h (eq938 r) rfl
  let h30 := pos h (eq939 r) rfl
  let h31 := pos h (eq940 r) rfl
  let h32 := pos h (eq942 r) rfl
  let h33 := pos h (eq465 r) rfl
  let h34 := pos h (eq466 r) rfl
  let h35 := pos h (eq467 r) rfl
  let h36 := pos h (eq468 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq726 r) rfl
  let h41 := pos h (eq727 r) rfl
  let h42 := pos h (eq729 r) rfl
  fourTest r.q 2 9 4 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_6_up r 2 h4 h5 h6 h7)
    (cut2_4_6_9p r h8 h9 h10 h11)
    (cut2_6_z_up r 6 4 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 6 h17)
    (cut9_4_z_up r 2 9 h18)
    (cut9_6_z_up r 2 4 h19)
    (cut4_2_9_6p r h20 h21 h22 h23)
    (cut4_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut4_6_9_up r 4 h29 h30 h31 h32)
    (cut6_2_z_up r 4 6 h33 h34 h35 h36)
    (cut6_9_z_up r 4 2 h37 h38 h39)
    (cut6_4_z_9p r 4 h40 h41 h42)

theorem seed14871 (r : Model) : Yes (asgn r) (seeds 14871) :=
  moveClause r 14871 (sparseMask 0x93036a036c0370037403b803ba03bc03e205210558055a055e056205c205c605ec07ea07ec07ee07f007f2081208140816081a085609260928092c092e0942094409460948094a096609680aaf0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq688 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1016 r) rfl
  let h15 := pos h (eq1017 r) rfl
  let h16 := pos h (eq1018 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq438 r) rfl
  let h21 := pos h (eq439 r) rfl
  let h22 := pos h (eq441 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq1186 r) rfl
  let h25 := pos h (eq1187 r) rfl
  let h26 := pos h (eq1188 r) rfl
  let h27 := pos h (eq1189 r) rfl
  let h28 := pos h (eq1190 r) rfl
  let h29 := pos h (eq1034 r) rfl
  let h30 := pos h (eq1035 r) rfl
  let h31 := pos h (eq1036 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq738 r) rfl
  let h39 := pos h (eq740 r) rfl
  fourTest r.q 2 9 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_7_up r 2 h4 h5 h6 h7)
    (cut2_4_7_9p r h8 h9 h10 h11)
    (cut2_7_z_up r 7 4 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 7 h17)
    (cut9_4_z_up r 2 9 h18)
    (cut9_7_z_up r 2 4 h19)
    (cut4_2_9_7p r h20 h21 h22 h23)
    (cut4_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut4_7_9_up r 4 h29 h30 h31 h32)
    (cut7_2_z_up r 4 7 h33 h34 h35)
    (cut7_9_z_up r 4 2 h36 h37)
    (cut7_4_z_9p r 4 h38 h39)

theorem seed14872 (r : Model) : Yes (asgn r) (seeds 14872) :=
  moveClause r 14872 (sparseMask 0x97036a036c036e037403ce03d003e205210558055a055c056205da05ec0898089a089c089e08a008bc08be08c008c408f609260928092a092e0942094409460948094a096e0aaf0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq687 r) rfl
  let h11 := pos h (eq690 r) rfl
  let h12 := pos h (eq1101 r) rfl
  let h13 := pos h (eq1102 r) rfl
  let h14 := pos h (eq1103 r) rfl
  let h15 := pos h (eq1104 r) rfl
  let h16 := pos h (eq1105 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1148 r) rfl
  let h20 := pos h (eq438 r) rfl
  let h21 := pos h (eq439 r) rfl
  let h22 := pos h (eq440 r) rfl
  let h23 := pos h (eq443 r) rfl
  let h24 := pos h (eq1186 r) rfl
  let h25 := pos h (eq1187 r) rfl
  let h26 := pos h (eq1188 r) rfl
  let h27 := pos h (eq1189 r) rfl
  let h28 := pos h (eq1190 r) rfl
  let h29 := pos h (eq1119 r) rfl
  let h30 := pos h (eq1120 r) rfl
  let h31 := pos h (eq1121 r) rfl
  let h32 := pos h (eq1123 r) rfl
  let h33 := pos h (eq488 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq1208 r) rfl
  let h36 := pos h (eq750 r) rfl
  fourTest r.q 2 9 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_8_up r 2 h4 h5 h6 h7)
    (cut2_4_8_9p r h8 h9 h10 h11)
    (cut2_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut9_2_z_up r 2 8 h17)
    (cut9_4_z_up r 2 9 h18)
    (cut9_8_z_up r 2 4 h19)
    (cut4_2_9_8p r h20 h21 h22 h23)
    (cut4_9_z_up r 9 2 h24 h25 h26 h27 h28)
    (cut4_8_9_up r 4 h29 h30 h31 h32)
    (cut8_2_z_up r 4 8 h33 h34)
    (cut8_9_z_up r 4 2 h35)
    (cut8_4_z_9p r 4 h36)

theorem seed14873 (r : Model) : Yes (asgn r) (seeds 14873) :=
  moveClause r 14873 (sparseMask 0x9f036a036c036e037005210558055a055c055e05ec09260928092a092c0942094409460948094a099409960998099a099c09ac09ae09b009b20aaf0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq685 r) rfl
  let h9 := pos h (eq686 r) rfl
  let h10 := pos h (eq687 r) rfl
  let h11 := pos h (eq688 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1229 r) rfl
  let h15 := pos h (eq1230 r) rfl
  let h16 := pos h (eq1231 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq438 r) rfl
  let h19 := pos h (eq439 r) rfl
  let h20 := pos h (eq440 r) rfl
  let h21 := pos h (eq441 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1240 r) rfl
  let h29 := pos h (eq1241 r) rfl
  let h30 := pos h (eq1242 r) rfl
  fourTest r.q 2 9 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_10_up r 2 h4 h5 h6 h7)
    (cut2_4_10_9p r h8 h9 h10 h11)
    (cut2_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut9_2_z_10p r 2)
    (cut9_4_z_up r 2 9 h17)
    (cut9_10_z_up r 2 4)
    (cut4_2_9_10p r h18 h19 h20 h21)
    (cut4_9_z_up r 9 2 h22 h23 h24 h25 h26)
    (cut4_10_9_up r 4 h27 h28 h29 h30)
    (cut10_2_z_up r 4 10)
    (cut10_9_z_up r 4 2)
    (cut10_4_z_up r 4 9)

theorem seed14874 (r : Model) : Yes (asgn r) (seeds 14874) :=
  moveClause r 14874 (sparseMask 0x8f0388038a038e03a003a203a403a603e2061b064e0650065406940696069a06d006e70728072a072c072e0768076a076e079e0926092a092c092e0950095209540956095c095e09600aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1174 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq808 r) rfl
  let h9 := pos h (eq809 r) rfl
  let h10 := pos h (eq811 r) rfl
  let h11 := pos h (eq917 r) rfl
  let h12 := pos h (eq918 r) rfl
  let h13 := pos h (eq919 r) rfl
  let h14 := pos h (eq920 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq453 r) rfl
  let h19 := pos h (eq454 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq1193 r) rfl
  let h22 := pos h (eq1194 r) rfl
  let h23 := pos h (eq1195 r) rfl
  let h24 := pos h (eq1196 r) rfl
  let h25 := pos h (eq949 r) rfl
  let h26 := pos h (eq950 r) rfl
  let h27 := pos h (eq952 r) rfl
  let h28 := pos h (eq465 r) rfl
  let h29 := pos h (eq466 r) rfl
  let h30 := pos h (eq467 r) rfl
  let h31 := pos h (eq468 r) rfl
  let h32 := pos h (eq1199 r) rfl
  let h33 := pos h (eq1200 r) rfl
  let h34 := pos h (eq1201 r) rfl
  let h35 := pos h (eq843 r) rfl
  let h36 := pos h (eq844 r) rfl
  let h37 := pos h (eq846 r) rfl
  fourTest r.q 2 9 5 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_6_up r 2 h4 h5 h6 h7)
    (cut2_5_6_9p r h8 h9 h10)
    (cut2_6_z_5p r 6 h11 h12 h13 h14)
    (cut9_2_z_up r 2 6 h15)
    (cut9_5_z_up r 2 9 h16)
    (cut9_6_z_up r 2 5 h17)
    (cut5_2_9_6p r h18 h19 h20)
    (cut5_9_z_up r 9 2 h21 h22 h23 h24)
    (cut5_6_9_up r 5 h25 h26 h27)
    (cut6_2_z_up r 5 6 h28 h29 h30 h31)
    (cut6_9_z_up r 5 2 h32 h33 h34)
    (cut6_5_z_9p r 5 h35 h36 h37)

theorem seed14875 (r : Model) : Yes (asgn r) (seeds 14875) :=
  moveClause r 14875 (sparseMask 0x930386038a038e03b803ba03bc03e2061b064c0650065406aa06ae06d007b107ec07ee07f007f208260828082c085609260928092c092e0950095209540956096609680aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq807 r) rfl
  let h9 := pos h (eq809 r) rfl
  let h10 := pos h (eq811 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq452 r) rfl
  let h19 := pos h (eq454 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq1193 r) rfl
  let h22 := pos h (eq1194 r) rfl
  let h23 := pos h (eq1195 r) rfl
  let h24 := pos h (eq1196 r) rfl
  let h25 := pos h (eq1044 r) rfl
  let h26 := pos h (eq1045 r) rfl
  let h27 := pos h (eq1047 r) rfl
  let h28 := pos h (eq477 r) rfl
  let h29 := pos h (eq478 r) rfl
  let h30 := pos h (eq479 r) rfl
  let h31 := pos h (eq1204 r) rfl
  let h32 := pos h (eq1205 r) rfl
  let h33 := pos h (eq854 r) rfl
  let h34 := pos h (eq856 r) rfl
  fourTest r.q 2 9 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_7_up r 2 h4 h5 h6 h7)
    (cut2_5_7_9p r h8 h9 h10)
    (cut2_7_z_5p r 7 h11 h12 h13 h14)
    (cut9_2_z_up r 2 7 h15)
    (cut9_5_z_up r 2 9 h16)
    (cut9_7_z_up r 2 5 h17)
    (cut5_2_9_7p r h18 h19 h20)
    (cut5_9_z_up r 9 2 h21 h22 h23 h24)
    (cut5_7_9_up r 5 h25 h26 h27)
    (cut7_2_z_up r 5 7 h28 h29 h30)
    (cut7_9_z_up r 5 2 h31 h32)
    (cut7_5_z_9p r 5 h33 h34)

theorem seed14876 (r : Model) : Yes (asgn r) (seeds 14876) :=
  moveClause r 14876 (sparseMask 0x9703860388038e03ce03d003e2061b064c064e065406c006d00865089a089c089e08a008ce08d008d408f609260928092a092e0950095209540956096e0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq807 r) rfl
  let h9 := pos h (eq808 r) rfl
  let h10 := pos h (eq811 r) rfl
  let h11 := pos h (eq1102 r) rfl
  let h12 := pos h (eq1103 r) rfl
  let h13 := pos h (eq1104 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1148 r) rfl
  let h18 := pos h (eq452 r) rfl
  let h19 := pos h (eq453 r) rfl
  let h20 := pos h (eq456 r) rfl
  let h21 := pos h (eq1193 r) rfl
  let h22 := pos h (eq1194 r) rfl
  let h23 := pos h (eq1195 r) rfl
  let h24 := pos h (eq1196 r) rfl
  let h25 := pos h (eq1128 r) rfl
  let h26 := pos h (eq1129 r) rfl
  let h27 := pos h (eq1131 r) rfl
  let h28 := pos h (eq488 r) rfl
  let h29 := pos h (eq489 r) rfl
  let h30 := pos h (eq1208 r) rfl
  let h31 := pos h (eq865 r) rfl
  fourTest r.q 2 9 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_8_up r 2 h4 h5 h6 h7)
    (cut2_5_8_9p r h8 h9 h10)
    (cut2_8_z_5p r 8 h11 h12 h13 h14)
    (cut9_2_z_up r 2 8 h15)
    (cut9_5_z_up r 2 9 h16)
    (cut9_8_z_up r 2 5 h17)
    (cut5_2_9_8p r h18 h19 h20)
    (cut5_9_z_up r 9 2 h21 h22 h23 h24)
    (cut5_8_9_up r 5 h25 h26 h27)
    (cut8_2_z_up r 5 8 h28 h29)
    (cut8_9_z_up r 5 2 h30)
    (cut8_5_z_9p r 5 h31)

theorem seed14877 (r : Model) : Yes (asgn r) (seeds 14877) :=
  moveClause r 14877 (sparseMask 0x9f03860388038a061b064c064e065006d009260928092a092c0950095209540956097109960998099a099c09b809ba09bc0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1175 r) rfl
  let h8 := pos h (eq807 r) rfl
  let h9 := pos h (eq808 r) rfl
  let h10 := pos h (eq809 r) rfl
  let h11 := pos h (eq1228 r) rfl
  let h12 := pos h (eq1229 r) rfl
  let h13 := pos h (eq1230 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq452 r) rfl
  let h17 := pos h (eq453 r) rfl
  let h18 := pos h (eq454 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1247 r) rfl
  fourTest r.q 2 9 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_10_up r 2 h4 h5 h6 h7)
    (cut2_5_10_9p r h8 h9 h10)
    (cut2_10_z_5p r 10 h11 h12 h13 h14)
    (cut9_2_z_10p r 2)
    (cut9_5_z_up r 2 9 h15)
    (cut9_10_z_up r 2 5)
    (cut5_2_9_10p r h16 h17 h18)
    (cut5_9_z_up r 9 2 h19 h20 h21 h22)
    (cut5_10_9_up r 5 h23 h24 h25)
    (cut10_2_z_up r 5 10)
    (cut10_9_z_up r 5 2)
    (cut10_5_z_up r 5 9)

theorem seed14878 (r : Model) : Yes (asgn r) (seeds 14878) :=
  moveClause r 14878 (sparseMask 0x9303a203a603b803ba03bc03e206f90726072a072e077c0780079e07b507ea07ee07f007f20838083c085609260928092c092e095c095e0960096609680aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1175 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq916 r) rfl
  let h9 := pos h (eq918 r) rfl
  let h10 := pos h (eq920 r) rfl
  let h11 := pos h (eq1014 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq466 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq1199 r) rfl
  let h21 := pos h (eq1200 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq1053 r) rfl
  let h24 := pos h (eq1055 r) rfl
  let h25 := pos h (eq477 r) rfl
  let h26 := pos h (eq478 r) rfl
  let h27 := pos h (eq479 r) rfl
  let h28 := pos h (eq1204 r) rfl
  let h29 := pos h (eq1205 r) rfl
  let h30 := pos h (eq959 r) rfl
  let h31 := pos h (eq961 r) rfl
  fourTest r.q 2 9 6 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_7_up r 2 h4 h5 h6 h7)
    (cut2_6_7_9p r h8 h9 h10)
    (cut2_7_z_6p r 7 h11 h12 h13 h14)
    (cut9_2_z_up r 2 7 h15)
    (cut9_6_z_up r 2 9 h16)
    (cut9_7_z_up r 2 6 h17)
    (cut6_2_9_7p r h18 h19)
    (cut6_9_z_up r 9 2 h20 h21 h22)
    (cut6_7_9_up r 6 h23 h24)
    (cut7_2_z_up r 6 7 h25 h26 h27)
    (cut7_9_z_up r 6 2 h28 h29)
    (cut7_6_z_9p r 6 h30 h31)

theorem seed14879 (r : Model) : Yes (asgn r) (seeds 14879) :=
  moveClause r 14879 (sparseMask 0x9703a003a603ce03d003e206f907260728072e0790079e08690898089c089e08a008de08e208f609260928092a092e095c095e0960096e0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1369 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq1172 r) rfl
  let h5 := pos h (eq1173 r) rfl
  let h6 := pos h (eq1174 r) rfl
  let h7 := pos h (eq1176 r) rfl
  let h8 := pos h (eq916 r) rfl
  let h9 := pos h (eq917 r) rfl
  let h10 := pos h (eq920 r) rfl
  let h11 := pos h (eq1101 r) rfl
  let h12 := pos h (eq1103 r) rfl
  let h13 := pos h (eq1104 r) rfl
  let h14 := pos h (eq1105 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1148 r) rfl
  let h18 := pos h (eq465 r) rfl
  let h19 := pos h (eq468 r) rfl
  let h20 := pos h (eq1199 r) rfl
  let h21 := pos h (eq1200 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq1136 r) rfl
  let h24 := pos h (eq1138 r) rfl
  let h25 := pos h (eq488 r) rfl
  let h26 := pos h (eq489 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq969 r) rfl
  fourTest r.q 2 9 6 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_9_8_up r 2 h4 h5 h6 h7)
    (cut2_6_8_9p r h8 h9 h10)
    (cut2_8_z_6p r 8 h11 h12 h13 h14)
    (cut9_2_z_up r 2 8 h15)
    (cut9_6_z_up r 2 9 h16)
    (cut9_8_z_up r 2 6 h17)
    (cut6_2_9_8p r h18 h19)
    (cut6_9_z_up r 9 2 h20 h21 h22)
    (cut6_8_9_up r 6 h23 h24)
    (cut8_2_z_up r 6 8 h25 h26)
    (cut8_9_z_up r 6 2 h27)
    (cut8_6_z_9p r 6 h28)

end ElevenFiveSAT
