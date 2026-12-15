import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed14400 (r : Model) : Yes (asgn r) (seeds 14400) :=
  moveClause r 14400 (sparseMask 0x4b025e0260026402660278027a027e028002c002c20509053e0540054405460590059205940596059805d805da06340636063a063c067c067e06800682068406be06c008860888088a088c088e08be08c008c208c408ce08d008d208d40a1d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq672 r) rfl
  let h9 := pos h (eq673 r) rfl
  let h10 := pos h (eq675 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq318 r) rfl
  let h19 := pos h (eq320 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq713 r) rfl
  let h22 := pos h (eq714 r) rfl
  let h23 := pos h (eq715 r) rfl
  let h24 := pos h (eq716 r) rfl
  let h25 := pos h (eq717 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1130 r) rfl
  let h29 := pos h (eq1131 r) rfl
  let h30 := pos h (eq304 r) rfl
  let h31 := pos h (eq305 r) rfl
  let h32 := pos h (eq307 r) rfl
  let h33 := pos h (eq308 r) rfl
  let h34 := pos h (eq831 r) rfl
  let h35 := pos h (eq832 r) rfl
  let h36 := pos h (eq833 r) rfl
  let h37 := pos h (eq834 r) rfl
  let h38 := pos h (eq835 r) rfl
  let h39 := pos h (eq1120 r) rfl
  let h40 := pos h (eq1121 r) rfl
  let h41 := pos h (eq1122 r) rfl
  let h42 := pos h (eq1123 r) rfl
  let h43 := pos h (eq353 r) rfl
  let h44 := pos h (eq354 r) rfl
  let h45 := pos h (eq864 r) rfl
  let h46 := pos h (eq865 r) rfl
  let h47 := pos h (eq749 r) rfl
  let h48 := pos h (eq750 r) rfl
  fourTest r.q 1 5 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_8_up r 1 h4 h5 h6 h7)
    (cut1_4_8_5p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut5_1_z_8p r 1 h17 h18 h19 h20)
    (cut5_4_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_8_z_up r 1 4 h26 h27 h28 h29)
    (cut4_1_5_8p r h30 h31 h32 h33)
    (cut4_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut4_8_5_up r 4 h39 h40 h41 h42)
    (cut8_1_z_up r 4 8 h43 h44)
    (cut8_5_z_up r 4 1 h45 h46)
    (cut8_4_z_up r 4 5 h47 h48)

theorem seed14401 (r : Model) : Yes (asgn r) (seeds 14401) :=
  moveClause r 14401 (sparseMask 0x55025e0260026202660278027a027c028002d40509053e0540054205460590059205940596059805ec063406360638063c067c067e06800682068406d00918091a091c091e0920094409460948094a09500952095409560a1d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq672 r) rfl
  let h9 := pos h (eq673 r) rfl
  let h10 := pos h (eq674 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq318 r) rfl
  let h19 := pos h (eq319 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq713 r) rfl
  let h22 := pos h (eq714 r) rfl
  let h23 := pos h (eq715 r) rfl
  let h24 := pos h (eq716 r) rfl
  let h25 := pos h (eq717 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1195 r) rfl
  let h29 := pos h (eq1196 r) rfl
  let h30 := pos h (eq304 r) rfl
  let h31 := pos h (eq305 r) rfl
  let h32 := pos h (eq306 r) rfl
  let h33 := pos h (eq308 r) rfl
  let h34 := pos h (eq831 r) rfl
  let h35 := pos h (eq832 r) rfl
  let h36 := pos h (eq833 r) rfl
  let h37 := pos h (eq834 r) rfl
  let h38 := pos h (eq835 r) rfl
  let h39 := pos h (eq1187 r) rfl
  let h40 := pos h (eq1188 r) rfl
  let h41 := pos h (eq1189 r) rfl
  let h42 := pos h (eq1190 r) rfl
  let h43 := pos h (eq363 r) rfl
  let h44 := pos h (eq873 r) rfl
  let h45 := pos h (eq759 r) rfl
  fourTest r.q 1 5 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_9_up r 1 h4 h5 h6 h7)
    (cut1_4_9_5p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut5_1_z_9p r 1 h17 h18 h19 h20)
    (cut5_4_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_9_z_up r 1 4 h26 h27 h28 h29)
    (cut4_1_5_9p r h30 h31 h32 h33)
    (cut4_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut4_9_5_up r 4 h39 h40 h41 h42)
    (cut9_1_z_up r 4 9 h43)
    (cut9_5_z_up r 4 1 h44)
    (cut9_4_z_up r 4 5 h45)

theorem seed14402 (r : Model) : Yes (asgn r) (seeds 14402) :=
  moveClause r 14402 (sparseMask 0x5f025e0260026202640278027a027c027e0509053e05400542054405900592059405960598063406360638063a067c067e0680068206840988098a098c098e099009ae09b009b209b409b809ba09bc09be0a1d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq798 r) rfl
  let h8 := pos h (eq672 r) rfl
  let h9 := pos h (eq673 r) rfl
  let h10 := pos h (eq674 r) rfl
  let h11 := pos h (eq675 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq318 r) rfl
  let h19 := pos h (eq319 r) rfl
  let h20 := pos h (eq320 r) rfl
  let h21 := pos h (eq713 r) rfl
  let h22 := pos h (eq714 r) rfl
  let h23 := pos h (eq715 r) rfl
  let h24 := pos h (eq716 r) rfl
  let h25 := pos h (eq717 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1247 r) rfl
  let h29 := pos h (eq1248 r) rfl
  let h30 := pos h (eq304 r) rfl
  let h31 := pos h (eq305 r) rfl
  let h32 := pos h (eq306 r) rfl
  let h33 := pos h (eq307 r) rfl
  let h34 := pos h (eq831 r) rfl
  let h35 := pos h (eq832 r) rfl
  let h36 := pos h (eq833 r) rfl
  let h37 := pos h (eq834 r) rfl
  let h38 := pos h (eq835 r) rfl
  let h39 := pos h (eq1240 r) rfl
  let h40 := pos h (eq1241 r) rfl
  let h41 := pos h (eq1242 r) rfl
  let h42 := pos h (eq1243 r) rfl
  fourTest r.q 1 5 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_10_up r 1 h4 h5 h6 h7)
    (cut1_4_10_5p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut5_1_z_10p r 1 h17 h18 h19 h20)
    (cut5_4_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_10_z_up r 1 4 h26 h27 h28 h29)
    (cut4_1_5_10p r h30 h31 h32 h33)
    (cut4_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut4_10_5_up r 4 h39 h40 h41 h42)
    (cut10_1_z_up r 4 10)
    (cut10_5_z_up r 4 1)
    (cut10_4_z_up r 4 5)

theorem seed14403 (r : Model) : Yes (asgn r) (seeds 14403) :=
  moveClause r 14403 (sparseMask 0x410278027c027e028002940296029802aa02ac02ae06340638063a063c069406960698069a06aa06ac06ae06e70714071607180768076a076c076e077c077e078007b507d607da07dc07de0828082a082c0838083a083c0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq797 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq907 r) rfl
  let h9 := pos h (eq908 r) rfl
  let h10 := pos h (eq909 r) rfl
  let h11 := pos h (eq1004 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1007 r) rfl
  let h14 := pos h (eq1008 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq319 r) rfl
  let h17 := pos h (eq320 r) rfl
  let h18 := pos h (eq321 r) rfl
  let h19 := pos h (eq949 r) rfl
  let h20 := pos h (eq950 r) rfl
  let h21 := pos h (eq951 r) rfl
  let h22 := pos h (eq952 r) rfl
  let h23 := pos h (eq1045 r) rfl
  let h24 := pos h (eq1046 r) rfl
  let h25 := pos h (eq1047 r) rfl
  let h26 := pos h (eq331 r) rfl
  let h27 := pos h (eq332 r) rfl
  let h28 := pos h (eq333 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq846 r) rfl
  let h33 := pos h (eq1053 r) rfl
  let h34 := pos h (eq1054 r) rfl
  let h35 := pos h (eq1055 r) rfl
  let h36 := pos h (eq342 r) rfl
  let h37 := pos h (eq343 r) rfl
  let h38 := pos h (eq344 r) rfl
  let h39 := pos h (eq854 r) rfl
  let h40 := pos h (eq855 r) rfl
  let h41 := pos h (eq856 r) rfl
  let h42 := pos h (eq959 r) rfl
  let h43 := pos h (eq960 r) rfl
  let h44 := pos h (eq961 r) rfl
  fourTest r.q 1 5 6 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_7_up r 1 h4 h5 h6 h7)
    (cut1_6_7_5p r h8 h9 h10)
    (cut1_7_z_6p r 7 h11 h12 h13 h14)
    (cut5_1_z_7p r 1 h15 h16 h17 h18)
    (cut5_6_z_up r 1 5 h19 h20 h21 h22)
    (cut5_7_z_6p r 1 h23 h24 h25)
    (cut6_1_z_7p r 5 h26 h27 h28)
    (cut6_5_z_up r 5 1 h29 h30 h31 h32)
    (cut6_7_z_up r 5 6 h33 h34 h35)
    (cut7_1_z_up r 6 7 h36 h37 h38)
    (cut7_5_z_up r 6 1 h39 h40 h41)
    (cut7_6_z_up r 6 5 h42 h43 h44)

theorem seed14404 (r : Model) : Yes (asgn r) (seeds 14404) :=
  moveClause r 14404 (sparseMask 0x4b0278027a027e028002920296029802c002c206340636063a063c069406960698069a06be06c006e70712071607180768076a076c076e078e079008690886088a088c088e08d008d208d408de08e008e20a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq906 r) rfl
  let h9 := pos h (eq908 r) rfl
  let h10 := pos h (eq909 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1094 r) rfl
  let h13 := pos h (eq1095 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq320 r) rfl
  let h18 := pos h (eq321 r) rfl
  let h19 := pos h (eq949 r) rfl
  let h20 := pos h (eq950 r) rfl
  let h21 := pos h (eq951 r) rfl
  let h22 := pos h (eq952 r) rfl
  let h23 := pos h (eq1129 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq330 r) rfl
  let h27 := pos h (eq332 r) rfl
  let h28 := pos h (eq333 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq846 r) rfl
  let h33 := pos h (eq1136 r) rfl
  let h34 := pos h (eq1137 r) rfl
  let h35 := pos h (eq1138 r) rfl
  let h36 := pos h (eq353 r) rfl
  let h37 := pos h (eq354 r) rfl
  let h38 := pos h (eq864 r) rfl
  let h39 := pos h (eq865 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  fourTest r.q 1 5 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_8_up r 1 h4 h5 h6 h7)
    (cut1_6_8_5p r h8 h9 h10)
    (cut1_8_z_6p r 8 h11 h12 h13 h14)
    (cut5_1_z_8p r 1 h15 h16 h17 h18)
    (cut5_6_z_up r 1 5 h19 h20 h21 h22)
    (cut5_8_z_6p r 1 h23 h24 h25)
    (cut6_1_z_8p r 5 h26 h27 h28)
    (cut6_5_z_up r 5 1 h29 h30 h31 h32)
    (cut6_8_z_up r 5 6 h33 h34 h35)
    (cut8_1_z_up r 6 8 h36 h37)
    (cut8_5_z_up r 6 1 h38 h39)
    (cut8_6_z_up r 6 5 h40 h41)

theorem seed14405 (r : Model) : Yes (asgn r) (seeds 14405) :=
  moveClause r 14405 (sparseMask 0x550278027a027c028002920294029802d4063406360638063c069406960698069a06d006e70712071407180768076a076c076e079e09010918091c091e0920095209540956095c095e09600a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq906 r) rfl
  let h9 := pos h (eq907 r) rfl
  let h10 := pos h (eq909 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1167 r) rfl
  let h13 := pos h (eq1168 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq319 r) rfl
  let h18 := pos h (eq321 r) rfl
  let h19 := pos h (eq949 r) rfl
  let h20 := pos h (eq950 r) rfl
  let h21 := pos h (eq951 r) rfl
  let h22 := pos h (eq952 r) rfl
  let h23 := pos h (eq1194 r) rfl
  let h24 := pos h (eq1195 r) rfl
  let h25 := pos h (eq1196 r) rfl
  let h26 := pos h (eq330 r) rfl
  let h27 := pos h (eq331 r) rfl
  let h28 := pos h (eq333 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq846 r) rfl
  let h33 := pos h (eq1199 r) rfl
  let h34 := pos h (eq1200 r) rfl
  let h35 := pos h (eq1201 r) rfl
  let h36 := pos h (eq363 r) rfl
  let h37 := pos h (eq873 r) rfl
  let h38 := pos h (eq976 r) rfl
  fourTest r.q 1 5 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_9_up r 1 h4 h5 h6 h7)
    (cut1_6_9_5p r h8 h9 h10)
    (cut1_9_z_6p r 9 h11 h12 h13 h14)
    (cut5_1_z_9p r 1 h15 h16 h17 h18)
    (cut5_6_z_up r 1 5 h19 h20 h21 h22)
    (cut5_9_z_6p r 1 h23 h24 h25)
    (cut6_1_z_9p r 5 h26 h27 h28)
    (cut6_5_z_up r 5 1 h29 h30 h31 h32)
    (cut6_9_z_up r 5 6 h33 h34 h35)
    (cut9_1_z_up r 6 9 h36)
    (cut9_5_z_up r 6 1 h37)
    (cut9_6_z_up r 6 5 h38)

theorem seed14406 (r : Model) : Yes (asgn r) (seeds 14406) :=
  moveClause r 14406 (sparseMask 0x5f0278027a027c027e029202940296063406360638063a069406960698069a06e70712071407160768076a076c076e09750988098c098e099009ba09bc09be09c209c409c60a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq798 r) rfl
  let h8 := pos h (eq906 r) rfl
  let h9 := pos h (eq907 r) rfl
  let h10 := pos h (eq908 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1223 r) rfl
  let h13 := pos h (eq1224 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq319 r) rfl
  let h18 := pos h (eq320 r) rfl
  let h19 := pos h (eq949 r) rfl
  let h20 := pos h (eq950 r) rfl
  let h21 := pos h (eq951 r) rfl
  let h22 := pos h (eq952 r) rfl
  let h23 := pos h (eq1246 r) rfl
  let h24 := pos h (eq1247 r) rfl
  let h25 := pos h (eq1248 r) rfl
  let h26 := pos h (eq330 r) rfl
  let h27 := pos h (eq331 r) rfl
  let h28 := pos h (eq332 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq846 r) rfl
  let h33 := pos h (eq1250 r) rfl
  let h34 := pos h (eq1251 r) rfl
  let h35 := pos h (eq1252 r) rfl
  fourTest r.q 1 5 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_10_up r 1 h4 h5 h6 h7)
    (cut1_6_10_5p r h8 h9 h10)
    (cut1_10_z_6p r 10 h11 h12 h13 h14)
    (cut5_1_z_10p r 1 h15 h16 h17 h18)
    (cut5_6_z_up r 1 5 h19 h20 h21 h22)
    (cut5_10_z_6p r 1 h23 h24 h25)
    (cut6_1_z_10p r 5 h26 h27 h28)
    (cut6_5_z_up r 5 1 h29 h30 h31 h32)
    (cut6_10_z_up r 5 6 h33 h34 h35)
    (cut10_1_z_up r 6 10)
    (cut10_5_z_up r 6 1)
    (cut10_6_z_up r 6 5)

theorem seed14407 (r : Model) : Yes (asgn r) (seeds 14407) :=
  moveClause r 14407 (sparseMask 0x4b0278027a027e028002ac02ae02c002c206340636063a063c06aa06ac06ae06be06c007b107d807dc07de08260828082a082c0848084a086d08860888088c088e08ce08d208d408ec08ee0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq1005 r) rfl
  let h9 := pos h (eq1007 r) rfl
  let h10 := pos h (eq1008 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1093 r) rfl
  let h13 := pos h (eq1095 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq320 r) rfl
  let h18 := pos h (eq321 r) rfl
  let h19 := pos h (eq1044 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq1128 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq343 r) rfl
  let h27 := pos h (eq344 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq856 r) rfl
  let h31 := pos h (eq1143 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq353 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  fourTest r.q 1 5 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_8_up r 1 h4 h5 h6 h7)
    (cut1_7_8_5p r h8 h9 h10)
    (cut1_8_z_7p r 8 h11 h12 h13 h14)
    (cut5_1_z_8p r 1 h15 h16 h17 h18)
    (cut5_7_z_up r 1 5 h19 h20 h21 h22)
    (cut5_8_z_7p r 1 h23 h24 h25)
    (cut7_1_z_8p r 5 h26 h27)
    (cut7_5_z_up r 5 1 h28 h29 h30)
    (cut7_8_z_up r 5 7 h31 h32)
    (cut8_1_z_up r 7 8 h33 h34)
    (cut8_5_z_up r 7 1 h35 h36)
    (cut8_7_z_up r 7 5 h37 h38)

theorem seed14408 (r : Model) : Yes (asgn r) (seeds 14408) :=
  moveClause r 14408 (sparseMask 0x550278027a027c028002aa02ae02d4063406360638063c06aa06ac06ae06d007b107d807da07de08260828082a082c085609050918091a091e0920095009540956096609680a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq1005 r) rfl
  let h9 := pos h (eq1006 r) rfl
  let h10 := pos h (eq1008 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1166 r) rfl
  let h13 := pos h (eq1168 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq319 r) rfl
  let h18 := pos h (eq321 r) rfl
  let h19 := pos h (eq1044 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq1193 r) rfl
  let h24 := pos h (eq1195 r) rfl
  let h25 := pos h (eq1196 r) rfl
  let h26 := pos h (eq342 r) rfl
  let h27 := pos h (eq344 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq856 r) rfl
  let h31 := pos h (eq1204 r) rfl
  let h32 := pos h (eq1205 r) rfl
  let h33 := pos h (eq363 r) rfl
  let h34 := pos h (eq873 r) rfl
  let h35 := pos h (eq1068 r) rfl
  fourTest r.q 1 5 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_9_up r 1 h4 h5 h6 h7)
    (cut1_7_9_5p r h8 h9 h10)
    (cut1_9_z_7p r 9 h11 h12 h13 h14)
    (cut5_1_z_9p r 1 h15 h16 h17 h18)
    (cut5_7_z_up r 1 5 h19 h20 h21 h22)
    (cut5_9_z_7p r 1 h23 h24 h25)
    (cut7_1_z_9p r 5 h26 h27)
    (cut7_5_z_up r 5 1 h28 h29 h30)
    (cut7_9_z_up r 5 7 h31 h32)
    (cut9_1_z_up r 7 9 h33)
    (cut9_5_z_up r 7 1 h34)
    (cut9_7_z_up r 7 5 h35)

theorem seed14409 (r : Model) : Yes (asgn r) (seeds 14409) :=
  moveClause r 14409 (sparseMask 0x5f0278027a027c027e02aa02ac063406360638063a06aa06ac06ae07b107d807da07dc08260828082a082c09790988098a098e099009b809bc09be09ca09cc0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq798 r) rfl
  let h8 := pos h (eq1005 r) rfl
  let h9 := pos h (eq1006 r) rfl
  let h10 := pos h (eq1007 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1222 r) rfl
  let h13 := pos h (eq1224 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq319 r) rfl
  let h18 := pos h (eq320 r) rfl
  let h19 := pos h (eq1044 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1247 r) rfl
  let h25 := pos h (eq1248 r) rfl
  let h26 := pos h (eq342 r) rfl
  let h27 := pos h (eq343 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq856 r) rfl
  let h31 := pos h (eq1254 r) rfl
  let h32 := pos h (eq1255 r) rfl
  fourTest r.q 1 5 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_10_up r 1 h4 h5 h6 h7)
    (cut1_7_10_5p r h8 h9 h10)
    (cut1_10_z_7p r 10 h11 h12 h13 h14)
    (cut5_1_z_10p r 1 h15 h16 h17 h18)
    (cut5_7_z_up r 1 5 h19 h20 h21 h22)
    (cut5_10_z_7p r 1 h23 h24 h25)
    (cut7_1_z_10p r 5 h26 h27)
    (cut7_5_z_up r 5 1 h28 h29 h30)
    (cut7_10_z_up r 5 7 h31 h32)
    (cut10_1_z_up r 7 10)
    (cut10_5_z_up r 7 1)
    (cut10_7_z_up r 7 5)

theorem seed14410 (r : Model) : Yes (asgn r) (seeds 14410) :=
  moveClause r 14410 (sparseMask 0x550278027a027c028002c202d4063406360638063c06be06c006d008650888088a088e08ce08d008d208d408f609090918091a091c0920095009520956096e0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq1093 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1096 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1166 r) rfl
  let h13 := pos h (eq1167 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq319 r) rfl
  let h18 := pos h (eq321 r) rfl
  let h19 := pos h (eq1128 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq1193 r) rfl
  let h24 := pos h (eq1194 r) rfl
  let h25 := pos h (eq1196 r) rfl
  let h26 := pos h (eq354 r) rfl
  let h27 := pos h (eq864 r) rfl
  let h28 := pos h (eq865 r) rfl
  let h29 := pos h (eq1208 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq873 r) rfl
  let h32 := pos h (eq1148 r) rfl
  fourTest r.q 1 5 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_9_up r 1 h4 h5 h6 h7)
    (cut1_8_9_5p r h8 h9 h10)
    (cut1_9_z_8p r 9 h11 h12 h13 h14)
    (cut5_1_z_9p r 1 h15 h16 h17 h18)
    (cut5_8_z_up r 1 5 h19 h20 h21 h22)
    (cut5_9_z_8p r 1 h23 h24 h25)
    (cut8_1_z_9p r 5 h26)
    (cut8_5_z_up r 5 1 h27 h28)
    (cut8_9_z_up r 5 8 h29)
    (cut9_1_z_up r 8 9 h30)
    (cut9_5_z_up r 8 1 h31)
    (cut9_8_z_up r 8 5 h32)

theorem seed14411 (r : Model) : Yes (asgn r) (seeds 14411) :=
  moveClause r 14411 (sparseMask 0x5f0278027a027c027e02c0063406360638063a06be06c008650888088a088c08ce08d008d208d4097d0988098a098c099009b809ba09be09d00a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq798 r) rfl
  let h8 := pos h (eq1093 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1095 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1222 r) rfl
  let h13 := pos h (eq1223 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq319 r) rfl
  let h18 := pos h (eq320 r) rfl
  let h19 := pos h (eq1128 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1248 r) rfl
  let h26 := pos h (eq353 r) rfl
  let h27 := pos h (eq864 r) rfl
  let h28 := pos h (eq865 r) rfl
  let h29 := pos h (eq1257 r) rfl
  fourTest r.q 1 5 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_10_up r 1 h4 h5 h6 h7)
    (cut1_8_10_5p r h8 h9 h10)
    (cut1_10_z_8p r 10 h11 h12 h13 h14)
    (cut5_1_z_10p r 1 h15 h16 h17 h18)
    (cut5_8_z_up r 1 5 h19 h20 h21 h22)
    (cut5_10_z_8p r 1 h23 h24 h25)
    (cut8_1_z_10p r 5 h26)
    (cut8_5_z_up r 5 1 h27 h28)
    (cut8_10_z_up r 5 8 h29)
    (cut10_1_z_up r 8 10)
    (cut10_5_z_up r 8 1)
    (cut10_8_z_up r 8 5)

theorem seed14412 (r : Model) : Yes (asgn r) (seeds 14412) :=
  moveClause r 14412 (sparseMask 0x410278027c027e028002aa02ae02d406340638063a063c06aa06ae06d007c107d607d807da07de08260828082c085608fd091a091e09200950095209540956096609680a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq797 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq1166 r) rfl
  let h9 := pos h (eq1168 r) rfl
  let h10 := pos h (eq1169 r) rfl
  let h11 := pos h (eq1004 r) rfl
  let h12 := pos h (eq1005 r) rfl
  let h13 := pos h (eq1006 r) rfl
  let h14 := pos h (eq1008 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq319 r) rfl
  let h17 := pos h (eq320 r) rfl
  let h18 := pos h (eq321 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq1044 r) rfl
  let h24 := pos h (eq1045 r) rfl
  let h25 := pos h (eq1047 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq873 r) rfl
  let h28 := pos h (eq1068 r) rfl
  let h29 := pos h (eq342 r) rfl
  let h30 := pos h (eq344 r) rfl
  let h31 := pos h (eq854 r) rfl
  let h32 := pos h (eq856 r) rfl
  let h33 := pos h (eq1204 r) rfl
  let h34 := pos h (eq1205 r) rfl
  fourTest r.q 1 5 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_5_7_up r 1 h4 h5 h6 h7)
    (cut1_9_7_5p r h8 h9 h10)
    (cut1_7_z_9p r 7 h11 h12 h13 h14)
    (cut5_1_z_7p r 1 h15 h16 h17 h18)
    (cut5_9_z_up r 1 5 h19 h20 h21 h22)
    (cut5_7_z_9p r 1 h23 h24 h25)
    (cut9_1_z_up r 5 7 h26)
    (cut9_5_z_up r 5 1 h27)
    (cut9_7_z_up r 5 9 h28)
    (cut7_1_9_up r 7 h29 h30)
    (cut7_5_9_up r 1 h31 h32)
    (cut7_9_z_up r 9 5 h33 h34)

theorem seed14413 (r : Model) : Yes (asgn r) (seeds 14413) :=
  moveClause r 14413 (sparseMask 0x4b0278027a027e028002c202d406340636063a063c06c006d0087308860888088a088e08ce08d008d408f608fd091a091c09200950095209540956096e0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq1166 r) rfl
  let h9 := pos h (eq1167 r) rfl
  let h10 := pos h (eq1169 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1093 r) rfl
  let h13 := pos h (eq1094 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq320 r) rfl
  let h18 := pos h (eq321 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq1128 r) rfl
  let h24 := pos h (eq1129 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq873 r) rfl
  let h28 := pos h (eq1148 r) rfl
  let h29 := pos h (eq354 r) rfl
  let h30 := pos h (eq865 r) rfl
  let h31 := pos h (eq1208 r) rfl
  fourTest r.q 1 5 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_5_8_up r 1 h4 h5 h6 h7)
    (cut1_9_8_5p r h8 h9 h10)
    (cut1_8_z_9p r 8 h11 h12 h13 h14)
    (cut5_1_z_8p r 1 h15 h16 h17 h18)
    (cut5_9_z_up r 1 5 h19 h20 h21 h22)
    (cut5_8_z_9p r 1 h23 h24 h25)
    (cut9_1_z_up r 5 8 h26)
    (cut9_5_z_up r 5 1 h27)
    (cut9_8_z_up r 5 9 h28)
    (cut8_1_9_up r 8 h29)
    (cut8_5_9_up r 1 h30)
    (cut8_9_z_up r 9 5 h31)

theorem seed14414 (r : Model) : Yes (asgn r) (seeds 14414) :=
  moveClause r 14414 (sparseMask 0x5f0278027a027c027e063406360638063a06d008fd091a091c091e095009520954095609810988098a098c098e09b809ba09bc0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq798 r) rfl
  let h8 := pos h (eq1166 r) rfl
  let h9 := pos h (eq1167 r) rfl
  let h10 := pos h (eq1168 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1222 r) rfl
  let h13 := pos h (eq1223 r) rfl
  let h14 := pos h (eq1224 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq319 r) rfl
  let h18 := pos h (eq320 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1247 r) rfl
  let h26 := pos h (eq873 r) rfl
  fourTest r.q 1 5 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_10_up r 1 h4 h5 h6 h7)
    (cut1_9_10_5p r h8 h9 h10)
    (cut1_10_z_9p r 10 h11 h12 h13 h14)
    (cut5_1_z_10p r 1 h15 h16 h17 h18)
    (cut5_9_z_up r 1 5 h19 h20 h21 h22)
    (cut5_10_z_9p r 1 h23 h24 h25)
    (cut9_1_z_10p r 5)
    (cut9_5_z_up r 5 1 h26)
    (cut9_10_z_up r 5 9)
    (cut10_1_z_up r 9 10)
    (cut10_5_z_up r 9 1)
    (cut10_9_z_up r 9 5)

theorem seed14415 (r : Model) : Yes (asgn r) (seeds 14415) :=
  moveClause r 14415 (sparseMask 0x37027a027c027e028002920294029606360638063a063c06940696069806ff07100712071407160768076a076c0971098c098e099009b809ba09bc09be09c209c409c60a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq796 r) rfl
  let h5 := pos h (eq797 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq1223 r) rfl
  let h9 := pos h (eq1224 r) rfl
  let h10 := pos h (eq1225 r) rfl
  let h11 := pos h (eq905 r) rfl
  let h12 := pos h (eq906 r) rfl
  let h13 := pos h (eq907 r) rfl
  let h14 := pos h (eq908 r) rfl
  let h15 := pos h (eq318 r) rfl
  let h16 := pos h (eq319 r) rfl
  let h17 := pos h (eq320 r) rfl
  let h18 := pos h (eq321 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1248 r) rfl
  let h23 := pos h (eq949 r) rfl
  let h24 := pos h (eq950 r) rfl
  let h25 := pos h (eq951 r) rfl
  let h26 := pos h (eq330 r) rfl
  let h27 := pos h (eq331 r) rfl
  let h28 := pos h (eq332 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq1250 r) rfl
  let h33 := pos h (eq1251 r) rfl
  let h34 := pos h (eq1252 r) rfl
  fourTest r.q 1 5 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_5_6_up r 1 h4 h5 h6 h7)
    (cut1_10_6_5p r h8 h9 h10)
    (cut1_6_z_10p r 6 h11 h12 h13 h14)
    (cut5_1_z_6p r 1 h15 h16 h17 h18)
    (cut5_10_z_up r 1 5 h19 h20 h21 h22)
    (cut5_6_z_10p r 1 h23 h24 h25)
    (cut10_1_z_up r 5 6)
    (cut10_5_z_up r 5 1)
    (cut10_6_z_up r 5 10)
    (cut6_1_10_up r 6 h26 h27 h28)
    (cut6_5_10_up r 1 h29 h30 h31)
    (cut6_10_z_up r 10 5 h32 h33 h34)

theorem seed14416 (r : Model) : Yes (asgn r) (seeds 14416) :=
  moveClause r 14416 (sparseMask 0x410278027c027e028002aa02ac06340638063a063c06aa06ac07c707d607d807da07dc08260828082a0971098a098e099009b809ba09bc09be09ca09cc0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq797 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq1222 r) rfl
  let h9 := pos h (eq1224 r) rfl
  let h10 := pos h (eq1225 r) rfl
  let h11 := pos h (eq1004 r) rfl
  let h12 := pos h (eq1005 r) rfl
  let h13 := pos h (eq1006 r) rfl
  let h14 := pos h (eq1007 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq319 r) rfl
  let h17 := pos h (eq320 r) rfl
  let h18 := pos h (eq321 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1248 r) rfl
  let h23 := pos h (eq1044 r) rfl
  let h24 := pos h (eq1045 r) rfl
  let h25 := pos h (eq1046 r) rfl
  let h26 := pos h (eq342 r) rfl
  let h27 := pos h (eq343 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq1254 r) rfl
  let h31 := pos h (eq1255 r) rfl
  fourTest r.q 1 5 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_5_7_up r 1 h4 h5 h6 h7)
    (cut1_10_7_5p r h8 h9 h10)
    (cut1_7_z_10p r 7 h11 h12 h13 h14)
    (cut5_1_z_7p r 1 h15 h16 h17 h18)
    (cut5_10_z_up r 1 5 h19 h20 h21 h22)
    (cut5_7_z_10p r 1 h23 h24 h25)
    (cut10_1_z_up r 5 7)
    (cut10_5_z_up r 5 1)
    (cut10_7_z_up r 5 10)
    (cut7_1_10_up r 7 h26 h27)
    (cut7_5_10_up r 1 h28 h29)
    (cut7_10_z_up r 10 5 h30 h31)

theorem seed14417 (r : Model) : Yes (asgn r) (seeds 14417) :=
  moveClause r 14417 (sparseMask 0x4b0278027a027e028002c006340636063a063c06be087908860888088a088c08ce08d008d20971098a098c099009b809ba09bc09be09d00a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq1222 r) rfl
  let h9 := pos h (eq1223 r) rfl
  let h10 := pos h (eq1225 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1093 r) rfl
  let h13 := pos h (eq1094 r) rfl
  let h14 := pos h (eq1095 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq320 r) rfl
  let h18 := pos h (eq321 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1248 r) rfl
  let h23 := pos h (eq1128 r) rfl
  let h24 := pos h (eq1129 r) rfl
  let h25 := pos h (eq1130 r) rfl
  let h26 := pos h (eq353 r) rfl
  let h27 := pos h (eq864 r) rfl
  let h28 := pos h (eq1257 r) rfl
  fourTest r.q 1 5 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_5_8_up r 1 h4 h5 h6 h7)
    (cut1_10_8_5p r h8 h9 h10)
    (cut1_8_z_10p r 8 h11 h12 h13 h14)
    (cut5_1_z_8p r 1 h15 h16 h17 h18)
    (cut5_10_z_up r 1 5 h19 h20 h21 h22)
    (cut5_8_z_10p r 1 h23 h24 h25)
    (cut10_1_z_up r 5 8)
    (cut10_5_z_up r 5 1)
    (cut10_8_z_up r 5 10)
    (cut8_1_10_up r 8 h26)
    (cut8_5_10_up r 1 h27)
    (cut8_10_z_up r 10 5 h28)

theorem seed14418 (r : Model) : Yes (asgn r) (seeds 14418) :=
  moveClause r 14418 (sparseMask 0x550278027a027c0280063406360638063c090f0918091a091c091e0950095209540971098a098c098e09b809ba09bc09be0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq1222 r) rfl
  let h9 := pos h (eq1223 r) rfl
  let h10 := pos h (eq1224 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1166 r) rfl
  let h13 := pos h (eq1167 r) rfl
  let h14 := pos h (eq1168 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq319 r) rfl
  let h18 := pos h (eq321 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1248 r) rfl
  let h23 := pos h (eq1193 r) rfl
  let h24 := pos h (eq1194 r) rfl
  let h25 := pos h (eq1195 r) rfl
  fourTest r.q 1 5 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_5_9_up r 1 h4 h5 h6 h7)
    (cut1_10_9_5p r h8 h9 h10)
    (cut1_9_z_10p r 9 h11 h12 h13 h14)
    (cut5_1_z_9p r 1 h15 h16 h17 h18)
    (cut5_10_z_up r 1 5 h19 h20 h21 h22)
    (cut5_9_z_10p r 1 h23 h24 h25)
    (cut10_1_z_up r 5 9)
    (cut10_5_z_up r 5 1)
    (cut10_9_z_up r 5 10)
    (cut9_1_10_up r 9)
    (cut9_5_10_up r 1)
    (cut9_10_z_up r 10 5)

theorem seed14419 (r : Model) : Yes (asgn r) (seeds 14419) :=
  moveClause r 14419 (sparseMask 0x36003d00410054005e0068016001640168016c0186018a018e01e201f401fa020002940296029802aa02ac02ae06ea06f006f606fc07020710071407160718077c077e078007b407be07c407ca07d607d807da07dc07de0838083a083c0a2b0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq907 r) rfl
  let h6 := pos h (eq908 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq28 r) rfl
  let h9 := pos h (eq43 r) rfl
  let h10 := pos h (eq48 r) rfl
  let h11 := pos h (eq53 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq331 r) rfl
  let h18 := pos h (eq332 r) rfl
  let h19 := pos h (eq333 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq179 r) rfl
  let h22 := pos h (eq181 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq242 r) rfl
  let h28 := pos h (eq251 r) rfl
  let h29 := pos h (eq254 r) rfl
  let h30 := pos h (eq257 r) rfl
  let h31 := pos h (eq886 r) rfl
  let h32 := pos h (eq889 r) rfl
  let h33 := pos h (eq892 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq987 r) rfl
  let h37 := pos h (eq992 r) rfl
  let h38 := pos h (eq995 r) rfl
  let h39 := pos h (eq998 r) rfl
  let h40 := pos h (eq342 r) rfl
  let h41 := pos h (eq343 r) rfl
  let h42 := pos h (eq344 r) rfl
  let h43 := pos h (eq959 r) rfl
  let h44 := pos h (eq960 r) rfl
  let h45 := pos h (eq961 r) rfl
  let h46 := pos h (eq196 r) rfl
  let h47 := pos h (eq198 r) rfl
  let h48 := pos h (eq200 r) rfl
  fourTest r.q 1 6 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_7_up r 1 h4 h5 h6 h7)
    (cut1_0_7_6p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut6_1_z_7p r 1 h17 h18 h19)
    (cut6_0_z_up r 1 6 h20 h21 h22 h23)
    (cut6_7_z_up r 1 0 h24 h25 h26)
    (cut0_1_6_7p r h27 h28 h29 h30)
    (cut0_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut0_7_6_up r 0 h36 h37 h38 h39)
    (cut7_1_z_up r 0 7 h40 h41 h42)
    (cut7_6_z_up r 0 1 h43 h44 h45)
    (cut7_0_z_up r 0 6 h46 h47 h48)

theorem seed14420 (r : Model) : Yes (asgn r) (seeds 14420) :=
  moveClause r 14420 (sparseMask 0x36003d004a004b005e0068016001640168016c01a601aa01e201ee01fa020002920296029802c002c206ea06f006f606fc07020710071207160718078e0790086808700876087c08860888088a088c088e08de08e008e20a2b0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq908 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq28 r) rfl
  let h9 := pos h (eq38 r) rfl
  let h10 := pos h (eq48 r) rfl
  let h11 := pos h (eq53 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq332 r) rfl
  let h19 := pos h (eq333 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq179 r) rfl
  let h22 := pos h (eq181 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq242 r) rfl
  let h28 := pos h (eq248 r) rfl
  let h29 := pos h (eq254 r) rfl
  let h30 := pos h (eq257 r) rfl
  let h31 := pos h (eq886 r) rfl
  let h32 := pos h (eq889 r) rfl
  let h33 := pos h (eq892 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq1077 r) rfl
  let h37 := pos h (eq1081 r) rfl
  let h38 := pos h (eq1084 r) rfl
  let h39 := pos h (eq1087 r) rfl
  let h40 := pos h (eq353 r) rfl
  let h41 := pos h (eq354 r) rfl
  let h42 := pos h (eq968 r) rfl
  let h43 := pos h (eq969 r) rfl
  let h44 := pos h (eq212 r) rfl
  let h45 := pos h (eq214 r) rfl
  fourTest r.q 1 6 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_8_up r 1 h4 h5 h6 h7)
    (cut1_0_8_6p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 0 h12 h13 h14 h15 h16)
    (cut6_1_z_8p r 1 h17 h18 h19)
    (cut6_0_z_up r 1 6 h20 h21 h22 h23)
    (cut6_8_z_up r 1 0 h24 h25 h26)
    (cut0_1_6_8p r h27 h28 h29 h30)
    (cut0_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut0_8_6_up r 0 h36 h37 h38 h39)
    (cut8_1_z_up r 0 8 h40 h41)
    (cut8_6_z_up r 0 1 h42 h43)
    (cut8_0_z_up r 0 6 h44 h45)

theorem seed14421 (r : Model) : Yes (asgn r) (seeds 14421) :=
  moveClause r 14421 (sparseMask 0x36003d004a005400550068016001640168016c01c001e201ee01f4020002920294029802d406ea06f006f606fc07020710071207140718079e09000908090c09120918091a091c091e0920095c095e09600a2b0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq28 r) rfl
  let h9 := pos h (eq38 r) rfl
  let h10 := pos h (eq43 r) rfl
  let h11 := pos h (eq53 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq331 r) rfl
  let h19 := pos h (eq333 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq179 r) rfl
  let h22 := pos h (eq181 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1200 r) rfl
  let h26 := pos h (eq1201 r) rfl
  let h27 := pos h (eq242 r) rfl
  let h28 := pos h (eq248 r) rfl
  let h29 := pos h (eq251 r) rfl
  let h30 := pos h (eq257 r) rfl
  let h31 := pos h (eq886 r) rfl
  let h32 := pos h (eq889 r) rfl
  let h33 := pos h (eq892 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq1153 r) rfl
  let h37 := pos h (eq1157 r) rfl
  let h38 := pos h (eq1159 r) rfl
  let h39 := pos h (eq1162 r) rfl
  let h40 := pos h (eq363 r) rfl
  let h41 := pos h (eq976 r) rfl
  let h42 := pos h (eq225 r) rfl
  fourTest r.q 1 6 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_9_up r 1 h4 h5 h6 h7)
    (cut1_0_9_6p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut6_1_z_9p r 1 h17 h18 h19)
    (cut6_0_z_up r 1 6 h20 h21 h22 h23)
    (cut6_9_z_up r 1 0 h24 h25 h26)
    (cut0_1_6_9p r h27 h28 h29 h30)
    (cut0_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut0_9_6_up r 0 h36 h37 h38 h39)
    (cut9_1_z_up r 0 9 h40)
    (cut9_6_z_up r 0 1 h41)
    (cut9_0_z_up r 0 6 h42)

theorem seed14422 (r : Model) : Yes (asgn r) (seeds 14422) :=
  moveClause r 14422 (sparseMask 0x36003d004a0054005e005f016001640168016c01e201ee01f401fa02920294029606ea06f006f606fc070207100712071407160974097c098009840988098a098c098e099009c209c409c60a2b0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq908 r) rfl
  let h8 := pos h (eq28 r) rfl
  let h9 := pos h (eq38 r) rfl
  let h10 := pos h (eq43 r) rfl
  let h11 := pos h (eq48 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq331 r) rfl
  let h19 := pos h (eq332 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq179 r) rfl
  let h22 := pos h (eq181 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1251 r) rfl
  let h26 := pos h (eq1252 r) rfl
  let h27 := pos h (eq242 r) rfl
  let h28 := pos h (eq248 r) rfl
  let h29 := pos h (eq251 r) rfl
  let h30 := pos h (eq254 r) rfl
  let h31 := pos h (eq886 r) rfl
  let h32 := pos h (eq889 r) rfl
  let h33 := pos h (eq892 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq1211 r) rfl
  let h37 := pos h (eq1215 r) rfl
  let h38 := pos h (eq1217 r) rfl
  let h39 := pos h (eq1219 r) rfl
  fourTest r.q 1 6 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_10_up r 1 h4 h5 h6 h7)
    (cut1_0_10_6p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 0 h12 h13 h14 h15 h16)
    (cut6_1_z_10p r 1 h17 h18 h19)
    (cut6_0_z_up r 1 6 h20 h21 h22 h23)
    (cut6_10_z_up r 1 0 h24 h25 h26)
    (cut0_1_6_10p r h27 h28 h29 h30)
    (cut0_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut0_10_6_up r 0 h36 h37 h38 h39)
    (cut10_1_z_up r 0 10)
    (cut10_6_z_up r 0 1)
    (cut10_0_z_up r 0 6)

theorem seed14423 (r : Model) : Yes (asgn r) (seeds 14423) :=
  moveClause r 14423 (sparseMask 0x4b0218021c0220022202920296029802c002c202f90326032a032e033003a003a203a403a603ce03d0071007120716071807260728072a072c072e078e079008860888088a088c088e0898089c089e08a008de08e008e20a2b0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq908 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq406 r) rfl
  let h10 := pos h (eq408 r) rfl
  let h11 := pos h (eq409 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq332 r) rfl
  let h19 := pos h (eq333 r) rfl
  let h20 := pos h (eq465 r) rfl
  let h21 := pos h (eq466 r) rfl
  let h22 := pos h (eq467 r) rfl
  let h23 := pos h (eq468 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq269 r) rfl
  let h28 := pos h (eq271 r) rfl
  let h29 := pos h (eq273 r) rfl
  let h30 := pos h (eq274 r) rfl
  let h31 := pos h (eq916 r) rfl
  let h32 := pos h (eq917 r) rfl
  let h33 := pos h (eq918 r) rfl
  let h34 := pos h (eq919 r) rfl
  let h35 := pos h (eq920 r) rfl
  let h36 := pos h (eq1101 r) rfl
  let h37 := pos h (eq1103 r) rfl
  let h38 := pos h (eq1104 r) rfl
  let h39 := pos h (eq1105 r) rfl
  let h40 := pos h (eq353 r) rfl
  let h41 := pos h (eq354 r) rfl
  let h42 := pos h (eq968 r) rfl
  let h43 := pos h (eq969 r) rfl
  let h44 := pos h (eq488 r) rfl
  let h45 := pos h (eq489 r) rfl
  fourTest r.q 1 6 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_8_up r 1 h4 h5 h6 h7)
    (cut1_2_8_6p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 2 h12 h13 h14 h15 h16)
    (cut6_1_z_8p r 1 h17 h18 h19)
    (cut6_2_z_up r 1 6 h20 h21 h22 h23)
    (cut6_8_z_up r 1 2 h24 h25 h26)
    (cut2_1_6_8p r h27 h28 h29 h30)
    (cut2_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut2_8_6_up r 2 h36 h37 h38 h39)
    (cut8_1_z_up r 2 8 h40 h41)
    (cut8_6_z_up r 2 1 h42 h43)
    (cut8_2_z_up r 2 6 h44 h45)

theorem seed14424 (r : Model) : Yes (asgn r) (seeds 14424) :=
  moveClause r 14424 (sparseMask 0x550218021c021e022202920294029802d402f90326032a032c033003a003a203a403a603e2071007120714071807260728072a072c072e079e0918091a091c091e09200926092a092c092e095c095e09600a2b0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq406 r) rfl
  let h10 := pos h (eq407 r) rfl
  let h11 := pos h (eq409 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq331 r) rfl
  let h19 := pos h (eq333 r) rfl
  let h20 := pos h (eq465 r) rfl
  let h21 := pos h (eq466 r) rfl
  let h22 := pos h (eq467 r) rfl
  let h23 := pos h (eq468 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1200 r) rfl
  let h26 := pos h (eq1201 r) rfl
  let h27 := pos h (eq269 r) rfl
  let h28 := pos h (eq271 r) rfl
  let h29 := pos h (eq272 r) rfl
  let h30 := pos h (eq274 r) rfl
  let h31 := pos h (eq916 r) rfl
  let h32 := pos h (eq917 r) rfl
  let h33 := pos h (eq918 r) rfl
  let h34 := pos h (eq919 r) rfl
  let h35 := pos h (eq920 r) rfl
  let h36 := pos h (eq1172 r) rfl
  let h37 := pos h (eq1174 r) rfl
  let h38 := pos h (eq1175 r) rfl
  let h39 := pos h (eq1176 r) rfl
  let h40 := pos h (eq363 r) rfl
  let h41 := pos h (eq976 r) rfl
  let h42 := pos h (eq498 r) rfl
  fourTest r.q 1 6 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_9_up r 1 h4 h5 h6 h7)
    (cut1_2_9_6p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 2 h12 h13 h14 h15 h16)
    (cut6_1_z_9p r 1 h17 h18 h19)
    (cut6_2_z_up r 1 6 h20 h21 h22 h23)
    (cut6_9_z_up r 1 2 h24 h25 h26)
    (cut2_1_6_9p r h27 h28 h29 h30)
    (cut2_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut2_9_6_up r 2 h36 h37 h38 h39)
    (cut9_1_z_up r 2 9 h40)
    (cut9_6_z_up r 2 1 h41)
    (cut9_2_z_up r 2 6 h42)

theorem seed14425 (r : Model) : Yes (asgn r) (seeds 14425) :=
  moveClause r 14425 (sparseMask 0x5f0218021c021e022002920294029602f90326032a032c032e03a003a203a403a6071007120714071607260728072a072c072e0988098a098c098e099009940998099a099c09c209c409c60a2b0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq908 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq406 r) rfl
  let h10 := pos h (eq407 r) rfl
  let h11 := pos h (eq408 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq331 r) rfl
  let h19 := pos h (eq332 r) rfl
  let h20 := pos h (eq465 r) rfl
  let h21 := pos h (eq466 r) rfl
  let h22 := pos h (eq467 r) rfl
  let h23 := pos h (eq468 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1251 r) rfl
  let h26 := pos h (eq1252 r) rfl
  let h27 := pos h (eq269 r) rfl
  let h28 := pos h (eq271 r) rfl
  let h29 := pos h (eq272 r) rfl
  let h30 := pos h (eq273 r) rfl
  let h31 := pos h (eq916 r) rfl
  let h32 := pos h (eq917 r) rfl
  let h33 := pos h (eq918 r) rfl
  let h34 := pos h (eq919 r) rfl
  let h35 := pos h (eq920 r) rfl
  let h36 := pos h (eq1227 r) rfl
  let h37 := pos h (eq1229 r) rfl
  let h38 := pos h (eq1230 r) rfl
  let h39 := pos h (eq1231 r) rfl
  fourTest r.q 1 6 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_10_up r 1 h4 h5 h6 h7)
    (cut1_2_10_6p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 2 h12 h13 h14 h15 h16)
    (cut6_1_z_10p r 1 h17 h18 h19)
    (cut6_2_z_up r 1 6 h20 h21 h22 h23)
    (cut6_10_z_up r 1 2 h24 h25 h26)
    (cut2_1_6_10p r h27 h28 h29 h30)
    (cut2_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut2_10_6_up r 2 h36 h37 h38 h39)
    (cut10_1_z_up r 2 10)
    (cut10_6_z_up r 2 1)
    (cut10_2_z_up r 2 6)

theorem seed14426 (r : Model) : Yes (asgn r) (seeds 14426) :=
  moveClause r 14426 (sparseMask 0x41023a02400242024402940296029802aa02ac02ae04070434043a043c043e04a804aa04ac04ae04c004c204c40710071407160718073c073e074007420744077c077e078007d607d807da07dc07de07fe0802080408060838083a083c0a2b0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq907 r) rfl
  let h6 := pos h (eq908 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq542 r) rfl
  let h10 := pos h (eq543 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq331 r) rfl
  let h18 := pos h (eq332 r) rfl
  let h19 := pos h (eq333 r) rfl
  let h20 := pos h (eq597 r) rfl
  let h21 := pos h (eq598 r) rfl
  let h22 := pos h (eq599 r) rfl
  let h23 := pos h (eq600 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq286 r) rfl
  let h28 := pos h (eq289 r) rfl
  let h29 := pos h (eq290 r) rfl
  let h30 := pos h (eq291 r) rfl
  let h31 := pos h (eq927 r) rfl
  let h32 := pos h (eq928 r) rfl
  let h33 := pos h (eq929 r) rfl
  let h34 := pos h (eq930 r) rfl
  let h35 := pos h (eq931 r) rfl
  let h36 := pos h (eq1024 r) rfl
  let h37 := pos h (eq1026 r) rfl
  let h38 := pos h (eq1027 r) rfl
  let h39 := pos h (eq1028 r) rfl
  let h40 := pos h (eq342 r) rfl
  let h41 := pos h (eq343 r) rfl
  let h42 := pos h (eq344 r) rfl
  let h43 := pos h (eq959 r) rfl
  let h44 := pos h (eq960 r) rfl
  let h45 := pos h (eq961 r) rfl
  let h46 := pos h (eq609 r) rfl
  let h47 := pos h (eq610 r) rfl
  let h48 := pos h (eq611 r) rfl
  fourTest r.q 1 6 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_7_up r 1 h4 h5 h6 h7)
    (cut1_3_7_6p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 3 h12 h13 h14 h15 h16)
    (cut6_1_z_7p r 1 h17 h18 h19)
    (cut6_3_z_up r 1 6 h20 h21 h22 h23)
    (cut6_7_z_up r 1 3 h24 h25 h26)
    (cut3_1_6_7p r h27 h28 h29 h30)
    (cut3_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut3_7_6_up r 3 h36 h37 h38 h39)
    (cut7_1_z_up r 3 7 h40 h41 h42)
    (cut7_6_z_up r 3 1 h43 h44 h45)
    (cut7_3_z_up r 3 6 h46 h47 h48)

theorem seed14427 (r : Model) : Yes (asgn r) (seeds 14427) :=
  moveClause r 14427 (sparseMask 0x4b023a023e0242024402920296029802c002c2040704340438043c043e04a804aa04ac04ae04d604d80710071207160718073c073e074007420744078e079008860888088a088c088e08aa08ae08b008b208de08e008e20a2b0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq908 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq541 r) rfl
  let h10 := pos h (eq543 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq332 r) rfl
  let h19 := pos h (eq333 r) rfl
  let h20 := pos h (eq597 r) rfl
  let h21 := pos h (eq598 r) rfl
  let h22 := pos h (eq599 r) rfl
  let h23 := pos h (eq600 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq286 r) rfl
  let h28 := pos h (eq288 r) rfl
  let h29 := pos h (eq290 r) rfl
  let h30 := pos h (eq291 r) rfl
  let h31 := pos h (eq927 r) rfl
  let h32 := pos h (eq928 r) rfl
  let h33 := pos h (eq929 r) rfl
  let h34 := pos h (eq930 r) rfl
  let h35 := pos h (eq931 r) rfl
  let h36 := pos h (eq1110 r) rfl
  let h37 := pos h (eq1112 r) rfl
  let h38 := pos h (eq1113 r) rfl
  let h39 := pos h (eq1114 r) rfl
  let h40 := pos h (eq353 r) rfl
  let h41 := pos h (eq354 r) rfl
  let h42 := pos h (eq968 r) rfl
  let h43 := pos h (eq969 r) rfl
  let h44 := pos h (eq620 r) rfl
  let h45 := pos h (eq621 r) rfl
  fourTest r.q 1 6 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_8_up r 1 h4 h5 h6 h7)
    (cut1_3_8_6p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut6_1_z_8p r 1 h17 h18 h19)
    (cut6_3_z_up r 1 6 h20 h21 h22 h23)
    (cut6_8_z_up r 1 3 h24 h25 h26)
    (cut3_1_6_8p r h27 h28 h29 h30)
    (cut3_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut3_8_6_up r 3 h36 h37 h38 h39)
    (cut8_1_z_up r 3 8 h40 h41)
    (cut8_6_z_up r 3 1 h42 h43)
    (cut8_3_z_up r 3 6 h44 h45)

theorem seed14428 (r : Model) : Yes (asgn r) (seeds 14428) :=
  moveClause r 14428 (sparseMask 0x55023a023e0240024402920294029802d4040704340438043a043e04a804aa04ac04ae04ea0710071207140718073c073e074007420744079e0918091a091c091e092009340938093a093c095c095e09600a2b0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq541 r) rfl
  let h10 := pos h (eq542 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq331 r) rfl
  let h19 := pos h (eq333 r) rfl
  let h20 := pos h (eq597 r) rfl
  let h21 := pos h (eq598 r) rfl
  let h22 := pos h (eq599 r) rfl
  let h23 := pos h (eq600 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1200 r) rfl
  let h26 := pos h (eq1201 r) rfl
  let h27 := pos h (eq286 r) rfl
  let h28 := pos h (eq288 r) rfl
  let h29 := pos h (eq289 r) rfl
  let h30 := pos h (eq291 r) rfl
  let h31 := pos h (eq927 r) rfl
  let h32 := pos h (eq928 r) rfl
  let h33 := pos h (eq929 r) rfl
  let h34 := pos h (eq930 r) rfl
  let h35 := pos h (eq931 r) rfl
  let h36 := pos h (eq1179 r) rfl
  let h37 := pos h (eq1181 r) rfl
  let h38 := pos h (eq1182 r) rfl
  let h39 := pos h (eq1183 r) rfl
  let h40 := pos h (eq363 r) rfl
  let h41 := pos h (eq976 r) rfl
  let h42 := pos h (eq630 r) rfl
  fourTest r.q 1 6 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_9_up r 1 h4 h5 h6 h7)
    (cut1_3_9_6p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut6_1_z_9p r 1 h17 h18 h19)
    (cut6_3_z_up r 1 6 h20 h21 h22 h23)
    (cut6_9_z_up r 1 3 h24 h25 h26)
    (cut3_1_6_9p r h27 h28 h29 h30)
    (cut3_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut3_9_6_up r 3 h36 h37 h38 h39)
    (cut9_1_z_up r 3 9 h40)
    (cut9_6_z_up r 3 1 h41)
    (cut9_3_z_up r 3 6 h42)

theorem seed14429 (r : Model) : Yes (asgn r) (seeds 14429) :=
  moveClause r 14429 (sparseMask 0x5f023a023e02400242029202940296040704340438043a043c04a804aa04ac04ae0710071207140716073c073e0740074207440988098a098c098e099009a009a409a609a809c209c409c60a2b0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq908 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq541 r) rfl
  let h10 := pos h (eq542 r) rfl
  let h11 := pos h (eq543 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq331 r) rfl
  let h19 := pos h (eq332 r) rfl
  let h20 := pos h (eq597 r) rfl
  let h21 := pos h (eq598 r) rfl
  let h22 := pos h (eq599 r) rfl
  let h23 := pos h (eq600 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1251 r) rfl
  let h26 := pos h (eq1252 r) rfl
  let h27 := pos h (eq286 r) rfl
  let h28 := pos h (eq288 r) rfl
  let h29 := pos h (eq289 r) rfl
  let h30 := pos h (eq290 r) rfl
  let h31 := pos h (eq927 r) rfl
  let h32 := pos h (eq928 r) rfl
  let h33 := pos h (eq929 r) rfl
  let h34 := pos h (eq930 r) rfl
  let h35 := pos h (eq931 r) rfl
  let h36 := pos h (eq1233 r) rfl
  let h37 := pos h (eq1235 r) rfl
  let h38 := pos h (eq1236 r) rfl
  let h39 := pos h (eq1237 r) rfl
  fourTest r.q 1 6 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_10_up r 1 h4 h5 h6 h7)
    (cut1_3_10_6p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 3 h12 h13 h14 h15 h16)
    (cut6_1_z_10p r 1 h17 h18 h19)
    (cut6_3_z_up r 1 6 h20 h21 h22 h23)
    (cut6_10_z_up r 1 3 h24 h25 h26)
    (cut3_1_6_10p r h27 h28 h29 h30)
    (cut3_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut3_10_6_up r 3 h36 h37 h38 h39)
    (cut10_1_z_up r 3 10)
    (cut10_6_z_up r 3 1)
    (cut10_3_z_up r 3 6)

theorem seed14430 (r : Model) : Yes (asgn r) (seeds 14430) :=
  moveClause r 14430 (sparseMask 0x41025c02620264026602940296029802aa02ac02ae050f053c05420544054605aa05ac05ae05b005c205c405c607100714071607180752075407560758075a077c077e078007d607d807da07dc07de081208160818081a0838083a083c0a2b0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq907 r) rfl
  let h6 := pos h (eq908 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq674 r) rfl
  let h10 := pos h (eq675 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq331 r) rfl
  let h18 := pos h (eq332 r) rfl
  let h19 := pos h (eq333 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq727 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq303 r) rfl
  let h28 := pos h (eq306 r) rfl
  let h29 := pos h (eq307 r) rfl
  let h30 := pos h (eq308 r) rfl
  let h31 := pos h (eq938 r) rfl
  let h32 := pos h (eq939 r) rfl
  let h33 := pos h (eq940 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq1034 r) rfl
  let h37 := pos h (eq1036 r) rfl
  let h38 := pos h (eq1037 r) rfl
  let h39 := pos h (eq1038 r) rfl
  let h40 := pos h (eq342 r) rfl
  let h41 := pos h (eq343 r) rfl
  let h42 := pos h (eq344 r) rfl
  let h43 := pos h (eq959 r) rfl
  let h44 := pos h (eq960 r) rfl
  let h45 := pos h (eq961 r) rfl
  let h46 := pos h (eq738 r) rfl
  let h47 := pos h (eq739 r) rfl
  let h48 := pos h (eq740 r) rfl
  fourTest r.q 1 6 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_7_up r 1 h4 h5 h6 h7)
    (cut1_4_7_6p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 4 h12 h13 h14 h15 h16)
    (cut6_1_z_7p r 1 h17 h18 h19)
    (cut6_4_z_up r 1 6 h20 h21 h22 h23)
    (cut6_7_z_up r 1 4 h24 h25 h26)
    (cut4_1_6_7p r h27 h28 h29 h30)
    (cut4_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut4_7_6_up r 4 h36 h37 h38 h39)
    (cut7_1_z_up r 4 7 h40 h41 h42)
    (cut7_6_z_up r 4 1 h43 h44 h45)
    (cut7_4_z_up r 4 6 h46 h47 h48)

theorem seed14431 (r : Model) : Yes (asgn r) (seeds 14431) :=
  moveClause r 14431 (sparseMask 0x4b025c02600264026602920296029802c002c2050f053c05400544054605aa05ac05ae05b005d805da07100712071607180752075407560758075a078e079008860888088a088c088e08bc08c008c208c408de08e008e20a2b0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq908 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq673 r) rfl
  let h10 := pos h (eq675 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq332 r) rfl
  let h19 := pos h (eq333 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq727 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq303 r) rfl
  let h28 := pos h (eq305 r) rfl
  let h29 := pos h (eq307 r) rfl
  let h30 := pos h (eq308 r) rfl
  let h31 := pos h (eq938 r) rfl
  let h32 := pos h (eq939 r) rfl
  let h33 := pos h (eq940 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq1119 r) rfl
  let h37 := pos h (eq1121 r) rfl
  let h38 := pos h (eq1122 r) rfl
  let h39 := pos h (eq1123 r) rfl
  let h40 := pos h (eq353 r) rfl
  let h41 := pos h (eq354 r) rfl
  let h42 := pos h (eq968 r) rfl
  let h43 := pos h (eq969 r) rfl
  let h44 := pos h (eq749 r) rfl
  let h45 := pos h (eq750 r) rfl
  fourTest r.q 1 6 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_8_up r 1 h4 h5 h6 h7)
    (cut1_4_8_6p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut6_1_z_8p r 1 h17 h18 h19)
    (cut6_4_z_up r 1 6 h20 h21 h22 h23)
    (cut6_8_z_up r 1 4 h24 h25 h26)
    (cut4_1_6_8p r h27 h28 h29 h30)
    (cut4_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut4_8_6_up r 4 h36 h37 h38 h39)
    (cut8_1_z_up r 4 8 h40 h41)
    (cut8_6_z_up r 4 1 h42 h43)
    (cut8_4_z_up r 4 6 h44 h45)

theorem seed14432 (r : Model) : Yes (asgn r) (seeds 14432) :=
  moveClause r 14432 (sparseMask 0x55025c02600262026602920294029802d4050f053c05400542054605aa05ac05ae05b005ec07100712071407180752075407560758075a079e0918091a091c091e0920094209460948094a095c095e09600a2b0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq673 r) rfl
  let h10 := pos h (eq674 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq331 r) rfl
  let h19 := pos h (eq333 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq727 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1200 r) rfl
  let h26 := pos h (eq1201 r) rfl
  let h27 := pos h (eq303 r) rfl
  let h28 := pos h (eq305 r) rfl
  let h29 := pos h (eq306 r) rfl
  let h30 := pos h (eq308 r) rfl
  let h31 := pos h (eq938 r) rfl
  let h32 := pos h (eq939 r) rfl
  let h33 := pos h (eq940 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq1186 r) rfl
  let h37 := pos h (eq1188 r) rfl
  let h38 := pos h (eq1189 r) rfl
  let h39 := pos h (eq1190 r) rfl
  let h40 := pos h (eq363 r) rfl
  let h41 := pos h (eq976 r) rfl
  let h42 := pos h (eq759 r) rfl
  fourTest r.q 1 6 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_9_up r 1 h4 h5 h6 h7)
    (cut1_4_9_6p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut6_1_z_9p r 1 h17 h18 h19)
    (cut6_4_z_up r 1 6 h20 h21 h22 h23)
    (cut6_9_z_up r 1 4 h24 h25 h26)
    (cut4_1_6_9p r h27 h28 h29 h30)
    (cut4_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut4_9_6_up r 4 h36 h37 h38 h39)
    (cut9_1_z_up r 4 9 h40)
    (cut9_6_z_up r 4 1 h41)
    (cut9_4_z_up r 4 6 h42)

theorem seed14433 (r : Model) : Yes (asgn r) (seeds 14433) :=
  moveClause r 14433 (sparseMask 0x5f025c026002620264029202940296050f053c05400542054405aa05ac05ae05b007100712071407160752075407560758075a0988098a098c098e099009ac09b009b209b409c209c409c60a2b0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq908 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq673 r) rfl
  let h10 := pos h (eq674 r) rfl
  let h11 := pos h (eq675 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq331 r) rfl
  let h19 := pos h (eq332 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq727 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1251 r) rfl
  let h26 := pos h (eq1252 r) rfl
  let h27 := pos h (eq303 r) rfl
  let h28 := pos h (eq305 r) rfl
  let h29 := pos h (eq306 r) rfl
  let h30 := pos h (eq307 r) rfl
  let h31 := pos h (eq938 r) rfl
  let h32 := pos h (eq939 r) rfl
  let h33 := pos h (eq940 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq1239 r) rfl
  let h37 := pos h (eq1241 r) rfl
  let h38 := pos h (eq1242 r) rfl
  let h39 := pos h (eq1243 r) rfl
  fourTest r.q 1 6 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_10_up r 1 h4 h5 h6 h7)
    (cut1_4_10_6p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut6_1_z_10p r 1 h17 h18 h19)
    (cut6_4_z_up r 1 6 h20 h21 h22 h23)
    (cut6_10_z_up r 1 4 h24 h25 h26)
    (cut4_1_6_10p r h27 h28 h29 h30)
    (cut4_6_z_up r 6 1 h31 h32 h33 h34 h35)
    (cut4_10_6_up r 4 h36 h37 h38 h39)
    (cut10_1_z_up r 4 10)
    (cut10_6_z_up r 4 1)
    (cut10_4_z_up r 4 6)

theorem seed14434 (r : Model) : Yes (asgn r) (seeds 14434) :=
  moveClause r 14434 (sparseMask 0x41027c027e028002940296029802aa02ac02ae06090638063a063c069406960698069a06aa06ac06ae07100714071607180768076a076c076e077c077e078007b107d807da07dc07de0828082a082c0838083a083c0a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq907 r) rfl
  let h6 := pos h (eq908 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq797 r) rfl
  let h9 := pos h (eq798 r) rfl
  let h10 := pos h (eq799 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1007 r) rfl
  let h14 := pos h (eq1008 r) rfl
  let h15 := pos h (eq331 r) rfl
  let h16 := pos h (eq332 r) rfl
  let h17 := pos h (eq333 r) rfl
  let h18 := pos h (eq843 r) rfl
  let h19 := pos h (eq844 r) rfl
  let h20 := pos h (eq845 r) rfl
  let h21 := pos h (eq846 r) rfl
  let h22 := pos h (eq1053 r) rfl
  let h23 := pos h (eq1054 r) rfl
  let h24 := pos h (eq1055 r) rfl
  let h25 := pos h (eq319 r) rfl
  let h26 := pos h (eq320 r) rfl
  let h27 := pos h (eq321 r) rfl
  let h28 := pos h (eq949 r) rfl
  let h29 := pos h (eq950 r) rfl
  let h30 := pos h (eq951 r) rfl
  let h31 := pos h (eq952 r) rfl
  let h32 := pos h (eq1045 r) rfl
  let h33 := pos h (eq1046 r) rfl
  let h34 := pos h (eq1047 r) rfl
  let h35 := pos h (eq342 r) rfl
  let h36 := pos h (eq343 r) rfl
  let h37 := pos h (eq344 r) rfl
  let h38 := pos h (eq959 r) rfl
  let h39 := pos h (eq960 r) rfl
  let h40 := pos h (eq961 r) rfl
  let h41 := pos h (eq854 r) rfl
  let h42 := pos h (eq855 r) rfl
  let h43 := pos h (eq856 r) rfl
  fourTest r.q 1 6 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_7_up r 1 h4 h5 h6 h7)
    (cut1_5_7_6p r h8 h9 h10)
    (cut1_7_z_5p r 7 h11 h12 h13 h14)
    (cut6_1_z_7p r 1 h15 h16 h17)
    (cut6_5_z_up r 1 6 h18 h19 h20 h21)
    (cut6_7_z_up r 1 5 h22 h23 h24)
    (cut5_1_6_7p r h25 h26 h27)
    (cut5_6_z_up r 6 1 h28 h29 h30 h31)
    (cut5_7_6_up r 5 h32 h33 h34)
    (cut7_1_z_up r 5 7 h35 h36 h37)
    (cut7_6_z_up r 5 1 h38 h39 h40)
    (cut7_5_z_up r 5 6 h41 h42 h43)

theorem seed14435 (r : Model) : Yes (asgn r) (seeds 14435) :=
  moveClause r 14435 (sparseMask 0x4b027a027e028002920296029802c002c206090636063a063c069406960698069a06be06c007100712071607180768076a076c076e078e079008650888088a088c088e08d008d208d408de08e008e20a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq908 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq796 r) rfl
  let h9 := pos h (eq798 r) rfl
  let h10 := pos h (eq799 r) rfl
  let h11 := pos h (eq1093 r) rfl
  let h12 := pos h (eq1094 r) rfl
  let h13 := pos h (eq1095 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq330 r) rfl
  let h16 := pos h (eq332 r) rfl
  let h17 := pos h (eq333 r) rfl
  let h18 := pos h (eq843 r) rfl
  let h19 := pos h (eq844 r) rfl
  let h20 := pos h (eq845 r) rfl
  let h21 := pos h (eq846 r) rfl
  let h22 := pos h (eq1136 r) rfl
  let h23 := pos h (eq1137 r) rfl
  let h24 := pos h (eq1138 r) rfl
  let h25 := pos h (eq318 r) rfl
  let h26 := pos h (eq320 r) rfl
  let h27 := pos h (eq321 r) rfl
  let h28 := pos h (eq949 r) rfl
  let h29 := pos h (eq950 r) rfl
  let h30 := pos h (eq951 r) rfl
  let h31 := pos h (eq952 r) rfl
  let h32 := pos h (eq1129 r) rfl
  let h33 := pos h (eq1130 r) rfl
  let h34 := pos h (eq1131 r) rfl
  let h35 := pos h (eq353 r) rfl
  let h36 := pos h (eq354 r) rfl
  let h37 := pos h (eq968 r) rfl
  let h38 := pos h (eq969 r) rfl
  let h39 := pos h (eq864 r) rfl
  let h40 := pos h (eq865 r) rfl
  fourTest r.q 1 6 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_8_up r 1 h4 h5 h6 h7)
    (cut1_5_8_6p r h8 h9 h10)
    (cut1_8_z_5p r 8 h11 h12 h13 h14)
    (cut6_1_z_8p r 1 h15 h16 h17)
    (cut6_5_z_up r 1 6 h18 h19 h20 h21)
    (cut6_8_z_up r 1 5 h22 h23 h24)
    (cut5_1_6_8p r h25 h26 h27)
    (cut5_6_z_up r 6 1 h28 h29 h30 h31)
    (cut5_8_6_up r 5 h32 h33 h34)
    (cut8_1_z_up r 5 8 h35 h36)
    (cut8_6_z_up r 5 1 h37 h38)
    (cut8_5_z_up r 5 6 h39 h40)

theorem seed14436 (r : Model) : Yes (asgn r) (seeds 14436) :=
  moveClause r 14436 (sparseMask 0x55027a027c028002920294029802d4060906360638063c069406960698069a06d007100712071407180768076a076c076e079e08fd091a091c091e0920095209540956095c095e09600a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq796 r) rfl
  let h9 := pos h (eq797 r) rfl
  let h10 := pos h (eq799 r) rfl
  let h11 := pos h (eq1166 r) rfl
  let h12 := pos h (eq1167 r) rfl
  let h13 := pos h (eq1168 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq330 r) rfl
  let h16 := pos h (eq331 r) rfl
  let h17 := pos h (eq333 r) rfl
  let h18 := pos h (eq843 r) rfl
  let h19 := pos h (eq844 r) rfl
  let h20 := pos h (eq845 r) rfl
  let h21 := pos h (eq846 r) rfl
  let h22 := pos h (eq1199 r) rfl
  let h23 := pos h (eq1200 r) rfl
  let h24 := pos h (eq1201 r) rfl
  let h25 := pos h (eq318 r) rfl
  let h26 := pos h (eq319 r) rfl
  let h27 := pos h (eq321 r) rfl
  let h28 := pos h (eq949 r) rfl
  let h29 := pos h (eq950 r) rfl
  let h30 := pos h (eq951 r) rfl
  let h31 := pos h (eq952 r) rfl
  let h32 := pos h (eq1194 r) rfl
  let h33 := pos h (eq1195 r) rfl
  let h34 := pos h (eq1196 r) rfl
  let h35 := pos h (eq363 r) rfl
  let h36 := pos h (eq976 r) rfl
  let h37 := pos h (eq873 r) rfl
  fourTest r.q 1 6 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_9_up r 1 h4 h5 h6 h7)
    (cut1_5_9_6p r h8 h9 h10)
    (cut1_9_z_5p r 9 h11 h12 h13 h14)
    (cut6_1_z_9p r 1 h15 h16 h17)
    (cut6_5_z_up r 1 6 h18 h19 h20 h21)
    (cut6_9_z_up r 1 5 h22 h23 h24)
    (cut5_1_6_9p r h25 h26 h27)
    (cut5_6_z_up r 6 1 h28 h29 h30 h31)
    (cut5_9_6_up r 5 h32 h33 h34)
    (cut9_1_z_up r 5 9 h35)
    (cut9_6_z_up r 5 1 h36)
    (cut9_5_z_up r 5 6 h37)

theorem seed14437 (r : Model) : Yes (asgn r) (seeds 14437) :=
  moveClause r 14437 (sparseMask 0x5f027a027c027e029202940296060906360638063a069406960698069a07100712071407160768076a076c076e0971098a098c098e099009ba09bc09be09c209c409c60a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq908 r) rfl
  let h8 := pos h (eq796 r) rfl
  let h9 := pos h (eq797 r) rfl
  let h10 := pos h (eq798 r) rfl
  let h11 := pos h (eq1222 r) rfl
  let h12 := pos h (eq1223 r) rfl
  let h13 := pos h (eq1224 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq330 r) rfl
  let h16 := pos h (eq331 r) rfl
  let h17 := pos h (eq332 r) rfl
  let h18 := pos h (eq843 r) rfl
  let h19 := pos h (eq844 r) rfl
  let h20 := pos h (eq845 r) rfl
  let h21 := pos h (eq846 r) rfl
  let h22 := pos h (eq1250 r) rfl
  let h23 := pos h (eq1251 r) rfl
  let h24 := pos h (eq1252 r) rfl
  let h25 := pos h (eq318 r) rfl
  let h26 := pos h (eq319 r) rfl
  let h27 := pos h (eq320 r) rfl
  let h28 := pos h (eq949 r) rfl
  let h29 := pos h (eq950 r) rfl
  let h30 := pos h (eq951 r) rfl
  let h31 := pos h (eq952 r) rfl
  let h32 := pos h (eq1246 r) rfl
  let h33 := pos h (eq1247 r) rfl
  let h34 := pos h (eq1248 r) rfl
  fourTest r.q 1 6 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_10_up r 1 h4 h5 h6 h7)
    (cut1_5_10_6p r h8 h9 h10)
    (cut1_10_z_5p r 10 h11 h12 h13 h14)
    (cut6_1_z_10p r 1 h15 h16 h17)
    (cut6_5_z_up r 1 6 h18 h19 h20 h21)
    (cut6_10_z_up r 1 5 h22 h23 h24)
    (cut5_1_6_10p r h25 h26 h27)
    (cut5_6_z_up r 6 1 h28 h29 h30 h31)
    (cut5_10_6_up r 5 h32 h33 h34)
    (cut10_1_z_up r 5 10)
    (cut10_6_z_up r 5 1)
    (cut10_5_z_up r 5 6)

theorem seed14438 (r : Model) : Yes (asgn r) (seeds 14438) :=
  moveClause r 14438 (sparseMask 0x4b02920296029802ac02ae02c002c20710071207160718077c077e0780078e079007b507d607dc07de0838083a083c0848084a086d08860888088c088e08e008e208ec08ee0a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq908 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1007 r) rfl
  let h10 := pos h (eq1008 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1093 r) rfl
  let h13 := pos h (eq1095 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq330 r) rfl
  let h16 := pos h (eq332 r) rfl
  let h17 := pos h (eq333 r) rfl
  let h18 := pos h (eq1053 r) rfl
  let h19 := pos h (eq1054 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1137 r) rfl
  let h22 := pos h (eq1138 r) rfl
  let h23 := pos h (eq343 r) rfl
  let h24 := pos h (eq344 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1143 r) rfl
  let h29 := pos h (eq1144 r) rfl
  let h30 := pos h (eq353 r) rfl
  let h31 := pos h (eq354 r) rfl
  let h32 := pos h (eq968 r) rfl
  let h33 := pos h (eq969 r) rfl
  let h34 := pos h (eq1061 r) rfl
  let h35 := pos h (eq1062 r) rfl
  fourTest r.q 1 6 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_8_up r 1 h4 h5 h6 h7)
    (cut1_7_8_6p r h8 h9 h10)
    (cut1_8_z_7p r 8 h11 h12 h13 h14)
    (cut6_1_z_8p r 1 h15 h16 h17)
    (cut6_7_z_up r 1 6 h18 h19 h20)
    (cut6_8_z_7p r 1 h21 h22)
    (cut7_1_z_8p r 6 h23 h24)
    (cut7_6_z_up r 6 1 h25 h26 h27)
    (cut7_8_z_up r 6 7 h28 h29)
    (cut8_1_z_up r 7 8 h30 h31)
    (cut8_6_z_up r 7 1 h32 h33)
    (cut8_7_z_up r 7 6 h34 h35)

theorem seed14439 (r : Model) : Yes (asgn r) (seeds 14439) :=
  moveClause r 14439 (sparseMask 0x5502920294029802aa02ae02d40710071207140718077c077e0780079e07b507d607da07de0838083a083c085609050918091a091e0920095e0960096609680a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1006 r) rfl
  let h10 := pos h (eq1008 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1166 r) rfl
  let h13 := pos h (eq1168 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq330 r) rfl
  let h16 := pos h (eq331 r) rfl
  let h17 := pos h (eq333 r) rfl
  let h18 := pos h (eq1053 r) rfl
  let h19 := pos h (eq1054 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1200 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq342 r) rfl
  let h24 := pos h (eq344 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1204 r) rfl
  let h29 := pos h (eq1205 r) rfl
  let h30 := pos h (eq363 r) rfl
  let h31 := pos h (eq976 r) rfl
  let h32 := pos h (eq1068 r) rfl
  fourTest r.q 1 6 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_9_up r 1 h4 h5 h6 h7)
    (cut1_7_9_6p r h8 h9 h10)
    (cut1_9_z_7p r 9 h11 h12 h13 h14)
    (cut6_1_z_9p r 1 h15 h16 h17)
    (cut6_7_z_up r 1 6 h18 h19 h20)
    (cut6_9_z_7p r 1 h21 h22)
    (cut7_1_z_9p r 6 h23 h24)
    (cut7_6_z_up r 6 1 h25 h26 h27)
    (cut7_9_z_up r 6 7 h28 h29)
    (cut9_1_z_up r 7 9 h30)
    (cut9_6_z_up r 7 1 h31)
    (cut9_7_z_up r 7 6 h32)

theorem seed14440 (r : Model) : Yes (asgn r) (seeds 14440) :=
  moveClause r 14440 (sparseMask 0x5f02920294029602aa02ac0710071207140716077c077e078007b507d607da07dc0838083a083c09790988098a098e099009c409c609ca09cc0a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq908 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1006 r) rfl
  let h10 := pos h (eq1007 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1222 r) rfl
  let h13 := pos h (eq1224 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq330 r) rfl
  let h16 := pos h (eq331 r) rfl
  let h17 := pos h (eq332 r) rfl
  let h18 := pos h (eq1053 r) rfl
  let h19 := pos h (eq1054 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1251 r) rfl
  let h22 := pos h (eq1252 r) rfl
  let h23 := pos h (eq342 r) rfl
  let h24 := pos h (eq343 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1254 r) rfl
  let h29 := pos h (eq1255 r) rfl
  fourTest r.q 1 6 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_10_up r 1 h4 h5 h6 h7)
    (cut1_7_10_6p r h8 h9 h10)
    (cut1_10_z_7p r 10 h11 h12 h13 h14)
    (cut6_1_z_10p r 1 h15 h16 h17)
    (cut6_7_z_up r 1 6 h18 h19 h20)
    (cut6_10_z_7p r 1 h21 h22)
    (cut7_1_z_10p r 6 h23 h24)
    (cut7_6_z_up r 6 1 h25 h26 h27)
    (cut7_10_z_up r 6 7 h28 h29)
    (cut10_1_z_up r 7 10)
    (cut10_6_z_up r 7 1)
    (cut10_7_z_up r 7 6)

theorem seed14441 (r : Model) : Yes (asgn r) (seeds 14441) :=
  moveClause r 14441 (sparseMask 0x5502920294029802c202d40710071207140718078e0790079e08690886088a088e08de08e008e208f609090918091a091c0920095c0960096e0a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq1092 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1096 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1166 r) rfl
  let h13 := pos h (eq1167 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq330 r) rfl
  let h16 := pos h (eq331 r) rfl
  let h17 := pos h (eq333 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1199 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq354 r) rfl
  let h24 := pos h (eq968 r) rfl
  let h25 := pos h (eq969 r) rfl
  let h26 := pos h (eq1208 r) rfl
  let h27 := pos h (eq363 r) rfl
  let h28 := pos h (eq976 r) rfl
  let h29 := pos h (eq1148 r) rfl
  fourTest r.q 1 6 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_9_up r 1 h4 h5 h6 h7)
    (cut1_8_9_6p r h8 h9 h10)
    (cut1_9_z_8p r 9 h11 h12 h13 h14)
    (cut6_1_z_9p r 1 h15 h16 h17)
    (cut6_8_z_up r 1 6 h18 h19 h20)
    (cut6_9_z_8p r 1 h21 h22)
    (cut8_1_z_9p r 6 h23)
    (cut8_6_z_up r 6 1 h24 h25)
    (cut8_9_z_up r 6 8 h26)
    (cut9_1_z_up r 8 9 h27)
    (cut9_6_z_up r 8 1 h28)
    (cut9_8_z_up r 8 6 h29)

theorem seed14442 (r : Model) : Yes (asgn r) (seeds 14442) :=
  moveClause r 14442 (sparseMask 0x5f02920294029602c00710071207140716078e079008690886088a088c08de08e008e2097d0988098a098c099009c209c609d00a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq908 r) rfl
  let h8 := pos h (eq1092 r) rfl
  let h9 := pos h (eq1094 r) rfl
  let h10 := pos h (eq1095 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1222 r) rfl
  let h13 := pos h (eq1223 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq330 r) rfl
  let h16 := pos h (eq331 r) rfl
  let h17 := pos h (eq332 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1252 r) rfl
  let h23 := pos h (eq353 r) rfl
  let h24 := pos h (eq968 r) rfl
  let h25 := pos h (eq969 r) rfl
  let h26 := pos h (eq1257 r) rfl
  fourTest r.q 1 6 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_10_up r 1 h4 h5 h6 h7)
    (cut1_8_10_6p r h8 h9 h10)
    (cut1_10_z_8p r 10 h11 h12 h13 h14)
    (cut6_1_z_10p r 1 h15 h16 h17)
    (cut6_8_z_up r 1 6 h18 h19 h20)
    (cut6_10_z_8p r 1 h21 h22)
    (cut8_1_z_10p r 6 h23)
    (cut8_6_z_up r 6 1 h24 h25)
    (cut8_10_z_up r 6 8 h26)
    (cut10_1_z_up r 8 10)
    (cut10_6_z_up r 8 1)
    (cut10_8_z_up r 8 6)

theorem seed14443 (r : Model) : Yes (asgn r) (seeds 14443) :=
  moveClause r 14443 (sparseMask 0x4b02920296029802c202d407100712071607180790079e087308860888088a088e08de08e208f609010918091c0920095c095e0960096e0a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq908 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq1165 r) rfl
  let h9 := pos h (eq1167 r) rfl
  let h10 := pos h (eq1169 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1093 r) rfl
  let h13 := pos h (eq1094 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq330 r) rfl
  let h16 := pos h (eq332 r) rfl
  let h17 := pos h (eq333 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1138 r) rfl
  let h23 := pos h (eq363 r) rfl
  let h24 := pos h (eq976 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq354 r) rfl
  let h27 := pos h (eq969 r) rfl
  let h28 := pos h (eq1208 r) rfl
  fourTest r.q 1 6 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_6_8_up r 1 h4 h5 h6 h7)
    (cut1_9_8_6p r h8 h9 h10)
    (cut1_8_z_9p r 8 h11 h12 h13 h14)
    (cut6_1_z_8p r 1 h15 h16 h17)
    (cut6_9_z_up r 1 6 h18 h19 h20)
    (cut6_8_z_9p r 1 h21 h22)
    (cut9_1_z_up r 6 8 h23)
    (cut9_6_z_up r 6 1 h24)
    (cut9_8_z_up r 6 9 h25)
    (cut8_1_9_up r 8 h26)
    (cut8_6_9_up r 1 h27)
    (cut8_9_z_up r 9 6 h28)

theorem seed14444 (r : Model) : Yes (asgn r) (seeds 14444) :=
  moveClause r 14444 (sparseMask 0x5f0292029402960710071207140716079e09010918091c091e095c095e096009810988098a098c098e09c209c40a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq908 r) rfl
  let h8 := pos h (eq1165 r) rfl
  let h9 := pos h (eq1167 r) rfl
  let h10 := pos h (eq1168 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1222 r) rfl
  let h13 := pos h (eq1223 r) rfl
  let h14 := pos h (eq1224 r) rfl
  let h15 := pos h (eq330 r) rfl
  let h16 := pos h (eq331 r) rfl
  let h17 := pos h (eq332 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1251 r) rfl
  let h23 := pos h (eq976 r) rfl
  fourTest r.q 1 6 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_6_10_up r 1 h4 h5 h6 h7)
    (cut1_9_10_6p r h8 h9 h10)
    (cut1_10_z_9p r 10 h11 h12 h13 h14)
    (cut6_1_z_10p r 1 h15 h16 h17)
    (cut6_9_z_up r 1 6 h18 h19 h20)
    (cut6_10_z_9p r 1 h21 h22)
    (cut9_1_z_10p r 6)
    (cut9_6_z_up r 6 1 h23)
    (cut9_10_z_up r 6 9)
    (cut10_1_z_up r 9 10)
    (cut10_6_z_up r 9 1)
    (cut10_9_z_up r 9 6)

theorem seed14445 (r : Model) : Yes (asgn r) (seeds 14445) :=
  moveClause r 14445 (sparseMask 0x4102940296029802aa02ac0710071407160718077c077e07c707d607d807da07dc0838083a09750988098e099009c209c409c609ca09cc0a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq907 r) rfl
  let h6 := pos h (eq908 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq1221 r) rfl
  let h9 := pos h (eq1224 r) rfl
  let h10 := pos h (eq1225 r) rfl
  let h11 := pos h (eq1004 r) rfl
  let h12 := pos h (eq1005 r) rfl
  let h13 := pos h (eq1006 r) rfl
  let h14 := pos h (eq1007 r) rfl
  let h15 := pos h (eq331 r) rfl
  let h16 := pos h (eq332 r) rfl
  let h17 := pos h (eq333 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1252 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1054 r) rfl
  let h23 := pos h (eq342 r) rfl
  let h24 := pos h (eq343 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq1254 r) rfl
  let h28 := pos h (eq1255 r) rfl
  fourTest r.q 1 6 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_6_7_up r 1 h4 h5 h6 h7)
    (cut1_10_7_6p r h8 h9 h10)
    (cut1_7_z_10p r 7 h11 h12 h13 h14)
    (cut6_1_z_7p r 1 h15 h16 h17)
    (cut6_10_z_up r 1 6 h18 h19 h20)
    (cut6_7_z_10p r 1 h21 h22)
    (cut10_1_z_up r 6 7)
    (cut10_6_z_up r 6 1)
    (cut10_7_z_up r 6 10)
    (cut7_1_10_up r 7 h23 h24)
    (cut7_6_10_up r 1 h25 h26)
    (cut7_10_z_up r 10 6 h27 h28)

theorem seed14446 (r : Model) : Yes (asgn r) (seeds 14446) :=
  moveClause r 14446 (sparseMask 0x4b02920296029802c00710071207160718078e087908860888088a088c08de08e009750988098c099009c209c409c609d00a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq908 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq1221 r) rfl
  let h9 := pos h (eq1223 r) rfl
  let h10 := pos h (eq1225 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1093 r) rfl
  let h13 := pos h (eq1094 r) rfl
  let h14 := pos h (eq1095 r) rfl
  let h15 := pos h (eq330 r) rfl
  let h16 := pos h (eq332 r) rfl
  let h17 := pos h (eq333 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1252 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1137 r) rfl
  let h23 := pos h (eq353 r) rfl
  let h24 := pos h (eq968 r) rfl
  let h25 := pos h (eq1257 r) rfl
  fourTest r.q 1 6 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_6_8_up r 1 h4 h5 h6 h7)
    (cut1_10_8_6p r h8 h9 h10)
    (cut1_8_z_10p r 8 h11 h12 h13 h14)
    (cut6_1_z_8p r 1 h15 h16 h17)
    (cut6_10_z_up r 1 6 h18 h19 h20)
    (cut6_8_z_10p r 1 h21 h22)
    (cut10_1_z_up r 6 8)
    (cut10_6_z_up r 6 1)
    (cut10_8_z_up r 6 10)
    (cut8_1_10_up r 8 h23)
    (cut8_6_10_up r 1 h24)
    (cut8_10_z_up r 10 6 h25)

theorem seed14447 (r : Model) : Yes (asgn r) (seeds 14447) :=
  moveClause r 14447 (sparseMask 0x550292029402980710071207140718090f0918091a091c091e095c095e09750988098c098e09c209c409c60a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1303 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq905 r) rfl
  let h5 := pos h (eq906 r) rfl
  let h6 := pos h (eq907 r) rfl
  let h7 := pos h (eq909 r) rfl
  let h8 := pos h (eq1221 r) rfl
  let h9 := pos h (eq1223 r) rfl
  let h10 := pos h (eq1224 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1166 r) rfl
  let h13 := pos h (eq1167 r) rfl
  let h14 := pos h (eq1168 r) rfl
  let h15 := pos h (eq330 r) rfl
  let h16 := pos h (eq331 r) rfl
  let h17 := pos h (eq333 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1252 r) rfl
  let h21 := pos h (eq1199 r) rfl
  let h22 := pos h (eq1200 r) rfl
  fourTest r.q 1 6 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_6_9_up r 1 h4 h5 h6 h7)
    (cut1_10_9_6p r h8 h9 h10)
    (cut1_9_z_10p r 9 h11 h12 h13 h14)
    (cut6_1_z_9p r 1 h15 h16 h17)
    (cut6_10_z_up r 1 6 h18 h19 h20)
    (cut6_9_z_10p r 1 h21 h22)
    (cut10_1_z_up r 6 9)
    (cut10_6_z_up r 6 1)
    (cut10_9_z_up r 6 10)
    (cut9_1_10_up r 9)
    (cut9_6_10_up r 1)
    (cut9_10_z_up r 10 6)

theorem seed14448 (r : Model) : Yes (asgn r) (seeds 14448) :=
  moveClause r 14448 (sparseMask 0x3600400047004b005e00680186018a018e01a601aa01e201e801fa020002ac02ae02c002c207b407b807be07c407ca07d607d807dc07de0848084a0868086c0876087c08860888088a088c088e08ec08ee0a370c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1007 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq28 r) rfl
  let h9 := pos h (eq33 r) rfl
  let h10 := pos h (eq48 r) rfl
  let h11 := pos h (eq53 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq344 r) rfl
  let h19 := pos h (eq196 r) rfl
  let h20 := pos h (eq198 r) rfl
  let h21 := pos h (eq200 r) rfl
  let h22 := pos h (eq1143 r) rfl
  let h23 := pos h (eq1144 r) rfl
  let h24 := pos h (eq242 r) rfl
  let h25 := pos h (eq245 r) rfl
  let h26 := pos h (eq254 r) rfl
  let h27 := pos h (eq257 r) rfl
  let h28 := pos h (eq987 r) rfl
  let h29 := pos h (eq989 r) rfl
  let h30 := pos h (eq992 r) rfl
  let h31 := pos h (eq995 r) rfl
  let h32 := pos h (eq998 r) rfl
  let h33 := pos h (eq1077 r) rfl
  let h34 := pos h (eq1079 r) rfl
  let h35 := pos h (eq1084 r) rfl
  let h36 := pos h (eq1087 r) rfl
  let h37 := pos h (eq353 r) rfl
  let h38 := pos h (eq354 r) rfl
  let h39 := pos h (eq1061 r) rfl
  let h40 := pos h (eq1062 r) rfl
  let h41 := pos h (eq212 r) rfl
  let h42 := pos h (eq214 r) rfl
  fourTest r.q 1 7 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_8_up r 1 h4 h5 h6 h7)
    (cut1_0_8_7p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 0 h12 h13 h14 h15 h16)
    (cut7_1_z_8p r 1 h17 h18)
    (cut7_0_z_up r 1 7 h19 h20 h21)
    (cut7_8_z_up r 1 0 h22 h23)
    (cut0_1_7_8p r h24 h25 h26 h27)
    (cut0_7_z_up r 7 1 h28 h29 h30 h31 h32)
    (cut0_8_7_up r 0 h33 h34 h35 h36)
    (cut8_1_z_up r 0 8 h37 h38)
    (cut8_7_z_up r 0 1 h39 h40)
    (cut8_0_z_up r 0 7 h41 h42)

theorem seed14449 (r : Model) : Yes (asgn r) (seeds 14449) :=
  moveClause r 14449 (sparseMask 0x36004000470054005500680186018a018e01c001e201e801f4020002aa02ae02d407b407b807be07c407ca07d607d807da07de085609000904090c09120918091a091c091e0920096609680a370c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq28 r) rfl
  let h9 := pos h (eq33 r) rfl
  let h10 := pos h (eq43 r) rfl
  let h11 := pos h (eq53 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq342 r) rfl
  let h18 := pos h (eq344 r) rfl
  let h19 := pos h (eq196 r) rfl
  let h20 := pos h (eq198 r) rfl
  let h21 := pos h (eq200 r) rfl
  let h22 := pos h (eq1204 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq242 r) rfl
  let h25 := pos h (eq245 r) rfl
  let h26 := pos h (eq251 r) rfl
  let h27 := pos h (eq257 r) rfl
  let h28 := pos h (eq987 r) rfl
  let h29 := pos h (eq989 r) rfl
  let h30 := pos h (eq992 r) rfl
  let h31 := pos h (eq995 r) rfl
  let h32 := pos h (eq998 r) rfl
  let h33 := pos h (eq1153 r) rfl
  let h34 := pos h (eq1155 r) rfl
  let h35 := pos h (eq1159 r) rfl
  let h36 := pos h (eq1162 r) rfl
  let h37 := pos h (eq363 r) rfl
  let h38 := pos h (eq1068 r) rfl
  let h39 := pos h (eq225 r) rfl
  fourTest r.q 1 7 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_9_up r 1 h4 h5 h6 h7)
    (cut1_0_9_7p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut7_1_z_9p r 1 h17 h18)
    (cut7_0_z_up r 1 7 h19 h20 h21)
    (cut7_9_z_up r 1 0 h22 h23)
    (cut0_1_7_9p r h24 h25 h26 h27)
    (cut0_7_z_up r 7 1 h28 h29 h30 h31 h32)
    (cut0_9_7_up r 0 h33 h34 h35 h36)
    (cut9_1_z_up r 0 9 h37)
    (cut9_7_z_up r 0 1 h38)
    (cut9_0_z_up r 0 7 h39)

theorem seed14450 (r : Model) : Yes (asgn r) (seeds 14450) :=
  moveClause r 14450 (sparseMask 0x36004000470054005e005f0186018a018e01e201e801f401fa02aa02ac07b407b807be07c407ca07d607d807da07dc09740978098009840988098a098c098e099009ca09cc0a370ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1007 r) rfl
  let h8 := pos h (eq28 r) rfl
  let h9 := pos h (eq33 r) rfl
  let h10 := pos h (eq43 r) rfl
  let h11 := pos h (eq48 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq342 r) rfl
  let h18 := pos h (eq343 r) rfl
  let h19 := pos h (eq196 r) rfl
  let h20 := pos h (eq198 r) rfl
  let h21 := pos h (eq200 r) rfl
  let h22 := pos h (eq1254 r) rfl
  let h23 := pos h (eq1255 r) rfl
  let h24 := pos h (eq242 r) rfl
  let h25 := pos h (eq245 r) rfl
  let h26 := pos h (eq251 r) rfl
  let h27 := pos h (eq254 r) rfl
  let h28 := pos h (eq987 r) rfl
  let h29 := pos h (eq989 r) rfl
  let h30 := pos h (eq992 r) rfl
  let h31 := pos h (eq995 r) rfl
  let h32 := pos h (eq998 r) rfl
  let h33 := pos h (eq1211 r) rfl
  let h34 := pos h (eq1213 r) rfl
  let h35 := pos h (eq1217 r) rfl
  let h36 := pos h (eq1219 r) rfl
  fourTest r.q 1 7 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_10_up r 1 h4 h5 h6 h7)
    (cut1_0_10_7p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 0 h12 h13 h14 h15 h16)
    (cut7_1_z_10p r 1 h17 h18)
    (cut7_0_z_up r 1 7 h19 h20 h21)
    (cut7_10_z_up r 1 0 h22 h23)
    (cut0_1_7_10p r h24 h25 h26 h27)
    (cut0_7_z_up r 7 1 h28 h29 h30 h31 h32)
    (cut0_10_7_up r 0 h33 h34 h35 h36)
    (cut10_1_z_up r 0 10)
    (cut10_7_z_up r 0 1)
    (cut10_0_z_up r 0 7)

theorem seed14451 (r : Model) : Yes (asgn r) (seeds 14451) :=
  moveClause r 14451 (sparseMask 0x550218021a021e022202aa02ae02d402ff03260328032c033003b803ba03bc03e207d607d807da07de07ea07ec07ee07f007f208560918091a091c091e092009260928092c092e096609680a370aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq405 r) rfl
  let h10 := pos h (eq407 r) rfl
  let h11 := pos h (eq409 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq342 r) rfl
  let h18 := pos h (eq344 r) rfl
  let h19 := pos h (eq477 r) rfl
  let h20 := pos h (eq478 r) rfl
  let h21 := pos h (eq479 r) rfl
  let h22 := pos h (eq1204 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq269 r) rfl
  let h25 := pos h (eq270 r) rfl
  let h26 := pos h (eq272 r) rfl
  let h27 := pos h (eq274 r) rfl
  let h28 := pos h (eq1014 r) rfl
  let h29 := pos h (eq1015 r) rfl
  let h30 := pos h (eq1016 r) rfl
  let h31 := pos h (eq1017 r) rfl
  let h32 := pos h (eq1018 r) rfl
  let h33 := pos h (eq1172 r) rfl
  let h34 := pos h (eq1173 r) rfl
  let h35 := pos h (eq1175 r) rfl
  let h36 := pos h (eq1176 r) rfl
  let h37 := pos h (eq363 r) rfl
  let h38 := pos h (eq1068 r) rfl
  let h39 := pos h (eq498 r) rfl
  fourTest r.q 1 7 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_9_up r 1 h4 h5 h6 h7)
    (cut1_2_9_7p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 2 h12 h13 h14 h15 h16)
    (cut7_1_z_9p r 1 h17 h18)
    (cut7_2_z_up r 1 7 h19 h20 h21)
    (cut7_9_z_up r 1 2 h22 h23)
    (cut2_1_7_9p r h24 h25 h26 h27)
    (cut2_7_z_up r 7 1 h28 h29 h30 h31 h32)
    (cut2_9_7_up r 2 h33 h34 h35 h36)
    (cut9_1_z_up r 2 9 h37)
    (cut9_7_z_up r 2 1 h38)
    (cut9_2_z_up r 2 7 h39)

theorem seed14452 (r : Model) : Yes (asgn r) (seeds 14452) :=
  moveClause r 14452 (sparseMask 0x5f0218021a021e022002aa02ac02ff03260328032c032e03b803ba03bc07d607d807da07dc07ea07ec07ee07f007f20988098a098c098e099009940996099a099c09ca09cc0a370ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1007 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq405 r) rfl
  let h10 := pos h (eq407 r) rfl
  let h11 := pos h (eq408 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq342 r) rfl
  let h18 := pos h (eq343 r) rfl
  let h19 := pos h (eq477 r) rfl
  let h20 := pos h (eq478 r) rfl
  let h21 := pos h (eq479 r) rfl
  let h22 := pos h (eq1254 r) rfl
  let h23 := pos h (eq1255 r) rfl
  let h24 := pos h (eq269 r) rfl
  let h25 := pos h (eq270 r) rfl
  let h26 := pos h (eq272 r) rfl
  let h27 := pos h (eq273 r) rfl
  let h28 := pos h (eq1014 r) rfl
  let h29 := pos h (eq1015 r) rfl
  let h30 := pos h (eq1016 r) rfl
  let h31 := pos h (eq1017 r) rfl
  let h32 := pos h (eq1018 r) rfl
  let h33 := pos h (eq1227 r) rfl
  let h34 := pos h (eq1228 r) rfl
  let h35 := pos h (eq1230 r) rfl
  let h36 := pos h (eq1231 r) rfl
  fourTest r.q 1 7 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_10_up r 1 h4 h5 h6 h7)
    (cut1_2_10_7p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 2 h12 h13 h14 h15 h16)
    (cut7_1_z_10p r 1 h17 h18)
    (cut7_2_z_up r 1 7 h19 h20 h21)
    (cut7_10_z_up r 1 2 h22 h23)
    (cut2_1_7_10p r h24 h25 h26 h27)
    (cut2_7_z_up r 7 1 h28 h29 h30 h31 h32)
    (cut2_10_7_up r 2 h33 h34 h35 h36)
    (cut10_1_z_up r 2 10)
    (cut10_7_z_up r 2 1)
    (cut10_2_z_up r 2 7)

theorem seed14453 (r : Model) : Yes (asgn r) (seeds 14453) :=
  moveClause r 14453 (sparseMask 0x4b023a023c0242024402ac02ae02c002c2040d04340436043c043e04c004c204c404d604d807d607d807dc07de07fe08000802080408060848084a08860888088a088c088e08aa08ac08b008b208ec08ee0a370b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1007 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq543 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq344 r) rfl
  let h19 := pos h (eq609 r) rfl
  let h20 := pos h (eq610 r) rfl
  let h21 := pos h (eq611 r) rfl
  let h22 := pos h (eq1143 r) rfl
  let h23 := pos h (eq1144 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq290 r) rfl
  let h27 := pos h (eq291 r) rfl
  let h28 := pos h (eq1024 r) rfl
  let h29 := pos h (eq1025 r) rfl
  let h30 := pos h (eq1026 r) rfl
  let h31 := pos h (eq1027 r) rfl
  let h32 := pos h (eq1028 r) rfl
  let h33 := pos h (eq1110 r) rfl
  let h34 := pos h (eq1111 r) rfl
  let h35 := pos h (eq1113 r) rfl
  let h36 := pos h (eq1114 r) rfl
  let h37 := pos h (eq353 r) rfl
  let h38 := pos h (eq354 r) rfl
  let h39 := pos h (eq1061 r) rfl
  let h40 := pos h (eq1062 r) rfl
  let h41 := pos h (eq620 r) rfl
  let h42 := pos h (eq621 r) rfl
  fourTest r.q 1 7 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_8_up r 1 h4 h5 h6 h7)
    (cut1_3_8_7p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut7_1_z_8p r 1 h17 h18)
    (cut7_3_z_up r 1 7 h19 h20 h21)
    (cut7_8_z_up r 1 3 h22 h23)
    (cut3_1_7_8p r h24 h25 h26 h27)
    (cut3_7_z_up r 7 1 h28 h29 h30 h31 h32)
    (cut3_8_7_up r 3 h33 h34 h35 h36)
    (cut8_1_z_up r 3 8 h37 h38)
    (cut8_7_z_up r 3 1 h39 h40)
    (cut8_3_z_up r 3 7 h41 h42)

theorem seed14454 (r : Model) : Yes (asgn r) (seeds 14454) :=
  moveClause r 14454 (sparseMask 0x55023a023c0240024402aa02ae02d4040d04340436043a043e04c004c204c404ea07d607d807da07de07fe080008020804080608560918091a091c091e092009340936093a093c096609680a370b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq542 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq342 r) rfl
  let h18 := pos h (eq344 r) rfl
  let h19 := pos h (eq609 r) rfl
  let h20 := pos h (eq610 r) rfl
  let h21 := pos h (eq611 r) rfl
  let h22 := pos h (eq1204 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq289 r) rfl
  let h27 := pos h (eq291 r) rfl
  let h28 := pos h (eq1024 r) rfl
  let h29 := pos h (eq1025 r) rfl
  let h30 := pos h (eq1026 r) rfl
  let h31 := pos h (eq1027 r) rfl
  let h32 := pos h (eq1028 r) rfl
  let h33 := pos h (eq1179 r) rfl
  let h34 := pos h (eq1180 r) rfl
  let h35 := pos h (eq1182 r) rfl
  let h36 := pos h (eq1183 r) rfl
  let h37 := pos h (eq363 r) rfl
  let h38 := pos h (eq1068 r) rfl
  let h39 := pos h (eq630 r) rfl
  fourTest r.q 1 7 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_9_up r 1 h4 h5 h6 h7)
    (cut1_3_9_7p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut7_1_z_9p r 1 h17 h18)
    (cut7_3_z_up r 1 7 h19 h20 h21)
    (cut7_9_z_up r 1 3 h22 h23)
    (cut3_1_7_9p r h24 h25 h26 h27)
    (cut3_7_z_up r 7 1 h28 h29 h30 h31 h32)
    (cut3_9_7_up r 3 h33 h34 h35 h36)
    (cut9_1_z_up r 3 9 h37)
    (cut9_7_z_up r 3 1 h38)
    (cut9_3_z_up r 3 7 h39)

theorem seed14455 (r : Model) : Yes (asgn r) (seeds 14455) :=
  moveClause r 14455 (sparseMask 0x5f023a023c0240024202aa02ac040d04340436043a043c04c004c204c407d607d807da07dc07fe08000802080408060988098a098c098e099009a009a209a609a809ca09cc0a370b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1007 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq542 r) rfl
  let h11 := pos h (eq543 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq342 r) rfl
  let h18 := pos h (eq343 r) rfl
  let h19 := pos h (eq609 r) rfl
  let h20 := pos h (eq610 r) rfl
  let h21 := pos h (eq611 r) rfl
  let h22 := pos h (eq1254 r) rfl
  let h23 := pos h (eq1255 r) rfl
  let h24 := pos h (eq286 r) rfl
  let h25 := pos h (eq287 r) rfl
  let h26 := pos h (eq289 r) rfl
  let h27 := pos h (eq290 r) rfl
  let h28 := pos h (eq1024 r) rfl
  let h29 := pos h (eq1025 r) rfl
  let h30 := pos h (eq1026 r) rfl
  let h31 := pos h (eq1027 r) rfl
  let h32 := pos h (eq1028 r) rfl
  let h33 := pos h (eq1233 r) rfl
  let h34 := pos h (eq1234 r) rfl
  let h35 := pos h (eq1236 r) rfl
  let h36 := pos h (eq1237 r) rfl
  fourTest r.q 1 7 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_10_up r 1 h4 h5 h6 h7)
    (cut1_3_10_7p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 3 h12 h13 h14 h15 h16)
    (cut7_1_z_10p r 1 h17 h18)
    (cut7_3_z_up r 1 7 h19 h20 h21)
    (cut7_10_z_up r 1 3 h22 h23)
    (cut3_1_7_10p r h24 h25 h26 h27)
    (cut3_7_z_up r 7 1 h28 h29 h30 h31 h32)
    (cut3_10_7_up r 3 h33 h34 h35 h36)
    (cut10_1_z_up r 3 10)
    (cut10_7_z_up r 3 1)
    (cut10_3_z_up r 3 7)

theorem seed14456 (r : Model) : Yes (asgn r) (seeds 14456) :=
  moveClause r 14456 (sparseMask 0x4b025c025e0264026602ac02ae02c002c20515053c053e0544054605c205c405c605d805da07d607d807dc07de0812081408160818081a0848084a08860888088a088c088e08bc08be08c208c408ec08ee0a370b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1007 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq675 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq344 r) rfl
  let h19 := pos h (eq738 r) rfl
  let h20 := pos h (eq739 r) rfl
  let h21 := pos h (eq740 r) rfl
  let h22 := pos h (eq1143 r) rfl
  let h23 := pos h (eq1144 r) rfl
  let h24 := pos h (eq303 r) rfl
  let h25 := pos h (eq304 r) rfl
  let h26 := pos h (eq307 r) rfl
  let h27 := pos h (eq308 r) rfl
  let h28 := pos h (eq1034 r) rfl
  let h29 := pos h (eq1035 r) rfl
  let h30 := pos h (eq1036 r) rfl
  let h31 := pos h (eq1037 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq1119 r) rfl
  let h34 := pos h (eq1120 r) rfl
  let h35 := pos h (eq1122 r) rfl
  let h36 := pos h (eq1123 r) rfl
  let h37 := pos h (eq353 r) rfl
  let h38 := pos h (eq354 r) rfl
  let h39 := pos h (eq1061 r) rfl
  let h40 := pos h (eq1062 r) rfl
  let h41 := pos h (eq749 r) rfl
  let h42 := pos h (eq750 r) rfl
  fourTest r.q 1 7 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_8_up r 1 h4 h5 h6 h7)
    (cut1_4_8_7p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut7_1_z_8p r 1 h17 h18)
    (cut7_4_z_up r 1 7 h19 h20 h21)
    (cut7_8_z_up r 1 4 h22 h23)
    (cut4_1_7_8p r h24 h25 h26 h27)
    (cut4_7_z_up r 7 1 h28 h29 h30 h31 h32)
    (cut4_8_7_up r 4 h33 h34 h35 h36)
    (cut8_1_z_up r 4 8 h37 h38)
    (cut8_7_z_up r 4 1 h39 h40)
    (cut8_4_z_up r 4 7 h41 h42)

theorem seed14457 (r : Model) : Yes (asgn r) (seeds 14457) :=
  moveClause r 14457 (sparseMask 0x55025c025e0262026602aa02ae02d40515053c053e0542054605c205c405c605ec07d607d807da07de0812081408160818081a08560918091a091c091e0920094209440948094a096609680a370b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq674 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq342 r) rfl
  let h18 := pos h (eq344 r) rfl
  let h19 := pos h (eq738 r) rfl
  let h20 := pos h (eq739 r) rfl
  let h21 := pos h (eq740 r) rfl
  let h22 := pos h (eq1204 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq303 r) rfl
  let h25 := pos h (eq304 r) rfl
  let h26 := pos h (eq306 r) rfl
  let h27 := pos h (eq308 r) rfl
  let h28 := pos h (eq1034 r) rfl
  let h29 := pos h (eq1035 r) rfl
  let h30 := pos h (eq1036 r) rfl
  let h31 := pos h (eq1037 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq1186 r) rfl
  let h34 := pos h (eq1187 r) rfl
  let h35 := pos h (eq1189 r) rfl
  let h36 := pos h (eq1190 r) rfl
  let h37 := pos h (eq363 r) rfl
  let h38 := pos h (eq1068 r) rfl
  let h39 := pos h (eq759 r) rfl
  fourTest r.q 1 7 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_9_up r 1 h4 h5 h6 h7)
    (cut1_4_9_7p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut7_1_z_9p r 1 h17 h18)
    (cut7_4_z_up r 1 7 h19 h20 h21)
    (cut7_9_z_up r 1 4 h22 h23)
    (cut4_1_7_9p r h24 h25 h26 h27)
    (cut4_7_z_up r 7 1 h28 h29 h30 h31 h32)
    (cut4_9_7_up r 4 h33 h34 h35 h36)
    (cut9_1_z_up r 4 9 h37)
    (cut9_7_z_up r 4 1 h38)
    (cut9_4_z_up r 4 7 h39)

theorem seed14458 (r : Model) : Yes (asgn r) (seeds 14458) :=
  moveClause r 14458 (sparseMask 0x5f025c025e0262026402aa02ac0515053c053e0542054405c205c405c607d607d807da07dc0812081408160818081a0988098a098c098e099009ac09ae09b209b409ca09cc0a370b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1007 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq674 r) rfl
  let h11 := pos h (eq675 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq342 r) rfl
  let h18 := pos h (eq343 r) rfl
  let h19 := pos h (eq738 r) rfl
  let h20 := pos h (eq739 r) rfl
  let h21 := pos h (eq740 r) rfl
  let h22 := pos h (eq1254 r) rfl
  let h23 := pos h (eq1255 r) rfl
  let h24 := pos h (eq303 r) rfl
  let h25 := pos h (eq304 r) rfl
  let h26 := pos h (eq306 r) rfl
  let h27 := pos h (eq307 r) rfl
  let h28 := pos h (eq1034 r) rfl
  let h29 := pos h (eq1035 r) rfl
  let h30 := pos h (eq1036 r) rfl
  let h31 := pos h (eq1037 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq1239 r) rfl
  let h34 := pos h (eq1240 r) rfl
  let h35 := pos h (eq1242 r) rfl
  let h36 := pos h (eq1243 r) rfl
  fourTest r.q 1 7 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_10_up r 1 h4 h5 h6 h7)
    (cut1_4_10_7p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut7_1_z_10p r 1 h17 h18)
    (cut7_4_z_up r 1 7 h19 h20 h21)
    (cut7_10_z_up r 1 4 h22 h23)
    (cut4_1_7_10p r h24 h25 h26 h27)
    (cut4_7_z_up r 7 1 h28 h29 h30 h31 h32)
    (cut4_10_7_up r 4 h33 h34 h35 h36)
    (cut10_1_z_up r 4 10)
    (cut10_7_z_up r 4 1)
    (cut10_4_z_up r 4 7)

theorem seed14459 (r : Model) : Yes (asgn r) (seeds 14459) :=
  moveClause r 14459 (sparseMask 0x4b0278027e028002ac02ae02c002c2060f0634063a063c06aa06ac06ae06be06c007d607d807dc07de08260828082a082c0848084a08650888088a088c088e08ce08d208d408ec08ee0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1007 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq795 r) rfl
  let h9 := pos h (eq798 r) rfl
  let h10 := pos h (eq799 r) rfl
  let h11 := pos h (eq1093 r) rfl
  let h12 := pos h (eq1094 r) rfl
  let h13 := pos h (eq1095 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq343 r) rfl
  let h16 := pos h (eq344 r) rfl
  let h17 := pos h (eq854 r) rfl
  let h18 := pos h (eq855 r) rfl
  let h19 := pos h (eq856 r) rfl
  let h20 := pos h (eq1143 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq317 r) rfl
  let h23 := pos h (eq320 r) rfl
  let h24 := pos h (eq321 r) rfl
  let h25 := pos h (eq1044 r) rfl
  let h26 := pos h (eq1045 r) rfl
  let h27 := pos h (eq1046 r) rfl
  let h28 := pos h (eq1047 r) rfl
  let h29 := pos h (eq1128 r) rfl
  let h30 := pos h (eq1130 r) rfl
  let h31 := pos h (eq1131 r) rfl
  let h32 := pos h (eq353 r) rfl
  let h33 := pos h (eq354 r) rfl
  let h34 := pos h (eq1061 r) rfl
  let h35 := pos h (eq1062 r) rfl
  let h36 := pos h (eq864 r) rfl
  let h37 := pos h (eq865 r) rfl
  fourTest r.q 1 7 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_8_up r 1 h4 h5 h6 h7)
    (cut1_5_8_7p r h8 h9 h10)
    (cut1_8_z_5p r 8 h11 h12 h13 h14)
    (cut7_1_z_8p r 1 h15 h16)
    (cut7_5_z_up r 1 7 h17 h18 h19)
    (cut7_8_z_up r 1 5 h20 h21)
    (cut5_1_7_8p r h22 h23 h24)
    (cut5_7_z_up r 7 1 h25 h26 h27 h28)
    (cut5_8_7_up r 5 h29 h30 h31)
    (cut8_1_z_up r 5 8 h32 h33)
    (cut8_7_z_up r 5 1 h34 h35)
    (cut8_5_z_up r 5 7 h36 h37)

theorem seed14460 (r : Model) : Yes (asgn r) (seeds 14460) :=
  moveClause r 14460 (sparseMask 0x550278027c028002aa02ae02d4060f06340638063c06aa06ac06ae06d007d607d807da07de08260828082a082c085608fd091a091c091e0920095009540956096609680a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq795 r) rfl
  let h9 := pos h (eq797 r) rfl
  let h10 := pos h (eq799 r) rfl
  let h11 := pos h (eq1166 r) rfl
  let h12 := pos h (eq1167 r) rfl
  let h13 := pos h (eq1168 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq344 r) rfl
  let h17 := pos h (eq854 r) rfl
  let h18 := pos h (eq855 r) rfl
  let h19 := pos h (eq856 r) rfl
  let h20 := pos h (eq1204 r) rfl
  let h21 := pos h (eq1205 r) rfl
  let h22 := pos h (eq317 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq321 r) rfl
  let h25 := pos h (eq1044 r) rfl
  let h26 := pos h (eq1045 r) rfl
  let h27 := pos h (eq1046 r) rfl
  let h28 := pos h (eq1047 r) rfl
  let h29 := pos h (eq1193 r) rfl
  let h30 := pos h (eq1195 r) rfl
  let h31 := pos h (eq1196 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq873 r) rfl
  fourTest r.q 1 7 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_9_up r 1 h4 h5 h6 h7)
    (cut1_5_9_7p r h8 h9 h10)
    (cut1_9_z_5p r 9 h11 h12 h13 h14)
    (cut7_1_z_9p r 1 h15 h16)
    (cut7_5_z_up r 1 7 h17 h18 h19)
    (cut7_9_z_up r 1 5 h20 h21)
    (cut5_1_7_9p r h22 h23 h24)
    (cut5_7_z_up r 7 1 h25 h26 h27 h28)
    (cut5_9_7_up r 5 h29 h30 h31)
    (cut9_1_z_up r 5 9 h32)
    (cut9_7_z_up r 5 1 h33)
    (cut9_5_z_up r 5 7 h34)

theorem seed14461 (r : Model) : Yes (asgn r) (seeds 14461) :=
  moveClause r 14461 (sparseMask 0x5f0278027c027e02aa02ac060f06340638063a06aa06ac06ae07d607d807da07dc08260828082a082c0971098a098c098e099009b809bc09be09ca09cc0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1007 r) rfl
  let h8 := pos h (eq795 r) rfl
  let h9 := pos h (eq797 r) rfl
  let h10 := pos h (eq798 r) rfl
  let h11 := pos h (eq1222 r) rfl
  let h12 := pos h (eq1223 r) rfl
  let h13 := pos h (eq1224 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq343 r) rfl
  let h17 := pos h (eq854 r) rfl
  let h18 := pos h (eq855 r) rfl
  let h19 := pos h (eq856 r) rfl
  let h20 := pos h (eq1254 r) rfl
  let h21 := pos h (eq1255 r) rfl
  let h22 := pos h (eq317 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq1044 r) rfl
  let h26 := pos h (eq1045 r) rfl
  let h27 := pos h (eq1046 r) rfl
  let h28 := pos h (eq1047 r) rfl
  let h29 := pos h (eq1245 r) rfl
  let h30 := pos h (eq1247 r) rfl
  let h31 := pos h (eq1248 r) rfl
  fourTest r.q 1 7 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_10_up r 1 h4 h5 h6 h7)
    (cut1_5_10_7p r h8 h9 h10)
    (cut1_10_z_5p r 10 h11 h12 h13 h14)
    (cut7_1_z_10p r 1 h15 h16)
    (cut7_5_z_up r 1 7 h17 h18 h19)
    (cut7_10_z_up r 1 5 h20 h21)
    (cut5_1_7_10p r h22 h23 h24)
    (cut5_7_z_up r 7 1 h25 h26 h27 h28)
    (cut5_10_7_up r 5 h29 h30 h31)
    (cut10_1_z_up r 5 10)
    (cut10_7_z_up r 5 1)
    (cut10_5_z_up r 5 7)

theorem seed14462 (r : Model) : Yes (asgn r) (seeds 14462) :=
  moveClause r 14462 (sparseMask 0x4b0296029802ac02ae02c002c206ed071007160718077c077e0780078e079007d607d807dc07de0838083a083c0848084a08690886088a088c088e08e008e208ec08ee0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1007 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq905 r) rfl
  let h9 := pos h (eq908 r) rfl
  let h10 := pos h (eq909 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1094 r) rfl
  let h13 := pos h (eq1095 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq343 r) rfl
  let h16 := pos h (eq344 r) rfl
  let h17 := pos h (eq959 r) rfl
  let h18 := pos h (eq960 r) rfl
  let h19 := pos h (eq961 r) rfl
  let h20 := pos h (eq1143 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq332 r) rfl
  let h23 := pos h (eq333 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq1137 r) rfl
  let h28 := pos h (eq1138 r) rfl
  let h29 := pos h (eq353 r) rfl
  let h30 := pos h (eq354 r) rfl
  let h31 := pos h (eq1061 r) rfl
  let h32 := pos h (eq1062 r) rfl
  let h33 := pos h (eq968 r) rfl
  let h34 := pos h (eq969 r) rfl
  fourTest r.q 1 7 6 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_8_up r 1 h4 h5 h6 h7)
    (cut1_6_8_7p r h8 h9 h10)
    (cut1_8_z_6p r 8 h11 h12 h13 h14)
    (cut7_1_z_8p r 1 h15 h16)
    (cut7_6_z_up r 1 7 h17 h18 h19)
    (cut7_8_z_up r 1 6 h20 h21)
    (cut6_1_7_8p r h22 h23)
    (cut6_7_z_up r 7 1 h24 h25 h26)
    (cut6_8_7_up r 6 h27 h28)
    (cut8_1_z_up r 6 8 h29 h30)
    (cut8_7_z_up r 6 1 h31 h32)
    (cut8_6_z_up r 6 7 h33 h34)

theorem seed14463 (r : Model) : Yes (asgn r) (seeds 14463) :=
  moveClause r 14463 (sparseMask 0x550294029802aa02ae02d406ed071007140718077c077e0780079e07d607d807da07de0838083a083c085609010918091c091e0920095e0960096609680a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq905 r) rfl
  let h9 := pos h (eq907 r) rfl
  let h10 := pos h (eq909 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1167 r) rfl
  let h13 := pos h (eq1168 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq344 r) rfl
  let h17 := pos h (eq959 r) rfl
  let h18 := pos h (eq960 r) rfl
  let h19 := pos h (eq961 r) rfl
  let h20 := pos h (eq1204 r) rfl
  let h21 := pos h (eq1205 r) rfl
  let h22 := pos h (eq331 r) rfl
  let h23 := pos h (eq333 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq1200 r) rfl
  let h28 := pos h (eq1201 r) rfl
  let h29 := pos h (eq363 r) rfl
  let h30 := pos h (eq1068 r) rfl
  let h31 := pos h (eq976 r) rfl
  fourTest r.q 1 7 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_9_up r 1 h4 h5 h6 h7)
    (cut1_6_9_7p r h8 h9 h10)
    (cut1_9_z_6p r 9 h11 h12 h13 h14)
    (cut7_1_z_9p r 1 h15 h16)
    (cut7_6_z_up r 1 7 h17 h18 h19)
    (cut7_9_z_up r 1 6 h20 h21)
    (cut6_1_7_9p r h22 h23)
    (cut6_7_z_up r 7 1 h24 h25 h26)
    (cut6_9_7_up r 6 h27 h28)
    (cut9_1_z_up r 6 9 h29)
    (cut9_7_z_up r 6 1 h30)
    (cut9_6_z_up r 6 7 h31)

theorem seed14464 (r : Model) : Yes (asgn r) (seeds 14464) :=
  moveClause r 14464 (sparseMask 0x5f0294029602aa02ac06ed071007140716077c077e078007d607d807da07dc0838083a083c09750988098c098e099009c409c609ca09cc0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1007 r) rfl
  let h8 := pos h (eq905 r) rfl
  let h9 := pos h (eq907 r) rfl
  let h10 := pos h (eq908 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1223 r) rfl
  let h13 := pos h (eq1224 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq343 r) rfl
  let h17 := pos h (eq959 r) rfl
  let h18 := pos h (eq960 r) rfl
  let h19 := pos h (eq961 r) rfl
  let h20 := pos h (eq1254 r) rfl
  let h21 := pos h (eq1255 r) rfl
  let h22 := pos h (eq331 r) rfl
  let h23 := pos h (eq332 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq1251 r) rfl
  let h28 := pos h (eq1252 r) rfl
  fourTest r.q 1 7 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_10_up r 1 h4 h5 h6 h7)
    (cut1_6_10_7p r h8 h9 h10)
    (cut1_10_z_6p r 10 h11 h12 h13 h14)
    (cut7_1_z_10p r 1 h15 h16)
    (cut7_6_z_up r 1 7 h17 h18 h19)
    (cut7_10_z_up r 1 6 h20 h21)
    (cut6_1_7_10p r h22 h23)
    (cut6_7_z_up r 7 1 h24 h25 h26)
    (cut6_10_7_up r 6 h27 h28)
    (cut10_1_z_up r 6 10)
    (cut10_7_z_up r 6 1)
    (cut10_6_z_up r 6 7)

theorem seed14465 (r : Model) : Yes (asgn r) (seeds 14465) :=
  moveClause r 14465 (sparseMask 0x5502aa02ae02c202d407d607d807da07de0848084a0856086d08860888088e08ec08ee08f609090918091a091c09200968096e0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq1092 r) rfl
  let h9 := pos h (eq1093 r) rfl
  let h10 := pos h (eq1096 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1166 r) rfl
  let h13 := pos h (eq1167 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq344 r) rfl
  let h17 := pos h (eq1143 r) rfl
  let h18 := pos h (eq1144 r) rfl
  let h19 := pos h (eq1205 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq1208 r) rfl
  let h24 := pos h (eq363 r) rfl
  let h25 := pos h (eq1068 r) rfl
  let h26 := pos h (eq1148 r) rfl
  fourTest r.q 1 7 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_9_up r 1 h4 h5 h6 h7)
    (cut1_8_9_7p r h8 h9 h10)
    (cut1_9_z_8p r 9 h11 h12 h13 h14)
    (cut7_1_z_9p r 1 h15 h16)
    (cut7_8_z_up r 1 7 h17 h18)
    (cut7_9_z_8p r 1 h19)
    (cut8_1_z_9p r 7 h20)
    (cut8_7_z_up r 7 1 h21 h22)
    (cut8_9_z_up r 7 8 h23)
    (cut9_1_z_up r 8 9 h24)
    (cut9_7_z_up r 8 1 h25)
    (cut9_8_z_up r 8 7 h26)

theorem seed14466 (r : Model) : Yes (asgn r) (seeds 14466) :=
  moveClause r 14466 (sparseMask 0x5f02aa02ac02c007d607d807da07dc0848084a086d08860888088c08ec08ee097d0988098a098c099009cc09d00a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1007 r) rfl
  let h8 := pos h (eq1092 r) rfl
  let h9 := pos h (eq1093 r) rfl
  let h10 := pos h (eq1095 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1222 r) rfl
  let h13 := pos h (eq1223 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq343 r) rfl
  let h17 := pos h (eq1143 r) rfl
  let h18 := pos h (eq1144 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq353 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq1257 r) rfl
  fourTest r.q 1 7 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_10_up r 1 h4 h5 h6 h7)
    (cut1_8_10_7p r h8 h9 h10)
    (cut1_10_z_8p r 10 h11 h12 h13 h14)
    (cut7_1_z_10p r 1 h15 h16)
    (cut7_8_z_up r 1 7 h17 h18)
    (cut7_10_z_8p r 1 h19)
    (cut8_1_z_10p r 7 h20)
    (cut8_7_z_up r 7 1 h21 h22)
    (cut8_10_z_up r 7 8 h23)
    (cut10_1_z_up r 8 10)
    (cut10_7_z_up r 8 1)
    (cut10_8_z_up r 8 7)

theorem seed14467 (r : Model) : Yes (asgn r) (seeds 14467) :=
  moveClause r 14467 (sparseMask 0x4b02ac02ae02c202d407d607d807dc07de084a0856087308860888088a088e08ee08f609050918091a092009660968096e0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1007 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq1165 r) rfl
  let h9 := pos h (eq1166 r) rfl
  let h10 := pos h (eq1169 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1093 r) rfl
  let h13 := pos h (eq1094 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq343 r) rfl
  let h16 := pos h (eq344 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1205 r) rfl
  let h19 := pos h (eq1144 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq354 r) rfl
  let h24 := pos h (eq1062 r) rfl
  let h25 := pos h (eq1208 r) rfl
  fourTest r.q 1 7 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_7_8_up r 1 h4 h5 h6 h7)
    (cut1_9_8_7p r h8 h9 h10)
    (cut1_8_z_9p r 8 h11 h12 h13 h14)
    (cut7_1_z_8p r 1 h15 h16)
    (cut7_9_z_up r 1 7 h17 h18)
    (cut7_8_z_9p r 1 h19)
    (cut9_1_z_up r 7 8 h20)
    (cut9_7_z_up r 7 1 h21)
    (cut9_8_z_up r 7 9 h22)
    (cut8_1_9_up r 8 h23)
    (cut8_7_9_up r 1 h24)
    (cut8_9_z_up r 9 7 h25)

theorem seed14468 (r : Model) : Yes (asgn r) (seeds 14468) :=
  moveClause r 14468 (sparseMask 0x5f02aa02ac07d607d807da07dc085609050918091a091e0966096809810988098a098c098e09ca0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1007 r) rfl
  let h8 := pos h (eq1165 r) rfl
  let h9 := pos h (eq1166 r) rfl
  let h10 := pos h (eq1168 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1222 r) rfl
  let h13 := pos h (eq1223 r) rfl
  let h14 := pos h (eq1224 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq343 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1205 r) rfl
  let h19 := pos h (eq1254 r) rfl
  let h20 := pos h (eq1068 r) rfl
  fourTest r.q 1 7 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_7_10_up r 1 h4 h5 h6 h7)
    (cut1_9_10_7p r h8 h9 h10)
    (cut1_10_z_9p r 10 h11 h12 h13 h14)
    (cut7_1_z_10p r 1 h15 h16)
    (cut7_9_z_up r 1 7 h17 h18)
    (cut7_10_z_9p r 1 h19)
    (cut9_1_z_10p r 7)
    (cut9_7_z_up r 7 1 h20)
    (cut9_10_z_up r 7 9)
    (cut10_1_z_up r 9 10)
    (cut10_7_z_up r 9 1)
    (cut10_9_z_up r 9 7)

theorem seed14469 (r : Model) : Yes (asgn r) (seeds 14469) :=
  moveClause r 14469 (sparseMask 0x4b02ac02ae02c007d607d807dc07de0848087908860888088a088c08ec09790988098a099009ca09cc09d00a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1007 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq1221 r) rfl
  let h9 := pos h (eq1222 r) rfl
  let h10 := pos h (eq1225 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1093 r) rfl
  let h13 := pos h (eq1094 r) rfl
  let h14 := pos h (eq1095 r) rfl
  let h15 := pos h (eq343 r) rfl
  let h16 := pos h (eq344 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq353 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1257 r) rfl
  fourTest r.q 1 7 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_7_8_up r 1 h4 h5 h6 h7)
    (cut1_10_8_7p r h8 h9 h10)
    (cut1_8_z_10p r 8 h11 h12 h13 h14)
    (cut7_1_z_8p r 1 h15 h16)
    (cut7_10_z_up r 1 7 h17 h18)
    (cut7_8_z_10p r 1 h19)
    (cut10_1_z_up r 7 8)
    (cut10_7_z_up r 7 1)
    (cut10_8_z_up r 7 10)
    (cut8_1_10_up r 8 h20)
    (cut8_7_10_up r 1 h21)
    (cut8_10_z_up r 10 7 h22)

theorem seed14470 (r : Model) : Yes (asgn r) (seeds 14470) :=
  moveClause r 14470 (sparseMask 0x5502aa02ae07d607d807da07de090f0918091a091c091e096609790988098a098e09ca09cc0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq1004 r) rfl
  let h5 := pos h (eq1005 r) rfl
  let h6 := pos h (eq1006 r) rfl
  let h7 := pos h (eq1008 r) rfl
  let h8 := pos h (eq1221 r) rfl
  let h9 := pos h (eq1222 r) rfl
  let h10 := pos h (eq1224 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1166 r) rfl
  let h13 := pos h (eq1167 r) rfl
  let h14 := pos h (eq1168 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq344 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq1204 r) rfl
  fourTest r.q 1 7 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_7_9_up r 1 h4 h5 h6 h7)
    (cut1_10_9_7p r h8 h9 h10)
    (cut1_9_z_10p r 9 h11 h12 h13 h14)
    (cut7_1_z_9p r 1 h15 h16)
    (cut7_10_z_up r 1 7 h17 h18)
    (cut7_9_z_10p r 1 h19)
    (cut10_1_z_up r 7 9)
    (cut10_7_z_up r 7 1)
    (cut10_9_z_up r 7 10)
    (cut9_1_10_up r 9)
    (cut9_7_10_up r 1)
    (cut9_10_z_up r 10 7)

theorem seed14471 (r : Model) : Yes (asgn r) (seeds 14471) :=
  moveClause r 14471 (sparseMask 0x360040004a00510055006801a601aa01c001e201e801ee020002c202d40868086c08700876087c08860888088a088e08f609000904090809120918091a091c091e0920096e0a410c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1096 r) rfl
  let h8 := pos h (eq28 r) rfl
  let h9 := pos h (eq33 r) rfl
  let h10 := pos h (eq38 r) rfl
  let h11 := pos h (eq53 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq242 r) rfl
  let h22 := pos h (eq245 r) rfl
  let h23 := pos h (eq248 r) rfl
  let h24 := pos h (eq257 r) rfl
  let h25 := pos h (eq1077 r) rfl
  let h26 := pos h (eq1079 r) rfl
  let h27 := pos h (eq1081 r) rfl
  let h28 := pos h (eq1084 r) rfl
  let h29 := pos h (eq1087 r) rfl
  let h30 := pos h (eq1153 r) rfl
  let h31 := pos h (eq1155 r) rfl
  let h32 := pos h (eq1157 r) rfl
  let h33 := pos h (eq1162 r) rfl
  let h34 := pos h (eq363 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq225 r) rfl
  fourTest r.q 1 8 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_9_up r 1 h4 h5 h6 h7)
    (cut1_0_9_8p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut8_1_z_9p r 1 h17)
    (cut8_0_z_up r 1 8 h18 h19)
    (cut8_9_z_up r 1 0 h20)
    (cut0_1_8_9p r h21 h22 h23 h24)
    (cut0_8_z_up r 8 1 h25 h26 h27 h28 h29)
    (cut0_9_8_up r 0 h30 h31 h32 h33)
    (cut9_1_z_up r 0 9 h34)
    (cut9_8_z_up r 0 1 h35)
    (cut9_0_z_up r 0 8 h36)

theorem seed14472 (r : Model) : Yes (asgn r) (seeds 14472) :=
  moveClause r 14472 (sparseMask 0x360040004a0051005e005f01a601aa01e201e801ee01fa02c00868086c08700876087c08860888088a088c09740978097c09840988098a098c098e099009d00a410ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1095 r) rfl
  let h8 := pos h (eq28 r) rfl
  let h9 := pos h (eq33 r) rfl
  let h10 := pos h (eq38 r) rfl
  let h11 := pos h (eq48 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq242 r) rfl
  let h22 := pos h (eq245 r) rfl
  let h23 := pos h (eq248 r) rfl
  let h24 := pos h (eq254 r) rfl
  let h25 := pos h (eq1077 r) rfl
  let h26 := pos h (eq1079 r) rfl
  let h27 := pos h (eq1081 r) rfl
  let h28 := pos h (eq1084 r) rfl
  let h29 := pos h (eq1087 r) rfl
  let h30 := pos h (eq1211 r) rfl
  let h31 := pos h (eq1213 r) rfl
  let h32 := pos h (eq1215 r) rfl
  let h33 := pos h (eq1219 r) rfl
  fourTest r.q 1 8 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_10_up r 1 h4 h5 h6 h7)
    (cut1_0_10_8p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 0 h12 h13 h14 h15 h16)
    (cut8_1_z_10p r 1 h17)
    (cut8_0_z_up r 1 8 h18 h19)
    (cut8_10_z_up r 1 0 h20)
    (cut0_1_8_10p r h21 h22 h23 h24)
    (cut0_8_z_up r 8 1 h25 h26 h27 h28 h29)
    (cut0_10_8_up r 0 h30 h31 h32 h33)
    (cut10_1_z_up r 0 10)
    (cut10_8_z_up r 0 1)
    (cut10_0_z_up r 0 8)

theorem seed14473 (r : Model) : Yes (asgn r) (seeds 14473) :=
  moveClause r 14473 (sparseMask 0x370218021c02200222029202940296029802c002c203050326032a032e033003a003a403a603ce03d00710071207140716071807260728072c072e078e07900886088a088c088e0898089a089c089e08a008de08e008e20a410a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1094 r) rfl
  let h6 := pos h (eq1095 r) rfl
  let h7 := pos h (eq1096 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq406 r) rfl
  let h10 := pos h (eq408 r) rfl
  let h11 := pos h (eq409 r) rfl
  let h12 := pos h (eq905 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq269 r) rfl
  let h24 := pos h (eq271 r) rfl
  let h25 := pos h (eq273 r) rfl
  let h26 := pos h (eq274 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1103 r) rfl
  let h30 := pos h (eq1104 r) rfl
  let h31 := pos h (eq1105 r) rfl
  let h32 := pos h (eq916 r) rfl
  let h33 := pos h (eq917 r) rfl
  let h34 := pos h (eq919 r) rfl
  let h35 := pos h (eq920 r) rfl
  let h36 := pos h (eq330 r) rfl
  let h37 := pos h (eq331 r) rfl
  let h38 := pos h (eq332 r) rfl
  let h39 := pos h (eq333 r) rfl
  let h40 := pos h (eq1136 r) rfl
  let h41 := pos h (eq1137 r) rfl
  let h42 := pos h (eq1138 r) rfl
  let h43 := pos h (eq465 r) rfl
  let h44 := pos h (eq467 r) rfl
  let h45 := pos h (eq468 r) rfl
  fourTest r.q 1 8 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_6_up r 1 h4 h5 h6 h7)
    (cut1_2_6_8p r h8 h9 h10 h11)
    (cut1_6_z_up r 6 2 h12 h13 h14 h15 h16)
    (cut8_1_z_up r 1 6 h17 h18)
    (cut8_2_z_up r 1 8 h19 h20)
    (cut8_6_z_up r 1 2 h21 h22)
    (cut2_1_8_6p r h23 h24 h25 h26)
    (cut2_8_z_up r 8 1 h27 h28 h29 h30 h31)
    (cut2_6_8_up r 2 h32 h33 h34 h35)
    (cut6_1_z_up r 2 6 h36 h37 h38 h39)
    (cut6_8_z_up r 2 1 h40 h41 h42)
    (cut6_2_z_8p r 2 h43 h44 h45)

theorem seed14474 (r : Model) : Yes (asgn r) (seeds 14474) :=
  moveClause r 14474 (sparseMask 0x550218021a021c022202c202d4030503260328032a033003ce03d003e208860888088a088e0898089a089c089e08a008f60918091a091c091e092009260928092a092e096e0a410aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1096 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq405 r) rfl
  let h10 := pos h (eq406 r) rfl
  let h11 := pos h (eq409 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq269 r) rfl
  let h22 := pos h (eq270 r) rfl
  let h23 := pos h (eq271 r) rfl
  let h24 := pos h (eq274 r) rfl
  let h25 := pos h (eq1101 r) rfl
  let h26 := pos h (eq1102 r) rfl
  let h27 := pos h (eq1103 r) rfl
  let h28 := pos h (eq1104 r) rfl
  let h29 := pos h (eq1105 r) rfl
  let h30 := pos h (eq1172 r) rfl
  let h31 := pos h (eq1173 r) rfl
  let h32 := pos h (eq1174 r) rfl
  let h33 := pos h (eq1176 r) rfl
  let h34 := pos h (eq363 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq498 r) rfl
  fourTest r.q 1 8 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_9_up r 1 h4 h5 h6 h7)
    (cut1_2_9_8p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 2 h12 h13 h14 h15 h16)
    (cut8_1_z_9p r 1 h17)
    (cut8_2_z_up r 1 8 h18 h19)
    (cut8_9_z_up r 1 2 h20)
    (cut2_1_8_9p r h21 h22 h23 h24)
    (cut2_8_z_up r 8 1 h25 h26 h27 h28 h29)
    (cut2_9_8_up r 2 h30 h31 h32 h33)
    (cut9_1_z_up r 2 9 h34)
    (cut9_8_z_up r 2 1 h35)
    (cut9_2_z_up r 2 8 h36)

theorem seed14475 (r : Model) : Yes (asgn r) (seeds 14475) :=
  moveClause r 14475 (sparseMask 0x5f0218021a021c022002c0030503260328032a032e03ce03d008860888088a088c0898089a089c089e08a00988098a098c098e0990099409960998099c09d00a410ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1095 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq405 r) rfl
  let h10 := pos h (eq406 r) rfl
  let h11 := pos h (eq408 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq269 r) rfl
  let h22 := pos h (eq270 r) rfl
  let h23 := pos h (eq271 r) rfl
  let h24 := pos h (eq273 r) rfl
  let h25 := pos h (eq1101 r) rfl
  let h26 := pos h (eq1102 r) rfl
  let h27 := pos h (eq1103 r) rfl
  let h28 := pos h (eq1104 r) rfl
  let h29 := pos h (eq1105 r) rfl
  let h30 := pos h (eq1227 r) rfl
  let h31 := pos h (eq1228 r) rfl
  let h32 := pos h (eq1229 r) rfl
  let h33 := pos h (eq1231 r) rfl
  fourTest r.q 1 8 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_10_up r 1 h4 h5 h6 h7)
    (cut1_2_10_8p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 2 h12 h13 h14 h15 h16)
    (cut8_1_z_10p r 1 h17)
    (cut8_2_z_up r 1 8 h18 h19)
    (cut8_10_z_up r 1 2 h20)
    (cut2_1_8_10p r h21 h22 h23 h24)
    (cut2_8_z_up r 8 1 h25 h26 h27 h28 h29)
    (cut2_10_8_up r 2 h30 h31 h32 h33)
    (cut10_1_z_up r 2 10)
    (cut10_8_z_up r 2 1)
    (cut10_2_z_up r 2 8)

theorem seed14476 (r : Model) : Yes (asgn r) (seeds 14476) :=
  moveClause r 14476 (sparseMask 0x37023a023e02420244029202940296029802c002c2041304340438043c043e04a804ac04ae04d604d807100712071407160718073c073e07420744078e07900886088a088c088e08aa08ac08ae08b008b208de08e008e20a410af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1094 r) rfl
  let h6 := pos h (eq1095 r) rfl
  let h7 := pos h (eq1096 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq541 r) rfl
  let h10 := pos h (eq543 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq905 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq286 r) rfl
  let h24 := pos h (eq288 r) rfl
  let h25 := pos h (eq290 r) rfl
  let h26 := pos h (eq291 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1112 r) rfl
  let h30 := pos h (eq1113 r) rfl
  let h31 := pos h (eq1114 r) rfl
  let h32 := pos h (eq927 r) rfl
  let h33 := pos h (eq928 r) rfl
  let h34 := pos h (eq930 r) rfl
  let h35 := pos h (eq931 r) rfl
  let h36 := pos h (eq330 r) rfl
  let h37 := pos h (eq331 r) rfl
  let h38 := pos h (eq332 r) rfl
  let h39 := pos h (eq333 r) rfl
  let h40 := pos h (eq1136 r) rfl
  let h41 := pos h (eq1137 r) rfl
  let h42 := pos h (eq1138 r) rfl
  let h43 := pos h (eq597 r) rfl
  let h44 := pos h (eq599 r) rfl
  let h45 := pos h (eq600 r) rfl
  fourTest r.q 1 8 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_6_up r 1 h4 h5 h6 h7)
    (cut1_3_6_8p r h8 h9 h10 h11)
    (cut1_6_z_up r 6 3 h12 h13 h14 h15 h16)
    (cut8_1_z_up r 1 6 h17 h18)
    (cut8_3_z_up r 1 8 h19 h20)
    (cut8_6_z_up r 1 3 h21 h22)
    (cut3_1_8_6p r h23 h24 h25 h26)
    (cut3_8_z_up r 8 1 h27 h28 h29 h30 h31)
    (cut3_6_8_up r 3 h32 h33 h34 h35)
    (cut6_1_z_up r 3 6 h36 h37 h38 h39)
    (cut6_8_z_up r 3 1 h40 h41 h42)
    (cut6_3_z_8p r 3 h43 h44 h45)

theorem seed14477 (r : Model) : Yes (asgn r) (seeds 14477) :=
  moveClause r 14477 (sparseMask 0x41023a023c0242024402aa02ac02ae02c002c2041304340436043c043e04c204c404d604d807d607d807da07dc07de07fe0800080408060848084a08860888088c088e08aa08ac08ae08b008b208ec08ee0a410b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1095 r) rfl
  let h7 := pos h (eq1096 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq543 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq286 r) rfl
  let h24 := pos h (eq287 r) rfl
  let h25 := pos h (eq290 r) rfl
  let h26 := pos h (eq291 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1112 r) rfl
  let h30 := pos h (eq1113 r) rfl
  let h31 := pos h (eq1114 r) rfl
  let h32 := pos h (eq1024 r) rfl
  let h33 := pos h (eq1025 r) rfl
  let h34 := pos h (eq1027 r) rfl
  let h35 := pos h (eq1028 r) rfl
  let h36 := pos h (eq342 r) rfl
  let h37 := pos h (eq343 r) rfl
  let h38 := pos h (eq344 r) rfl
  let h39 := pos h (eq1143 r) rfl
  let h40 := pos h (eq1144 r) rfl
  let h41 := pos h (eq610 r) rfl
  let h42 := pos h (eq611 r) rfl
  fourTest r.q 1 8 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_7_up r 1 h4 h5 h6 h7)
    (cut1_3_7_8p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 3 h12 h13 h14 h15 h16)
    (cut8_1_z_up r 1 7 h17 h18)
    (cut8_3_z_up r 1 8 h19 h20)
    (cut8_7_z_up r 1 3 h21 h22)
    (cut3_1_8_7p r h23 h24 h25 h26)
    (cut3_8_z_up r 8 1 h27 h28 h29 h30 h31)
    (cut3_7_8_up r 3 h32 h33 h34 h35)
    (cut7_1_z_up r 3 7 h36 h37 h38)
    (cut7_8_z_up r 3 1 h39 h40)
    (cut7_3_z_8p r 3 h41 h42)

theorem seed14478 (r : Model) : Yes (asgn r) (seeds 14478) :=
  moveClause r 14478 (sparseMask 0x55023a023c023e024402c202d40413043404360438043e04d604d804ea08860888088a088e08aa08ac08ae08b008b208f60918091a091c091e0920093409360938093c096e0a410b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1096 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq541 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq286 r) rfl
  let h22 := pos h (eq287 r) rfl
  let h23 := pos h (eq288 r) rfl
  let h24 := pos h (eq291 r) rfl
  let h25 := pos h (eq1110 r) rfl
  let h26 := pos h (eq1111 r) rfl
  let h27 := pos h (eq1112 r) rfl
  let h28 := pos h (eq1113 r) rfl
  let h29 := pos h (eq1114 r) rfl
  let h30 := pos h (eq1179 r) rfl
  let h31 := pos h (eq1180 r) rfl
  let h32 := pos h (eq1181 r) rfl
  let h33 := pos h (eq1183 r) rfl
  let h34 := pos h (eq363 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq630 r) rfl
  fourTest r.q 1 8 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_9_up r 1 h4 h5 h6 h7)
    (cut1_3_9_8p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut8_1_z_9p r 1 h17)
    (cut8_3_z_up r 1 8 h18 h19)
    (cut8_9_z_up r 1 3 h20)
    (cut3_1_8_9p r h21 h22 h23 h24)
    (cut3_8_z_up r 8 1 h25 h26 h27 h28 h29)
    (cut3_9_8_up r 3 h30 h31 h32 h33)
    (cut9_1_z_up r 3 9 h34)
    (cut9_8_z_up r 3 1 h35)
    (cut9_3_z_up r 3 8 h36)

theorem seed14479 (r : Model) : Yes (asgn r) (seeds 14479) :=
  moveClause r 14479 (sparseMask 0x5f023a023c023e024202c00413043404360438043c04d604d808860888088a088c08aa08ac08ae08b008b20988098a098c098e099009a009a209a409a809d00a410b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1095 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq541 r) rfl
  let h11 := pos h (eq543 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq286 r) rfl
  let h22 := pos h (eq287 r) rfl
  let h23 := pos h (eq288 r) rfl
  let h24 := pos h (eq290 r) rfl
  let h25 := pos h (eq1110 r) rfl
  let h26 := pos h (eq1111 r) rfl
  let h27 := pos h (eq1112 r) rfl
  let h28 := pos h (eq1113 r) rfl
  let h29 := pos h (eq1114 r) rfl
  let h30 := pos h (eq1233 r) rfl
  let h31 := pos h (eq1234 r) rfl
  let h32 := pos h (eq1235 r) rfl
  let h33 := pos h (eq1237 r) rfl
  fourTest r.q 1 8 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_10_up r 1 h4 h5 h6 h7)
    (cut1_3_10_8p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 3 h12 h13 h14 h15 h16)
    (cut8_1_z_10p r 1 h17)
    (cut8_3_z_up r 1 8 h18 h19)
    (cut8_10_z_up r 1 3 h20)
    (cut3_1_8_10p r h21 h22 h23 h24)
    (cut3_8_z_up r 8 1 h25 h26 h27 h28 h29)
    (cut3_10_8_up r 3 h30 h31 h32 h33)
    (cut10_1_z_up r 3 10)
    (cut10_8_z_up r 3 1)
    (cut10_3_z_up r 3 8)

theorem seed14480 (r : Model) : Yes (asgn r) (seeds 14480) :=
  moveClause r 14480 (sparseMask 0x37025c026002640266029202940296029802c002c2051b053c05400544054605aa05ae05b005d805da07100712071407160718075207540758075a078e07900886088a088c088e08bc08be08c008c208c408de08e008e20a410b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1094 r) rfl
  let h6 := pos h (eq1095 r) rfl
  let h7 := pos h (eq1096 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq673 r) rfl
  let h10 := pos h (eq675 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq905 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq303 r) rfl
  let h24 := pos h (eq305 r) rfl
  let h25 := pos h (eq307 r) rfl
  let h26 := pos h (eq308 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1121 r) rfl
  let h30 := pos h (eq1122 r) rfl
  let h31 := pos h (eq1123 r) rfl
  let h32 := pos h (eq938 r) rfl
  let h33 := pos h (eq939 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq330 r) rfl
  let h37 := pos h (eq331 r) rfl
  let h38 := pos h (eq332 r) rfl
  let h39 := pos h (eq333 r) rfl
  let h40 := pos h (eq1136 r) rfl
  let h41 := pos h (eq1137 r) rfl
  let h42 := pos h (eq1138 r) rfl
  let h43 := pos h (eq726 r) rfl
  let h44 := pos h (eq728 r) rfl
  let h45 := pos h (eq729 r) rfl
  fourTest r.q 1 8 4 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_6_up r 1 h4 h5 h6 h7)
    (cut1_4_6_8p r h8 h9 h10 h11)
    (cut1_6_z_up r 6 4 h12 h13 h14 h15 h16)
    (cut8_1_z_up r 1 6 h17 h18)
    (cut8_4_z_up r 1 8 h19 h20)
    (cut8_6_z_up r 1 4 h21 h22)
    (cut4_1_8_6p r h23 h24 h25 h26)
    (cut4_8_z_up r 8 1 h27 h28 h29 h30 h31)
    (cut4_6_8_up r 4 h32 h33 h34 h35)
    (cut6_1_z_up r 4 6 h36 h37 h38 h39)
    (cut6_8_z_up r 4 1 h40 h41 h42)
    (cut6_4_z_8p r 4 h43 h44 h45)

theorem seed14481 (r : Model) : Yes (asgn r) (seeds 14481) :=
  moveClause r 14481 (sparseMask 0x41025c025e0264026602aa02ac02ae02c002c2051b053c053e0544054605c405c605d805da07d607d807da07dc07de081208140818081a0848084a08860888088c088e08bc08be08c008c208c408ec08ee0a410b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1095 r) rfl
  let h7 := pos h (eq1096 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq675 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq303 r) rfl
  let h24 := pos h (eq304 r) rfl
  let h25 := pos h (eq307 r) rfl
  let h26 := pos h (eq308 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1121 r) rfl
  let h30 := pos h (eq1122 r) rfl
  let h31 := pos h (eq1123 r) rfl
  let h32 := pos h (eq1034 r) rfl
  let h33 := pos h (eq1035 r) rfl
  let h34 := pos h (eq1037 r) rfl
  let h35 := pos h (eq1038 r) rfl
  let h36 := pos h (eq342 r) rfl
  let h37 := pos h (eq343 r) rfl
  let h38 := pos h (eq344 r) rfl
  let h39 := pos h (eq1143 r) rfl
  let h40 := pos h (eq1144 r) rfl
  let h41 := pos h (eq739 r) rfl
  let h42 := pos h (eq740 r) rfl
  fourTest r.q 1 8 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_7_up r 1 h4 h5 h6 h7)
    (cut1_4_7_8p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 4 h12 h13 h14 h15 h16)
    (cut8_1_z_up r 1 7 h17 h18)
    (cut8_4_z_up r 1 8 h19 h20)
    (cut8_7_z_up r 1 4 h21 h22)
    (cut4_1_8_7p r h23 h24 h25 h26)
    (cut4_8_z_up r 8 1 h27 h28 h29 h30 h31)
    (cut4_7_8_up r 4 h32 h33 h34 h35)
    (cut7_1_z_up r 4 7 h36 h37 h38)
    (cut7_8_z_up r 4 1 h39 h40)
    (cut7_4_z_8p r 4 h41 h42)

theorem seed14482 (r : Model) : Yes (asgn r) (seeds 14482) :=
  moveClause r 14482 (sparseMask 0x55025c025e0260026602c202d4051b053c053e0540054605d805da05ec08860888088a088e08bc08be08c008c208c408f60918091a091c091e0920094209440946094a096e0a410b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1096 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq673 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq303 r) rfl
  let h22 := pos h (eq304 r) rfl
  let h23 := pos h (eq305 r) rfl
  let h24 := pos h (eq308 r) rfl
  let h25 := pos h (eq1119 r) rfl
  let h26 := pos h (eq1120 r) rfl
  let h27 := pos h (eq1121 r) rfl
  let h28 := pos h (eq1122 r) rfl
  let h29 := pos h (eq1123 r) rfl
  let h30 := pos h (eq1186 r) rfl
  let h31 := pos h (eq1187 r) rfl
  let h32 := pos h (eq1188 r) rfl
  let h33 := pos h (eq1190 r) rfl
  let h34 := pos h (eq363 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq759 r) rfl
  fourTest r.q 1 8 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_9_up r 1 h4 h5 h6 h7)
    (cut1_4_9_8p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut8_1_z_9p r 1 h17)
    (cut8_4_z_up r 1 8 h18 h19)
    (cut8_9_z_up r 1 4 h20)
    (cut4_1_8_9p r h21 h22 h23 h24)
    (cut4_8_z_up r 8 1 h25 h26 h27 h28 h29)
    (cut4_9_8_up r 4 h30 h31 h32 h33)
    (cut9_1_z_up r 4 9 h34)
    (cut9_8_z_up r 4 1 h35)
    (cut9_4_z_up r 4 8 h36)

theorem seed14483 (r : Model) : Yes (asgn r) (seeds 14483) :=
  moveClause r 14483 (sparseMask 0x5f025c025e0260026402c0051b053c053e0540054405d805da08860888088a088c08bc08be08c008c208c40988098a098c098e099009ac09ae09b009b409d00a410b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1095 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq673 r) rfl
  let h11 := pos h (eq675 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq303 r) rfl
  let h22 := pos h (eq304 r) rfl
  let h23 := pos h (eq305 r) rfl
  let h24 := pos h (eq307 r) rfl
  let h25 := pos h (eq1119 r) rfl
  let h26 := pos h (eq1120 r) rfl
  let h27 := pos h (eq1121 r) rfl
  let h28 := pos h (eq1122 r) rfl
  let h29 := pos h (eq1123 r) rfl
  let h30 := pos h (eq1239 r) rfl
  let h31 := pos h (eq1240 r) rfl
  let h32 := pos h (eq1241 r) rfl
  let h33 := pos h (eq1243 r) rfl
  fourTest r.q 1 8 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_10_up r 1 h4 h5 h6 h7)
    (cut1_4_10_8p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut8_1_z_10p r 1 h17)
    (cut8_4_z_up r 1 8 h18 h19)
    (cut8_10_z_up r 1 4 h20)
    (cut4_1_8_10p r h21 h22 h23 h24)
    (cut4_8_z_up r 8 1 h25 h26 h27 h28 h29)
    (cut4_10_8_up r 4 h30 h31 h32 h33)
    (cut10_1_z_up r 4 10)
    (cut10_8_z_up r 4 1)
    (cut10_4_z_up r 4 8)

theorem seed14484 (r : Model) : Yes (asgn r) (seeds 14484) :=
  moveClause r 14484 (sparseMask 0x550278027a028002c202d4061506340636063c06be06c006d008860888088a088e08ce08d008d208d408f608fd091a091c091e0920095009520956096e0a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1096 r) rfl
  let h8 := pos h (eq795 r) rfl
  let h9 := pos h (eq796 r) rfl
  let h10 := pos h (eq799 r) rfl
  let h11 := pos h (eq1166 r) rfl
  let h12 := pos h (eq1167 r) rfl
  let h13 := pos h (eq1168 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq354 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq1208 r) rfl
  let h19 := pos h (eq317 r) rfl
  let h20 := pos h (eq318 r) rfl
  let h21 := pos h (eq321 r) rfl
  let h22 := pos h (eq1128 r) rfl
  let h23 := pos h (eq1129 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1196 r) rfl
  let h29 := pos h (eq363 r) rfl
  let h30 := pos h (eq1148 r) rfl
  let h31 := pos h (eq873 r) rfl
  fourTest r.q 1 8 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_9_up r 1 h4 h5 h6 h7)
    (cut1_5_9_8p r h8 h9 h10)
    (cut1_9_z_5p r 9 h11 h12 h13 h14)
    (cut8_1_z_9p r 1 h15)
    (cut8_5_z_up r 1 8 h16 h17)
    (cut8_9_z_up r 1 5 h18)
    (cut5_1_8_9p r h19 h20 h21)
    (cut5_8_z_up r 8 1 h22 h23 h24 h25)
    (cut5_9_8_up r 5 h26 h27 h28)
    (cut9_1_z_up r 5 9 h29)
    (cut9_8_z_up r 5 1 h30)
    (cut9_5_z_up r 5 8 h31)

theorem seed14485 (r : Model) : Yes (asgn r) (seeds 14485) :=
  moveClause r 14485 (sparseMask 0x5f0278027a027e02c0061506340636063a06be06c008860888088a088c08ce08d008d208d40971098a098c098e099009b809ba09be09d00a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1095 r) rfl
  let h8 := pos h (eq795 r) rfl
  let h9 := pos h (eq796 r) rfl
  let h10 := pos h (eq798 r) rfl
  let h11 := pos h (eq1222 r) rfl
  let h12 := pos h (eq1223 r) rfl
  let h13 := pos h (eq1224 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq1257 r) rfl
  let h19 := pos h (eq317 r) rfl
  let h20 := pos h (eq318 r) rfl
  let h21 := pos h (eq320 r) rfl
  let h22 := pos h (eq1128 r) rfl
  let h23 := pos h (eq1129 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1248 r) rfl
  fourTest r.q 1 8 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_10_up r 1 h4 h5 h6 h7)
    (cut1_5_10_8p r h8 h9 h10)
    (cut1_10_z_5p r 10 h11 h12 h13 h14)
    (cut8_1_z_10p r 1 h15)
    (cut8_5_z_up r 1 8 h16 h17)
    (cut8_10_z_up r 1 5 h18)
    (cut5_1_8_10p r h19 h20 h21)
    (cut5_8_z_up r 8 1 h22 h23 h24 h25)
    (cut5_10_8_up r 5 h26 h27 h28)
    (cut10_1_z_up r 5 10)
    (cut10_8_z_up r 5 1)
    (cut10_5_z_up r 5 8)

theorem seed14486 (r : Model) : Yes (asgn r) (seeds 14486) :=
  moveClause r 14486 (sparseMask 0x410296029802aa02ac02ae02c002c206f3071007160718077e0780078e079007b507d607da07dc07de083a083c0848084a08860888088c088e08de08e008e208ec08ee0a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1095 r) rfl
  let h7 := pos h (eq1096 r) rfl
  let h8 := pos h (eq905 r) rfl
  let h9 := pos h (eq908 r) rfl
  let h10 := pos h (eq909 r) rfl
  let h11 := pos h (eq1004 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1007 r) rfl
  let h14 := pos h (eq1008 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq354 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq332 r) rfl
  let h22 := pos h (eq333 r) rfl
  let h23 := pos h (eq1136 r) rfl
  let h24 := pos h (eq1137 r) rfl
  let h25 := pos h (eq1138 r) rfl
  let h26 := pos h (eq1054 r) rfl
  let h27 := pos h (eq1055 r) rfl
  let h28 := pos h (eq342 r) rfl
  let h29 := pos h (eq343 r) rfl
  let h30 := pos h (eq344 r) rfl
  let h31 := pos h (eq1143 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq960 r) rfl
  let h34 := pos h (eq961 r) rfl
  fourTest r.q 1 8 6 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_7_up r 1 h4 h5 h6 h7)
    (cut1_6_7_8p r h8 h9 h10)
    (cut1_7_z_6p r 7 h11 h12 h13 h14)
    (cut8_1_z_up r 1 7 h15 h16)
    (cut8_6_z_up r 1 8 h17 h18)
    (cut8_7_z_up r 1 6 h19 h20)
    (cut6_1_8_7p r h21 h22)
    (cut6_8_z_up r 8 1 h23 h24 h25)
    (cut6_7_8_up r 6 h26 h27)
    (cut7_1_z_up r 6 7 h28 h29 h30)
    (cut7_8_z_up r 6 1 h31 h32)
    (cut7_6_z_8p r 6 h33 h34)

theorem seed14487 (r : Model) : Yes (asgn r) (seeds 14487) :=
  moveClause r 14487 (sparseMask 0x550292029802c202d406f3071007120718078e0790079e08860888088a088e08de08e008e208f609010918091c091e0920095c0960096e0a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1096 r) rfl
  let h8 := pos h (eq905 r) rfl
  let h9 := pos h (eq906 r) rfl
  let h10 := pos h (eq909 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1167 r) rfl
  let h13 := pos h (eq1168 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq354 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq1208 r) rfl
  let h19 := pos h (eq330 r) rfl
  let h20 := pos h (eq333 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1137 r) rfl
  let h23 := pos h (eq1138 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1201 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq1148 r) rfl
  let h28 := pos h (eq976 r) rfl
  fourTest r.q 1 8 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_9_up r 1 h4 h5 h6 h7)
    (cut1_6_9_8p r h8 h9 h10)
    (cut1_9_z_6p r 9 h11 h12 h13 h14)
    (cut8_1_z_9p r 1 h15)
    (cut8_6_z_up r 1 8 h16 h17)
    (cut8_9_z_up r 1 6 h18)
    (cut6_1_8_9p r h19 h20)
    (cut6_8_z_up r 8 1 h21 h22 h23)
    (cut6_9_8_up r 6 h24 h25)
    (cut9_1_z_up r 6 9 h26)
    (cut9_8_z_up r 6 1 h27)
    (cut9_6_z_up r 6 8 h28)

theorem seed14488 (r : Model) : Yes (asgn r) (seeds 14488) :=
  moveClause r 14488 (sparseMask 0x5f0292029602c006f3071007120716078e079008860888088a088c08de08e008e209750988098c098e099009c209c609d00a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1095 r) rfl
  let h8 := pos h (eq905 r) rfl
  let h9 := pos h (eq906 r) rfl
  let h10 := pos h (eq908 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1223 r) rfl
  let h13 := pos h (eq1224 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq1257 r) rfl
  let h19 := pos h (eq330 r) rfl
  let h20 := pos h (eq332 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1137 r) rfl
  let h23 := pos h (eq1138 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1252 r) rfl
  fourTest r.q 1 8 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_10_up r 1 h4 h5 h6 h7)
    (cut1_6_10_8p r h8 h9 h10)
    (cut1_10_z_6p r 10 h11 h12 h13 h14)
    (cut8_1_z_10p r 1 h15)
    (cut8_6_z_up r 1 8 h16 h17)
    (cut8_10_z_up r 1 6 h18)
    (cut6_1_8_10p r h19 h20)
    (cut6_8_z_up r 8 1 h21 h22 h23)
    (cut6_10_8_up r 6 h24 h25)
    (cut10_1_z_up r 6 10)
    (cut10_8_z_up r 6 1)
    (cut10_6_z_up r 6 8)

theorem seed14489 (r : Model) : Yes (asgn r) (seeds 14489) :=
  moveClause r 14489 (sparseMask 0x5502ae02c202d407bb07d607d807de0848084a085608860888088a088e08ec08ee08f609050918091a091e09200968096e0a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1096 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1005 r) rfl
  let h10 := pos h (eq1008 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1166 r) rfl
  let h13 := pos h (eq1168 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq354 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1062 r) rfl
  let h18 := pos h (eq1208 r) rfl
  let h19 := pos h (eq344 r) rfl
  let h20 := pos h (eq1143 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1205 r) rfl
  let h23 := pos h (eq363 r) rfl
  let h24 := pos h (eq1148 r) rfl
  let h25 := pos h (eq1068 r) rfl
  fourTest r.q 1 8 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_9_up r 1 h4 h5 h6 h7)
    (cut1_7_9_8p r h8 h9 h10)
    (cut1_9_z_7p r 9 h11 h12 h13 h14)
    (cut8_1_z_9p r 1 h15)
    (cut8_7_z_up r 1 8 h16 h17)
    (cut8_9_z_up r 1 7 h18)
    (cut7_1_8_9p r h19)
    (cut7_8_z_up r 8 1 h20 h21)
    (cut7_9_8_up r 7 h22)
    (cut9_1_z_up r 7 9 h23)
    (cut9_8_z_up r 7 1 h24)
    (cut9_7_z_up r 7 8 h25)

theorem seed14490 (r : Model) : Yes (asgn r) (seeds 14490) :=
  moveClause r 14490 (sparseMask 0x5f02ac02c007bb07d607d807dc0848084a08860888088a088c08ec08ee09790988098a098e099009cc09d00a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1095 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1005 r) rfl
  let h10 := pos h (eq1007 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1222 r) rfl
  let h13 := pos h (eq1224 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1062 r) rfl
  let h18 := pos h (eq1257 r) rfl
  let h19 := pos h (eq343 r) rfl
  let h20 := pos h (eq1143 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1255 r) rfl
  fourTest r.q 1 8 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_10_up r 1 h4 h5 h6 h7)
    (cut1_7_10_8p r h8 h9 h10)
    (cut1_10_z_7p r 10 h11 h12 h13 h14)
    (cut8_1_z_10p r 1 h15)
    (cut8_7_z_up r 1 8 h16 h17)
    (cut8_10_z_up r 1 7 h18)
    (cut7_1_8_10p r h19)
    (cut7_8_z_up r 8 1 h20 h21)
    (cut7_10_8_up r 7 h22)
    (cut10_1_z_up r 7 10)
    (cut10_8_z_up r 7 1)
    (cut10_7_z_up r 7 8)

theorem seed14491 (r : Model) : Yes (asgn r) (seeds 14491) :=
  moveClause r 14491 (sparseMask 0x5f02c008860888088a088c08f609090918091a091c096e09810988098a098c098e0a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1095 r) rfl
  let h8 := pos h (eq1165 r) rfl
  let h9 := pos h (eq1166 r) rfl
  let h10 := pos h (eq1167 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1222 r) rfl
  let h13 := pos h (eq1223 r) rfl
  let h14 := pos h (eq1224 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1148 r) rfl
  fourTest r.q 1 8 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_8_10_up r 1 h4 h5 h6 h7)
    (cut1_9_10_8p r h8 h9 h10)
    (cut1_10_z_9p r 10 h11 h12 h13 h14)
    (cut8_1_z_10p r 1 h15)
    (cut8_9_z_up r 1 8 h16)
    (cut8_10_z_9p r 1)
    (cut9_1_z_10p r 8)
    (cut9_8_z_up r 8 1 h17)
    (cut9_10_z_up r 8 9)
    (cut10_1_z_up r 9 10)
    (cut10_8_z_up r 9 1)
    (cut10_9_z_up r 9 8)

theorem seed14492 (r : Model) : Yes (asgn r) (seeds 14492) :=
  moveClause r 14492 (sparseMask 0x5502c208860888088a088e090f0918091a091c091e097d0988098a098c09d00a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq1092 r) rfl
  let h5 := pos h (eq1093 r) rfl
  let h6 := pos h (eq1094 r) rfl
  let h7 := pos h (eq1096 r) rfl
  let h8 := pos h (eq1221 r) rfl
  let h9 := pos h (eq1222 r) rfl
  let h10 := pos h (eq1223 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1166 r) rfl
  let h13 := pos h (eq1167 r) rfl
  let h14 := pos h (eq1168 r) rfl
  let h15 := pos h (eq354 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fourTest r.q 1 8 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_8_9_up r 1 h4 h5 h6 h7)
    (cut1_10_9_8p r h8 h9 h10)
    (cut1_9_z_10p r 9 h11 h12 h13 h14)
    (cut8_1_z_9p r 1 h15)
    (cut8_10_z_up r 1 8 h16)
    (cut8_9_z_10p r 1)
    (cut10_1_z_up r 8 9)
    (cut10_8_z_up r 8 1)
    (cut10_9_z_up r 8 10)
    (cut9_1_10_up r 9)
    (cut9_8_10_up r 1)
    (cut9_10_z_up r 10 8)

theorem seed14493 (r : Model) : Yes (asgn r) (seeds 14493) :=
  moveClause r 14493 (sparseMask 0x360040004a0054005b005f01c001e201e801ee01f4090009040908090c09120918091a091c091e09740978097c09800988098a098c098e09900a490ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq28 r) rfl
  let h9 := pos h (eq33 r) rfl
  let h10 := pos h (eq38 r) rfl
  let h11 := pos h (eq43 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq242 r) rfl
  let h19 := pos h (eq245 r) rfl
  let h20 := pos h (eq248 r) rfl
  let h21 := pos h (eq251 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1155 r) rfl
  let h24 := pos h (eq1157 r) rfl
  let h25 := pos h (eq1159 r) rfl
  let h26 := pos h (eq1162 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1213 r) rfl
  let h29 := pos h (eq1215 r) rfl
  let h30 := pos h (eq1217 r) rfl
  fourTest r.q 1 9 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_10_up r 1 h4 h5 h6 h7)
    (cut1_0_10_9p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 0 h12 h13 h14 h15 h16)
    (cut9_1_z_10p r 1)
    (cut9_0_z_up r 1 9 h17)
    (cut9_10_z_up r 1 0)
    (cut0_1_9_10p r h18 h19 h20 h21)
    (cut0_9_z_up r 9 1 h22 h23 h24 h25 h26)
    (cut0_10_9_up r 0 h27 h28 h29 h30)
    (cut10_1_z_up r 0 10)
    (cut10_9_z_up r 0 1)
    (cut10_0_z_up r 0 9)

theorem seed14494 (r : Model) : Yes (asgn r) (seeds 14494) :=
  moveClause r 14494 (sparseMask 0x370218021c021e0222029202940296029802d4030b0326032a032c033003a003a203a603e20710071207140716071807260728072a072e079e0918091c091e092009260928092a092c092e095c095e09600a490a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1167 r) rfl
  let h6 := pos h (eq1168 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq406 r) rfl
  let h10 := pos h (eq407 r) rfl
  let h11 := pos h (eq409 r) rfl
  let h12 := pos h (eq905 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq269 r) rfl
  let h21 := pos h (eq271 r) rfl
  let h22 := pos h (eq272 r) rfl
  let h23 := pos h (eq274 r) rfl
  let h24 := pos h (eq1172 r) rfl
  let h25 := pos h (eq1173 r) rfl
  let h26 := pos h (eq1174 r) rfl
  let h27 := pos h (eq1175 r) rfl
  let h28 := pos h (eq1176 r) rfl
  let h29 := pos h (eq916 r) rfl
  let h30 := pos h (eq917 r) rfl
  let h31 := pos h (eq918 r) rfl
  let h32 := pos h (eq920 r) rfl
  let h33 := pos h (eq330 r) rfl
  let h34 := pos h (eq331 r) rfl
  let h35 := pos h (eq332 r) rfl
  let h36 := pos h (eq333 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq465 r) rfl
  let h41 := pos h (eq466 r) rfl
  let h42 := pos h (eq468 r) rfl
  fourTest r.q 1 9 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_6_up r 1 h4 h5 h6 h7)
    (cut1_2_6_9p r h8 h9 h10 h11)
    (cut1_6_z_up r 6 2 h12 h13 h14 h15 h16)
    (cut9_1_z_up r 1 6 h17)
    (cut9_2_z_up r 1 9 h18)
    (cut9_6_z_up r 1 2 h19)
    (cut2_1_9_6p r h20 h21 h22 h23)
    (cut2_9_z_up r 9 1 h24 h25 h26 h27 h28)
    (cut2_6_9_up r 2 h29 h30 h31 h32)
    (cut6_1_z_up r 2 6 h33 h34 h35 h36)
    (cut6_9_z_up r 2 1 h37 h38 h39)
    (cut6_2_z_9p r 2 h40 h41 h42)

theorem seed14495 (r : Model) : Yes (asgn r) (seeds 14495) :=
  moveClause r 14495 (sparseMask 0x410218021a021e022202aa02ac02ae02d4030b03260328032c033003b803bc03e207d607d807da07dc07de07ea07ec07ee07f208560918091a091e092009260928092a092c092e096609680a490aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1168 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq405 r) rfl
  let h10 := pos h (eq407 r) rfl
  let h11 := pos h (eq409 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq269 r) rfl
  let h21 := pos h (eq270 r) rfl
  let h22 := pos h (eq272 r) rfl
  let h23 := pos h (eq274 r) rfl
  let h24 := pos h (eq1172 r) rfl
  let h25 := pos h (eq1173 r) rfl
  let h26 := pos h (eq1174 r) rfl
  let h27 := pos h (eq1175 r) rfl
  let h28 := pos h (eq1176 r) rfl
  let h29 := pos h (eq1014 r) rfl
  let h30 := pos h (eq1015 r) rfl
  let h31 := pos h (eq1016 r) rfl
  let h32 := pos h (eq1018 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq477 r) rfl
  let h39 := pos h (eq479 r) rfl
  fourTest r.q 1 9 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_7_up r 1 h4 h5 h6 h7)
    (cut1_2_7_9p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 2 h12 h13 h14 h15 h16)
    (cut9_1_z_up r 1 7 h17)
    (cut9_2_z_up r 1 9 h18)
    (cut9_7_z_up r 1 2 h19)
    (cut2_1_9_7p r h20 h21 h22 h23)
    (cut2_9_z_up r 9 1 h24 h25 h26 h27 h28)
    (cut2_7_9_up r 2 h29 h30 h31 h32)
    (cut7_1_z_up r 2 7 h33 h34 h35)
    (cut7_9_z_up r 2 1 h36 h37)
    (cut7_2_z_9p r 2 h38 h39)

theorem seed14496 (r : Model) : Yes (asgn r) (seeds 14496) :=
  moveClause r 14496 (sparseMask 0x4b0218021a021c022202c002c202d4030b03260328032a033003d003e208860888088a088c088e0898089a089c08a008f60918091a091c092009260928092a092c092e096e0a490aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq405 r) rfl
  let h10 := pos h (eq406 r) rfl
  let h11 := pos h (eq409 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq1148 r) rfl
  let h20 := pos h (eq269 r) rfl
  let h21 := pos h (eq270 r) rfl
  let h22 := pos h (eq271 r) rfl
  let h23 := pos h (eq274 r) rfl
  let h24 := pos h (eq1172 r) rfl
  let h25 := pos h (eq1173 r) rfl
  let h26 := pos h (eq1174 r) rfl
  let h27 := pos h (eq1175 r) rfl
  let h28 := pos h (eq1176 r) rfl
  let h29 := pos h (eq1101 r) rfl
  let h30 := pos h (eq1102 r) rfl
  let h31 := pos h (eq1103 r) rfl
  let h32 := pos h (eq1105 r) rfl
  let h33 := pos h (eq353 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq1208 r) rfl
  let h36 := pos h (eq489 r) rfl
  fourTest r.q 1 9 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_8_up r 1 h4 h5 h6 h7)
    (cut1_2_8_9p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 2 h12 h13 h14 h15 h16)
    (cut9_1_z_up r 1 8 h17)
    (cut9_2_z_up r 1 9 h18)
    (cut9_8_z_up r 1 2 h19)
    (cut2_1_9_8p r h20 h21 h22 h23)
    (cut2_9_z_up r 9 1 h24 h25 h26 h27 h28)
    (cut2_8_9_up r 2 h29 h30 h31 h32)
    (cut8_1_z_up r 2 8 h33 h34)
    (cut8_9_z_up r 2 1 h35)
    (cut8_2_z_9p r 2 h36)

theorem seed14497 (r : Model) : Yes (asgn r) (seeds 14497) :=
  moveClause r 14497 (sparseMask 0x5f0218021a021c021e030b03260328032a032c03e20918091a091c091e09260928092a092c092e0988098a098c098e0990099409960998099a0a490ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq405 r) rfl
  let h10 := pos h (eq406 r) rfl
  let h11 := pos h (eq407 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq269 r) rfl
  let h19 := pos h (eq270 r) rfl
  let h20 := pos h (eq271 r) rfl
  let h21 := pos h (eq272 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1228 r) rfl
  let h29 := pos h (eq1229 r) rfl
  let h30 := pos h (eq1230 r) rfl
  fourTest r.q 1 9 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_10_up r 1 h4 h5 h6 h7)
    (cut1_2_10_9p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 2 h12 h13 h14 h15 h16)
    (cut9_1_z_10p r 1)
    (cut9_2_z_up r 1 9 h17)
    (cut9_10_z_up r 1 2)
    (cut2_1_9_10p r h18 h19 h20 h21)
    (cut2_9_z_up r 9 1 h22 h23 h24 h25 h26)
    (cut2_10_9_up r 2 h27 h28 h29 h30)
    (cut10_1_z_up r 2 10)
    (cut10_9_z_up r 2 1)
    (cut10_2_z_up r 2 9)

theorem seed14498 (r : Model) : Yes (asgn r) (seeds 14498) :=
  moveClause r 14498 (sparseMask 0x2d023c023e024002440278027a027c027e028002d4041904360438043a043e048e04900492049604ea063406360638063a063c066406660668066c06d0091a091c091e0920093409360938093a093c09500952095409560a490aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq1166 r) rfl
  let h5 := pos h (eq1167 r) rfl
  let h6 := pos h (eq1168 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq540 r) rfl
  let h9 := pos h (eq541 r) rfl
  let h10 := pos h (eq542 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq795 r) rfl
  let h13 := pos h (eq796 r) rfl
  let h14 := pos h (eq797 r) rfl
  let h15 := pos h (eq798 r) rfl
  let h16 := pos h (eq799 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq289 r) rfl
  let h23 := pos h (eq291 r) rfl
  let h24 := pos h (eq1179 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq819 r) rfl
  let h30 := pos h (eq820 r) rfl
  let h31 := pos h (eq821 r) rfl
  let h32 := pos h (eq823 r) rfl
  let h33 := pos h (eq317 r) rfl
  let h34 := pos h (eq318 r) rfl
  let h35 := pos h (eq319 r) rfl
  let h36 := pos h (eq320 r) rfl
  let h37 := pos h (eq321 r) rfl
  let h38 := pos h (eq1193 r) rfl
  let h39 := pos h (eq1194 r) rfl
  let h40 := pos h (eq1195 r) rfl
  let h41 := pos h (eq1196 r) rfl
  let h42 := pos h (eq584 r) rfl
  let h43 := pos h (eq585 r) rfl
  let h44 := pos h (eq586 r) rfl
  let h45 := pos h (eq588 r) rfl
  fourTest r.q 1 9 3 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_5_up r 1 h4 h5 h6 h7)
    (cut1_3_5_9p r h8 h9 h10 h11)
    (cut1_5_z_up r 5 3 h12 h13 h14 h15 h16)
    (cut9_1_z_up r 1 5 h17)
    (cut9_3_z_up r 1 9 h18)
    (cut9_5_z_up r 1 3 h19)
    (cut3_1_9_5p r h20 h21 h22 h23)
    (cut3_9_z_up r 9 1 h24 h25 h26 h27 h28)
    (cut3_5_9_up r 3 h29 h30 h31 h32)
    (cut5_1_z_up r 3 5 h33 h34 h35 h36 h37)
    (cut5_9_z_up r 3 1 h38 h39 h40 h41)
    (cut5_3_z_9p r 3 h42 h43 h44 h45)

theorem seed14499 (r : Model) : Yes (asgn r) (seeds 14499) :=
  moveClause r 14499 (sparseMask 0x37023a023e02400244029202940296029802d4041904340438043a043e04a804aa04ae04ea07100712071407160718073c073e07400744079e0918091c091e0920093409360938093a093c095c095e09600a490af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1167 r) rfl
  let h6 := pos h (eq1168 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq541 r) rfl
  let h10 := pos h (eq542 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq905 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq286 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq289 r) rfl
  let h23 := pos h (eq291 r) rfl
  let h24 := pos h (eq1179 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq927 r) rfl
  let h30 := pos h (eq928 r) rfl
  let h31 := pos h (eq929 r) rfl
  let h32 := pos h (eq931 r) rfl
  let h33 := pos h (eq330 r) rfl
  let h34 := pos h (eq331 r) rfl
  let h35 := pos h (eq332 r) rfl
  let h36 := pos h (eq333 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq597 r) rfl
  let h41 := pos h (eq598 r) rfl
  let h42 := pos h (eq600 r) rfl
  fourTest r.q 1 9 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_6_up r 1 h4 h5 h6 h7)
    (cut1_3_6_9p r h8 h9 h10 h11)
    (cut1_6_z_up r 6 3 h12 h13 h14 h15 h16)
    (cut9_1_z_up r 1 6 h17)
    (cut9_3_z_up r 1 9 h18)
    (cut9_6_z_up r 1 3 h19)
    (cut3_1_9_6p r h20 h21 h22 h23)
    (cut3_9_z_up r 9 1 h24 h25 h26 h27 h28)
    (cut3_6_9_up r 3 h29 h30 h31 h32)
    (cut6_1_z_up r 3 6 h33 h34 h35 h36)
    (cut6_9_z_up r 3 1 h37 h38 h39)
    (cut6_3_z_9p r 3 h40 h41 h42)

theorem seed14500 (r : Model) : Yes (asgn r) (seeds 14500) :=
  moveClause r 14500 (sparseMask 0x41023a023c0240024402aa02ac02ae02d4041904340436043a043e04c004c404ea07d607d807da07dc07de07fe08000802080608560918091a091e0920093409360938093a093c096609680a490b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1168 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq542 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq286 r) rfl
  let h21 := pos h (eq287 r) rfl
  let h22 := pos h (eq289 r) rfl
  let h23 := pos h (eq291 r) rfl
  let h24 := pos h (eq1179 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq1024 r) rfl
  let h30 := pos h (eq1025 r) rfl
  let h31 := pos h (eq1026 r) rfl
  let h32 := pos h (eq1028 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq609 r) rfl
  let h39 := pos h (eq611 r) rfl
  fourTest r.q 1 9 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_7_up r 1 h4 h5 h6 h7)
    (cut1_3_7_9p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 3 h12 h13 h14 h15 h16)
    (cut9_1_z_up r 1 7 h17)
    (cut9_3_z_up r 1 9 h18)
    (cut9_7_z_up r 1 3 h19)
    (cut3_1_9_7p r h20 h21 h22 h23)
    (cut3_9_z_up r 9 1 h24 h25 h26 h27 h28)
    (cut3_7_9_up r 3 h29 h30 h31 h32)
    (cut7_1_z_up r 3 7 h33 h34 h35)
    (cut7_9_z_up r 3 1 h36 h37)
    (cut7_3_z_9p r 3 h38 h39)

theorem seed14501 (r : Model) : Yes (asgn r) (seeds 14501) :=
  moveClause r 14501 (sparseMask 0x4b023a023c023e024402c002c202d40419043404360438043e04d804ea08860888088a088c088e08aa08ac08ae08b208f60918091a091c0920093409360938093a093c096e0a490b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq541 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq1148 r) rfl
  let h20 := pos h (eq286 r) rfl
  let h21 := pos h (eq287 r) rfl
  let h22 := pos h (eq288 r) rfl
  let h23 := pos h (eq291 r) rfl
  let h24 := pos h (eq1179 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq1110 r) rfl
  let h30 := pos h (eq1111 r) rfl
  let h31 := pos h (eq1112 r) rfl
  let h32 := pos h (eq1114 r) rfl
  let h33 := pos h (eq353 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq1208 r) rfl
  let h36 := pos h (eq621 r) rfl
  fourTest r.q 1 9 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_8_up r 1 h4 h5 h6 h7)
    (cut1_3_8_9p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut9_1_z_up r 1 8 h17)
    (cut9_3_z_up r 1 9 h18)
    (cut9_8_z_up r 1 3 h19)
    (cut3_1_9_8p r h20 h21 h22 h23)
    (cut3_9_z_up r 9 1 h24 h25 h26 h27 h28)
    (cut3_8_9_up r 3 h29 h30 h31 h32)
    (cut8_1_z_up r 3 8 h33 h34)
    (cut8_9_z_up r 3 1 h35)
    (cut8_3_z_9p r 3 h36)

theorem seed14502 (r : Model) : Yes (asgn r) (seeds 14502) :=
  moveClause r 14502 (sparseMask 0x5f023a023c023e02400419043404360438043a04ea0918091a091c091e093409360938093a093c0988098a098c098e099009a009a209a409a60a490b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq541 r) rfl
  let h11 := pos h (eq542 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq286 r) rfl
  let h19 := pos h (eq287 r) rfl
  let h20 := pos h (eq288 r) rfl
  let h21 := pos h (eq289 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1234 r) rfl
  let h29 := pos h (eq1235 r) rfl
  let h30 := pos h (eq1236 r) rfl
  fourTest r.q 1 9 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_10_up r 1 h4 h5 h6 h7)
    (cut1_3_10_9p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 3 h12 h13 h14 h15 h16)
    (cut9_1_z_10p r 1)
    (cut9_3_z_up r 1 9 h17)
    (cut9_10_z_up r 1 3)
    (cut3_1_9_10p r h18 h19 h20 h21)
    (cut3_9_z_up r 9 1 h22 h23 h24 h25 h26)
    (cut3_10_9_up r 3 h27 h28 h29 h30)
    (cut10_1_z_up r 3 10)
    (cut10_9_z_up r 3 1)
    (cut10_3_z_up r 3 9)

theorem seed14503 (r : Model) : Yes (asgn r) (seeds 14503) :=
  moveClause r 14503 (sparseMask 0x2d025e0260026202660278027a027c027e028002d40521053e054005420546059005920594059805ec063406360638063a063c067c067e0680068406d0091a091c091e09200942094409460948094a09500952095409560a490b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq1166 r) rfl
  let h5 := pos h (eq1167 r) rfl
  let h6 := pos h (eq1168 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq672 r) rfl
  let h9 := pos h (eq673 r) rfl
  let h10 := pos h (eq674 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq795 r) rfl
  let h13 := pos h (eq796 r) rfl
  let h14 := pos h (eq797 r) rfl
  let h15 := pos h (eq798 r) rfl
  let h16 := pos h (eq799 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq304 r) rfl
  let h21 := pos h (eq305 r) rfl
  let h22 := pos h (eq306 r) rfl
  let h23 := pos h (eq308 r) rfl
  let h24 := pos h (eq1186 r) rfl
  let h25 := pos h (eq1187 r) rfl
  let h26 := pos h (eq1188 r) rfl
  let h27 := pos h (eq1189 r) rfl
  let h28 := pos h (eq1190 r) rfl
  let h29 := pos h (eq831 r) rfl
  let h30 := pos h (eq832 r) rfl
  let h31 := pos h (eq833 r) rfl
  let h32 := pos h (eq835 r) rfl
  let h33 := pos h (eq317 r) rfl
  let h34 := pos h (eq318 r) rfl
  let h35 := pos h (eq319 r) rfl
  let h36 := pos h (eq320 r) rfl
  let h37 := pos h (eq321 r) rfl
  let h38 := pos h (eq1193 r) rfl
  let h39 := pos h (eq1194 r) rfl
  let h40 := pos h (eq1195 r) rfl
  let h41 := pos h (eq1196 r) rfl
  let h42 := pos h (eq713 r) rfl
  let h43 := pos h (eq714 r) rfl
  let h44 := pos h (eq715 r) rfl
  let h45 := pos h (eq717 r) rfl
  fourTest r.q 1 9 4 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_5_up r 1 h4 h5 h6 h7)
    (cut1_4_5_9p r h8 h9 h10 h11)
    (cut1_5_z_up r 5 4 h12 h13 h14 h15 h16)
    (cut9_1_z_up r 1 5 h17)
    (cut9_4_z_up r 1 9 h18)
    (cut9_5_z_up r 1 4 h19)
    (cut4_1_9_5p r h20 h21 h22 h23)
    (cut4_9_z_up r 9 1 h24 h25 h26 h27 h28)
    (cut4_5_9_up r 4 h29 h30 h31 h32)
    (cut5_1_z_up r 4 5 h33 h34 h35 h36 h37)
    (cut5_9_z_up r 4 1 h38 h39 h40 h41)
    (cut5_4_z_9p r 4 h42 h43 h44 h45)

theorem seed14504 (r : Model) : Yes (asgn r) (seeds 14504) :=
  moveClause r 14504 (sparseMask 0x37025c026002620266029202940296029802d40521053c05400542054605aa05ac05b005ec07100712071407160718075207540756075a079e0918091c091e09200942094409460948094a095c095e09600a490b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1167 r) rfl
  let h6 := pos h (eq1168 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq673 r) rfl
  let h10 := pos h (eq674 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq905 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq303 r) rfl
  let h21 := pos h (eq305 r) rfl
  let h22 := pos h (eq306 r) rfl
  let h23 := pos h (eq308 r) rfl
  let h24 := pos h (eq1186 r) rfl
  let h25 := pos h (eq1187 r) rfl
  let h26 := pos h (eq1188 r) rfl
  let h27 := pos h (eq1189 r) rfl
  let h28 := pos h (eq1190 r) rfl
  let h29 := pos h (eq938 r) rfl
  let h30 := pos h (eq939 r) rfl
  let h31 := pos h (eq940 r) rfl
  let h32 := pos h (eq942 r) rfl
  let h33 := pos h (eq330 r) rfl
  let h34 := pos h (eq331 r) rfl
  let h35 := pos h (eq332 r) rfl
  let h36 := pos h (eq333 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq726 r) rfl
  let h41 := pos h (eq727 r) rfl
  let h42 := pos h (eq729 r) rfl
  fourTest r.q 1 9 4 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_6_up r 1 h4 h5 h6 h7)
    (cut1_4_6_9p r h8 h9 h10 h11)
    (cut1_6_z_up r 6 4 h12 h13 h14 h15 h16)
    (cut9_1_z_up r 1 6 h17)
    (cut9_4_z_up r 1 9 h18)
    (cut9_6_z_up r 1 4 h19)
    (cut4_1_9_6p r h20 h21 h22 h23)
    (cut4_9_z_up r 9 1 h24 h25 h26 h27 h28)
    (cut4_6_9_up r 4 h29 h30 h31 h32)
    (cut6_1_z_up r 4 6 h33 h34 h35 h36)
    (cut6_9_z_up r 4 1 h37 h38 h39)
    (cut6_4_z_9p r 4 h40 h41 h42)

theorem seed14505 (r : Model) : Yes (asgn r) (seeds 14505) :=
  moveClause r 14505 (sparseMask 0x41025c025e0262026602aa02ac02ae02d40521053c053e0542054605c205c605ec07d607d807da07dc07de081208140816081a08560918091a091e09200942094409460948094a096609680a490b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1168 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq674 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq303 r) rfl
  let h21 := pos h (eq304 r) rfl
  let h22 := pos h (eq306 r) rfl
  let h23 := pos h (eq308 r) rfl
  let h24 := pos h (eq1186 r) rfl
  let h25 := pos h (eq1187 r) rfl
  let h26 := pos h (eq1188 r) rfl
  let h27 := pos h (eq1189 r) rfl
  let h28 := pos h (eq1190 r) rfl
  let h29 := pos h (eq1034 r) rfl
  let h30 := pos h (eq1035 r) rfl
  let h31 := pos h (eq1036 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq738 r) rfl
  let h39 := pos h (eq740 r) rfl
  fourTest r.q 1 9 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_7_up r 1 h4 h5 h6 h7)
    (cut1_4_7_9p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 4 h12 h13 h14 h15 h16)
    (cut9_1_z_up r 1 7 h17)
    (cut9_4_z_up r 1 9 h18)
    (cut9_7_z_up r 1 4 h19)
    (cut4_1_9_7p r h20 h21 h22 h23)
    (cut4_9_z_up r 9 1 h24 h25 h26 h27 h28)
    (cut4_7_9_up r 4 h29 h30 h31 h32)
    (cut7_1_z_up r 4 7 h33 h34 h35)
    (cut7_9_z_up r 4 1 h36 h37)
    (cut7_4_z_9p r 4 h38 h39)

theorem seed14506 (r : Model) : Yes (asgn r) (seeds 14506) :=
  moveClause r 14506 (sparseMask 0x4b025c025e0260026602c002c202d40521053c053e0540054605da05ec08860888088a088c088e08bc08be08c008c408f60918091a091c09200942094409460948094a096e0a490b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq673 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1148 r) rfl
  let h20 := pos h (eq303 r) rfl
  let h21 := pos h (eq304 r) rfl
  let h22 := pos h (eq305 r) rfl
  let h23 := pos h (eq308 r) rfl
  let h24 := pos h (eq1186 r) rfl
  let h25 := pos h (eq1187 r) rfl
  let h26 := pos h (eq1188 r) rfl
  let h27 := pos h (eq1189 r) rfl
  let h28 := pos h (eq1190 r) rfl
  let h29 := pos h (eq1119 r) rfl
  let h30 := pos h (eq1120 r) rfl
  let h31 := pos h (eq1121 r) rfl
  let h32 := pos h (eq1123 r) rfl
  let h33 := pos h (eq353 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq1208 r) rfl
  let h36 := pos h (eq750 r) rfl
  fourTest r.q 1 9 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_8_up r 1 h4 h5 h6 h7)
    (cut1_4_8_9p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut9_1_z_up r 1 8 h17)
    (cut9_4_z_up r 1 9 h18)
    (cut9_8_z_up r 1 4 h19)
    (cut4_1_9_8p r h20 h21 h22 h23)
    (cut4_9_z_up r 9 1 h24 h25 h26 h27 h28)
    (cut4_8_9_up r 4 h29 h30 h31 h32)
    (cut8_1_z_up r 4 8 h33 h34)
    (cut8_9_z_up r 4 1 h35)
    (cut8_4_z_9p r 4 h36)

theorem seed14507 (r : Model) : Yes (asgn r) (seeds 14507) :=
  moveClause r 14507 (sparseMask 0x5f025c025e026002620521053c053e0540054205ec0918091a091c091e0942094409460948094a0988098a098c098e099009ac09ae09b009b20a490b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq673 r) rfl
  let h11 := pos h (eq674 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq303 r) rfl
  let h19 := pos h (eq304 r) rfl
  let h20 := pos h (eq305 r) rfl
  let h21 := pos h (eq306 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1240 r) rfl
  let h29 := pos h (eq1241 r) rfl
  let h30 := pos h (eq1242 r) rfl
  fourTest r.q 1 9 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_10_up r 1 h4 h5 h6 h7)
    (cut1_4_10_9p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut9_1_z_10p r 1)
    (cut9_4_z_up r 1 9 h17)
    (cut9_10_z_up r 1 4)
    (cut4_1_9_10p r h18 h19 h20 h21)
    (cut4_9_z_up r 9 1 h22 h23 h24 h25 h26)
    (cut4_10_9_up r 4 h27 h28 h29 h30)
    (cut10_1_z_up r 4 10)
    (cut10_9_z_up r 4 1)
    (cut10_4_z_up r 4 9)

theorem seed14508 (r : Model) : Yes (asgn r) (seeds 14508) :=
  moveClause r 14508 (sparseMask 0x37027a027c0280029202940296029802d4061b06360638063c06940696069a06d006e707120714071607180768076a076e079e0918091c091e09200950095209540956095c095e09600a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1167 r) rfl
  let h6 := pos h (eq1168 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq796 r) rfl
  let h9 := pos h (eq797 r) rfl
  let h10 := pos h (eq799 r) rfl
  let h11 := pos h (eq906 r) rfl
  let h12 := pos h (eq907 r) rfl
  let h13 := pos h (eq908 r) rfl
  let h14 := pos h (eq909 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq318 r) rfl
  let h19 := pos h (eq319 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq1193 r) rfl
  let h22 := pos h (eq1194 r) rfl
  let h23 := pos h (eq1195 r) rfl
  let h24 := pos h (eq1196 r) rfl
  let h25 := pos h (eq949 r) rfl
  let h26 := pos h (eq950 r) rfl
  let h27 := pos h (eq952 r) rfl
  let h28 := pos h (eq330 r) rfl
  let h29 := pos h (eq331 r) rfl
  let h30 := pos h (eq332 r) rfl
  let h31 := pos h (eq333 r) rfl
  let h32 := pos h (eq1199 r) rfl
  let h33 := pos h (eq1200 r) rfl
  let h34 := pos h (eq1201 r) rfl
  let h35 := pos h (eq843 r) rfl
  let h36 := pos h (eq844 r) rfl
  let h37 := pos h (eq846 r) rfl
  fourTest r.q 1 9 5 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_6_up r 1 h4 h5 h6 h7)
    (cut1_5_6_9p r h8 h9 h10)
    (cut1_6_z_5p r 6 h11 h12 h13 h14)
    (cut9_1_z_up r 1 6 h15)
    (cut9_5_z_up r 1 9 h16)
    (cut9_6_z_up r 1 5 h17)
    (cut5_1_9_6p r h18 h19 h20)
    (cut5_9_z_up r 9 1 h21 h22 h23 h24)
    (cut5_6_9_up r 5 h25 h26 h27)
    (cut6_1_z_up r 5 6 h28 h29 h30 h31)
    (cut6_9_z_up r 5 1 h32 h33 h34)
    (cut6_5_z_9p r 5 h35 h36 h37)

theorem seed14509 (r : Model) : Yes (asgn r) (seeds 14509) :=
  moveClause r 14509 (sparseMask 0x410278027c028002aa02ac02ae02d4061b06340638063c06aa06ae06d007b107d807da07dc07de08260828082c08560918091a091e09200950095209540956096609680a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1168 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq795 r) rfl
  let h9 := pos h (eq797 r) rfl
  let h10 := pos h (eq799 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1007 r) rfl
  let h14 := pos h (eq1008 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq317 r) rfl
  let h19 := pos h (eq319 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq1193 r) rfl
  let h22 := pos h (eq1194 r) rfl
  let h23 := pos h (eq1195 r) rfl
  let h24 := pos h (eq1196 r) rfl
  let h25 := pos h (eq1044 r) rfl
  let h26 := pos h (eq1045 r) rfl
  let h27 := pos h (eq1047 r) rfl
  let h28 := pos h (eq342 r) rfl
  let h29 := pos h (eq343 r) rfl
  let h30 := pos h (eq344 r) rfl
  let h31 := pos h (eq1204 r) rfl
  let h32 := pos h (eq1205 r) rfl
  let h33 := pos h (eq854 r) rfl
  let h34 := pos h (eq856 r) rfl
  fourTest r.q 1 9 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_7_up r 1 h4 h5 h6 h7)
    (cut1_5_7_9p r h8 h9 h10)
    (cut1_7_z_5p r 7 h11 h12 h13 h14)
    (cut9_1_z_up r 1 7 h15)
    (cut9_5_z_up r 1 9 h16)
    (cut9_7_z_up r 1 5 h17)
    (cut5_1_9_7p r h18 h19 h20)
    (cut5_9_z_up r 9 1 h21 h22 h23 h24)
    (cut5_7_9_up r 5 h25 h26 h27)
    (cut7_1_z_up r 5 7 h28 h29 h30)
    (cut7_9_z_up r 5 1 h31 h32)
    (cut7_5_z_9p r 5 h33 h34)

theorem seed14510 (r : Model) : Yes (asgn r) (seeds 14510) :=
  moveClause r 14510 (sparseMask 0x4b0278027a028002c002c202d4061b06340636063c06c006d008650888088a088c088e08ce08d008d408f60918091a091c09200950095209540956096e0a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq795 r) rfl
  let h9 := pos h (eq796 r) rfl
  let h10 := pos h (eq799 r) rfl
  let h11 := pos h (eq1093 r) rfl
  let h12 := pos h (eq1094 r) rfl
  let h13 := pos h (eq1095 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1148 r) rfl
  let h18 := pos h (eq317 r) rfl
  let h19 := pos h (eq318 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq1193 r) rfl
  let h22 := pos h (eq1194 r) rfl
  let h23 := pos h (eq1195 r) rfl
  let h24 := pos h (eq1196 r) rfl
  let h25 := pos h (eq1128 r) rfl
  let h26 := pos h (eq1129 r) rfl
  let h27 := pos h (eq1131 r) rfl
  let h28 := pos h (eq353 r) rfl
  let h29 := pos h (eq354 r) rfl
  let h30 := pos h (eq1208 r) rfl
  let h31 := pos h (eq865 r) rfl
  fourTest r.q 1 9 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_8_up r 1 h4 h5 h6 h7)
    (cut1_5_8_9p r h8 h9 h10)
    (cut1_8_z_5p r 8 h11 h12 h13 h14)
    (cut9_1_z_up r 1 8 h15)
    (cut9_5_z_up r 1 9 h16)
    (cut9_8_z_up r 1 5 h17)
    (cut5_1_9_8p r h18 h19 h20)
    (cut5_9_z_up r 9 1 h21 h22 h23 h24)
    (cut5_8_9_up r 5 h25 h26 h27)
    (cut8_1_z_up r 5 8 h28 h29)
    (cut8_9_z_up r 5 1 h30)
    (cut8_5_z_9p r 5 h31)

theorem seed14511 (r : Model) : Yes (asgn r) (seeds 14511) :=
  moveClause r 14511 (sparseMask 0x5f0278027a027c061b06340636063806d00918091a091c091e09500952095409560971098a098c098e099009b809ba09bc0a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq795 r) rfl
  let h9 := pos h (eq796 r) rfl
  let h10 := pos h (eq797 r) rfl
  let h11 := pos h (eq1222 r) rfl
  let h12 := pos h (eq1223 r) rfl
  let h13 := pos h (eq1224 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq317 r) rfl
  let h17 := pos h (eq318 r) rfl
  let h18 := pos h (eq319 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1247 r) rfl
  fourTest r.q 1 9 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_10_up r 1 h4 h5 h6 h7)
    (cut1_5_10_9p r h8 h9 h10)
    (cut1_10_z_5p r 10 h11 h12 h13 h14)
    (cut9_1_z_10p r 1)
    (cut9_5_z_up r 1 9 h15)
    (cut9_10_z_up r 1 5)
    (cut5_1_9_10p r h16 h17 h18)
    (cut5_9_z_up r 9 1 h19 h20 h21 h22)
    (cut5_10_9_up r 5 h23 h24 h25)
    (cut10_1_z_up r 5 10)
    (cut10_9_z_up r 5 1)
    (cut10_5_z_up r 5 9)

theorem seed14512 (r : Model) : Yes (asgn r) (seeds 14512) :=
  moveClause r 14512 (sparseMask 0x410294029802aa02ac02ae02d406f9071007140718077c0780079e07b507d607da07dc07de0838083c08560918091a091e0920095c095e0960096609680a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1168 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq905 r) rfl
  let h9 := pos h (eq907 r) rfl
  let h10 := pos h (eq909 r) rfl
  let h11 := pos h (eq1004 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1007 r) rfl
  let h14 := pos h (eq1008 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq331 r) rfl
  let h19 := pos h (eq333 r) rfl
  let h20 := pos h (eq1199 r) rfl
  let h21 := pos h (eq1200 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq1053 r) rfl
  let h24 := pos h (eq1055 r) rfl
  let h25 := pos h (eq342 r) rfl
  let h26 := pos h (eq343 r) rfl
  let h27 := pos h (eq344 r) rfl
  let h28 := pos h (eq1204 r) rfl
  let h29 := pos h (eq1205 r) rfl
  let h30 := pos h (eq959 r) rfl
  let h31 := pos h (eq961 r) rfl
  fourTest r.q 1 9 6 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_7_up r 1 h4 h5 h6 h7)
    (cut1_6_7_9p r h8 h9 h10)
    (cut1_7_z_6p r 7 h11 h12 h13 h14)
    (cut9_1_z_up r 1 7 h15)
    (cut9_6_z_up r 1 9 h16)
    (cut9_7_z_up r 1 6 h17)
    (cut6_1_9_7p r h18 h19)
    (cut6_9_z_up r 9 1 h20 h21 h22)
    (cut6_7_9_up r 6 h23 h24)
    (cut7_1_z_up r 6 7 h25 h26 h27)
    (cut7_9_z_up r 6 1 h28 h29)
    (cut7_6_z_9p r 6 h30 h31)

theorem seed14513 (r : Model) : Yes (asgn r) (seeds 14513) :=
  moveClause r 14513 (sparseMask 0x4b0292029802c002c202d406f90710071207180790079e08690886088a088c088e08de08e208f60918091a091c0920095c095e0960096e0a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq905 r) rfl
  let h9 := pos h (eq906 r) rfl
  let h10 := pos h (eq909 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1094 r) rfl
  let h13 := pos h (eq1095 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1148 r) rfl
  let h18 := pos h (eq330 r) rfl
  let h19 := pos h (eq333 r) rfl
  let h20 := pos h (eq1199 r) rfl
  let h21 := pos h (eq1200 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq1136 r) rfl
  let h24 := pos h (eq1138 r) rfl
  let h25 := pos h (eq353 r) rfl
  let h26 := pos h (eq354 r) rfl
  let h27 := pos h (eq1208 r) rfl
  let h28 := pos h (eq969 r) rfl
  fourTest r.q 1 9 6 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_8_up r 1 h4 h5 h6 h7)
    (cut1_6_8_9p r h8 h9 h10)
    (cut1_8_z_6p r 8 h11 h12 h13 h14)
    (cut9_1_z_up r 1 8 h15)
    (cut9_6_z_up r 1 9 h16)
    (cut9_8_z_up r 1 6 h17)
    (cut6_1_9_8p r h18 h19)
    (cut6_9_z_up r 9 1 h20 h21 h22)
    (cut6_8_9_up r 6 h23 h24)
    (cut8_1_z_up r 6 8 h25 h26)
    (cut8_9_z_up r 6 1 h27)
    (cut8_6_z_9p r 6 h28)

theorem seed14514 (r : Model) : Yes (asgn r) (seeds 14514) :=
  moveClause r 14514 (sparseMask 0x5f0292029406f9071007120714079e0918091a091c091e095c095e096009750988098c098e099009c209c40a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq905 r) rfl
  let h9 := pos h (eq906 r) rfl
  let h10 := pos h (eq907 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1223 r) rfl
  let h13 := pos h (eq1224 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq330 r) rfl
  let h17 := pos h (eq331 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1251 r) rfl
  fourTest r.q 1 9 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_10_up r 1 h4 h5 h6 h7)
    (cut1_6_10_9p r h8 h9 h10)
    (cut1_10_z_6p r 10 h11 h12 h13 h14)
    (cut9_1_z_10p r 1)
    (cut9_6_z_up r 1 9 h15)
    (cut9_10_z_up r 1 6)
    (cut6_1_9_10p r h16 h17)
    (cut6_9_z_up r 9 1 h18 h19 h20)
    (cut6_10_9_up r 6 h21 h22)
    (cut10_1_z_up r 6 10)
    (cut10_9_z_up r 6 1)
    (cut10_6_z_up r 6 9)

theorem seed14515 (r : Model) : Yes (asgn r) (seeds 14515) :=
  moveClause r 14515 (sparseMask 0x4b02ae02c002c202d407c107d607d807de084a0856086d08860888088c088e08ee08f60918091a091c092009660968096e0a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1169 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1005 r) rfl
  let h10 := pos h (eq1008 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1093 r) rfl
  let h13 := pos h (eq1095 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq1148 r) rfl
  let h18 := pos h (eq344 r) rfl
  let h19 := pos h (eq1204 r) rfl
  let h20 := pos h (eq1205 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq353 r) rfl
  let h23 := pos h (eq354 r) rfl
  let h24 := pos h (eq1208 r) rfl
  let h25 := pos h (eq1062 r) rfl
  fourTest r.q 1 9 7 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_8_up r 1 h4 h5 h6 h7)
    (cut1_7_8_9p r h8 h9 h10)
    (cut1_8_z_7p r 8 h11 h12 h13 h14)
    (cut9_1_z_up r 1 8 h15)
    (cut9_7_z_up r 1 9 h16)
    (cut9_8_z_up r 1 7 h17)
    (cut7_1_9_8p r h18)
    (cut7_9_z_up r 9 1 h19 h20)
    (cut7_8_9_up r 7 h21)
    (cut8_1_z_up r 7 8 h22 h23)
    (cut8_9_z_up r 7 1 h24)
    (cut8_7_z_9p r 7 h25)

theorem seed14516 (r : Model) : Yes (asgn r) (seeds 14516) :=
  moveClause r 14516 (sparseMask 0x5f02aa07c107d607d807da08560918091a091c091e0966096809790988098a098e099009ca0a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1005 r) rfl
  let h10 := pos h (eq1006 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1222 r) rfl
  let h13 := pos h (eq1224 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq1068 r) rfl
  let h16 := pos h (eq342 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1205 r) rfl
  let h19 := pos h (eq1254 r) rfl
  fourTest r.q 1 9 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_10_up r 1 h4 h5 h6 h7)
    (cut1_7_10_9p r h8 h9 h10)
    (cut1_10_z_7p r 10 h11 h12 h13 h14)
    (cut9_1_z_10p r 1)
    (cut9_7_z_up r 1 9 h15)
    (cut9_10_z_up r 1 7)
    (cut7_1_9_10p r h16)
    (cut7_9_z_up r 9 1 h17 h18)
    (cut7_10_9_up r 7 h19)
    (cut10_1_z_up r 7 10)
    (cut10_9_z_up r 7 1)
    (cut10_7_z_up r 7 9)

theorem seed14517 (r : Model) : Yes (asgn r) (seeds 14517) :=
  moveClause r 14517 (sparseMask 0x5f087308860888088a08f60918091a091c091e096e097d0988098a098c09900a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1318 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1165 r) rfl
  let h5 := pos h (eq1166 r) rfl
  let h6 := pos h (eq1167 r) rfl
  let h7 := pos h (eq1168 r) rfl
  let h8 := pos h (eq1092 r) rfl
  let h9 := pos h (eq1093 r) rfl
  let h10 := pos h (eq1094 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1222 r) rfl
  let h13 := pos h (eq1223 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fourTest r.q 1 9 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_9_10_up r 1 h4 h5 h6 h7)
    (cut1_8_10_9p r h8 h9 h10)
    (cut1_10_z_8p r 10 h11 h12 h13 h14)
    (cut9_1_z_10p r 1)
    (cut9_8_z_up r 1 9 h15)
    (cut9_10_z_up r 1 8)
    (cut8_1_9_10p r )
    (cut8_9_z_up r 9 1 h16)
    (cut8_10_9_up r 8)
    (cut10_1_z_up r 8 10)
    (cut10_9_z_up r 8 1)
    (cut10_8_z_up r 8 9)

theorem seed14518 (r : Model) : Yes (asgn r) (seeds 14518) :=
  moveClause r 14518 (sparseMask 0x360040004a00540055006501e201e801ee01f402d4090009040908090c0918091a091c091e092009740978097c098009840988098a098c098e0a4d0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1223 r) rfl
  let h7 := pos h (eq1224 r) rfl
  let h8 := pos h (eq28 r) rfl
  let h9 := pos h (eq33 r) rfl
  let h10 := pos h (eq38 r) rfl
  let h11 := pos h (eq43 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq248 r) rfl
  let h20 := pos h (eq251 r) rfl
  let h21 := pos h (eq1211 r) rfl
  let h22 := pos h (eq1213 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1217 r) rfl
  let h25 := pos h (eq1219 r) rfl
  let h26 := pos h (eq1153 r) rfl
  let h27 := pos h (eq1155 r) rfl
  let h28 := pos h (eq1157 r) rfl
  let h29 := pos h (eq1159 r) rfl
  let h30 := pos h (eq363 r) rfl
  fourTest r.q 1 10 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_9_up r 1 h4 h5 h6 h7)
    (cut1_0_9_10p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 9)
    (cut10_0_z_up r 1 10)
    (cut10_9_z_up r 1 0)
    (cut0_1_10_9p r h17 h18 h19 h20)
    (cut0_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut0_9_10_up r 0 h26 h27 h28 h29)
    (cut9_1_z_up r 0 9 h30)
    (cut9_10_z_up r 0 1)
    (cut9_0_z_10p r 0)

theorem seed14519 (r : Model) : Yes (asgn r) (seeds 14519) :=
  moveClause r 14519 (sparseMask 0x2d021a021c021e02200278027a027c027e028003110328032a032c032e03860388038a038c063406360638063a063c064c064e06500652098a098c098e0990099409960998099a099c09b809ba09bc09be0a4d0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq1222 r) rfl
  let h5 := pos h (eq1223 r) rfl
  let h6 := pos h (eq1224 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq405 r) rfl
  let h9 := pos h (eq406 r) rfl
  let h10 := pos h (eq407 r) rfl
  let h11 := pos h (eq408 r) rfl
  let h12 := pos h (eq795 r) rfl
  let h13 := pos h (eq796 r) rfl
  let h14 := pos h (eq797 r) rfl
  let h15 := pos h (eq798 r) rfl
  let h16 := pos h (eq799 r) rfl
  let h17 := pos h (eq270 r) rfl
  let h18 := pos h (eq271 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq1227 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq807 r) rfl
  let h27 := pos h (eq808 r) rfl
  let h28 := pos h (eq809 r) rfl
  let h29 := pos h (eq810 r) rfl
  let h30 := pos h (eq317 r) rfl
  let h31 := pos h (eq318 r) rfl
  let h32 := pos h (eq319 r) rfl
  let h33 := pos h (eq320 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq1245 r) rfl
  let h36 := pos h (eq1246 r) rfl
  let h37 := pos h (eq1247 r) rfl
  let h38 := pos h (eq1248 r) rfl
  let h39 := pos h (eq452 r) rfl
  let h40 := pos h (eq453 r) rfl
  let h41 := pos h (eq454 r) rfl
  let h42 := pos h (eq455 r) rfl
  fourTest r.q 1 10 2 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_5_up r 1 h4 h5 h6 h7)
    (cut1_2_5_10p r h8 h9 h10 h11)
    (cut1_5_z_up r 5 2 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 5)
    (cut10_2_z_up r 1 10)
    (cut10_5_z_up r 1 2)
    (cut2_1_10_5p r h17 h18 h19 h20)
    (cut2_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut2_5_10_up r 2 h26 h27 h28 h29)
    (cut5_1_z_up r 2 5 h30 h31 h32 h33 h34)
    (cut5_10_z_up r 2 1 h35 h36 h37 h38)
    (cut5_2_z_10p r 2 h39 h40 h41 h42)

theorem seed14520 (r : Model) : Yes (asgn r) (seeds 14520) :=
  moveClause r 14520 (sparseMask 0x370218021c021e0220029202940296029803110326032a032c032e03a003a203a40710071207140716071807260728072a072c0988098c098e0990099409960998099a099c09c209c409c60a4d0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1223 r) rfl
  let h6 := pos h (eq1224 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq406 r) rfl
  let h10 := pos h (eq407 r) rfl
  let h11 := pos h (eq408 r) rfl
  let h12 := pos h (eq905 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq271 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq1227 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq918 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq330 r) rfl
  let h31 := pos h (eq331 r) rfl
  let h32 := pos h (eq332 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq1250 r) rfl
  let h35 := pos h (eq1251 r) rfl
  let h36 := pos h (eq1252 r) rfl
  let h37 := pos h (eq465 r) rfl
  let h38 := pos h (eq466 r) rfl
  let h39 := pos h (eq467 r) rfl
  fourTest r.q 1 10 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_6_up r 1 h4 h5 h6 h7)
    (cut1_2_6_10p r h8 h9 h10 h11)
    (cut1_6_z_up r 6 2 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 6)
    (cut10_2_z_up r 1 10)
    (cut10_6_z_up r 1 2)
    (cut2_1_10_6p r h17 h18 h19 h20)
    (cut2_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut2_6_10_up r 2 h26 h27 h28 h29)
    (cut6_1_z_up r 2 6 h30 h31 h32 h33)
    (cut6_10_z_up r 2 1 h34 h35 h36)
    (cut6_2_z_10p r 2 h37 h38 h39)

theorem seed14521 (r : Model) : Yes (asgn r) (seeds 14521) :=
  moveClause r 14521 (sparseMask 0x410218021a021e022002aa02ac02ae031103260328032c032e03b803ba07d607d807da07dc07de07ea07ec07ee07f00988098a098e0990099409960998099a099c09ca09cc0a4d0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1224 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq405 r) rfl
  let h10 := pos h (eq407 r) rfl
  let h11 := pos h (eq408 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq1227 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq1014 r) rfl
  let h27 := pos h (eq1015 r) rfl
  let h28 := pos h (eq1016 r) rfl
  let h29 := pos h (eq1017 r) rfl
  let h30 := pos h (eq342 r) rfl
  let h31 := pos h (eq343 r) rfl
  let h32 := pos h (eq344 r) rfl
  let h33 := pos h (eq1254 r) rfl
  let h34 := pos h (eq1255 r) rfl
  let h35 := pos h (eq477 r) rfl
  let h36 := pos h (eq478 r) rfl
  fourTest r.q 1 10 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_7_up r 1 h4 h5 h6 h7)
    (cut1_2_7_10p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 2 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 7)
    (cut10_2_z_up r 1 10)
    (cut10_7_z_up r 1 2)
    (cut2_1_10_7p r h17 h18 h19 h20)
    (cut2_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut2_7_10_up r 2 h26 h27 h28 h29)
    (cut7_1_z_up r 2 7 h30 h31 h32)
    (cut7_10_z_up r 2 1 h33 h34)
    (cut7_2_z_10p r 2 h35 h36)

theorem seed14522 (r : Model) : Yes (asgn r) (seeds 14522) :=
  moveClause r 14522 (sparseMask 0x4b0218021a021c022002c002c2031103260328032a032e03ce08860888088a088c088e0898089a089c089e0988098a098c0990099409960998099a099c09d00a4d0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1223 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq405 r) rfl
  let h10 := pos h (eq406 r) rfl
  let h11 := pos h (eq408 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq1227 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq1101 r) rfl
  let h27 := pos h (eq1102 r) rfl
  let h28 := pos h (eq1103 r) rfl
  let h29 := pos h (eq1104 r) rfl
  let h30 := pos h (eq353 r) rfl
  let h31 := pos h (eq354 r) rfl
  let h32 := pos h (eq1257 r) rfl
  let h33 := pos h (eq488 r) rfl
  fourTest r.q 1 10 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_8_up r 1 h4 h5 h6 h7)
    (cut1_2_8_10p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 2 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 8)
    (cut10_2_z_up r 1 10)
    (cut10_8_z_up r 1 2)
    (cut2_1_10_8p r h17 h18 h19 h20)
    (cut2_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut2_8_10_up r 2 h26 h27 h28 h29)
    (cut8_1_z_up r 2 8 h30 h31)
    (cut8_10_z_up r 2 1 h32)
    (cut8_2_z_10p r 2 h33)

theorem seed14523 (r : Model) : Yes (asgn r) (seeds 14523) :=
  moveClause r 14523 (sparseMask 0x550218021a021c021e02d4031103260328032a032c0918091a091c091e092009260928092a092c0988098a098c098e099409960998099a099c0a4d0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1223 r) rfl
  let h7 := pos h (eq1224 r) rfl
  let h8 := pos h (eq404 r) rfl
  let h9 := pos h (eq405 r) rfl
  let h10 := pos h (eq406 r) rfl
  let h11 := pos h (eq407 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq272 r) rfl
  let h21 := pos h (eq1227 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq1172 r) rfl
  let h27 := pos h (eq1173 r) rfl
  let h28 := pos h (eq1174 r) rfl
  let h29 := pos h (eq1175 r) rfl
  let h30 := pos h (eq363 r) rfl
  fourTest r.q 1 10 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_9_up r 1 h4 h5 h6 h7)
    (cut1_2_9_10p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 2 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 9)
    (cut10_2_z_up r 1 10)
    (cut10_9_z_up r 1 2)
    (cut2_1_10_9p r h17 h18 h19 h20)
    (cut2_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut2_9_10_up r 2 h26 h27 h28 h29)
    (cut9_1_z_up r 2 9 h30)
    (cut9_10_z_up r 2 1)
    (cut9_2_z_10p r 2)

theorem seed14524 (r : Model) : Yes (asgn r) (seeds 14524) :=
  moveClause r 14524 (sparseMask 0x2d023c023e024002420278027a027c027e0280041f04360438043a043c048e049004920494063406360638063a063c066406660668066a098a098c098e099009a009a209a409a609a809b809ba09bc09be0a4d0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq1222 r) rfl
  let h5 := pos h (eq1223 r) rfl
  let h6 := pos h (eq1224 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq540 r) rfl
  let h9 := pos h (eq541 r) rfl
  let h10 := pos h (eq542 r) rfl
  let h11 := pos h (eq543 r) rfl
  let h12 := pos h (eq795 r) rfl
  let h13 := pos h (eq796 r) rfl
  let h14 := pos h (eq797 r) rfl
  let h15 := pos h (eq798 r) rfl
  let h16 := pos h (eq799 r) rfl
  let h17 := pos h (eq287 r) rfl
  let h18 := pos h (eq288 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq819 r) rfl
  let h27 := pos h (eq820 r) rfl
  let h28 := pos h (eq821 r) rfl
  let h29 := pos h (eq822 r) rfl
  let h30 := pos h (eq317 r) rfl
  let h31 := pos h (eq318 r) rfl
  let h32 := pos h (eq319 r) rfl
  let h33 := pos h (eq320 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq1245 r) rfl
  let h36 := pos h (eq1246 r) rfl
  let h37 := pos h (eq1247 r) rfl
  let h38 := pos h (eq1248 r) rfl
  let h39 := pos h (eq584 r) rfl
  let h40 := pos h (eq585 r) rfl
  let h41 := pos h (eq586 r) rfl
  let h42 := pos h (eq587 r) rfl
  fourTest r.q 1 10 3 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_5_up r 1 h4 h5 h6 h7)
    (cut1_3_5_10p r h8 h9 h10 h11)
    (cut1_5_z_up r 5 3 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 5)
    (cut10_3_z_up r 1 10)
    (cut10_5_z_up r 1 3)
    (cut3_1_10_5p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut3_5_10_up r 3 h26 h27 h28 h29)
    (cut5_1_z_up r 3 5 h30 h31 h32 h33 h34)
    (cut5_10_z_up r 3 1 h35 h36 h37 h38)
    (cut5_3_z_10p r 3 h39 h40 h41 h42)

theorem seed14525 (r : Model) : Yes (asgn r) (seeds 14525) :=
  moveClause r 14525 (sparseMask 0x37023a023e024002420292029402960298041f04340438043a043c04a804aa04ac07100712071407160718073c073e074007420988098c098e099009a009a209a409a609a809c209c409c60a4d0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1223 r) rfl
  let h6 := pos h (eq1224 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq541 r) rfl
  let h10 := pos h (eq542 r) rfl
  let h11 := pos h (eq543 r) rfl
  let h12 := pos h (eq905 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq288 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq930 r) rfl
  let h30 := pos h (eq330 r) rfl
  let h31 := pos h (eq331 r) rfl
  let h32 := pos h (eq332 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq1250 r) rfl
  let h35 := pos h (eq1251 r) rfl
  let h36 := pos h (eq1252 r) rfl
  let h37 := pos h (eq597 r) rfl
  let h38 := pos h (eq598 r) rfl
  let h39 := pos h (eq599 r) rfl
  fourTest r.q 1 10 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_6_up r 1 h4 h5 h6 h7)
    (cut1_3_6_10p r h8 h9 h10 h11)
    (cut1_6_z_up r 6 3 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 6)
    (cut10_3_z_up r 1 10)
    (cut10_6_z_up r 1 3)
    (cut3_1_10_6p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut3_6_10_up r 3 h26 h27 h28 h29)
    (cut6_1_z_up r 3 6 h30 h31 h32 h33)
    (cut6_10_z_up r 3 1 h34 h35 h36)
    (cut6_3_z_10p r 3 h37 h38 h39)

theorem seed14526 (r : Model) : Yes (asgn r) (seeds 14526) :=
  moveClause r 14526 (sparseMask 0x41023a023c0240024202aa02ac02ae041f04340436043a043c04c004c207d607d807da07dc07de07fe0800080208040988098a098e099009a009a209a409a609a809ca09cc0a4d0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1224 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq542 r) rfl
  let h11 := pos h (eq543 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq1024 r) rfl
  let h27 := pos h (eq1025 r) rfl
  let h28 := pos h (eq1026 r) rfl
  let h29 := pos h (eq1027 r) rfl
  let h30 := pos h (eq342 r) rfl
  let h31 := pos h (eq343 r) rfl
  let h32 := pos h (eq344 r) rfl
  let h33 := pos h (eq1254 r) rfl
  let h34 := pos h (eq1255 r) rfl
  let h35 := pos h (eq609 r) rfl
  let h36 := pos h (eq610 r) rfl
  fourTest r.q 1 10 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_7_up r 1 h4 h5 h6 h7)
    (cut1_3_7_10p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 3 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 7)
    (cut10_3_z_up r 1 10)
    (cut10_7_z_up r 1 3)
    (cut3_1_10_7p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut3_7_10_up r 3 h26 h27 h28 h29)
    (cut7_1_z_up r 3 7 h30 h31 h32)
    (cut7_10_z_up r 3 1 h33 h34)
    (cut7_3_z_10p r 3 h35 h36)

theorem seed14527 (r : Model) : Yes (asgn r) (seeds 14527) :=
  moveClause r 14527 (sparseMask 0x4b023a023c023e024202c002c2041f043404360438043c04d608860888088a088c088e08aa08ac08ae08b00988098a098c099009a009a209a409a609a809d00a4d0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1223 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq541 r) rfl
  let h11 := pos h (eq543 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq1110 r) rfl
  let h27 := pos h (eq1111 r) rfl
  let h28 := pos h (eq1112 r) rfl
  let h29 := pos h (eq1113 r) rfl
  let h30 := pos h (eq353 r) rfl
  let h31 := pos h (eq354 r) rfl
  let h32 := pos h (eq1257 r) rfl
  let h33 := pos h (eq620 r) rfl
  fourTest r.q 1 10 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_8_up r 1 h4 h5 h6 h7)
    (cut1_3_8_10p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 8)
    (cut10_3_z_up r 1 10)
    (cut10_8_z_up r 1 3)
    (cut3_1_10_8p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut3_8_10_up r 3 h26 h27 h28 h29)
    (cut8_1_z_up r 3 8 h30 h31)
    (cut8_10_z_up r 3 1 h32)
    (cut8_3_z_10p r 3 h33)

theorem seed14528 (r : Model) : Yes (asgn r) (seeds 14528) :=
  moveClause r 14528 (sparseMask 0x55023a023c023e024002d4041f043404360438043a0918091a091c091e0920093409360938093a0988098a098c098e09a009a209a409a609a80a4d0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1223 r) rfl
  let h7 := pos h (eq1224 r) rfl
  let h8 := pos h (eq539 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq541 r) rfl
  let h11 := pos h (eq542 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq289 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq1179 r) rfl
  let h27 := pos h (eq1180 r) rfl
  let h28 := pos h (eq1181 r) rfl
  let h29 := pos h (eq1182 r) rfl
  let h30 := pos h (eq363 r) rfl
  fourTest r.q 1 10 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_9_up r 1 h4 h5 h6 h7)
    (cut1_3_9_10p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 9)
    (cut10_3_z_up r 1 10)
    (cut10_9_z_up r 1 3)
    (cut3_1_10_9p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut3_9_10_up r 3 h26 h27 h28 h29)
    (cut9_1_z_up r 3 9 h30)
    (cut9_10_z_up r 3 1)
    (cut9_3_z_10p r 3)

theorem seed14529 (r : Model) : Yes (asgn r) (seeds 14529) :=
  moveClause r 14529 (sparseMask 0x37025c02600262026402920294029602980527053c05400542054405aa05ac05ae0710071207140716071807520754075607580988098c098e099009ac09ae09b009b209b409c209c409c60a4d0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1223 r) rfl
  let h6 := pos h (eq1224 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq673 r) rfl
  let h10 := pos h (eq674 r) rfl
  let h11 := pos h (eq675 r) rfl
  let h12 := pos h (eq905 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq305 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq1239 r) rfl
  let h22 := pos h (eq1240 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq330 r) rfl
  let h31 := pos h (eq331 r) rfl
  let h32 := pos h (eq332 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq1250 r) rfl
  let h35 := pos h (eq1251 r) rfl
  let h36 := pos h (eq1252 r) rfl
  let h37 := pos h (eq726 r) rfl
  let h38 := pos h (eq727 r) rfl
  let h39 := pos h (eq728 r) rfl
  fourTest r.q 1 10 4 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_6_up r 1 h4 h5 h6 h7)
    (cut1_4_6_10p r h8 h9 h10 h11)
    (cut1_6_z_up r 6 4 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 6)
    (cut10_4_z_up r 1 10)
    (cut10_6_z_up r 1 4)
    (cut4_1_10_6p r h17 h18 h19 h20)
    (cut4_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut4_6_10_up r 4 h26 h27 h28 h29)
    (cut6_1_z_up r 4 6 h30 h31 h32 h33)
    (cut6_10_z_up r 4 1 h34 h35 h36)
    (cut6_4_z_10p r 4 h37 h38 h39)

theorem seed14530 (r : Model) : Yes (asgn r) (seeds 14530) :=
  moveClause r 14530 (sparseMask 0x41025c025e0262026402aa02ac02ae0527053c053e0542054405c205c407d607d807da07dc07de08120814081608180988098a098e099009ac09ae09b009b209b409ca09cc0a4d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1224 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq674 r) rfl
  let h11 := pos h (eq675 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq1239 r) rfl
  let h22 := pos h (eq1240 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq1034 r) rfl
  let h27 := pos h (eq1035 r) rfl
  let h28 := pos h (eq1036 r) rfl
  let h29 := pos h (eq1037 r) rfl
  let h30 := pos h (eq342 r) rfl
  let h31 := pos h (eq343 r) rfl
  let h32 := pos h (eq344 r) rfl
  let h33 := pos h (eq1254 r) rfl
  let h34 := pos h (eq1255 r) rfl
  let h35 := pos h (eq738 r) rfl
  let h36 := pos h (eq739 r) rfl
  fourTest r.q 1 10 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_7_up r 1 h4 h5 h6 h7)
    (cut1_4_7_10p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 4 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 7)
    (cut10_4_z_up r 1 10)
    (cut10_7_z_up r 1 4)
    (cut4_1_10_7p r h17 h18 h19 h20)
    (cut4_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut4_7_10_up r 4 h26 h27 h28 h29)
    (cut7_1_z_up r 4 7 h30 h31 h32)
    (cut7_10_z_up r 4 1 h33 h34)
    (cut7_4_z_10p r 4 h35 h36)

theorem seed14531 (r : Model) : Yes (asgn r) (seeds 14531) :=
  moveClause r 14531 (sparseMask 0x4b025c025e0260026402c002c20527053c053e0540054405d808860888088a088c088e08bc08be08c008c20988098a098c099009ac09ae09b009b209b409d00a4d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1223 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq673 r) rfl
  let h11 := pos h (eq675 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq1239 r) rfl
  let h22 := pos h (eq1240 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq1119 r) rfl
  let h27 := pos h (eq1120 r) rfl
  let h28 := pos h (eq1121 r) rfl
  let h29 := pos h (eq1122 r) rfl
  let h30 := pos h (eq353 r) rfl
  let h31 := pos h (eq354 r) rfl
  let h32 := pos h (eq1257 r) rfl
  let h33 := pos h (eq749 r) rfl
  fourTest r.q 1 10 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_8_up r 1 h4 h5 h6 h7)
    (cut1_4_8_10p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 8)
    (cut10_4_z_up r 1 10)
    (cut10_8_z_up r 1 4)
    (cut4_1_10_8p r h17 h18 h19 h20)
    (cut4_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut4_8_10_up r 4 h26 h27 h28 h29)
    (cut8_1_z_up r 4 8 h30 h31)
    (cut8_10_z_up r 4 1 h32)
    (cut8_4_z_10p r 4 h33)

theorem seed14532 (r : Model) : Yes (asgn r) (seeds 14532) :=
  moveClause r 14532 (sparseMask 0x55025c025e0260026202d40527053c053e054005420918091a091c091e092009420944094609480988098a098c098e09ac09ae09b009b209b40a4d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1223 r) rfl
  let h7 := pos h (eq1224 r) rfl
  let h8 := pos h (eq671 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq673 r) rfl
  let h11 := pos h (eq674 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq306 r) rfl
  let h21 := pos h (eq1239 r) rfl
  let h22 := pos h (eq1240 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq1186 r) rfl
  let h27 := pos h (eq1187 r) rfl
  let h28 := pos h (eq1188 r) rfl
  let h29 := pos h (eq1189 r) rfl
  let h30 := pos h (eq363 r) rfl
  fourTest r.q 1 10 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_9_up r 1 h4 h5 h6 h7)
    (cut1_4_9_10p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut10_1_z_up r 1 9)
    (cut10_4_z_up r 1 10)
    (cut10_9_z_up r 1 4)
    (cut4_1_10_9p r h17 h18 h19 h20)
    (cut4_10_z_up r 10 1 h21 h22 h23 h24 h25)
    (cut4_9_10_up r 4 h26 h27 h28 h29)
    (cut9_1_z_up r 4 9 h30)
    (cut9_10_z_up r 4 1)
    (cut9_4_z_10p r 4)

theorem seed14533 (r : Model) : Yes (asgn r) (seeds 14533) :=
  moveClause r 14533 (sparseMask 0x37027a027c027e0292029402960298062106360638063a06940696069806e707120714071607180768076a076c0988098c098e099009b809ba09bc09be09c209c409c60a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1223 r) rfl
  let h6 := pos h (eq1224 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq796 r) rfl
  let h9 := pos h (eq797 r) rfl
  let h10 := pos h (eq798 r) rfl
  let h11 := pos h (eq906 r) rfl
  let h12 := pos h (eq907 r) rfl
  let h13 := pos h (eq908 r) rfl
  let h14 := pos h (eq909 r) rfl
  let h15 := pos h (eq318 r) rfl
  let h16 := pos h (eq319 r) rfl
  let h17 := pos h (eq320 r) rfl
  let h18 := pos h (eq1245 r) rfl
  let h19 := pos h (eq1246 r) rfl
  let h20 := pos h (eq1247 r) rfl
  let h21 := pos h (eq1248 r) rfl
  let h22 := pos h (eq949 r) rfl
  let h23 := pos h (eq950 r) rfl
  let h24 := pos h (eq951 r) rfl
  let h25 := pos h (eq330 r) rfl
  let h26 := pos h (eq331 r) rfl
  let h27 := pos h (eq332 r) rfl
  let h28 := pos h (eq333 r) rfl
  let h29 := pos h (eq1250 r) rfl
  let h30 := pos h (eq1251 r) rfl
  let h31 := pos h (eq1252 r) rfl
  let h32 := pos h (eq843 r) rfl
  let h33 := pos h (eq844 r) rfl
  let h34 := pos h (eq845 r) rfl
  fourTest r.q 1 10 5 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_6_up r 1 h4 h5 h6 h7)
    (cut1_5_6_10p r h8 h9 h10)
    (cut1_6_z_5p r 6 h11 h12 h13 h14)
    (cut10_1_z_up r 1 6)
    (cut10_5_z_up r 1 10)
    (cut10_6_z_up r 1 5)
    (cut5_1_10_6p r h15 h16 h17)
    (cut5_10_z_up r 10 1 h18 h19 h20 h21)
    (cut5_6_10_up r 5 h22 h23 h24)
    (cut6_1_z_up r 5 6 h25 h26 h27 h28)
    (cut6_10_z_up r 5 1 h29 h30 h31)
    (cut6_5_z_10p r 5 h32 h33 h34)

theorem seed14534 (r : Model) : Yes (asgn r) (seeds 14534) :=
  moveClause r 14534 (sparseMask 0x410278027c027e02aa02ac02ae062106340638063a06aa06ac07b107d807da07dc07de08260828082a0988098a098e099009b809ba09bc09be09ca09cc0a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1224 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq795 r) rfl
  let h9 := pos h (eq797 r) rfl
  let h10 := pos h (eq798 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1007 r) rfl
  let h14 := pos h (eq1008 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq319 r) rfl
  let h17 := pos h (eq320 r) rfl
  let h18 := pos h (eq1245 r) rfl
  let h19 := pos h (eq1246 r) rfl
  let h20 := pos h (eq1247 r) rfl
  let h21 := pos h (eq1248 r) rfl
  let h22 := pos h (eq1044 r) rfl
  let h23 := pos h (eq1045 r) rfl
  let h24 := pos h (eq1046 r) rfl
  let h25 := pos h (eq342 r) rfl
  let h26 := pos h (eq343 r) rfl
  let h27 := pos h (eq344 r) rfl
  let h28 := pos h (eq1254 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq854 r) rfl
  let h31 := pos h (eq855 r) rfl
  fourTest r.q 1 10 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_7_up r 1 h4 h5 h6 h7)
    (cut1_5_7_10p r h8 h9 h10)
    (cut1_7_z_5p r 7 h11 h12 h13 h14)
    (cut10_1_z_up r 1 7)
    (cut10_5_z_up r 1 10)
    (cut10_7_z_up r 1 5)
    (cut5_1_10_7p r h15 h16 h17)
    (cut5_10_z_up r 10 1 h18 h19 h20 h21)
    (cut5_7_10_up r 5 h22 h23 h24)
    (cut7_1_z_up r 5 7 h25 h26 h27)
    (cut7_10_z_up r 5 1 h28 h29)
    (cut7_5_z_10p r 5 h30 h31)

theorem seed14535 (r : Model) : Yes (asgn r) (seeds 14535) :=
  moveClause r 14535 (sparseMask 0x4b0278027a027e02c002c2062106340636063a06be08650888088a088c088e08ce08d008d20988098a098c099009b809ba09bc09be09d00a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1223 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq795 r) rfl
  let h9 := pos h (eq796 r) rfl
  let h10 := pos h (eq798 r) rfl
  let h11 := pos h (eq1093 r) rfl
  let h12 := pos h (eq1094 r) rfl
  let h13 := pos h (eq1095 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq320 r) rfl
  let h18 := pos h (eq1245 r) rfl
  let h19 := pos h (eq1246 r) rfl
  let h20 := pos h (eq1247 r) rfl
  let h21 := pos h (eq1248 r) rfl
  let h22 := pos h (eq1128 r) rfl
  let h23 := pos h (eq1129 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq353 r) rfl
  let h26 := pos h (eq354 r) rfl
  let h27 := pos h (eq1257 r) rfl
  let h28 := pos h (eq864 r) rfl
  fourTest r.q 1 10 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_8_up r 1 h4 h5 h6 h7)
    (cut1_5_8_10p r h8 h9 h10)
    (cut1_8_z_5p r 8 h11 h12 h13 h14)
    (cut10_1_z_up r 1 8)
    (cut10_5_z_up r 1 10)
    (cut10_8_z_up r 1 5)
    (cut5_1_10_8p r h15 h16 h17)
    (cut5_10_z_up r 10 1 h18 h19 h20 h21)
    (cut5_8_10_up r 5 h22 h23 h24)
    (cut8_1_z_up r 5 8 h25 h26)
    (cut8_10_z_up r 5 1 h27)
    (cut8_5_z_10p r 5 h28)

theorem seed14536 (r : Model) : Yes (asgn r) (seeds 14536) :=
  moveClause r 14536 (sparseMask 0x550278027a027c02d4062106340636063808fd091a091c091e09200950095209540988098a098c098e09b809ba09bc09be0a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1223 r) rfl
  let h7 := pos h (eq1224 r) rfl
  let h8 := pos h (eq795 r) rfl
  let h9 := pos h (eq796 r) rfl
  let h10 := pos h (eq797 r) rfl
  let h11 := pos h (eq1166 r) rfl
  let h12 := pos h (eq1167 r) rfl
  let h13 := pos h (eq1168 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq317 r) rfl
  let h16 := pos h (eq318 r) rfl
  let h17 := pos h (eq319 r) rfl
  let h18 := pos h (eq1245 r) rfl
  let h19 := pos h (eq1246 r) rfl
  let h20 := pos h (eq1247 r) rfl
  let h21 := pos h (eq1248 r) rfl
  let h22 := pos h (eq1193 r) rfl
  let h23 := pos h (eq1194 r) rfl
  let h24 := pos h (eq1195 r) rfl
  let h25 := pos h (eq363 r) rfl
  fourTest r.q 1 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_9_up r 1 h4 h5 h6 h7)
    (cut1_5_9_10p r h8 h9 h10)
    (cut1_9_z_5p r 9 h11 h12 h13 h14)
    (cut10_1_z_up r 1 9)
    (cut10_5_z_up r 1 10)
    (cut10_9_z_up r 1 5)
    (cut5_1_10_9p r h15 h16 h17)
    (cut5_10_z_up r 10 1 h18 h19 h20 h21)
    (cut5_9_10_up r 5 h22 h23 h24)
    (cut9_1_z_up r 5 9 h25)
    (cut9_10_z_up r 5 1)
    (cut9_5_z_10p r 5)

theorem seed14537 (r : Model) : Yes (asgn r) (seeds 14537) :=
  moveClause r 14537 (sparseMask 0x410294029602aa02ac02ae06ff071007140716077c077e07b507d607da07dc07de0838083a0988098a098e099009c209c409c609ca09cc0a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1224 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq905 r) rfl
  let h9 := pos h (eq907 r) rfl
  let h10 := pos h (eq908 r) rfl
  let h11 := pos h (eq1004 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1007 r) rfl
  let h14 := pos h (eq1008 r) rfl
  let h15 := pos h (eq331 r) rfl
  let h16 := pos h (eq332 r) rfl
  let h17 := pos h (eq1250 r) rfl
  let h18 := pos h (eq1251 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1053 r) rfl
  let h21 := pos h (eq1054 r) rfl
  let h22 := pos h (eq342 r) rfl
  let h23 := pos h (eq343 r) rfl
  let h24 := pos h (eq344 r) rfl
  let h25 := pos h (eq1254 r) rfl
  let h26 := pos h (eq1255 r) rfl
  let h27 := pos h (eq959 r) rfl
  let h28 := pos h (eq960 r) rfl
  fourTest r.q 1 10 6 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_7_up r 1 h4 h5 h6 h7)
    (cut1_6_7_10p r h8 h9 h10)
    (cut1_7_z_6p r 7 h11 h12 h13 h14)
    (cut10_1_z_up r 1 7)
    (cut10_6_z_up r 1 10)
    (cut10_7_z_up r 1 6)
    (cut6_1_10_7p r h15 h16)
    (cut6_10_z_up r 10 1 h17 h18 h19)
    (cut6_7_10_up r 6 h20 h21)
    (cut7_1_z_up r 6 7 h22 h23 h24)
    (cut7_10_z_up r 6 1 h25 h26)
    (cut7_6_z_10p r 6 h27 h28)

theorem seed14538 (r : Model) : Yes (asgn r) (seeds 14538) :=
  moveClause r 14538 (sparseMask 0x4b0292029602c002c206ff071007120716078e08690886088a088c088e08de08e00988098a098c099009c209c409c609d00a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1223 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq905 r) rfl
  let h9 := pos h (eq906 r) rfl
  let h10 := pos h (eq908 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1094 r) rfl
  let h13 := pos h (eq1095 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq330 r) rfl
  let h16 := pos h (eq332 r) rfl
  let h17 := pos h (eq1250 r) rfl
  let h18 := pos h (eq1251 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1136 r) rfl
  let h21 := pos h (eq1137 r) rfl
  let h22 := pos h (eq353 r) rfl
  let h23 := pos h (eq354 r) rfl
  let h24 := pos h (eq1257 r) rfl
  let h25 := pos h (eq968 r) rfl
  fourTest r.q 1 10 6 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_8_up r 1 h4 h5 h6 h7)
    (cut1_6_8_10p r h8 h9 h10)
    (cut1_8_z_6p r 8 h11 h12 h13 h14)
    (cut10_1_z_up r 1 8)
    (cut10_6_z_up r 1 10)
    (cut10_8_z_up r 1 6)
    (cut6_1_10_8p r h15 h16)
    (cut6_10_z_up r 10 1 h17 h18 h19)
    (cut6_8_10_up r 6 h20 h21)
    (cut8_1_z_up r 6 8 h22 h23)
    (cut8_10_z_up r 6 1 h24)
    (cut8_6_z_10p r 6 h25)

theorem seed14539 (r : Model) : Yes (asgn r) (seeds 14539) :=
  moveClause r 14539 (sparseMask 0x550292029402d406ff07100712071409010918091c091e0920095c095e0988098a098c098e09c209c409c60a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1223 r) rfl
  let h7 := pos h (eq1224 r) rfl
  let h8 := pos h (eq905 r) rfl
  let h9 := pos h (eq906 r) rfl
  let h10 := pos h (eq907 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1167 r) rfl
  let h13 := pos h (eq1168 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq330 r) rfl
  let h16 := pos h (eq331 r) rfl
  let h17 := pos h (eq1250 r) rfl
  let h18 := pos h (eq1251 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1199 r) rfl
  let h21 := pos h (eq1200 r) rfl
  let h22 := pos h (eq363 r) rfl
  fourTest r.q 1 10 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_9_up r 1 h4 h5 h6 h7)
    (cut1_6_9_10p r h8 h9 h10)
    (cut1_9_z_6p r 9 h11 h12 h13 h14)
    (cut10_1_z_up r 1 9)
    (cut10_6_z_up r 1 10)
    (cut10_9_z_up r 1 6)
    (cut6_1_10_9p r h15 h16)
    (cut6_10_z_up r 10 1 h17 h18 h19)
    (cut6_9_10_up r 6 h20 h21)
    (cut9_1_z_up r 6 9 h22)
    (cut9_10_z_up r 6 1)
    (cut9_6_z_10p r 6)

theorem seed14540 (r : Model) : Yes (asgn r) (seeds 14540) :=
  moveClause r 14540 (sparseMask 0x4b02ac02c002c207c707d607d807dc0848086d08860888088c088e08ec0988098a098c099009ca09cc09d00a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1223 r) rfl
  let h7 := pos h (eq1225 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1005 r) rfl
  let h10 := pos h (eq1007 r) rfl
  let h11 := pos h (eq1092 r) rfl
  let h12 := pos h (eq1093 r) rfl
  let h13 := pos h (eq1095 r) rfl
  let h14 := pos h (eq1096 r) rfl
  let h15 := pos h (eq343 r) rfl
  let h16 := pos h (eq1254 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq1257 r) rfl
  let h22 := pos h (eq1061 r) rfl
  fourTest r.q 1 10 7 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_8_up r 1 h4 h5 h6 h7)
    (cut1_7_8_10p r h8 h9 h10)
    (cut1_8_z_7p r 8 h11 h12 h13 h14)
    (cut10_1_z_up r 1 8)
    (cut10_7_z_up r 1 10)
    (cut10_8_z_up r 1 7)
    (cut7_1_10_8p r h15)
    (cut7_10_z_up r 10 1 h16 h17)
    (cut7_8_10_up r 7 h18)
    (cut8_1_z_up r 7 8 h19 h20)
    (cut8_10_z_up r 7 1 h21)
    (cut8_7_z_10p r 7 h22)

theorem seed14541 (r : Model) : Yes (asgn r) (seeds 14541) :=
  moveClause r 14541 (sparseMask 0x5502aa02d407c707d607d807da09050918091a091e092009660988098a098c098e09ca09cc0a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1223 r) rfl
  let h7 := pos h (eq1224 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1005 r) rfl
  let h10 := pos h (eq1006 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1166 r) rfl
  let h13 := pos h (eq1168 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq1254 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq1204 r) rfl
  let h19 := pos h (eq363 r) rfl
  fourTest r.q 1 10 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_9_up r 1 h4 h5 h6 h7)
    (cut1_7_9_10p r h8 h9 h10)
    (cut1_9_z_7p r 9 h11 h12 h13 h14)
    (cut10_1_z_up r 1 9)
    (cut10_7_z_up r 1 10)
    (cut10_9_z_up r 1 7)
    (cut7_1_10_9p r h15)
    (cut7_10_z_up r 10 1 h16 h17)
    (cut7_9_10_up r 7 h18)
    (cut9_1_z_up r 7 9 h19)
    (cut9_10_z_up r 7 1)
    (cut9_7_z_10p r 7)

theorem seed14542 (r : Model) : Yes (asgn r) (seeds 14542) :=
  moveClause r 14542 (sparseMask 0x5502d4087908860888088a09090918091a091c09200988098a098c098e09d00a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1320 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq1221 r) rfl
  let h5 := pos h (eq1222 r) rfl
  let h6 := pos h (eq1223 r) rfl
  let h7 := pos h (eq1224 r) rfl
  let h8 := pos h (eq1092 r) rfl
  let h9 := pos h (eq1093 r) rfl
  let h10 := pos h (eq1094 r) rfl
  let h11 := pos h (eq1165 r) rfl
  let h12 := pos h (eq1166 r) rfl
  let h13 := pos h (eq1167 r) rfl
  let h14 := pos h (eq1169 r) rfl
  let h15 := pos h (eq1257 r) rfl
  let h16 := pos h (eq363 r) rfl
  fourTest r.q 1 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_10_9_up r 1 h4 h5 h6 h7)
    (cut1_8_9_10p r h8 h9 h10)
    (cut1_9_z_8p r 9 h11 h12 h13 h14)
    (cut10_1_z_up r 1 9)
    (cut10_8_z_up r 1 10)
    (cut10_9_z_up r 1 8)
    (cut8_1_10_9p r )
    (cut8_10_z_up r 10 1 h15)
    (cut8_9_10_up r 8)
    (cut9_1_z_up r 8 9 h16)
    (cut9_10_z_up r 8 1)
    (cut9_8_z_10p r 8)

theorem seed14543 (r : Model) : Yes (asgn r) (seeds 14543) :=
  moveClause r 14543 (sparseMask 0x360040004a0054005e0068008b00920096009a009e00a201340138013c0140014401e201e801ee01f401fa0200021a021c021e022002220278027a027c027e028002fc03020308030e03140328032a032c032e033003860388038a038c038e060c06120618061e0624063406360638063a063c064c064e06500652065409d109e10a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq74 r) rfl
  let h5 := pos h (eq76 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq383 r) rfl
  let h20 := pos h (eq386 r) rfl
  let h21 := pos h (eq389 r) rfl
  let h22 := pos h (eq392 r) rfl
  let h23 := pos h (eq395 r) rfl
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
  let h35 := pos h (eq405 r) rfl
  let h36 := pos h (eq406 r) rfl
  let h37 := pos h (eq407 r) rfl
  let h38 := pos h (eq408 r) rfl
  let h39 := pos h (eq409 r) rfl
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
  let h51 := pos h (eq452 r) rfl
  let h52 := pos h (eq453 r) rfl
  let h53 := pos h (eq454 r) rfl
  let h54 := pos h (eq455 r) rfl
  let h55 := pos h (eq456 r) rfl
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
  fourTest r.q 2 0 1 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_5_up r 0 h9 h10 h11 h12 h13)
    (cut2_5_z_up r 5 1 h14 h15 h16 h17 h18)
    (cut0_2_z_5p r 2 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_5_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_5p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut1_5_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut5_2_z_up r 1 5 h51 h52 h53 h54 h55)
    (cut5_0_z_up r 1 2 h56 h57 h58 h59 h60)
    (cut5_1_z_up r 1 0 h61 h62 h63 h64 h65)

theorem seed14544 (r : Model) : Yes (asgn r) (seeds 14544) :=
  moveClause r 14544 (sparseMask 0x360040004a0054005e0068008e008f0096009a009e00a2016001640168016c01e201e801ee01f401fa02000218021c021e02200222029202940296029802f603020308030e03140326032a032c032e033003a003a203a403a606ea06f006f606fc07020710071207140716071807260728072a072c072e09d109e10a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq76 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq386 r) rfl
  let h21 := pos h (eq389 r) rfl
  let h22 := pos h (eq392 r) rfl
  let h23 := pos h (eq395 r) rfl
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
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq406 r) rfl
  let h37 := pos h (eq407 r) rfl
  let h38 := pos h (eq408 r) rfl
  let h39 := pos h (eq409 r) rfl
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
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  let h55 := pos h (eq177 r) rfl
  let h56 := pos h (eq179 r) rfl
  let h57 := pos h (eq181 r) rfl
  let h58 := pos h (eq183 r) rfl
  let h59 := pos h (eq330 r) rfl
  let h60 := pos h (eq331 r) rfl
  let h61 := pos h (eq332 r) rfl
  let h62 := pos h (eq333 r) rfl
  fourTest r.q 2 0 1 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_6_up r 0 h9 h10 h11 h12 h13)
    (cut2_6_z_up r 6 1 h14 h15 h16 h17 h18)
    (cut0_2_z_6p r 2 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_6_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_6p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut1_6_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut6_2_z_up r 1 6 h51 h52 h53 h54)
    (cut6_0_z_up r 1 2 h55 h56 h57 h58)
    (cut6_1_z_up r 1 0 h59 h60 h61 h62)

theorem seed14545 (r : Model) : Yes (asgn r) (seeds 14545) :=
  moveClause r 14545 (sparseMask 0x360040004a0054005e0068008e00920093009a009e00a20186018a018e01e201e801ee01f401fa02000218021a021e0220022202aa02ac02ae02f602fc0308030e031403260328032c032e033003b803ba03bc07b407b807be07c407ca07d607d807da07dc07de07ea07ec07ee07f007f209d109e10a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq389 r) rfl
  let h22 := pos h (eq392 r) rfl
  let h23 := pos h (eq395 r) rfl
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
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq405 r) rfl
  let h37 := pos h (eq407 r) rfl
  let h38 := pos h (eq408 r) rfl
  let h39 := pos h (eq409 r) rfl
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
  let h51 := pos h (eq477 r) rfl
  let h52 := pos h (eq478 r) rfl
  let h53 := pos h (eq479 r) rfl
  let h54 := pos h (eq196 r) rfl
  let h55 := pos h (eq198 r) rfl
  let h56 := pos h (eq200 r) rfl
  let h57 := pos h (eq342 r) rfl
  let h58 := pos h (eq343 r) rfl
  let h59 := pos h (eq344 r) rfl
  fourTest r.q 2 0 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_7_up r 0 h9 h10 h11 h12 h13)
    (cut2_7_z_up r 7 1 h14 h15 h16 h17 h18)
    (cut0_2_z_7p r 2 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_7_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_7p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut1_7_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut7_2_z_up r 1 7 h51 h52 h53)
    (cut7_0_z_up r 1 2 h54 h55 h56)
    (cut7_1_z_up r 1 0 h57 h58 h59)

theorem seed14546 (r : Model) : Yes (asgn r) (seeds 14546) :=
  moveClause r 14546 (sparseMask 0x360040004a0054005e0068008e009200960097009e00a201a601aa01e201e801ee01f401fa02000218021a021c0220022202c002c202f602fc0302030e031403260328032a032e033003ce03d00868086c08700876087c08860888088a088c088e0898089a089c089e08a009d109e10a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq392 r) rfl
  let h23 := pos h (eq395 r) rfl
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
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq405 r) rfl
  let h37 := pos h (eq406 r) rfl
  let h38 := pos h (eq408 r) rfl
  let h39 := pos h (eq409 r) rfl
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
  let h51 := pos h (eq488 r) rfl
  let h52 := pos h (eq489 r) rfl
  let h53 := pos h (eq212 r) rfl
  let h54 := pos h (eq214 r) rfl
  let h55 := pos h (eq353 r) rfl
  let h56 := pos h (eq354 r) rfl
  fourTest r.q 2 0 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_8_up r 0 h9 h10 h11 h12 h13)
    (cut2_8_z_up r 8 1 h14 h15 h16 h17 h18)
    (cut0_2_z_8p r 2 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_8_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_8p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut1_8_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut8_2_z_up r 1 8 h51 h52)
    (cut8_0_z_up r 1 2 h53 h54)
    (cut8_1_z_up r 1 0 h55 h56)

theorem seed14547 (r : Model) : Yes (asgn r) (seeds 14547) :=
  moveClause r 14547 (sparseMask 0x360040004a0054005e0068008e00920096009a009b00a201c001e201e801ee01f401fa02000218021a021c021e022202d402f602fc03020308031403260328032a032c033003e2090009040908090c09120918091a091c091e092009260928092a092c092e09d109e10a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq389 r) rfl
  let h23 := pos h (eq395 r) rfl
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
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq405 r) rfl
  let h37 := pos h (eq406 r) rfl
  let h38 := pos h (eq407 r) rfl
  let h39 := pos h (eq409 r) rfl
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
  let h51 := pos h (eq498 r) rfl
  let h52 := pos h (eq225 r) rfl
  let h53 := pos h (eq363 r) rfl
  fourTest r.q 2 0 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_9_up r 0 h9 h10 h11 h12 h13)
    (cut2_9_z_up r 9 1 h14 h15 h16 h17 h18)
    (cut0_2_z_9p r 2 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_9_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_9p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut1_9_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut9_2_z_up r 1 9 h51)
    (cut9_0_z_up r 1 2 h52)
    (cut9_1_z_up r 1 0 h53)

theorem seed14548 (r : Model) : Yes (asgn r) (seeds 14548) :=
  moveClause r 14548 (sparseMask 0x360040004a0054005e0068008e00920096009a009e009f01e201e801ee01f401fa02000218021a021c021e022002f602fc03020308030e03260328032a032c032e09740978097c098009840988098a098c098e0990099409960998099a099c09d109e10a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq80 r) rfl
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
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq389 r) rfl
  let h23 := pos h (eq392 r) rfl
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
  let h35 := pos h (eq404 r) rfl
  let h36 := pos h (eq405 r) rfl
  let h37 := pos h (eq406 r) rfl
  let h38 := pos h (eq407 r) rfl
  let h39 := pos h (eq408 r) rfl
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
  fourTest r.q 2 0 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_1_10_up r 0 h9 h10 h11 h12 h13)
    (cut2_10_z_up r 10 1 h14 h15 h16 h17 h18)
    (cut0_2_z_10p r 2 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_10_z_up r 2 1 h30 h31 h32 h33 h34)
    (cut1_2_z_10p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut1_10_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut10_2_z_up r 1 10)
    (cut10_0_z_up r 1 2)
    (cut10_1_z_up r 1 0)

theorem seed14549 (r : Model) : Yes (asgn r) (seeds 14549) :=
  moveClause r 14549 (sparseMask 0x8b00920096009a009e00a200c800cc00d000d400d800dc01340138013c0140014402fc03020308030e0314034a034c034e0350035203860388038a038c038e0404040a04100416041c04220452045404560458045a048e0490049204940496060c06120618061e0624064c064e065006520654066406660668066a066c09d10ac10aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq74 r) rfl
  let h5 := pos h (eq76 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq383 r) rfl
  let h20 := pos h (eq386 r) rfl
  let h21 := pos h (eq389 r) rfl
  let h22 := pos h (eq392 r) rfl
  let h23 := pos h (eq395 r) rfl
  let h24 := pos h (eq515 r) rfl
  let h25 := pos h (eq518 r) rfl
  let h26 := pos h (eq521 r) rfl
  let h27 := pos h (eq524 r) rfl
  let h28 := pos h (eq527 r) rfl
  let h29 := pos h (eq530 r) rfl
  let h30 := pos h (eq775 r) rfl
  let h31 := pos h (eq778 r) rfl
  let h32 := pos h (eq781 r) rfl
  let h33 := pos h (eq784 r) rfl
  let h34 := pos h (eq787 r) rfl
  let h35 := pos h (eq422 r) rfl
  let h36 := pos h (eq423 r) rfl
  let h37 := pos h (eq424 r) rfl
  let h38 := pos h (eq425 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq101 r) rfl
  let h41 := pos h (eq103 r) rfl
  let h42 := pos h (eq105 r) rfl
  let h43 := pos h (eq107 r) rfl
  let h44 := pos h (eq109 r) rfl
  let h45 := pos h (eq111 r) rfl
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
  let h56 := pos h (eq155 r) rfl
  let h57 := pos h (eq157 r) rfl
  let h58 := pos h (eq159 r) rfl
  let h59 := pos h (eq161 r) rfl
  let h60 := pos h (eq163 r) rfl
  let h61 := pos h (eq584 r) rfl
  let h62 := pos h (eq585 r) rfl
  let h63 := pos h (eq586 r) rfl
  let h64 := pos h (eq587 r) rfl
  let h65 := pos h (eq588 r) rfl
  fourTest r.q 2 0 3 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_5_up r 0 h9 h10 h11 h12 h13)
    (cut2_5_z_up r 5 3 h14 h15 h16 h17 h18)
    (cut0_2_z_5p r 2 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_5_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_5p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut3_5_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut5_2_z_up r 3 5 h51 h52 h53 h54 h55)
    (cut5_0_z_up r 3 2 h56 h57 h58 h59 h60)
    (cut5_3_z_up r 3 0 h61 h62 h63 h64 h65)

theorem seed14550 (r : Model) : Yes (asgn r) (seeds 14550) :=
  moveClause r 14550 (sparseMask 0x8e008f0096009a009e00a200c800cc00d000d400d800dc016001640168016c02f603020308030e03140348034c034e0350035203a003a203a403a60404040a04100416041c04220450045404560458045a04a804aa04ac04ae06ea06f006f606fc070207260728072a072c072e073c073e07400742074409d10ac10af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq76 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq386 r) rfl
  let h21 := pos h (eq389 r) rfl
  let h22 := pos h (eq392 r) rfl
  let h23 := pos h (eq395 r) rfl
  let h24 := pos h (eq515 r) rfl
  let h25 := pos h (eq518 r) rfl
  let h26 := pos h (eq521 r) rfl
  let h27 := pos h (eq524 r) rfl
  let h28 := pos h (eq527 r) rfl
  let h29 := pos h (eq530 r) rfl
  let h30 := pos h (eq886 r) rfl
  let h31 := pos h (eq889 r) rfl
  let h32 := pos h (eq892 r) rfl
  let h33 := pos h (eq895 r) rfl
  let h34 := pos h (eq898 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq423 r) rfl
  let h37 := pos h (eq424 r) rfl
  let h38 := pos h (eq425 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq101 r) rfl
  let h41 := pos h (eq103 r) rfl
  let h42 := pos h (eq105 r) rfl
  let h43 := pos h (eq107 r) rfl
  let h44 := pos h (eq109 r) rfl
  let h45 := pos h (eq111 r) rfl
  let h46 := pos h (eq927 r) rfl
  let h47 := pos h (eq928 r) rfl
  let h48 := pos h (eq929 r) rfl
  let h49 := pos h (eq930 r) rfl
  let h50 := pos h (eq931 r) rfl
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  let h55 := pos h (eq177 r) rfl
  let h56 := pos h (eq179 r) rfl
  let h57 := pos h (eq181 r) rfl
  let h58 := pos h (eq183 r) rfl
  let h59 := pos h (eq597 r) rfl
  let h60 := pos h (eq598 r) rfl
  let h61 := pos h (eq599 r) rfl
  let h62 := pos h (eq600 r) rfl
  fourTest r.q 2 0 3 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_6_up r 0 h9 h10 h11 h12 h13)
    (cut2_6_z_up r 6 3 h14 h15 h16 h17 h18)
    (cut0_2_z_6p r 2 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_6_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_6p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut3_6_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut6_2_z_up r 3 6 h51 h52 h53 h54)
    (cut6_0_z_up r 3 2 h55 h56 h57 h58)
    (cut6_3_z_up r 3 0 h59 h60 h61 h62)

theorem seed14551 (r : Model) : Yes (asgn r) (seeds 14551) :=
  moveClause r 14551 (sparseMask 0x8e00920093009a009e00a200c800cc00d000d400d800dc0186018a018e02f602fc0308030e03140348034a034e0350035203b803ba03bc0404040a04100416041c04220450045204560458045a04c004c204c407b407b807be07c407ca07ea07ec07ee07f007f207fe080008020804080609d10ac10b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq389 r) rfl
  let h22 := pos h (eq392 r) rfl
  let h23 := pos h (eq395 r) rfl
  let h24 := pos h (eq515 r) rfl
  let h25 := pos h (eq518 r) rfl
  let h26 := pos h (eq521 r) rfl
  let h27 := pos h (eq524 r) rfl
  let h28 := pos h (eq527 r) rfl
  let h29 := pos h (eq530 r) rfl
  let h30 := pos h (eq987 r) rfl
  let h31 := pos h (eq989 r) rfl
  let h32 := pos h (eq992 r) rfl
  let h33 := pos h (eq995 r) rfl
  let h34 := pos h (eq998 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq422 r) rfl
  let h37 := pos h (eq424 r) rfl
  let h38 := pos h (eq425 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq101 r) rfl
  let h41 := pos h (eq103 r) rfl
  let h42 := pos h (eq105 r) rfl
  let h43 := pos h (eq107 r) rfl
  let h44 := pos h (eq109 r) rfl
  let h45 := pos h (eq111 r) rfl
  let h46 := pos h (eq1024 r) rfl
  let h47 := pos h (eq1025 r) rfl
  let h48 := pos h (eq1026 r) rfl
  let h49 := pos h (eq1027 r) rfl
  let h50 := pos h (eq1028 r) rfl
  let h51 := pos h (eq477 r) rfl
  let h52 := pos h (eq478 r) rfl
  let h53 := pos h (eq479 r) rfl
  let h54 := pos h (eq196 r) rfl
  let h55 := pos h (eq198 r) rfl
  let h56 := pos h (eq200 r) rfl
  let h57 := pos h (eq609 r) rfl
  let h58 := pos h (eq610 r) rfl
  let h59 := pos h (eq611 r) rfl
  fourTest r.q 2 0 3 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_7_up r 0 h9 h10 h11 h12 h13)
    (cut2_7_z_up r 7 3 h14 h15 h16 h17 h18)
    (cut0_2_z_7p r 2 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_7_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_7p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut3_7_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut7_2_z_up r 3 7 h51 h52 h53)
    (cut7_0_z_up r 3 2 h54 h55 h56)
    (cut7_3_z_up r 3 0 h57 h58 h59)

theorem seed14552 (r : Model) : Yes (asgn r) (seeds 14552) :=
  moveClause r 14552 (sparseMask 0x8e009200960097009e00a200c800cc00d000d400d800dc01a601aa02f602fc0302030e03140348034a034c0350035203ce03d00404040a04100416041c04220450045204540458045a04d604d80868086c08700876087c0898089a089c089e08a008aa08ac08ae08b008b209d10ac10b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq392 r) rfl
  let h23 := pos h (eq395 r) rfl
  let h24 := pos h (eq515 r) rfl
  let h25 := pos h (eq518 r) rfl
  let h26 := pos h (eq521 r) rfl
  let h27 := pos h (eq524 r) rfl
  let h28 := pos h (eq527 r) rfl
  let h29 := pos h (eq530 r) rfl
  let h30 := pos h (eq1077 r) rfl
  let h31 := pos h (eq1079 r) rfl
  let h32 := pos h (eq1081 r) rfl
  let h33 := pos h (eq1084 r) rfl
  let h34 := pos h (eq1087 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq422 r) rfl
  let h37 := pos h (eq423 r) rfl
  let h38 := pos h (eq425 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq101 r) rfl
  let h41 := pos h (eq103 r) rfl
  let h42 := pos h (eq105 r) rfl
  let h43 := pos h (eq107 r) rfl
  let h44 := pos h (eq109 r) rfl
  let h45 := pos h (eq111 r) rfl
  let h46 := pos h (eq1110 r) rfl
  let h47 := pos h (eq1111 r) rfl
  let h48 := pos h (eq1112 r) rfl
  let h49 := pos h (eq1113 r) rfl
  let h50 := pos h (eq1114 r) rfl
  let h51 := pos h (eq488 r) rfl
  let h52 := pos h (eq489 r) rfl
  let h53 := pos h (eq212 r) rfl
  let h54 := pos h (eq214 r) rfl
  let h55 := pos h (eq620 r) rfl
  let h56 := pos h (eq621 r) rfl
  fourTest r.q 2 0 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_8_up r 0 h9 h10 h11 h12 h13)
    (cut2_8_z_up r 8 3 h14 h15 h16 h17 h18)
    (cut0_2_z_8p r 2 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_8_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_8p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut3_8_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut8_2_z_up r 3 8 h51 h52)
    (cut8_0_z_up r 3 2 h53 h54)
    (cut8_3_z_up r 3 0 h55 h56)

theorem seed14553 (r : Model) : Yes (asgn r) (seeds 14553) :=
  moveClause r 14553 (sparseMask 0x8e00920096009a009b00a200c800cc00d000d400d800dc01c002f602fc0302030803140348034a034c034e035203e20404040a04100416041c04220450045204540456045a04ea090009040908090c091209260928092a092c092e093409360938093a093c09d10ac10b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq389 r) rfl
  let h23 := pos h (eq395 r) rfl
  let h24 := pos h (eq515 r) rfl
  let h25 := pos h (eq518 r) rfl
  let h26 := pos h (eq521 r) rfl
  let h27 := pos h (eq524 r) rfl
  let h28 := pos h (eq527 r) rfl
  let h29 := pos h (eq530 r) rfl
  let h30 := pos h (eq1153 r) rfl
  let h31 := pos h (eq1155 r) rfl
  let h32 := pos h (eq1157 r) rfl
  let h33 := pos h (eq1159 r) rfl
  let h34 := pos h (eq1162 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq422 r) rfl
  let h37 := pos h (eq423 r) rfl
  let h38 := pos h (eq424 r) rfl
  let h39 := pos h (eq426 r) rfl
  let h40 := pos h (eq101 r) rfl
  let h41 := pos h (eq103 r) rfl
  let h42 := pos h (eq105 r) rfl
  let h43 := pos h (eq107 r) rfl
  let h44 := pos h (eq109 r) rfl
  let h45 := pos h (eq111 r) rfl
  let h46 := pos h (eq1179 r) rfl
  let h47 := pos h (eq1180 r) rfl
  let h48 := pos h (eq1181 r) rfl
  let h49 := pos h (eq1182 r) rfl
  let h50 := pos h (eq1183 r) rfl
  let h51 := pos h (eq498 r) rfl
  let h52 := pos h (eq225 r) rfl
  let h53 := pos h (eq630 r) rfl
  fourTest r.q 2 0 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_9_up r 0 h9 h10 h11 h12 h13)
    (cut2_9_z_up r 9 3 h14 h15 h16 h17 h18)
    (cut0_2_z_9p r 2 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_9_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_9p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut3_9_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut9_2_z_up r 3 9 h51)
    (cut9_0_z_up r 3 2 h52)
    (cut9_3_z_up r 3 0 h53)

theorem seed14554 (r : Model) : Yes (asgn r) (seeds 14554) :=
  moveClause r 14554 (sparseMask 0x8e00920096009a009e009f00c800cc00d000d400d800dc02f602fc03020308030e0348034a034c034e03500404040a04100416041c04220450045204540456045809740978097c09800984099409960998099a099c09a009a209a409a609a809d10ac10b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq81 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq80 r) rfl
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
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq389 r) rfl
  let h23 := pos h (eq392 r) rfl
  let h24 := pos h (eq515 r) rfl
  let h25 := pos h (eq518 r) rfl
  let h26 := pos h (eq521 r) rfl
  let h27 := pos h (eq524 r) rfl
  let h28 := pos h (eq527 r) rfl
  let h29 := pos h (eq530 r) rfl
  let h30 := pos h (eq1211 r) rfl
  let h31 := pos h (eq1213 r) rfl
  let h32 := pos h (eq1215 r) rfl
  let h33 := pos h (eq1217 r) rfl
  let h34 := pos h (eq1219 r) rfl
  let h35 := pos h (eq421 r) rfl
  let h36 := pos h (eq422 r) rfl
  let h37 := pos h (eq423 r) rfl
  let h38 := pos h (eq424 r) rfl
  let h39 := pos h (eq425 r) rfl
  let h40 := pos h (eq101 r) rfl
  let h41 := pos h (eq103 r) rfl
  let h42 := pos h (eq105 r) rfl
  let h43 := pos h (eq107 r) rfl
  let h44 := pos h (eq109 r) rfl
  let h45 := pos h (eq111 r) rfl
  let h46 := pos h (eq1233 r) rfl
  let h47 := pos h (eq1234 r) rfl
  let h48 := pos h (eq1235 r) rfl
  let h49 := pos h (eq1236 r) rfl
  let h50 := pos h (eq1237 r) rfl
  fourTest r.q 2 0 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_10_up r 2 h4 h5 h6 h7 h8)
    (cut2_3_10_up r 0 h9 h10 h11 h12 h13)
    (cut2_10_z_up r 10 3 h14 h15 h16 h17 h18)
    (cut0_2_z_10p r 2 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_10_z_up r 2 3 h30 h31 h32 h33 h34)
    (cut3_2_z_10p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut3_10_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut10_2_z_up r 3 10)
    (cut10_0_z_up r 3 2)
    (cut10_3_z_up r 3 0)

theorem seed14555 (r : Model) : Yes (asgn r) (seeds 14555) :=
  moveClause r 14555 (sparseMask 0x8b00920096009a009e00a201020106010a010e0112011601340138013c0140014402fc03020308030e0314036c036e03700372037403860388038a038c038e050c05120518051e0524052a055a055c055e0560056205900592059405960598060c06120618061e0624064c064e065006520654067c067e06800682068409d10b230b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq71 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq74 r) rfl
  let h5 := pos h (eq76 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq383 r) rfl
  let h20 := pos h (eq386 r) rfl
  let h21 := pos h (eq389 r) rfl
  let h22 := pos h (eq392 r) rfl
  let h23 := pos h (eq395 r) rfl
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
  let h35 := pos h (eq439 r) rfl
  let h36 := pos h (eq440 r) rfl
  let h37 := pos h (eq441 r) rfl
  let h38 := pos h (eq442 r) rfl
  let h39 := pos h (eq443 r) rfl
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
  let h51 := pos h (eq452 r) rfl
  let h52 := pos h (eq453 r) rfl
  let h53 := pos h (eq454 r) rfl
  let h54 := pos h (eq455 r) rfl
  let h55 := pos h (eq456 r) rfl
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
  fourTest r.q 2 0 4 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_5_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_5_up r 0 h9 h10 h11 h12 h13)
    (cut2_5_z_up r 5 4 h14 h15 h16 h17 h18)
    (cut0_2_z_5p r 2 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_5_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_5p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut4_5_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut5_2_z_up r 4 5 h51 h52 h53 h54 h55)
    (cut5_0_z_up r 4 2 h56 h57 h58 h59 h60)
    (cut5_4_z_up r 4 0 h61 h62 h63 h64 h65)

theorem seed14556 (r : Model) : Yes (asgn r) (seeds 14556) :=
  moveClause r 14556 (sparseMask 0x8e008f0096009a009e00a201020106010a010e01120116016001640168016c02f603020308030e0314036a036e03700372037403a003a203a403a6050c05120518051e0524052a0558055c055e0560056205aa05ac05ae05b006ea06f006f606fc070207260728072a072c072e0752075407560758075a09d10b230b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq73 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq76 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq386 r) rfl
  let h21 := pos h (eq389 r) rfl
  let h22 := pos h (eq392 r) rfl
  let h23 := pos h (eq395 r) rfl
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
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq440 r) rfl
  let h37 := pos h (eq441 r) rfl
  let h38 := pos h (eq442 r) rfl
  let h39 := pos h (eq443 r) rfl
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
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  let h55 := pos h (eq177 r) rfl
  let h56 := pos h (eq179 r) rfl
  let h57 := pos h (eq181 r) rfl
  let h58 := pos h (eq183 r) rfl
  let h59 := pos h (eq726 r) rfl
  let h60 := pos h (eq727 r) rfl
  let h61 := pos h (eq728 r) rfl
  let h62 := pos h (eq729 r) rfl
  fourTest r.q 2 0 4 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_6_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_6_up r 0 h9 h10 h11 h12 h13)
    (cut2_6_z_up r 6 4 h14 h15 h16 h17 h18)
    (cut0_2_z_6p r 2 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_6_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_6p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut4_6_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut6_2_z_up r 4 6 h51 h52 h53 h54)
    (cut6_0_z_up r 4 2 h55 h56 h57 h58)
    (cut6_4_z_up r 4 0 h59 h60 h61 h62)

theorem seed14557 (r : Model) : Yes (asgn r) (seeds 14557) :=
  moveClause r 14557 (sparseMask 0x8e00920093009a009e00a201020106010a010e011201160186018a018e02f602fc0308030e0314036a036c03700372037403b803ba03bc050c05120518051e0524052a0558055a055e0560056205c205c405c607b407b807be07c407ca07ea07ec07ee07f007f20812081408160818081a09d10b230b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq75 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq78 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq389 r) rfl
  let h22 := pos h (eq392 r) rfl
  let h23 := pos h (eq395 r) rfl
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
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq439 r) rfl
  let h37 := pos h (eq441 r) rfl
  let h38 := pos h (eq442 r) rfl
  let h39 := pos h (eq443 r) rfl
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
  let h51 := pos h (eq477 r) rfl
  let h52 := pos h (eq478 r) rfl
  let h53 := pos h (eq479 r) rfl
  let h54 := pos h (eq196 r) rfl
  let h55 := pos h (eq198 r) rfl
  let h56 := pos h (eq200 r) rfl
  let h57 := pos h (eq738 r) rfl
  let h58 := pos h (eq739 r) rfl
  let h59 := pos h (eq740 r) rfl
  fourTest r.q 2 0 4 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_7_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_7_up r 0 h9 h10 h11 h12 h13)
    (cut2_7_z_up r 7 4 h14 h15 h16 h17 h18)
    (cut0_2_z_7p r 2 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_7_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_7p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut4_7_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut7_2_z_up r 4 7 h51 h52 h53)
    (cut7_0_z_up r 4 2 h54 h55 h56)
    (cut7_4_z_up r 4 0 h57 h58 h59)

theorem seed14558 (r : Model) : Yes (asgn r) (seeds 14558) :=
  moveClause r 14558 (sparseMask 0x8e009200960097009e00a201020106010a010e0112011601a601aa02f602fc0302030e0314036a036c036e0372037403ce03d0050c05120518051e0524052a0558055a055c0560056205d805da0868086c08700876087c0898089a089c089e08a008bc08be08c008c208c409d10b230b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq77 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq80 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq392 r) rfl
  let h23 := pos h (eq395 r) rfl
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
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq439 r) rfl
  let h37 := pos h (eq440 r) rfl
  let h38 := pos h (eq442 r) rfl
  let h39 := pos h (eq443 r) rfl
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
  let h51 := pos h (eq488 r) rfl
  let h52 := pos h (eq489 r) rfl
  let h53 := pos h (eq212 r) rfl
  let h54 := pos h (eq214 r) rfl
  let h55 := pos h (eq749 r) rfl
  let h56 := pos h (eq750 r) rfl
  fourTest r.q 2 0 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_8_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_8_up r 0 h9 h10 h11 h12 h13)
    (cut2_8_z_up r 8 4 h14 h15 h16 h17 h18)
    (cut0_2_z_8p r 2 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_8_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_8p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut4_8_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut8_2_z_up r 4 8 h51 h52)
    (cut8_0_z_up r 4 2 h53 h54)
    (cut8_4_z_up r 4 0 h55 h56)

theorem seed14559 (r : Model) : Yes (asgn r) (seeds 14559) :=
  moveClause r 14559 (sparseMask 0x8e00920096009a009b00a201020106010a010e0112011601c002f602fc030203080314036a036c036e0370037403e2050c05120518051e0524052a0558055a055c055e056205ec090009040908090c091209260928092a092c092e0942094409460948094a09d10b230b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq79 r) rfl
  let h1 := neg h (eq1258 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq72 r) rfl
  let h5 := pos h (eq74 r) rfl
  let h6 := pos h (eq76 r) rfl
  let h7 := pos h (eq78 r) rfl
  let h8 := pos h (eq82 r) rfl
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
  let h19 := pos h (eq380 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq389 r) rfl
  let h23 := pos h (eq395 r) rfl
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
  let h35 := pos h (eq438 r) rfl
  let h36 := pos h (eq439 r) rfl
  let h37 := pos h (eq440 r) rfl
  let h38 := pos h (eq441 r) rfl
  let h39 := pos h (eq443 r) rfl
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
  let h51 := pos h (eq498 r) rfl
  let h52 := pos h (eq225 r) rfl
  let h53 := pos h (eq759 r) rfl
  fourTest r.q 2 0 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut2_0_9_up r 2 h4 h5 h6 h7 h8)
    (cut2_4_9_up r 0 h9 h10 h11 h12 h13)
    (cut2_9_z_up r 9 4 h14 h15 h16 h17 h18)
    (cut0_2_z_9p r 2 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 2 0 h24 h25 h26 h27 h28 h29)
    (cut0_9_z_up r 2 4 h30 h31 h32 h33 h34)
    (cut4_2_z_9p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 2 h40 h41 h42 h43 h44 h45)
    (cut4_9_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut9_2_z_up r 4 9 h51)
    (cut9_0_z_up r 4 2 h52)
    (cut9_4_z_up r 4 0 h53)

end ElevenFiveSAT
