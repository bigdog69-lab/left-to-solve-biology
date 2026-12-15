import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed14240 (r : Model) : Yes (asgn r) (seeds 14240) :=
  moveClause r 14240 (sparseMask 0x360040004a004b005e006800c800cc00d000d400d800dc01a601aa01e201e801ee01fa0200023a023c023e0242024402c002c20404040a04100416041c0422043404360438043c043e04d604d80868086c08700876087c08860888088a088c088e08aa08ac08ae08b008b20a4f0ac10b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq539 r) rfl
  let h10 := pos h (eq540 r) rfl
  let h11 := pos h (eq541 r) rfl
  let h12 := pos h (eq543 r) rfl
  let h13 := pos h (eq544 r) rfl
  let h14 := pos h (eq1092 r) rfl
  let h15 := pos h (eq1093 r) rfl
  let h16 := pos h (eq1094 r) rfl
  let h17 := pos h (eq1095 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq248 r) rfl
  let h22 := pos h (eq254 r) rfl
  let h23 := pos h (eq257 r) rfl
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
  let h35 := pos h (eq286 r) rfl
  let h36 := pos h (eq287 r) rfl
  let h37 := pos h (eq288 r) rfl
  let h38 := pos h (eq290 r) rfl
  let h39 := pos h (eq291 r) rfl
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
  let h51 := pos h (eq353 r) rfl
  let h52 := pos h (eq354 r) rfl
  let h53 := pos h (eq212 r) rfl
  let h54 := pos h (eq214 r) rfl
  let h55 := pos h (eq620 r) rfl
  let h56 := pos h (eq621 r) rfl
  fourTest r.q 1 0 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_8_up r 0 h9 h10 h11 h12 h13)
    (cut1_8_z_up r 8 3 h14 h15 h16 h17 h18)
    (cut0_1_z_8p r 1 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_8_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_8p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut3_8_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut8_1_z_up r 3 8 h51 h52)
    (cut8_0_z_up r 3 1 h53 h54)
    (cut8_3_z_up r 3 0 h55 h56)

theorem seed14241 (r : Model) : Yes (asgn r) (seeds 14241) :=
  moveClause r 14241 (sparseMask 0x360040004a00540055006800c800cc00d000d400d800dc01c001e201e801ee01f40200023a023c023e0240024402d40404040a04100416041c0422043404360438043a043e04ea090009040908090c09120918091a091c091e0920093409360938093a093c0a4f0ac10b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq539 r) rfl
  let h10 := pos h (eq540 r) rfl
  let h11 := pos h (eq541 r) rfl
  let h12 := pos h (eq542 r) rfl
  let h13 := pos h (eq544 r) rfl
  let h14 := pos h (eq1165 r) rfl
  let h15 := pos h (eq1166 r) rfl
  let h16 := pos h (eq1167 r) rfl
  let h17 := pos h (eq1168 r) rfl
  let h18 := pos h (eq1169 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq248 r) rfl
  let h22 := pos h (eq251 r) rfl
  let h23 := pos h (eq257 r) rfl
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
  let h35 := pos h (eq286 r) rfl
  let h36 := pos h (eq287 r) rfl
  let h37 := pos h (eq288 r) rfl
  let h38 := pos h (eq289 r) rfl
  let h39 := pos h (eq291 r) rfl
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
  let h51 := pos h (eq363 r) rfl
  let h52 := pos h (eq225 r) rfl
  let h53 := pos h (eq630 r) rfl
  fourTest r.q 1 0 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_9_up r 0 h9 h10 h11 h12 h13)
    (cut1_9_z_up r 9 3 h14 h15 h16 h17 h18)
    (cut0_1_z_9p r 1 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_9_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_9p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut3_9_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut9_1_z_up r 3 9 h51)
    (cut9_0_z_up r 3 1 h52)
    (cut9_3_z_up r 3 0 h53)

theorem seed14242 (r : Model) : Yes (asgn r) (seeds 14242) :=
  moveClause r 14242 (sparseMask 0x360040004a0054005e005f00c800cc00d000d400d800dc01e201e801ee01f401fa023a023c023e024002420404040a04100416041c0422043404360438043a043c09740978097c098009840988098a098c098e099009a009a209a409a609a80a4f0ac10b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq48 r) rfl
  let h9 := pos h (eq539 r) rfl
  let h10 := pos h (eq540 r) rfl
  let h11 := pos h (eq541 r) rfl
  let h12 := pos h (eq542 r) rfl
  let h13 := pos h (eq543 r) rfl
  let h14 := pos h (eq1221 r) rfl
  let h15 := pos h (eq1222 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq248 r) rfl
  let h22 := pos h (eq251 r) rfl
  let h23 := pos h (eq254 r) rfl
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
  let h35 := pos h (eq286 r) rfl
  let h36 := pos h (eq287 r) rfl
  let h37 := pos h (eq288 r) rfl
  let h38 := pos h (eq289 r) rfl
  let h39 := pos h (eq290 r) rfl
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
  fourTest r.q 1 0 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_10_up r 0 h9 h10 h11 h12 h13)
    (cut1_10_z_up r 10 3 h14 h15 h16 h17 h18)
    (cut0_1_z_10p r 1 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_10_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_10p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut3_10_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut10_1_z_up r 3 10)
    (cut10_0_z_up r 3 1)
    (cut10_3_z_up r 3 0)

theorem seed14243 (r : Model) : Yes (asgn r) (seeds 14243) :=
  moveClause r 14243 (sparseMask 0x2d0040004a0054005e006801020106010a010e0112011601340138013c0140014401e801ee01f401fa0200025e02600262026402660278027a027c027e0280050c05120518051e0524052a053e054005420544054605900592059405960598060c06120618061e0624063406360638063a063c067c067e0680068206840a4f0b230b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq33 r) rfl
  let h5 := pos h (eq38 r) rfl
  let h6 := pos h (eq43 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq673 r) rfl
  let h11 := pos h (eq674 r) rfl
  let h12 := pos h (eq675 r) rfl
  let h13 := pos h (eq676 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq797 r) rfl
  let h17 := pos h (eq798 r) rfl
  let h18 := pos h (eq799 r) rfl
  let h19 := pos h (eq245 r) rfl
  let h20 := pos h (eq248 r) rfl
  let h21 := pos h (eq251 r) rfl
  let h22 := pos h (eq254 r) rfl
  let h23 := pos h (eq257 r) rfl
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
  let h35 := pos h (eq304 r) rfl
  let h36 := pos h (eq305 r) rfl
  let h37 := pos h (eq306 r) rfl
  let h38 := pos h (eq307 r) rfl
  let h39 := pos h (eq308 r) rfl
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
  let h51 := pos h (eq317 r) rfl
  let h52 := pos h (eq318 r) rfl
  let h53 := pos h (eq319 r) rfl
  let h54 := pos h (eq320 r) rfl
  let h55 := pos h (eq321 r) rfl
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
  fourTest r.q 1 0 4 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_5_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_5_up r 0 h9 h10 h11 h12 h13)
    (cut1_5_z_up r 5 4 h14 h15 h16 h17 h18)
    (cut0_1_z_5p r 1 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_5_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_5p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut4_5_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut5_1_z_up r 4 5 h51 h52 h53 h54 h55)
    (cut5_0_z_up r 4 1 h56 h57 h58 h59 h60)
    (cut5_4_z_up r 4 0 h61 h62 h63 h64 h65)

theorem seed14244 (r : Model) : Yes (asgn r) (seeds 14244) :=
  moveClause r 14244 (sparseMask 0x360037004a0054005e006801020106010a010e01120116016001640168016c01e201ee01f401fa0200025c02600262026402660292029402960298050c05120518051e0524052a053c054005420544054605aa05ac05ae05b006ea06f006f606fc0702071007120714071607180752075407560758075a0a4f0b230b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq38 r) rfl
  let h6 := pos h (eq43 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq671 r) rfl
  let h10 := pos h (eq673 r) rfl
  let h11 := pos h (eq674 r) rfl
  let h12 := pos h (eq675 r) rfl
  let h13 := pos h (eq676 r) rfl
  let h14 := pos h (eq905 r) rfl
  let h15 := pos h (eq906 r) rfl
  let h16 := pos h (eq907 r) rfl
  let h17 := pos h (eq908 r) rfl
  let h18 := pos h (eq909 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq248 r) rfl
  let h21 := pos h (eq251 r) rfl
  let h22 := pos h (eq254 r) rfl
  let h23 := pos h (eq257 r) rfl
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
  let h35 := pos h (eq303 r) rfl
  let h36 := pos h (eq305 r) rfl
  let h37 := pos h (eq306 r) rfl
  let h38 := pos h (eq307 r) rfl
  let h39 := pos h (eq308 r) rfl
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
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  let h55 := pos h (eq177 r) rfl
  let h56 := pos h (eq179 r) rfl
  let h57 := pos h (eq181 r) rfl
  let h58 := pos h (eq183 r) rfl
  let h59 := pos h (eq726 r) rfl
  let h60 := pos h (eq727 r) rfl
  let h61 := pos h (eq728 r) rfl
  let h62 := pos h (eq729 r) rfl
  fourTest r.q 1 0 4 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_6_up r 0 h9 h10 h11 h12 h13)
    (cut1_6_z_up r 6 4 h14 h15 h16 h17 h18)
    (cut0_1_z_6p r 1 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_6_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_6p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut4_6_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut6_1_z_up r 4 6 h51 h52 h53 h54)
    (cut6_0_z_up r 4 1 h55 h56 h57 h58)
    (cut6_4_z_up r 4 0 h59 h60 h61 h62)

theorem seed14245 (r : Model) : Yes (asgn r) (seeds 14245) :=
  moveClause r 14245 (sparseMask 0x36004000410054005e006801020106010a010e011201160186018a018e01e201e801f401fa0200025c025e02620264026602aa02ac02ae050c05120518051e0524052a053c053e05420544054605c205c405c607b407b807be07c407ca07d607d807da07dc07de0812081408160818081a0a4f0b230b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq43 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq671 r) rfl
  let h10 := pos h (eq672 r) rfl
  let h11 := pos h (eq674 r) rfl
  let h12 := pos h (eq675 r) rfl
  let h13 := pos h (eq676 r) rfl
  let h14 := pos h (eq1004 r) rfl
  let h15 := pos h (eq1005 r) rfl
  let h16 := pos h (eq1006 r) rfl
  let h17 := pos h (eq1007 r) rfl
  let h18 := pos h (eq1008 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq251 r) rfl
  let h22 := pos h (eq254 r) rfl
  let h23 := pos h (eq257 r) rfl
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
  let h35 := pos h (eq303 r) rfl
  let h36 := pos h (eq304 r) rfl
  let h37 := pos h (eq306 r) rfl
  let h38 := pos h (eq307 r) rfl
  let h39 := pos h (eq308 r) rfl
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
  let h51 := pos h (eq342 r) rfl
  let h52 := pos h (eq343 r) rfl
  let h53 := pos h (eq344 r) rfl
  let h54 := pos h (eq196 r) rfl
  let h55 := pos h (eq198 r) rfl
  let h56 := pos h (eq200 r) rfl
  let h57 := pos h (eq738 r) rfl
  let h58 := pos h (eq739 r) rfl
  let h59 := pos h (eq740 r) rfl
  fourTest r.q 1 0 4 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_7_up r 0 h9 h10 h11 h12 h13)
    (cut1_7_z_up r 7 4 h14 h15 h16 h17 h18)
    (cut0_1_z_7p r 1 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_7_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_7p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut4_7_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut7_1_z_up r 4 7 h51 h52 h53)
    (cut7_0_z_up r 4 1 h54 h55 h56)
    (cut7_4_z_up r 4 0 h57 h58 h59)

theorem seed14246 (r : Model) : Yes (asgn r) (seeds 14246) :=
  moveClause r 14246 (sparseMask 0x360040004a004b005e006801020106010a010e0112011601a601aa01e201e801ee01fa0200025c025e02600264026602c002c2050c05120518051e0524052a053c053e05400544054605d805da0868086c08700876087c08860888088a088c088e08bc08be08c008c208c40a4f0b230b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq671 r) rfl
  let h10 := pos h (eq672 r) rfl
  let h11 := pos h (eq673 r) rfl
  let h12 := pos h (eq675 r) rfl
  let h13 := pos h (eq676 r) rfl
  let h14 := pos h (eq1092 r) rfl
  let h15 := pos h (eq1093 r) rfl
  let h16 := pos h (eq1094 r) rfl
  let h17 := pos h (eq1095 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq248 r) rfl
  let h22 := pos h (eq254 r) rfl
  let h23 := pos h (eq257 r) rfl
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
  let h35 := pos h (eq303 r) rfl
  let h36 := pos h (eq304 r) rfl
  let h37 := pos h (eq305 r) rfl
  let h38 := pos h (eq307 r) rfl
  let h39 := pos h (eq308 r) rfl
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
  let h51 := pos h (eq353 r) rfl
  let h52 := pos h (eq354 r) rfl
  let h53 := pos h (eq212 r) rfl
  let h54 := pos h (eq214 r) rfl
  let h55 := pos h (eq749 r) rfl
  let h56 := pos h (eq750 r) rfl
  fourTest r.q 1 0 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_8_up r 0 h9 h10 h11 h12 h13)
    (cut1_8_z_up r 8 4 h14 h15 h16 h17 h18)
    (cut0_1_z_8p r 1 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_8_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_8p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut4_8_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut8_1_z_up r 4 8 h51 h52)
    (cut8_0_z_up r 4 1 h53 h54)
    (cut8_4_z_up r 4 0 h55 h56)

theorem seed14247 (r : Model) : Yes (asgn r) (seeds 14247) :=
  moveClause r 14247 (sparseMask 0x360040004a00540055006801020106010a010e0112011601c001e201e801ee01f40200025c025e02600262026602d4050c05120518051e0524052a053c053e05400542054605ec090009040908090c09120918091a091c091e09200942094409460948094a0a4f0b230b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq671 r) rfl
  let h10 := pos h (eq672 r) rfl
  let h11 := pos h (eq673 r) rfl
  let h12 := pos h (eq674 r) rfl
  let h13 := pos h (eq676 r) rfl
  let h14 := pos h (eq1165 r) rfl
  let h15 := pos h (eq1166 r) rfl
  let h16 := pos h (eq1167 r) rfl
  let h17 := pos h (eq1168 r) rfl
  let h18 := pos h (eq1169 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq248 r) rfl
  let h22 := pos h (eq251 r) rfl
  let h23 := pos h (eq257 r) rfl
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
  let h35 := pos h (eq303 r) rfl
  let h36 := pos h (eq304 r) rfl
  let h37 := pos h (eq305 r) rfl
  let h38 := pos h (eq306 r) rfl
  let h39 := pos h (eq308 r) rfl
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
  let h51 := pos h (eq363 r) rfl
  let h52 := pos h (eq225 r) rfl
  let h53 := pos h (eq759 r) rfl
  fourTest r.q 1 0 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_9_up r 0 h9 h10 h11 h12 h13)
    (cut1_9_z_up r 9 4 h14 h15 h16 h17 h18)
    (cut0_1_z_9p r 1 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_9_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_9p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut4_9_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut9_1_z_up r 4 9 h51)
    (cut9_0_z_up r 4 1 h52)
    (cut9_4_z_up r 4 0 h53)

theorem seed14248 (r : Model) : Yes (asgn r) (seeds 14248) :=
  moveClause r 14248 (sparseMask 0x360040004a0054005e005f01020106010a010e0112011601e201e801ee01f401fa025c025e026002620264050c05120518051e0524052a053c053e05400542054409740978097c098009840988098a098c098e099009ac09ae09b009b209b40a4f0b230b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq48 r) rfl
  let h9 := pos h (eq671 r) rfl
  let h10 := pos h (eq672 r) rfl
  let h11 := pos h (eq673 r) rfl
  let h12 := pos h (eq674 r) rfl
  let h13 := pos h (eq675 r) rfl
  let h14 := pos h (eq1221 r) rfl
  let h15 := pos h (eq1222 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq242 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq248 r) rfl
  let h22 := pos h (eq251 r) rfl
  let h23 := pos h (eq254 r) rfl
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
  let h35 := pos h (eq303 r) rfl
  let h36 := pos h (eq304 r) rfl
  let h37 := pos h (eq305 r) rfl
  let h38 := pos h (eq306 r) rfl
  let h39 := pos h (eq307 r) rfl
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
  fourTest r.q 1 0 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_10_up r 0 h9 h10 h11 h12 h13)
    (cut1_10_z_up r 10 4 h14 h15 h16 h17 h18)
    (cut0_1_z_10p r 1 h19 h20 h21 h22 h23)
    (cut0_4_z_up r 1 0 h24 h25 h26 h27 h28 h29)
    (cut0_10_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_10p r 0 h35 h36 h37 h38 h39)
    (cut4_0_z_up r 0 1 h40 h41 h42 h43 h44 h45)
    (cut4_10_z_up r 0 4 h46 h47 h48 h49 h50)
    (cut10_1_z_up r 4 10)
    (cut10_0_z_up r 4 1)
    (cut10_4_z_up r 4 0)

theorem seed14249 (r : Model) : Yes (asgn r) (seeds 14249) :=
  moveClause r 14249 (sparseMask 0x360037004a0054005e006801340138013c01400144016001640168016c01e201ee01f401fa0200027a027c027e02800292029402960298060c06120618061e062406360638063a063c069406960698069a06e706f006f606fc070207120714071607180768076a076c076e0a4f0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq38 r) rfl
  let h6 := pos h (eq43 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq796 r) rfl
  let h10 := pos h (eq797 r) rfl
  let h11 := pos h (eq798 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq248 r) rfl
  let h19 := pos h (eq251 r) rfl
  let h20 := pos h (eq254 r) rfl
  let h21 := pos h (eq257 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq318 r) rfl
  let h32 := pos h (eq319 r) rfl
  let h33 := pos h (eq320 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq949 r) rfl
  let h41 := pos h (eq950 r) rfl
  let h42 := pos h (eq951 r) rfl
  let h43 := pos h (eq952 r) rfl
  let h44 := pos h (eq330 r) rfl
  let h45 := pos h (eq331 r) rfl
  let h46 := pos h (eq332 r) rfl
  let h47 := pos h (eq333 r) rfl
  let h48 := pos h (eq177 r) rfl
  let h49 := pos h (eq179 r) rfl
  let h50 := pos h (eq181 r) rfl
  let h51 := pos h (eq183 r) rfl
  let h52 := pos h (eq843 r) rfl
  let h53 := pos h (eq844 r) rfl
  let h54 := pos h (eq845 r) rfl
  let h55 := pos h (eq846 r) rfl
  fourTest r.q 1 0 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_6_up r 0 h9 h10 h11 h12)
    (cut1_6_z_5p r 6 h13 h14 h15 h16)
    (cut0_1_z_6p r 1 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_6_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_6p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 1 h35 h36 h37 h38 h39)
    (cut5_6_z_up r 0 5 h40 h41 h42 h43)
    (cut6_1_z_up r 5 6 h44 h45 h46 h47)
    (cut6_0_z_up r 5 1 h48 h49 h50 h51)
    (cut6_5_z_up r 5 0 h52 h53 h54 h55)

theorem seed14250 (r : Model) : Yes (asgn r) (seeds 14250) :=
  moveClause r 14250 (sparseMask 0x36004000410054005e006801340138013c014001440186018a018e01e201e801f401fa02000278027c027e028002aa02ac02ae060c06120618061e062406340638063a063c06aa06ac06ae07b107b807be07c407ca07d807da07dc07de08260828082a082c0a4f0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq43 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq797 r) rfl
  let h11 := pos h (eq798 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq251 r) rfl
  let h20 := pos h (eq254 r) rfl
  let h21 := pos h (eq257 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq989 r) rfl
  let h28 := pos h (eq992 r) rfl
  let h29 := pos h (eq995 r) rfl
  let h30 := pos h (eq998 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq319 r) rfl
  let h33 := pos h (eq320 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq1044 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  let h44 := pos h (eq342 r) rfl
  let h45 := pos h (eq343 r) rfl
  let h46 := pos h (eq344 r) rfl
  let h47 := pos h (eq196 r) rfl
  let h48 := pos h (eq198 r) rfl
  let h49 := pos h (eq200 r) rfl
  let h50 := pos h (eq854 r) rfl
  let h51 := pos h (eq855 r) rfl
  let h52 := pos h (eq856 r) rfl
  fourTest r.q 1 0 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_7_up r 0 h9 h10 h11 h12)
    (cut1_7_z_5p r 7 h13 h14 h15 h16)
    (cut0_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_7_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_7p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 1 h35 h36 h37 h38 h39)
    (cut5_7_z_up r 0 5 h40 h41 h42 h43)
    (cut7_1_z_up r 5 7 h44 h45 h46)
    (cut7_0_z_up r 5 1 h47 h48 h49)
    (cut7_5_z_up r 5 0 h50 h51 h52)

theorem seed14251 (r : Model) : Yes (asgn r) (seeds 14251) :=
  moveClause r 14251 (sparseMask 0x360040004a004b005e006801340138013c0140014401a601aa01e201e801ee01fa02000278027a027e028002c002c2060c06120618061e062406340636063a063c06be06c00865086c08700876087c0888088a088c088e08ce08d008d208d40a4f0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq796 r) rfl
  let h11 := pos h (eq798 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq248 r) rfl
  let h20 := pos h (eq254 r) rfl
  let h21 := pos h (eq257 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq1079 r) rfl
  let h28 := pos h (eq1081 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq318 r) rfl
  let h33 := pos h (eq320 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq353 r) rfl
  let h45 := pos h (eq354 r) rfl
  let h46 := pos h (eq212 r) rfl
  let h47 := pos h (eq214 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 1 0 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_8_up r 0 h9 h10 h11 h12)
    (cut1_8_z_5p r 8 h13 h14 h15 h16)
    (cut0_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_8_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_8p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 1 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 0 5 h40 h41 h42 h43)
    (cut8_1_z_up r 5 8 h44 h45)
    (cut8_0_z_up r 5 1 h46 h47)
    (cut8_5_z_up r 5 0 h48 h49)

theorem seed14252 (r : Model) : Yes (asgn r) (seeds 14252) :=
  moveClause r 14252 (sparseMask 0x360040004a00540055006801340138013c0140014401c001e201e801ee01f402000278027a027c028002d4060c06120618061e0624063406360638063c06d008fd09040908090c0912091a091c091e092009500952095409560a4f0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq796 r) rfl
  let h11 := pos h (eq797 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq248 r) rfl
  let h20 := pos h (eq251 r) rfl
  let h21 := pos h (eq257 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq1155 r) rfl
  let h28 := pos h (eq1157 r) rfl
  let h29 := pos h (eq1159 r) rfl
  let h30 := pos h (eq1162 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq318 r) rfl
  let h33 := pos h (eq319 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq1193 r) rfl
  let h41 := pos h (eq1194 r) rfl
  let h42 := pos h (eq1195 r) rfl
  let h43 := pos h (eq1196 r) rfl
  let h44 := pos h (eq363 r) rfl
  let h45 := pos h (eq225 r) rfl
  let h46 := pos h (eq873 r) rfl
  fourTest r.q 1 0 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_9_up r 0 h9 h10 h11 h12)
    (cut1_9_z_5p r 9 h13 h14 h15 h16)
    (cut0_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_9_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_9p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 1 h35 h36 h37 h38 h39)
    (cut5_9_z_up r 0 5 h40 h41 h42 h43)
    (cut9_1_z_up r 5 9 h44)
    (cut9_0_z_up r 5 1 h45)
    (cut9_5_z_up r 5 0 h46)

theorem seed14253 (r : Model) : Yes (asgn r) (seeds 14253) :=
  moveClause r 14253 (sparseMask 0x360040004a0054005e005f01340138013c0140014401e201e801ee01f401fa0278027a027c027e060c06120618061e0624063406360638063a09710978097c09800984098a098c098e099009b809ba09bc09be0a4f0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq48 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq796 r) rfl
  let h11 := pos h (eq797 r) rfl
  let h12 := pos h (eq798 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq248 r) rfl
  let h20 := pos h (eq251 r) rfl
  let h21 := pos h (eq254 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq1213 r) rfl
  let h28 := pos h (eq1215 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq318 r) rfl
  let h33 := pos h (eq319 r) rfl
  let h34 := pos h (eq320 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 1 0 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_10_up r 0 h9 h10 h11 h12)
    (cut1_10_z_5p r 10 h13 h14 h15 h16)
    (cut0_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_10_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_10p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 1 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 0 5 h40 h41 h42 h43)
    (cut10_1_z_up r 5 10)
    (cut10_0_z_up r 5 1)
    (cut10_5_z_up r 5 0)

theorem seed14254 (r : Model) : Yes (asgn r) (seeds 14254) :=
  moveClause r 14254 (sparseMask 0x36004000410054005e0068016001640168016c0186018a018e01e201e801f401fa020002940296029802aa02ac02ae06ea06f006f606fc07020710071407160718077c077e078007b407b507be07c407ca07d607da07dc07de0838083a083c0a4f0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq43 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq907 r) rfl
  let h11 := pos h (eq908 r) rfl
  let h12 := pos h (eq909 r) rfl
  let h13 := pos h (eq1004 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq251 r) rfl
  let h20 := pos h (eq254 r) rfl
  let h21 := pos h (eq257 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq987 r) rfl
  let h28 := pos h (eq992 r) rfl
  let h29 := pos h (eq995 r) rfl
  let h30 := pos h (eq998 r) rfl
  let h31 := pos h (eq331 r) rfl
  let h32 := pos h (eq332 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq342 r) rfl
  let h42 := pos h (eq343 r) rfl
  let h43 := pos h (eq344 r) rfl
  let h44 := pos h (eq196 r) rfl
  let h45 := pos h (eq198 r) rfl
  let h46 := pos h (eq200 r) rfl
  let h47 := pos h (eq959 r) rfl
  let h48 := pos h (eq960 r) rfl
  let h49 := pos h (eq961 r) rfl
  fourTest r.q 1 0 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_7_up r 0 h9 h10 h11 h12)
    (cut1_7_z_6p r 7 h13 h14 h15 h16)
    (cut0_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_7_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_7p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 1 h34 h35 h36 h37)
    (cut6_7_z_up r 0 6 h38 h39 h40)
    (cut7_1_z_up r 6 7 h41 h42 h43)
    (cut7_0_z_up r 6 1 h44 h45 h46)
    (cut7_6_z_up r 6 0 h47 h48 h49)

theorem seed14255 (r : Model) : Yes (asgn r) (seeds 14255) :=
  moveClause r 14255 (sparseMask 0x360040004a004b005e0068016001640168016c01a601aa01e201e801ee01fa020002920296029802c002c206ea06f006f606fc07020710071207160718078e07900868086908700876087c0886088a088c088e08de08e008e20a4f0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq906 r) rfl
  let h11 := pos h (eq908 r) rfl
  let h12 := pos h (eq909 r) rfl
  let h13 := pos h (eq1092 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq248 r) rfl
  let h20 := pos h (eq254 r) rfl
  let h21 := pos h (eq257 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1081 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq332 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq353 r) rfl
  let h42 := pos h (eq354 r) rfl
  let h43 := pos h (eq212 r) rfl
  let h44 := pos h (eq214 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 1 0 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_8_up r 0 h9 h10 h11 h12)
    (cut1_8_z_6p r 8 h13 h14 h15 h16)
    (cut0_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_8_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_8p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 1 h34 h35 h36 h37)
    (cut6_8_z_up r 0 6 h38 h39 h40)
    (cut8_1_z_up r 6 8 h41 h42)
    (cut8_0_z_up r 6 1 h43 h44)
    (cut8_6_z_up r 6 0 h45 h46)

theorem seed14256 (r : Model) : Yes (asgn r) (seeds 14256) :=
  moveClause r 14256 (sparseMask 0x360040004a005400550068016001640168016c01c001e201e801ee01f4020002920294029802d406ea06f006f606fc07020710071207140718079e090009010908090c09120918091c091e0920095c095e09600a4f0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq906 r) rfl
  let h11 := pos h (eq907 r) rfl
  let h12 := pos h (eq909 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq248 r) rfl
  let h20 := pos h (eq251 r) rfl
  let h21 := pos h (eq257 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq1153 r) rfl
  let h28 := pos h (eq1157 r) rfl
  let h29 := pos h (eq1159 r) rfl
  let h30 := pos h (eq1162 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq331 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq363 r) rfl
  let h42 := pos h (eq225 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 1 0 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_9_up r 0 h9 h10 h11 h12)
    (cut1_9_z_6p r 9 h13 h14 h15 h16)
    (cut0_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_9_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_9p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 1 h34 h35 h36 h37)
    (cut6_9_z_up r 0 6 h38 h39 h40)
    (cut9_1_z_up r 6 9 h41)
    (cut9_0_z_up r 6 1 h42)
    (cut9_6_z_up r 6 0 h43)

theorem seed14257 (r : Model) : Yes (asgn r) (seeds 14257) :=
  moveClause r 14257 (sparseMask 0x360040004a0054005e005f016001640168016c01e201e801ee01f401fa02920294029606ea06f006f606fc0702071007120714071609740975097c098009840988098c098e099009c209c409c60a4f0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq48 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq906 r) rfl
  let h11 := pos h (eq907 r) rfl
  let h12 := pos h (eq908 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq248 r) rfl
  let h20 := pos h (eq251 r) rfl
  let h21 := pos h (eq254 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1215 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq331 r) rfl
  let h33 := pos h (eq332 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 1 0 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_10_up r 0 h9 h10 h11 h12)
    (cut1_10_z_6p r 10 h13 h14 h15 h16)
    (cut0_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_10_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_10p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 1 h34 h35 h36 h37)
    (cut6_10_z_up r 0 6 h38 h39 h40)
    (cut10_1_z_up r 6 10)
    (cut10_0_z_up r 6 1)
    (cut10_6_z_up r 6 0)

theorem seed14258 (r : Model) : Yes (asgn r) (seeds 14258) :=
  moveClause r 14258 (sparseMask 0x360040004a004b005e00680186018a018e01a601aa01e201e801ee01fa020002ac02ae02c002c207b407b807be07c407ca07d607d807dc07de0848084a0868086c086d0876087c08860888088c088e08ec08ee0a4f0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq48 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq1004 r) rfl
  let h10 := pos h (eq1005 r) rfl
  let h11 := pos h (eq1007 r) rfl
  let h12 := pos h (eq1008 r) rfl
  let h13 := pos h (eq1092 r) rfl
  let h14 := pos h (eq1093 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq248 r) rfl
  let h20 := pos h (eq254 r) rfl
  let h21 := pos h (eq257 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq343 r) rfl
  let h32 := pos h (eq344 r) rfl
  let h33 := pos h (eq196 r) rfl
  let h34 := pos h (eq198 r) rfl
  let h35 := pos h (eq200 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq353 r) rfl
  let h39 := pos h (eq354 r) rfl
  let h40 := pos h (eq212 r) rfl
  let h41 := pos h (eq214 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 1 0 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_7_8_up r 0 h9 h10 h11 h12)
    (cut1_8_z_7p r 8 h13 h14 h15 h16)
    (cut0_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_8_z_7p r 1 h27 h28 h29 h30)
    (cut7_1_z_8p r 0 h31 h32)
    (cut7_0_z_up r 0 1 h33 h34 h35)
    (cut7_8_z_up r 0 7 h36 h37)
    (cut8_1_z_up r 7 8 h38 h39)
    (cut8_0_z_up r 7 1 h40 h41)
    (cut8_7_z_up r 7 0 h42 h43)

theorem seed14259 (r : Model) : Yes (asgn r) (seeds 14259) :=
  moveClause r 14259 (sparseMask 0x360040004a0054005500680186018a018e01c001e201e801ee01f4020002aa02ae02d407b407b807be07c407ca07d607d807da07de0856090009040905090c09120918091a091e0920096609680a4f0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq1004 r) rfl
  let h10 := pos h (eq1005 r) rfl
  let h11 := pos h (eq1006 r) rfl
  let h12 := pos h (eq1008 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1166 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq248 r) rfl
  let h20 := pos h (eq251 r) rfl
  let h21 := pos h (eq257 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq1153 r) rfl
  let h28 := pos h (eq1155 r) rfl
  let h29 := pos h (eq1159 r) rfl
  let h30 := pos h (eq1162 r) rfl
  let h31 := pos h (eq342 r) rfl
  let h32 := pos h (eq344 r) rfl
  let h33 := pos h (eq196 r) rfl
  let h34 := pos h (eq198 r) rfl
  let h35 := pos h (eq200 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq363 r) rfl
  let h39 := pos h (eq225 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 1 0 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_7_9_up r 0 h9 h10 h11 h12)
    (cut1_9_z_7p r 9 h13 h14 h15 h16)
    (cut0_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_9_z_7p r 1 h27 h28 h29 h30)
    (cut7_1_z_9p r 0 h31 h32)
    (cut7_0_z_up r 0 1 h33 h34 h35)
    (cut7_9_z_up r 0 7 h36 h37)
    (cut9_1_z_up r 7 9 h38)
    (cut9_0_z_up r 7 1 h39)
    (cut9_7_z_up r 7 0 h40)

theorem seed14260 (r : Model) : Yes (asgn r) (seeds 14260) :=
  moveClause r 14260 (sparseMask 0x360040004a0054005e005f0186018a018e01e201e801ee01f401fa02aa02ac07b407b807be07c407ca07d607d807da07dc097409780979098009840988098a098e099009ca09cc0a4f0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq48 r) rfl
  let h9 := pos h (eq1004 r) rfl
  let h10 := pos h (eq1005 r) rfl
  let h11 := pos h (eq1006 r) rfl
  let h12 := pos h (eq1007 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq248 r) rfl
  let h20 := pos h (eq251 r) rfl
  let h21 := pos h (eq254 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1213 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq342 r) rfl
  let h32 := pos h (eq343 r) rfl
  let h33 := pos h (eq196 r) rfl
  let h34 := pos h (eq198 r) rfl
  let h35 := pos h (eq200 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 1 0 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_7_10_up r 0 h9 h10 h11 h12)
    (cut1_10_z_7p r 10 h13 h14 h15 h16)
    (cut0_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_10_z_7p r 1 h27 h28 h29 h30)
    (cut7_1_z_10p r 0 h31 h32)
    (cut7_0_z_up r 0 1 h33 h34 h35)
    (cut7_10_z_up r 0 7 h36 h37)
    (cut10_1_z_up r 7 10)
    (cut10_0_z_up r 7 1)
    (cut10_7_z_up r 7 0)

theorem seed14261 (r : Model) : Yes (asgn r) (seeds 14261) :=
  moveClause r 14261 (sparseMask 0x360040004a00540055006801a601aa01c001e201e801ee01f4020002c202d40868086c08700876087c08860888088a088e08f6090009040908090909120918091a091c0920096e0a4f0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq1092 r) rfl
  let h10 := pos h (eq1093 r) rfl
  let h11 := pos h (eq1094 r) rfl
  let h12 := pos h (eq1096 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1166 r) rfl
  let h15 := pos h (eq1167 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq248 r) rfl
  let h20 := pos h (eq251 r) rfl
  let h21 := pos h (eq257 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq1153 r) rfl
  let h28 := pos h (eq1155 r) rfl
  let h29 := pos h (eq1157 r) rfl
  let h30 := pos h (eq1162 r) rfl
  let h31 := pos h (eq354 r) rfl
  let h32 := pos h (eq212 r) rfl
  let h33 := pos h (eq214 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq363 r) rfl
  let h36 := pos h (eq225 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 1 0 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_8_9_up r 0 h9 h10 h11 h12)
    (cut1_9_z_8p r 9 h13 h14 h15 h16)
    (cut0_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_9_z_8p r 1 h27 h28 h29 h30)
    (cut8_1_z_9p r 0 h31)
    (cut8_0_z_up r 0 1 h32 h33)
    (cut8_9_z_up r 0 8 h34)
    (cut9_1_z_up r 8 9 h35)
    (cut9_0_z_up r 8 1 h36)
    (cut9_8_z_up r 8 0 h37)

theorem seed14262 (r : Model) : Yes (asgn r) (seeds 14262) :=
  moveClause r 14262 (sparseMask 0x360040004a0054005e005f01a601aa01e201e801ee01f401fa02c00868086c08700876087c08860888088a088c09740978097c097d09840988098a098c099009d00a4f0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq48 r) rfl
  let h9 := pos h (eq1092 r) rfl
  let h10 := pos h (eq1093 r) rfl
  let h11 := pos h (eq1094 r) rfl
  let h12 := pos h (eq1095 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1223 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq248 r) rfl
  let h20 := pos h (eq251 r) rfl
  let h21 := pos h (eq254 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1213 r) rfl
  let h29 := pos h (eq1215 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq353 r) rfl
  let h32 := pos h (eq212 r) rfl
  let h33 := pos h (eq214 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 1 0 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_8_10_up r 0 h9 h10 h11 h12)
    (cut1_10_z_8p r 10 h13 h14 h15 h16)
    (cut0_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_10_z_8p r 1 h27 h28 h29 h30)
    (cut8_1_z_10p r 0 h31)
    (cut8_0_z_up r 0 1 h32 h33)
    (cut8_10_z_up r 0 8 h34)
    (cut10_1_z_up r 8 10)
    (cut10_0_z_up r 8 1)
    (cut10_8_z_up r 8 0)

theorem seed14263 (r : Model) : Yes (asgn r) (seeds 14263) :=
  moveClause r 14263 (sparseMask 0x360040004a0054005e005f01c001e201e801ee01f401fa090009040908090c09120918091a091c091e09740978097c098009810988098a098c098e0a4f0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq48 r) rfl
  let h9 := pos h (eq1165 r) rfl
  let h10 := pos h (eq1166 r) rfl
  let h11 := pos h (eq1167 r) rfl
  let h12 := pos h (eq1168 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1223 r) rfl
  let h16 := pos h (eq1224 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq248 r) rfl
  let h20 := pos h (eq251 r) rfl
  let h21 := pos h (eq254 r) rfl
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
  fourTest r.q 1 0 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_0_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_9_10_up r 0 h9 h10 h11 h12)
    (cut1_10_z_9p r 10 h13 h14 h15 h16)
    (cut0_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut0_9_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_10_z_9p r 1 h27 h28 h29 h30)
    (cut9_1_z_10p r 0)
    (cut9_0_z_up r 0 1 h31)
    (cut9_10_z_up r 0 9)
    (cut10_1_z_up r 9 10)
    (cut10_0_z_up r 9 1)
    (cut10_9_z_up r 9 0)

theorem seed14264 (r : Model) : Yes (asgn r) (seeds 14264) :=
  moveClause r 14264 (sparseMask 0x360040004a00540055006801e201e801ee01f40200090009040908090c090f0918091a091c091e09740978097c098009840988098a098c098e0a4f0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1321 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq28 r) rfl
  let h5 := pos h (eq33 r) rfl
  let h6 := pos h (eq38 r) rfl
  let h7 := pos h (eq43 r) rfl
  let h8 := pos h (eq53 r) rfl
  let h9 := pos h (eq1221 r) rfl
  let h10 := pos h (eq1222 r) rfl
  let h11 := pos h (eq1223 r) rfl
  let h12 := pos h (eq1224 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1166 r) rfl
  let h15 := pos h (eq1167 r) rfl
  let h16 := pos h (eq1168 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq245 r) rfl
  let h19 := pos h (eq248 r) rfl
  let h20 := pos h (eq251 r) rfl
  let h21 := pos h (eq257 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq1153 r) rfl
  let h28 := pos h (eq1155 r) rfl
  let h29 := pos h (eq1157 r) rfl
  let h30 := pos h (eq1159 r) rfl
  fourTest r.q 1 0 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_0_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_10_9_up r 0 h9 h10 h11 h12)
    (cut1_9_z_10p r 9 h13 h14 h15 h16)
    (cut0_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 1 0 h22 h23 h24 h25 h26)
    (cut0_9_z_10p r 1 h27 h28 h29 h30)
    (cut10_1_z_up r 0 9)
    (cut10_0_z_up r 0 1)
    (cut10_9_z_up r 0 10)
    (cut9_1_10_up r 9)
    (cut9_0_10_up r 1)
    (cut9_10_z_up r 10 0)

theorem seed14265 (r : Model) : Yes (asgn r) (seeds 14265) :=
  moveClause r 14265 (sparseMask 0x2d0040004a0054005e0068008e00920096009a009e00a201340138013c0140014401e801ee01f401fa0200021a021c021e022002220278027a027c027e028002f602fc03020308030e03140328032a032c032e033003860388038a038c038e060c06120618061e0624063406360638063a063c064c064e06500652065409d109e30b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq405 r) rfl
  let h5 := pos h (eq406 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq33 r) rfl
  let h10 := pos h (eq38 r) rfl
  let h11 := pos h (eq43 r) rfl
  let h12 := pos h (eq48 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq797 r) rfl
  let h17 := pos h (eq798 r) rfl
  let h18 := pos h (eq799 r) rfl
  let h19 := pos h (eq270 r) rfl
  let h20 := pos h (eq271 r) rfl
  let h21 := pos h (eq272 r) rfl
  let h22 := pos h (eq273 r) rfl
  let h23 := pos h (eq274 r) rfl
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
  let h35 := pos h (eq245 r) rfl
  let h36 := pos h (eq248 r) rfl
  let h37 := pos h (eq251 r) rfl
  let h38 := pos h (eq254 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq317 r) rfl
  let h52 := pos h (eq318 r) rfl
  let h53 := pos h (eq319 r) rfl
  let h54 := pos h (eq320 r) rfl
  let h55 := pos h (eq321 r) rfl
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
  fourTest r.q 1 2 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_5_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_5_up r 2 h9 h10 h11 h12 h13)
    (cut1_5_z_up r 5 0 h14 h15 h16 h17 h18)
    (cut2_1_z_5p r 1 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_5_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_5p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut0_5_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut5_1_z_up r 0 5 h51 h52 h53 h54 h55)
    (cut5_2_z_up r 0 1 h56 h57 h58 h59 h60)
    (cut5_0_z_up r 0 2 h61 h62 h63 h64 h65)

theorem seed14266 (r : Model) : Yes (asgn r) (seeds 14266) :=
  moveClause r 14266 (sparseMask 0x360037004a0054005e0068008e00920096009a009e00a2016001640168016c01e201ee01f401fa02000218021c021e02200222029202940296029802f602fc03020308030e03140326032a032c032e033003a003a203a403a606ea06f006f606fc07020710071207140716071807260728072a072c072e09d109e30bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq406 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq38 r) rfl
  let h11 := pos h (eq43 r) rfl
  let h12 := pos h (eq48 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq905 r) rfl
  let h15 := pos h (eq906 r) rfl
  let h16 := pos h (eq907 r) rfl
  let h17 := pos h (eq908 r) rfl
  let h18 := pos h (eq909 r) rfl
  let h19 := pos h (eq269 r) rfl
  let h20 := pos h (eq271 r) rfl
  let h21 := pos h (eq272 r) rfl
  let h22 := pos h (eq273 r) rfl
  let h23 := pos h (eq274 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq248 r) rfl
  let h37 := pos h (eq251 r) rfl
  let h38 := pos h (eq254 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  let h55 := pos h (eq465 r) rfl
  let h56 := pos h (eq466 r) rfl
  let h57 := pos h (eq467 r) rfl
  let h58 := pos h (eq468 r) rfl
  let h59 := pos h (eq177 r) rfl
  let h60 := pos h (eq179 r) rfl
  let h61 := pos h (eq181 r) rfl
  let h62 := pos h (eq183 r) rfl
  fourTest r.q 1 2 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_6_up r 2 h9 h10 h11 h12 h13)
    (cut1_6_z_up r 6 0 h14 h15 h16 h17 h18)
    (cut2_1_z_6p r 1 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_6_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_6p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut0_6_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut6_1_z_up r 0 6 h51 h52 h53 h54)
    (cut6_2_z_up r 0 1 h55 h56 h57 h58)
    (cut6_0_z_up r 0 2 h59 h60 h61 h62)

theorem seed14267 (r : Model) : Yes (asgn r) (seeds 14267) :=
  moveClause r 14267 (sparseMask 0x36004000410054005e0068008e00920096009a009e00a20186018a018e01e201e801f401fa02000218021a021e0220022202aa02ac02ae02f602fc03020308030e031403260328032c032e033003b803ba03bc07b407b807be07c407ca07d607d807da07dc07de07ea07ec07ee07f007f209d109e30c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq33 r) rfl
  let h11 := pos h (eq43 r) rfl
  let h12 := pos h (eq48 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq1004 r) rfl
  let h15 := pos h (eq1005 r) rfl
  let h16 := pos h (eq1006 r) rfl
  let h17 := pos h (eq1007 r) rfl
  let h18 := pos h (eq1008 r) rfl
  let h19 := pos h (eq269 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq272 r) rfl
  let h22 := pos h (eq273 r) rfl
  let h23 := pos h (eq274 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq245 r) rfl
  let h37 := pos h (eq251 r) rfl
  let h38 := pos h (eq254 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq342 r) rfl
  let h52 := pos h (eq343 r) rfl
  let h53 := pos h (eq344 r) rfl
  let h54 := pos h (eq477 r) rfl
  let h55 := pos h (eq478 r) rfl
  let h56 := pos h (eq479 r) rfl
  let h57 := pos h (eq196 r) rfl
  let h58 := pos h (eq198 r) rfl
  let h59 := pos h (eq200 r) rfl
  fourTest r.q 1 2 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_7_up r 2 h9 h10 h11 h12 h13)
    (cut1_7_z_up r 7 0 h14 h15 h16 h17 h18)
    (cut2_1_z_7p r 1 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_7_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_7p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut0_7_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut7_1_z_up r 0 7 h51 h52 h53)
    (cut7_2_z_up r 0 1 h54 h55 h56)
    (cut7_0_z_up r 0 2 h57 h58 h59)

theorem seed14268 (r : Model) : Yes (asgn r) (seeds 14268) :=
  moveClause r 14268 (sparseMask 0x360040004a004b005e0068008e00920096009a009e00a201a601aa01e201e801ee01fa02000218021a021c0220022202c002c202f602fc03020308030e031403260328032a032e033003ce03d00868086c08700876087c08860888088a088c088e0898089a089c089e08a009d109e30c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq33 r) rfl
  let h11 := pos h (eq38 r) rfl
  let h12 := pos h (eq48 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq1092 r) rfl
  let h15 := pos h (eq1093 r) rfl
  let h16 := pos h (eq1094 r) rfl
  let h17 := pos h (eq1095 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq269 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq271 r) rfl
  let h22 := pos h (eq273 r) rfl
  let h23 := pos h (eq274 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq245 r) rfl
  let h37 := pos h (eq248 r) rfl
  let h38 := pos h (eq254 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq353 r) rfl
  let h52 := pos h (eq354 r) rfl
  let h53 := pos h (eq488 r) rfl
  let h54 := pos h (eq489 r) rfl
  let h55 := pos h (eq212 r) rfl
  let h56 := pos h (eq214 r) rfl
  fourTest r.q 1 2 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_8_up r 2 h9 h10 h11 h12 h13)
    (cut1_8_z_up r 8 0 h14 h15 h16 h17 h18)
    (cut2_1_z_8p r 1 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_8_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_8p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut0_8_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut8_1_z_up r 0 8 h51 h52)
    (cut8_2_z_up r 0 1 h53 h54)
    (cut8_0_z_up r 0 2 h55 h56)

theorem seed14269 (r : Model) : Yes (asgn r) (seeds 14269) :=
  moveClause r 14269 (sparseMask 0x360040004a005400550068008e00920096009a009e00a201c001e201e801ee01f402000218021a021c021e022202d402f602fc03020308030e031403260328032a032c033003e2090009040908090c09120918091a091c091e092009260928092a092c092e09d109e30c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq33 r) rfl
  let h11 := pos h (eq38 r) rfl
  let h12 := pos h (eq43 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq1165 r) rfl
  let h15 := pos h (eq1166 r) rfl
  let h16 := pos h (eq1167 r) rfl
  let h17 := pos h (eq1168 r) rfl
  let h18 := pos h (eq1169 r) rfl
  let h19 := pos h (eq269 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq271 r) rfl
  let h22 := pos h (eq272 r) rfl
  let h23 := pos h (eq274 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq245 r) rfl
  let h37 := pos h (eq248 r) rfl
  let h38 := pos h (eq251 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq363 r) rfl
  let h52 := pos h (eq498 r) rfl
  let h53 := pos h (eq225 r) rfl
  fourTest r.q 1 2 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_9_up r 2 h9 h10 h11 h12 h13)
    (cut1_9_z_up r 9 0 h14 h15 h16 h17 h18)
    (cut2_1_z_9p r 1 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_9_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_9p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut0_9_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut9_1_z_up r 0 9 h51)
    (cut9_2_z_up r 0 1 h52)
    (cut9_0_z_up r 0 2 h53)

theorem seed14270 (r : Model) : Yes (asgn r) (seeds 14270) :=
  moveClause r 14270 (sparseMask 0x360040004a0054005e005f008e00920096009a009e00a201e201e801ee01f401fa0218021a021c021e022002f602fc03020308030e031403260328032a032c032e09740978097c098009840988098a098c098e0990099409960998099a099c09d109e30ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq408 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq33 r) rfl
  let h11 := pos h (eq38 r) rfl
  let h12 := pos h (eq43 r) rfl
  let h13 := pos h (eq48 r) rfl
  let h14 := pos h (eq1221 r) rfl
  let h15 := pos h (eq1222 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq269 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq271 r) rfl
  let h22 := pos h (eq272 r) rfl
  let h23 := pos h (eq273 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq245 r) rfl
  let h37 := pos h (eq248 r) rfl
  let h38 := pos h (eq251 r) rfl
  let h39 := pos h (eq254 r) rfl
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
  fourTest r.q 1 2 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_10_up r 2 h9 h10 h11 h12 h13)
    (cut1_10_z_up r 10 0 h14 h15 h16 h17 h18)
    (cut2_1_z_10p r 1 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_10_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_10p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut0_10_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut10_1_z_up r 0 10)
    (cut10_2_z_up r 0 1)
    (cut10_0_z_up r 0 2)

theorem seed14271 (r : Model) : Yes (asgn r) (seeds 14271) :=
  moveClause r 14271 (sparseMask 0x2d021a021c021e02200222023c023e0240024202440278027a027c027e02800328032a032c032e03300348034a034c034e0350035203860388038a038c038e04360438043a043c043e04500452045404560458045a048e0490049204940496063406360638063a063c064c064e065006520654066406660668066a066c09e30a6d0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq405 r) rfl
  let h5 := pos h (eq406 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq541 r) rfl
  let h11 := pos h (eq542 r) rfl
  let h12 := pos h (eq543 r) rfl
  let h13 := pos h (eq544 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq797 r) rfl
  let h17 := pos h (eq798 r) rfl
  let h18 := pos h (eq799 r) rfl
  let h19 := pos h (eq270 r) rfl
  let h20 := pos h (eq271 r) rfl
  let h21 := pos h (eq272 r) rfl
  let h22 := pos h (eq273 r) rfl
  let h23 := pos h (eq274 r) rfl
  let h24 := pos h (eq553 r) rfl
  let h25 := pos h (eq554 r) rfl
  let h26 := pos h (eq555 r) rfl
  let h27 := pos h (eq556 r) rfl
  let h28 := pos h (eq557 r) rfl
  let h29 := pos h (eq558 r) rfl
  let h30 := pos h (eq807 r) rfl
  let h31 := pos h (eq808 r) rfl
  let h32 := pos h (eq809 r) rfl
  let h33 := pos h (eq810 r) rfl
  let h34 := pos h (eq811 r) rfl
  let h35 := pos h (eq287 r) rfl
  let h36 := pos h (eq288 r) rfl
  let h37 := pos h (eq289 r) rfl
  let h38 := pos h (eq290 r) rfl
  let h39 := pos h (eq291 r) rfl
  let h40 := pos h (eq421 r) rfl
  let h41 := pos h (eq422 r) rfl
  let h42 := pos h (eq423 r) rfl
  let h43 := pos h (eq424 r) rfl
  let h44 := pos h (eq425 r) rfl
  let h45 := pos h (eq426 r) rfl
  let h46 := pos h (eq819 r) rfl
  let h47 := pos h (eq820 r) rfl
  let h48 := pos h (eq821 r) rfl
  let h49 := pos h (eq822 r) rfl
  let h50 := pos h (eq823 r) rfl
  let h51 := pos h (eq317 r) rfl
  let h52 := pos h (eq318 r) rfl
  let h53 := pos h (eq319 r) rfl
  let h54 := pos h (eq320 r) rfl
  let h55 := pos h (eq321 r) rfl
  let h56 := pos h (eq452 r) rfl
  let h57 := pos h (eq453 r) rfl
  let h58 := pos h (eq454 r) rfl
  let h59 := pos h (eq455 r) rfl
  let h60 := pos h (eq456 r) rfl
  let h61 := pos h (eq584 r) rfl
  let h62 := pos h (eq585 r) rfl
  let h63 := pos h (eq586 r) rfl
  let h64 := pos h (eq587 r) rfl
  let h65 := pos h (eq588 r) rfl
  fourTest r.q 1 2 3 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_5_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_5_up r 2 h9 h10 h11 h12 h13)
    (cut1_5_z_up r 5 3 h14 h15 h16 h17 h18)
    (cut2_1_z_5p r 1 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_5_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_5p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut3_5_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut5_1_z_up r 3 5 h51 h52 h53 h54 h55)
    (cut5_2_z_up r 3 1 h56 h57 h58 h59 h60)
    (cut5_3_z_up r 3 2 h61 h62 h63 h64 h65)

theorem seed14272 (r : Model) : Yes (asgn r) (seeds 14272) :=
  moveClause r 14272 (sparseMask 0x370218021c021e02200222023a023e02400242024402920294029602980326032a032c032e03300348034a034c034e0350035203a003a203a403a604340438043a043c043e04500452045404560458045a04a804aa04ac04ae0710071207140716071807260728072a072c072e073c073e07400742074409e30a6d0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq406 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq539 r) rfl
  let h10 := pos h (eq541 r) rfl
  let h11 := pos h (eq542 r) rfl
  let h12 := pos h (eq543 r) rfl
  let h13 := pos h (eq544 r) rfl
  let h14 := pos h (eq905 r) rfl
  let h15 := pos h (eq906 r) rfl
  let h16 := pos h (eq907 r) rfl
  let h17 := pos h (eq908 r) rfl
  let h18 := pos h (eq909 r) rfl
  let h19 := pos h (eq269 r) rfl
  let h20 := pos h (eq271 r) rfl
  let h21 := pos h (eq272 r) rfl
  let h22 := pos h (eq273 r) rfl
  let h23 := pos h (eq274 r) rfl
  let h24 := pos h (eq553 r) rfl
  let h25 := pos h (eq554 r) rfl
  let h26 := pos h (eq555 r) rfl
  let h27 := pos h (eq556 r) rfl
  let h28 := pos h (eq557 r) rfl
  let h29 := pos h (eq558 r) rfl
  let h30 := pos h (eq916 r) rfl
  let h31 := pos h (eq917 r) rfl
  let h32 := pos h (eq918 r) rfl
  let h33 := pos h (eq919 r) rfl
  let h34 := pos h (eq920 r) rfl
  let h35 := pos h (eq286 r) rfl
  let h36 := pos h (eq288 r) rfl
  let h37 := pos h (eq289 r) rfl
  let h38 := pos h (eq290 r) rfl
  let h39 := pos h (eq291 r) rfl
  let h40 := pos h (eq421 r) rfl
  let h41 := pos h (eq422 r) rfl
  let h42 := pos h (eq423 r) rfl
  let h43 := pos h (eq424 r) rfl
  let h44 := pos h (eq425 r) rfl
  let h45 := pos h (eq426 r) rfl
  let h46 := pos h (eq927 r) rfl
  let h47 := pos h (eq928 r) rfl
  let h48 := pos h (eq929 r) rfl
  let h49 := pos h (eq930 r) rfl
  let h50 := pos h (eq931 r) rfl
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  let h55 := pos h (eq465 r) rfl
  let h56 := pos h (eq466 r) rfl
  let h57 := pos h (eq467 r) rfl
  let h58 := pos h (eq468 r) rfl
  let h59 := pos h (eq597 r) rfl
  let h60 := pos h (eq598 r) rfl
  let h61 := pos h (eq599 r) rfl
  let h62 := pos h (eq600 r) rfl
  fourTest r.q 1 2 3 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_6_up r 2 h9 h10 h11 h12 h13)
    (cut1_6_z_up r 6 3 h14 h15 h16 h17 h18)
    (cut2_1_z_6p r 1 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_6_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_6p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut3_6_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut6_1_z_up r 3 6 h51 h52 h53 h54)
    (cut6_2_z_up r 3 1 h55 h56 h57 h58)
    (cut6_3_z_up r 3 2 h59 h60 h61 h62)

theorem seed14273 (r : Model) : Yes (asgn r) (seeds 14273) :=
  moveClause r 14273 (sparseMask 0x410218021a021e02200222023a023c02400242024402aa02ac02ae03260328032c032e03300348034a034c034e0350035203b803ba03bc04340436043a043c043e04500452045404560458045a04c004c204c407d607d807da07dc07de07ea07ec07ee07f007f207fe080008020804080609e30a6d0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq539 r) rfl
  let h10 := pos h (eq540 r) rfl
  let h11 := pos h (eq542 r) rfl
  let h12 := pos h (eq543 r) rfl
  let h13 := pos h (eq544 r) rfl
  let h14 := pos h (eq1004 r) rfl
  let h15 := pos h (eq1005 r) rfl
  let h16 := pos h (eq1006 r) rfl
  let h17 := pos h (eq1007 r) rfl
  let h18 := pos h (eq1008 r) rfl
  let h19 := pos h (eq269 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq272 r) rfl
  let h22 := pos h (eq273 r) rfl
  let h23 := pos h (eq274 r) rfl
  let h24 := pos h (eq553 r) rfl
  let h25 := pos h (eq554 r) rfl
  let h26 := pos h (eq555 r) rfl
  let h27 := pos h (eq556 r) rfl
  let h28 := pos h (eq557 r) rfl
  let h29 := pos h (eq558 r) rfl
  let h30 := pos h (eq1014 r) rfl
  let h31 := pos h (eq1015 r) rfl
  let h32 := pos h (eq1016 r) rfl
  let h33 := pos h (eq1017 r) rfl
  let h34 := pos h (eq1018 r) rfl
  let h35 := pos h (eq286 r) rfl
  let h36 := pos h (eq287 r) rfl
  let h37 := pos h (eq289 r) rfl
  let h38 := pos h (eq290 r) rfl
  let h39 := pos h (eq291 r) rfl
  let h40 := pos h (eq421 r) rfl
  let h41 := pos h (eq422 r) rfl
  let h42 := pos h (eq423 r) rfl
  let h43 := pos h (eq424 r) rfl
  let h44 := pos h (eq425 r) rfl
  let h45 := pos h (eq426 r) rfl
  let h46 := pos h (eq1024 r) rfl
  let h47 := pos h (eq1025 r) rfl
  let h48 := pos h (eq1026 r) rfl
  let h49 := pos h (eq1027 r) rfl
  let h50 := pos h (eq1028 r) rfl
  let h51 := pos h (eq342 r) rfl
  let h52 := pos h (eq343 r) rfl
  let h53 := pos h (eq344 r) rfl
  let h54 := pos h (eq477 r) rfl
  let h55 := pos h (eq478 r) rfl
  let h56 := pos h (eq479 r) rfl
  let h57 := pos h (eq609 r) rfl
  let h58 := pos h (eq610 r) rfl
  let h59 := pos h (eq611 r) rfl
  fourTest r.q 1 2 3 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_7_up r 2 h9 h10 h11 h12 h13)
    (cut1_7_z_up r 7 3 h14 h15 h16 h17 h18)
    (cut2_1_z_7p r 1 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_7_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_7p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut3_7_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut7_1_z_up r 3 7 h51 h52 h53)
    (cut7_2_z_up r 3 1 h54 h55 h56)
    (cut7_3_z_up r 3 2 h57 h58 h59)

theorem seed14274 (r : Model) : Yes (asgn r) (seeds 14274) :=
  moveClause r 14274 (sparseMask 0x4b0218021a021c02200222023a023c023e0242024402c002c203260328032a032e03300348034a034c034e0350035203ce03d0043404360438043c043e04500452045404560458045a04d604d808860888088a088c088e0898089a089c089e08a008aa08ac08ae08b008b209e30a6d0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq539 r) rfl
  let h10 := pos h (eq540 r) rfl
  let h11 := pos h (eq541 r) rfl
  let h12 := pos h (eq543 r) rfl
  let h13 := pos h (eq544 r) rfl
  let h14 := pos h (eq1092 r) rfl
  let h15 := pos h (eq1093 r) rfl
  let h16 := pos h (eq1094 r) rfl
  let h17 := pos h (eq1095 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq269 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq271 r) rfl
  let h22 := pos h (eq273 r) rfl
  let h23 := pos h (eq274 r) rfl
  let h24 := pos h (eq553 r) rfl
  let h25 := pos h (eq554 r) rfl
  let h26 := pos h (eq555 r) rfl
  let h27 := pos h (eq556 r) rfl
  let h28 := pos h (eq557 r) rfl
  let h29 := pos h (eq558 r) rfl
  let h30 := pos h (eq1101 r) rfl
  let h31 := pos h (eq1102 r) rfl
  let h32 := pos h (eq1103 r) rfl
  let h33 := pos h (eq1104 r) rfl
  let h34 := pos h (eq1105 r) rfl
  let h35 := pos h (eq286 r) rfl
  let h36 := pos h (eq287 r) rfl
  let h37 := pos h (eq288 r) rfl
  let h38 := pos h (eq290 r) rfl
  let h39 := pos h (eq291 r) rfl
  let h40 := pos h (eq421 r) rfl
  let h41 := pos h (eq422 r) rfl
  let h42 := pos h (eq423 r) rfl
  let h43 := pos h (eq424 r) rfl
  let h44 := pos h (eq425 r) rfl
  let h45 := pos h (eq426 r) rfl
  let h46 := pos h (eq1110 r) rfl
  let h47 := pos h (eq1111 r) rfl
  let h48 := pos h (eq1112 r) rfl
  let h49 := pos h (eq1113 r) rfl
  let h50 := pos h (eq1114 r) rfl
  let h51 := pos h (eq353 r) rfl
  let h52 := pos h (eq354 r) rfl
  let h53 := pos h (eq488 r) rfl
  let h54 := pos h (eq489 r) rfl
  let h55 := pos h (eq620 r) rfl
  let h56 := pos h (eq621 r) rfl
  fourTest r.q 1 2 3 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_8_up r 2 h9 h10 h11 h12 h13)
    (cut1_8_z_up r 8 3 h14 h15 h16 h17 h18)
    (cut2_1_z_8p r 1 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_8_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_8p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut3_8_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut8_1_z_up r 3 8 h51 h52)
    (cut8_2_z_up r 3 1 h53 h54)
    (cut8_3_z_up r 3 2 h55 h56)

theorem seed14275 (r : Model) : Yes (asgn r) (seeds 14275) :=
  moveClause r 14275 (sparseMask 0x550218021a021c021e0222023a023c023e0240024402d403260328032a032c03300348034a034c034e0350035203e2043404360438043a043e04500452045404560458045a04ea0918091a091c091e092009260928092a092c092e093409360938093a093c09e30a6d0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq539 r) rfl
  let h10 := pos h (eq540 r) rfl
  let h11 := pos h (eq541 r) rfl
  let h12 := pos h (eq542 r) rfl
  let h13 := pos h (eq544 r) rfl
  let h14 := pos h (eq1165 r) rfl
  let h15 := pos h (eq1166 r) rfl
  let h16 := pos h (eq1167 r) rfl
  let h17 := pos h (eq1168 r) rfl
  let h18 := pos h (eq1169 r) rfl
  let h19 := pos h (eq269 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq271 r) rfl
  let h22 := pos h (eq272 r) rfl
  let h23 := pos h (eq274 r) rfl
  let h24 := pos h (eq553 r) rfl
  let h25 := pos h (eq554 r) rfl
  let h26 := pos h (eq555 r) rfl
  let h27 := pos h (eq556 r) rfl
  let h28 := pos h (eq557 r) rfl
  let h29 := pos h (eq558 r) rfl
  let h30 := pos h (eq1172 r) rfl
  let h31 := pos h (eq1173 r) rfl
  let h32 := pos h (eq1174 r) rfl
  let h33 := pos h (eq1175 r) rfl
  let h34 := pos h (eq1176 r) rfl
  let h35 := pos h (eq286 r) rfl
  let h36 := pos h (eq287 r) rfl
  let h37 := pos h (eq288 r) rfl
  let h38 := pos h (eq289 r) rfl
  let h39 := pos h (eq291 r) rfl
  let h40 := pos h (eq421 r) rfl
  let h41 := pos h (eq422 r) rfl
  let h42 := pos h (eq423 r) rfl
  let h43 := pos h (eq424 r) rfl
  let h44 := pos h (eq425 r) rfl
  let h45 := pos h (eq426 r) rfl
  let h46 := pos h (eq1179 r) rfl
  let h47 := pos h (eq1180 r) rfl
  let h48 := pos h (eq1181 r) rfl
  let h49 := pos h (eq1182 r) rfl
  let h50 := pos h (eq1183 r) rfl
  let h51 := pos h (eq363 r) rfl
  let h52 := pos h (eq498 r) rfl
  let h53 := pos h (eq630 r) rfl
  fourTest r.q 1 2 3 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_9_up r 2 h9 h10 h11 h12 h13)
    (cut1_9_z_up r 9 3 h14 h15 h16 h17 h18)
    (cut2_1_z_9p r 1 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_9_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_9p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut3_9_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut9_1_z_up r 3 9 h51)
    (cut9_2_z_up r 3 1 h52)
    (cut9_3_z_up r 3 2 h53)

theorem seed14276 (r : Model) : Yes (asgn r) (seeds 14276) :=
  moveClause r 14276 (sparseMask 0x5f0218021a021c021e0220023a023c023e0240024203260328032a032c032e0348034a034c034e03500352043404360438043a043c04500452045404560458045a0988098a098c098e0990099409960998099a099c09a009a209a409a609a809e30a6d0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq408 r) rfl
  let h9 := pos h (eq539 r) rfl
  let h10 := pos h (eq540 r) rfl
  let h11 := pos h (eq541 r) rfl
  let h12 := pos h (eq542 r) rfl
  let h13 := pos h (eq543 r) rfl
  let h14 := pos h (eq1221 r) rfl
  let h15 := pos h (eq1222 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq269 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq271 r) rfl
  let h22 := pos h (eq272 r) rfl
  let h23 := pos h (eq273 r) rfl
  let h24 := pos h (eq553 r) rfl
  let h25 := pos h (eq554 r) rfl
  let h26 := pos h (eq555 r) rfl
  let h27 := pos h (eq556 r) rfl
  let h28 := pos h (eq557 r) rfl
  let h29 := pos h (eq558 r) rfl
  let h30 := pos h (eq1227 r) rfl
  let h31 := pos h (eq1228 r) rfl
  let h32 := pos h (eq1229 r) rfl
  let h33 := pos h (eq1230 r) rfl
  let h34 := pos h (eq1231 r) rfl
  let h35 := pos h (eq286 r) rfl
  let h36 := pos h (eq287 r) rfl
  let h37 := pos h (eq288 r) rfl
  let h38 := pos h (eq289 r) rfl
  let h39 := pos h (eq290 r) rfl
  let h40 := pos h (eq421 r) rfl
  let h41 := pos h (eq422 r) rfl
  let h42 := pos h (eq423 r) rfl
  let h43 := pos h (eq424 r) rfl
  let h44 := pos h (eq425 r) rfl
  let h45 := pos h (eq426 r) rfl
  let h46 := pos h (eq1233 r) rfl
  let h47 := pos h (eq1234 r) rfl
  let h48 := pos h (eq1235 r) rfl
  let h49 := pos h (eq1236 r) rfl
  let h50 := pos h (eq1237 r) rfl
  fourTest r.q 1 2 3 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_10_up r 2 h9 h10 h11 h12 h13)
    (cut1_10_z_up r 10 3 h14 h15 h16 h17 h18)
    (cut2_1_z_10p r 1 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_10_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_10p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut3_10_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut10_1_z_up r 3 10)
    (cut10_2_z_up r 3 1)
    (cut10_3_z_up r 3 2)

theorem seed14277 (r : Model) : Yes (asgn r) (seeds 14277) :=
  moveClause r 14277 (sparseMask 0x410218021a021e02200222025c025e02620264026602aa02ac02ae03260328032c032e0330036a036c036e03700372037403b803ba03bc053c053e0542054405460558055a055c055e0560056205c205c405c607d607d807da07dc07de07ea07ec07ee07f007f20812081408160818081a09e30a7d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq671 r) rfl
  let h10 := pos h (eq672 r) rfl
  let h11 := pos h (eq674 r) rfl
  let h12 := pos h (eq675 r) rfl
  let h13 := pos h (eq676 r) rfl
  let h14 := pos h (eq1004 r) rfl
  let h15 := pos h (eq1005 r) rfl
  let h16 := pos h (eq1006 r) rfl
  let h17 := pos h (eq1007 r) rfl
  let h18 := pos h (eq1008 r) rfl
  let h19 := pos h (eq269 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq272 r) rfl
  let h22 := pos h (eq273 r) rfl
  let h23 := pos h (eq274 r) rfl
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
  let h35 := pos h (eq303 r) rfl
  let h36 := pos h (eq304 r) rfl
  let h37 := pos h (eq306 r) rfl
  let h38 := pos h (eq307 r) rfl
  let h39 := pos h (eq308 r) rfl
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
  let h51 := pos h (eq342 r) rfl
  let h52 := pos h (eq343 r) rfl
  let h53 := pos h (eq344 r) rfl
  let h54 := pos h (eq477 r) rfl
  let h55 := pos h (eq478 r) rfl
  let h56 := pos h (eq479 r) rfl
  let h57 := pos h (eq738 r) rfl
  let h58 := pos h (eq739 r) rfl
  let h59 := pos h (eq740 r) rfl
  fourTest r.q 1 2 4 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_7_up r 2 h9 h10 h11 h12 h13)
    (cut1_7_z_up r 7 4 h14 h15 h16 h17 h18)
    (cut2_1_z_7p r 1 h19 h20 h21 h22 h23)
    (cut2_4_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_7_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_7p r 2 h35 h36 h37 h38 h39)
    (cut4_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut4_7_z_up r 2 4 h46 h47 h48 h49 h50)
    (cut7_1_z_up r 4 7 h51 h52 h53)
    (cut7_2_z_up r 4 1 h54 h55 h56)
    (cut7_4_z_up r 4 2 h57 h58 h59)

theorem seed14278 (r : Model) : Yes (asgn r) (seeds 14278) :=
  moveClause r 14278 (sparseMask 0x4b0218021a021c02200222025c025e02600264026602c002c203260328032a032e0330036a036c036e03700372037403ce03d0053c053e0540054405460558055a055c055e0560056205d805da08860888088a088c088e0898089a089c089e08a008bc08be08c008c208c409e30a7d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq671 r) rfl
  let h10 := pos h (eq672 r) rfl
  let h11 := pos h (eq673 r) rfl
  let h12 := pos h (eq675 r) rfl
  let h13 := pos h (eq676 r) rfl
  let h14 := pos h (eq1092 r) rfl
  let h15 := pos h (eq1093 r) rfl
  let h16 := pos h (eq1094 r) rfl
  let h17 := pos h (eq1095 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq269 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq271 r) rfl
  let h22 := pos h (eq273 r) rfl
  let h23 := pos h (eq274 r) rfl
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
  let h35 := pos h (eq303 r) rfl
  let h36 := pos h (eq304 r) rfl
  let h37 := pos h (eq305 r) rfl
  let h38 := pos h (eq307 r) rfl
  let h39 := pos h (eq308 r) rfl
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
  let h51 := pos h (eq353 r) rfl
  let h52 := pos h (eq354 r) rfl
  let h53 := pos h (eq488 r) rfl
  let h54 := pos h (eq489 r) rfl
  let h55 := pos h (eq749 r) rfl
  let h56 := pos h (eq750 r) rfl
  fourTest r.q 1 2 4 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_8_up r 2 h9 h10 h11 h12 h13)
    (cut1_8_z_up r 8 4 h14 h15 h16 h17 h18)
    (cut2_1_z_8p r 1 h19 h20 h21 h22 h23)
    (cut2_4_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_8_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_8p r 2 h35 h36 h37 h38 h39)
    (cut4_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut4_8_z_up r 2 4 h46 h47 h48 h49 h50)
    (cut8_1_z_up r 4 8 h51 h52)
    (cut8_2_z_up r 4 1 h53 h54)
    (cut8_4_z_up r 4 2 h55 h56)

theorem seed14279 (r : Model) : Yes (asgn r) (seeds 14279) :=
  moveClause r 14279 (sparseMask 0x550218021a021c021e0222025c025e02600262026602d403260328032a032c0330036a036c036e03700372037403e2053c053e0540054205460558055a055c055e0560056205ec0918091a091c091e092009260928092a092c092e0942094409460948094a09e30a7d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq671 r) rfl
  let h10 := pos h (eq672 r) rfl
  let h11 := pos h (eq673 r) rfl
  let h12 := pos h (eq674 r) rfl
  let h13 := pos h (eq676 r) rfl
  let h14 := pos h (eq1165 r) rfl
  let h15 := pos h (eq1166 r) rfl
  let h16 := pos h (eq1167 r) rfl
  let h17 := pos h (eq1168 r) rfl
  let h18 := pos h (eq1169 r) rfl
  let h19 := pos h (eq269 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq271 r) rfl
  let h22 := pos h (eq272 r) rfl
  let h23 := pos h (eq274 r) rfl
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
  let h35 := pos h (eq303 r) rfl
  let h36 := pos h (eq304 r) rfl
  let h37 := pos h (eq305 r) rfl
  let h38 := pos h (eq306 r) rfl
  let h39 := pos h (eq308 r) rfl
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
  let h51 := pos h (eq363 r) rfl
  let h52 := pos h (eq498 r) rfl
  let h53 := pos h (eq759 r) rfl
  fourTest r.q 1 2 4 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_9_up r 2 h9 h10 h11 h12 h13)
    (cut1_9_z_up r 9 4 h14 h15 h16 h17 h18)
    (cut2_1_z_9p r 1 h19 h20 h21 h22 h23)
    (cut2_4_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_9_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_9p r 2 h35 h36 h37 h38 h39)
    (cut4_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut4_9_z_up r 2 4 h46 h47 h48 h49 h50)
    (cut9_1_z_up r 4 9 h51)
    (cut9_2_z_up r 4 1 h52)
    (cut9_4_z_up r 4 2 h53)

theorem seed14280 (r : Model) : Yes (asgn r) (seeds 14280) :=
  moveClause r 14280 (sparseMask 0x5f0218021a021c021e0220025c025e02600262026403260328032a032c032e036a036c036e037003720374053c053e0540054205440558055a055c055e056005620988098a098c098e0990099409960998099a099c09ac09ae09b009b209b409e30a7d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq408 r) rfl
  let h9 := pos h (eq671 r) rfl
  let h10 := pos h (eq672 r) rfl
  let h11 := pos h (eq673 r) rfl
  let h12 := pos h (eq674 r) rfl
  let h13 := pos h (eq675 r) rfl
  let h14 := pos h (eq1221 r) rfl
  let h15 := pos h (eq1222 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq269 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq271 r) rfl
  let h22 := pos h (eq272 r) rfl
  let h23 := pos h (eq273 r) rfl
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
  let h35 := pos h (eq303 r) rfl
  let h36 := pos h (eq304 r) rfl
  let h37 := pos h (eq305 r) rfl
  let h38 := pos h (eq306 r) rfl
  let h39 := pos h (eq307 r) rfl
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
  fourTest r.q 1 2 4 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_10_up r 2 h9 h10 h11 h12 h13)
    (cut1_10_z_up r 10 4 h14 h15 h16 h17 h18)
    (cut2_1_z_10p r 1 h19 h20 h21 h22 h23)
    (cut2_4_z_up r 1 2 h24 h25 h26 h27 h28 h29)
    (cut2_10_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_10p r 2 h35 h36 h37 h38 h39)
    (cut4_2_z_up r 2 1 h40 h41 h42 h43 h44 h45)
    (cut4_10_z_up r 2 4 h46 h47 h48 h49 h50)
    (cut10_1_z_up r 4 10)
    (cut10_2_z_up r 4 1)
    (cut10_4_z_up r 4 2)

theorem seed14281 (r : Model) : Yes (asgn r) (seeds 14281) :=
  moveClause r 14281 (sparseMask 0x370218021c021e02200222027a027c027e028002920294029602980326032a032c032e033003860388038a038c038e03a003a203a403a606360638063a063c064c064e065006520654069406960698069a06e707120714071607180728072a072c072e0768076a076c076e09e30a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq406 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq796 r) rfl
  let h10 := pos h (eq797 r) rfl
  let h11 := pos h (eq798 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq271 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq807 r) rfl
  let h23 := pos h (eq808 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq918 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq920 r) rfl
  let h31 := pos h (eq318 r) rfl
  let h32 := pos h (eq319 r) rfl
  let h33 := pos h (eq320 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq456 r) rfl
  let h40 := pos h (eq949 r) rfl
  let h41 := pos h (eq950 r) rfl
  let h42 := pos h (eq951 r) rfl
  let h43 := pos h (eq952 r) rfl
  let h44 := pos h (eq330 r) rfl
  let h45 := pos h (eq331 r) rfl
  let h46 := pos h (eq332 r) rfl
  let h47 := pos h (eq333 r) rfl
  let h48 := pos h (eq465 r) rfl
  let h49 := pos h (eq466 r) rfl
  let h50 := pos h (eq467 r) rfl
  let h51 := pos h (eq468 r) rfl
  let h52 := pos h (eq843 r) rfl
  let h53 := pos h (eq844 r) rfl
  let h54 := pos h (eq845 r) rfl
  let h55 := pos h (eq846 r) rfl
  fourTest r.q 1 2 5 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_6_up r 2 h9 h10 h11 h12)
    (cut1_6_z_5p r 6 h13 h14 h15 h16)
    (cut2_1_z_6p r 1 h17 h18 h19 h20 h21)
    (cut2_5_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_6_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_6p r 2 h31 h32 h33 h34)
    (cut5_2_z_up r 2 1 h35 h36 h37 h38 h39)
    (cut5_6_z_up r 2 5 h40 h41 h42 h43)
    (cut6_1_z_up r 5 6 h44 h45 h46 h47)
    (cut6_2_z_up r 5 1 h48 h49 h50 h51)
    (cut6_5_z_up r 5 2 h52 h53 h54 h55)

theorem seed14282 (r : Model) : Yes (asgn r) (seeds 14282) :=
  moveClause r 14282 (sparseMask 0x410218021a021e022002220278027c027e028002aa02ac02ae03260328032c032e033003860388038a038c038e03b803ba03bc06340638063a063c064c064e06500652065406aa06ac06ae07b107d807da07dc07de07ec07ee07f007f208260828082a082c09e30a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq797 r) rfl
  let h11 := pos h (eq798 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq807 r) rfl
  let h23 := pos h (eq808 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq1015 r) rfl
  let h28 := pos h (eq1016 r) rfl
  let h29 := pos h (eq1017 r) rfl
  let h30 := pos h (eq1018 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq319 r) rfl
  let h33 := pos h (eq320 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq456 r) rfl
  let h40 := pos h (eq1044 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  let h44 := pos h (eq342 r) rfl
  let h45 := pos h (eq343 r) rfl
  let h46 := pos h (eq344 r) rfl
  let h47 := pos h (eq477 r) rfl
  let h48 := pos h (eq478 r) rfl
  let h49 := pos h (eq479 r) rfl
  let h50 := pos h (eq854 r) rfl
  let h51 := pos h (eq855 r) rfl
  let h52 := pos h (eq856 r) rfl
  fourTest r.q 1 2 5 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_7_up r 2 h9 h10 h11 h12)
    (cut1_7_z_5p r 7 h13 h14 h15 h16)
    (cut2_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut2_5_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_7_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_7p r 2 h31 h32 h33 h34)
    (cut5_2_z_up r 2 1 h35 h36 h37 h38 h39)
    (cut5_7_z_up r 2 5 h40 h41 h42 h43)
    (cut7_1_z_up r 5 7 h44 h45 h46)
    (cut7_2_z_up r 5 1 h47 h48 h49)
    (cut7_5_z_up r 5 2 h50 h51 h52)

theorem seed14283 (r : Model) : Yes (asgn r) (seeds 14283) :=
  moveClause r 14283 (sparseMask 0x4b0218021a021c022002220278027a027e028002c002c203260328032a032e033003860388038a038c038e03ce03d006340636063a063c064c064e06500652065406be06c008650888088a088c088e089a089c089e08a008ce08d008d208d409e30a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq796 r) rfl
  let h11 := pos h (eq798 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq807 r) rfl
  let h23 := pos h (eq808 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq1102 r) rfl
  let h28 := pos h (eq1103 r) rfl
  let h29 := pos h (eq1104 r) rfl
  let h30 := pos h (eq1105 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq318 r) rfl
  let h33 := pos h (eq320 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq456 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq353 r) rfl
  let h45 := pos h (eq354 r) rfl
  let h46 := pos h (eq488 r) rfl
  let h47 := pos h (eq489 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 1 2 5 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_8_up r 2 h9 h10 h11 h12)
    (cut1_8_z_5p r 8 h13 h14 h15 h16)
    (cut2_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut2_5_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_8_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_8p r 2 h31 h32 h33 h34)
    (cut5_2_z_up r 2 1 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 2 5 h40 h41 h42 h43)
    (cut8_1_z_up r 5 8 h44 h45)
    (cut8_2_z_up r 5 1 h46 h47)
    (cut8_5_z_up r 5 2 h48 h49)

theorem seed14284 (r : Model) : Yes (asgn r) (seeds 14284) :=
  moveClause r 14284 (sparseMask 0x550218021a021c021e02220278027a027c028002d403260328032a032c033003860388038a038c038e03e2063406360638063c064c064e06500652065406d008fd091a091c091e09200928092a092c092e095009520954095609e30a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq796 r) rfl
  let h11 := pos h (eq797 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq272 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq807 r) rfl
  let h23 := pos h (eq808 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq1173 r) rfl
  let h28 := pos h (eq1174 r) rfl
  let h29 := pos h (eq1175 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq318 r) rfl
  let h33 := pos h (eq319 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq456 r) rfl
  let h40 := pos h (eq1193 r) rfl
  let h41 := pos h (eq1194 r) rfl
  let h42 := pos h (eq1195 r) rfl
  let h43 := pos h (eq1196 r) rfl
  let h44 := pos h (eq363 r) rfl
  let h45 := pos h (eq498 r) rfl
  let h46 := pos h (eq873 r) rfl
  fourTest r.q 1 2 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_9_up r 2 h9 h10 h11 h12)
    (cut1_9_z_5p r 9 h13 h14 h15 h16)
    (cut2_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut2_5_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_9_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_9p r 2 h31 h32 h33 h34)
    (cut5_2_z_up r 2 1 h35 h36 h37 h38 h39)
    (cut5_9_z_up r 2 5 h40 h41 h42 h43)
    (cut9_1_z_up r 5 9 h44)
    (cut9_2_z_up r 5 1 h45)
    (cut9_5_z_up r 5 2 h46)

theorem seed14285 (r : Model) : Yes (asgn r) (seeds 14285) :=
  moveClause r 14285 (sparseMask 0x5f0218021a021c021e02200278027a027c027e03260328032a032c032e03860388038a038c038e063406360638063a064c064e0650065206540971098a098c098e099009960998099a099c09b809ba09bc09be09e30a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq408 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq796 r) rfl
  let h11 := pos h (eq797 r) rfl
  let h12 := pos h (eq798 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq272 r) rfl
  let h21 := pos h (eq273 r) rfl
  let h22 := pos h (eq807 r) rfl
  let h23 := pos h (eq808 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq1228 r) rfl
  let h28 := pos h (eq1229 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq318 r) rfl
  let h33 := pos h (eq319 r) rfl
  let h34 := pos h (eq320 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq456 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 1 2 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_10_up r 2 h9 h10 h11 h12)
    (cut1_10_z_5p r 10 h13 h14 h15 h16)
    (cut2_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut2_5_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_10_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_10p r 2 h31 h32 h33 h34)
    (cut5_2_z_up r 2 1 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 2 5 h40 h41 h42 h43)
    (cut10_1_z_up r 5 10)
    (cut10_2_z_up r 5 1)
    (cut10_5_z_up r 5 2)

theorem seed14286 (r : Model) : Yes (asgn r) (seeds 14286) :=
  moveClause r 14286 (sparseMask 0x410218021a021e0220022202940296029802aa02ac02ae03260328032c032e033003a003a203a403a603b803ba03bc071007140716071807260728072a072c072e077c077e078007b507d607da07dc07de07ea07ee07f007f20838083a083c09e30a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq907 r) rfl
  let h11 := pos h (eq908 r) rfl
  let h12 := pos h (eq909 r) rfl
  let h13 := pos h (eq1004 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq1014 r) rfl
  let h28 := pos h (eq1016 r) rfl
  let h29 := pos h (eq1017 r) rfl
  let h30 := pos h (eq1018 r) rfl
  let h31 := pos h (eq331 r) rfl
  let h32 := pos h (eq332 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq342 r) rfl
  let h42 := pos h (eq343 r) rfl
  let h43 := pos h (eq344 r) rfl
  let h44 := pos h (eq477 r) rfl
  let h45 := pos h (eq478 r) rfl
  let h46 := pos h (eq479 r) rfl
  let h47 := pos h (eq959 r) rfl
  let h48 := pos h (eq960 r) rfl
  let h49 := pos h (eq961 r) rfl
  fourTest r.q 1 2 6 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_7_up r 2 h9 h10 h11 h12)
    (cut1_7_z_6p r 7 h13 h14 h15 h16)
    (cut2_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_7_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_7p r 2 h31 h32 h33)
    (cut6_2_z_up r 2 1 h34 h35 h36 h37)
    (cut6_7_z_up r 2 6 h38 h39 h40)
    (cut7_1_z_up r 6 7 h41 h42 h43)
    (cut7_2_z_up r 6 1 h44 h45 h46)
    (cut7_6_z_up r 6 2 h47 h48 h49)

theorem seed14287 (r : Model) : Yes (asgn r) (seeds 14287) :=
  moveClause r 14287 (sparseMask 0x4b0218021a021c0220022202920296029802c002c203260328032a032e033003a003a203a403a603ce03d0071007120716071807260728072a072c072e078e079008690886088a088c088e0898089c089e08a008de08e008e209e30a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq906 r) rfl
  let h11 := pos h (eq908 r) rfl
  let h12 := pos h (eq909 r) rfl
  let h13 := pos h (eq1092 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1103 r) rfl
  let h29 := pos h (eq1104 r) rfl
  let h30 := pos h (eq1105 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq332 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq353 r) rfl
  let h42 := pos h (eq354 r) rfl
  let h43 := pos h (eq488 r) rfl
  let h44 := pos h (eq489 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 1 2 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_8_up r 2 h9 h10 h11 h12)
    (cut1_8_z_6p r 8 h13 h14 h15 h16)
    (cut2_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_8_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_8p r 2 h31 h32 h33)
    (cut6_2_z_up r 2 1 h34 h35 h36 h37)
    (cut6_8_z_up r 2 6 h38 h39 h40)
    (cut8_1_z_up r 6 8 h41 h42)
    (cut8_2_z_up r 6 1 h43 h44)
    (cut8_6_z_up r 6 2 h45 h46)

theorem seed14288 (r : Model) : Yes (asgn r) (seeds 14288) :=
  moveClause r 14288 (sparseMask 0x550218021a021c021e022202920294029802d403260328032a032c033003a003a203a403a603e2071007120714071807260728072a072c072e079e09010918091c091e09200926092a092c092e095c095e096009e30a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq906 r) rfl
  let h11 := pos h (eq907 r) rfl
  let h12 := pos h (eq909 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq272 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq1172 r) rfl
  let h28 := pos h (eq1174 r) rfl
  let h29 := pos h (eq1175 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq331 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq363 r) rfl
  let h42 := pos h (eq498 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 1 2 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_9_up r 2 h9 h10 h11 h12)
    (cut1_9_z_6p r 9 h13 h14 h15 h16)
    (cut2_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_9_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_9p r 2 h31 h32 h33)
    (cut6_2_z_up r 2 1 h34 h35 h36 h37)
    (cut6_9_z_up r 2 6 h38 h39 h40)
    (cut9_1_z_up r 6 9 h41)
    (cut9_2_z_up r 6 1 h42)
    (cut9_6_z_up r 6 2 h43)

theorem seed14289 (r : Model) : Yes (asgn r) (seeds 14289) :=
  moveClause r 14289 (sparseMask 0x5f0218021a021c021e022002920294029603260328032a032c032e03a003a203a403a6071007120714071607260728072a072c072e09750988098c098e099009940998099a099c09c209c409c609e30a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq408 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq906 r) rfl
  let h11 := pos h (eq907 r) rfl
  let h12 := pos h (eq908 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq272 r) rfl
  let h21 := pos h (eq273 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1229 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq331 r) rfl
  let h33 := pos h (eq332 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 1 2 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_10_up r 2 h9 h10 h11 h12)
    (cut1_10_z_6p r 10 h13 h14 h15 h16)
    (cut2_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_10_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_10p r 2 h31 h32 h33)
    (cut6_2_z_up r 2 1 h34 h35 h36 h37)
    (cut6_10_z_up r 2 6 h38 h39 h40)
    (cut10_1_z_up r 6 10)
    (cut10_2_z_up r 6 1)
    (cut10_6_z_up r 6 2)

theorem seed14290 (r : Model) : Yes (asgn r) (seeds 14290) :=
  moveClause r 14290 (sparseMask 0x4b0218021a021c0220022202ac02ae02c002c203260328032a032e033003b803ba03bc03ce03d007d607d807dc07de07ea07ec07ee07f007f20848084a086d08860888088c088e0898089a089e08a008ec08ee09e30aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq1004 r) rfl
  let h10 := pos h (eq1005 r) rfl
  let h11 := pos h (eq1007 r) rfl
  let h12 := pos h (eq1008 r) rfl
  let h13 := pos h (eq1092 r) rfl
  let h14 := pos h (eq1093 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1015 r) rfl
  let h24 := pos h (eq1016 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1104 r) rfl
  let h30 := pos h (eq1105 r) rfl
  let h31 := pos h (eq343 r) rfl
  let h32 := pos h (eq344 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq353 r) rfl
  let h39 := pos h (eq354 r) rfl
  let h40 := pos h (eq488 r) rfl
  let h41 := pos h (eq489 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 1 2 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_7_8_up r 2 h9 h10 h11 h12)
    (cut1_8_z_7p r 8 h13 h14 h15 h16)
    (cut2_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut2_7_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_8_z_7p r 1 h27 h28 h29 h30)
    (cut7_1_z_8p r 2 h31 h32)
    (cut7_2_z_up r 2 1 h33 h34 h35)
    (cut7_8_z_up r 2 7 h36 h37)
    (cut8_1_z_up r 7 8 h38 h39)
    (cut8_2_z_up r 7 1 h40 h41)
    (cut8_7_z_up r 7 2 h42 h43)

theorem seed14291 (r : Model) : Yes (asgn r) (seeds 14291) :=
  moveClause r 14291 (sparseMask 0x550218021a021c021e022202aa02ae02d403260328032a032c033003b803ba03bc03e207d607d807da07de07ea07ec07ee07f007f2085609050918091a091e092009260928092c092e0966096809e30aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq1004 r) rfl
  let h10 := pos h (eq1005 r) rfl
  let h11 := pos h (eq1006 r) rfl
  let h12 := pos h (eq1008 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1166 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq272 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1015 r) rfl
  let h24 := pos h (eq1016 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq1172 r) rfl
  let h28 := pos h (eq1173 r) rfl
  let h29 := pos h (eq1175 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq342 r) rfl
  let h32 := pos h (eq344 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq363 r) rfl
  let h39 := pos h (eq498 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 1 2 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_7_9_up r 2 h9 h10 h11 h12)
    (cut1_9_z_7p r 9 h13 h14 h15 h16)
    (cut2_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut2_7_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_9_z_7p r 1 h27 h28 h29 h30)
    (cut7_1_z_9p r 2 h31 h32)
    (cut7_2_z_up r 2 1 h33 h34 h35)
    (cut7_9_z_up r 2 7 h36 h37)
    (cut9_1_z_up r 7 9 h38)
    (cut9_2_z_up r 7 1 h39)
    (cut9_7_z_up r 7 2 h40)

theorem seed14292 (r : Model) : Yes (asgn r) (seeds 14292) :=
  moveClause r 14292 (sparseMask 0x5f0218021a021c021e022002aa02ac03260328032a032c032e03b803ba03bc07d607d807da07dc07ea07ec07ee07f007f209790988098a098e099009940996099a099c09ca09cc09e30aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq408 r) rfl
  let h9 := pos h (eq1004 r) rfl
  let h10 := pos h (eq1005 r) rfl
  let h11 := pos h (eq1006 r) rfl
  let h12 := pos h (eq1007 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq272 r) rfl
  let h21 := pos h (eq273 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1015 r) rfl
  let h24 := pos h (eq1016 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1228 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq342 r) rfl
  let h32 := pos h (eq343 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 1 2 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_7_10_up r 2 h9 h10 h11 h12)
    (cut1_10_z_7p r 10 h13 h14 h15 h16)
    (cut2_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut2_7_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_10_z_7p r 1 h27 h28 h29 h30)
    (cut7_1_z_10p r 2 h31 h32)
    (cut7_2_z_up r 2 1 h33 h34 h35)
    (cut7_10_z_up r 2 7 h36 h37)
    (cut10_1_z_up r 7 10)
    (cut10_2_z_up r 7 1)
    (cut10_7_z_up r 7 2)

theorem seed14293 (r : Model) : Yes (asgn r) (seeds 14293) :=
  moveClause r 14293 (sparseMask 0x370218021c021e0220022202920296029802c002c20326032a032c032e033003a003a403a603ce03d006f3071007120716071807260728072c072e078e07900886088a088c088e0898089a089c089e08a008de08e008e209e30aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq406 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq1092 r) rfl
  let h10 := pos h (eq1094 r) rfl
  let h11 := pos h (eq1095 r) rfl
  let h12 := pos h (eq1096 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq271 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq916 r) rfl
  let h28 := pos h (eq917 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq920 r) rfl
  let h31 := pos h (eq353 r) rfl
  let h32 := pos h (eq354 r) rfl
  let h33 := pos h (eq488 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq330 r) rfl
  let h38 := pos h (eq332 r) rfl
  let h39 := pos h (eq333 r) rfl
  let h40 := pos h (eq465 r) rfl
  let h41 := pos h (eq467 r) rfl
  let h42 := pos h (eq468 r) rfl
  let h43 := pos h (eq1136 r) rfl
  let h44 := pos h (eq1137 r) rfl
  let h45 := pos h (eq1138 r) rfl
  fourTest r.q 1 2 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_2_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_8_6_up r 2 h9 h10 h11 h12)
    (cut1_6_z_8p r 6 h13 h14 h15 h16)
    (cut2_1_z_6p r 1 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_6_z_8p r 1 h27 h28 h29 h30)
    (cut8_1_z_up r 2 6 h31 h32)
    (cut8_2_z_up r 2 1 h33 h34)
    (cut8_6_z_up r 2 8 h35 h36)
    (cut6_1_8_up r 6 h37 h38 h39)
    (cut6_2_8_up r 1 h40 h41 h42)
    (cut6_8_z_up r 8 2 h43 h44 h45)

theorem seed14294 (r : Model) : Yes (asgn r) (seeds 14294) :=
  moveClause r 14294 (sparseMask 0x410218021a021e0220022202ac02ae02c002c203260328032c032e033003ba03bc03ce03d007bb07d607d807dc07de07ea07ec07f007f20848084a08860888088c088e0898089a089c089e08a008ec08ee09e30aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq1092 r) rfl
  let h10 := pos h (eq1093 r) rfl
  let h11 := pos h (eq1095 r) rfl
  let h12 := pos h (eq1096 r) rfl
  let h13 := pos h (eq1004 r) rfl
  let h14 := pos h (eq1005 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq1014 r) rfl
  let h28 := pos h (eq1015 r) rfl
  let h29 := pos h (eq1017 r) rfl
  let h30 := pos h (eq1018 r) rfl
  let h31 := pos h (eq353 r) rfl
  let h32 := pos h (eq354 r) rfl
  let h33 := pos h (eq488 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq343 r) rfl
  let h38 := pos h (eq344 r) rfl
  let h39 := pos h (eq478 r) rfl
  let h40 := pos h (eq479 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 1 2 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_2_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_8_7_up r 2 h9 h10 h11 h12)
    (cut1_7_z_8p r 7 h13 h14 h15 h16)
    (cut2_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_7_z_8p r 1 h27 h28 h29 h30)
    (cut8_1_z_up r 2 7 h31 h32)
    (cut8_2_z_up r 2 1 h33 h34)
    (cut8_7_z_up r 2 8 h35 h36)
    (cut7_1_8_up r 7 h37 h38)
    (cut7_2_8_up r 1 h39 h40)
    (cut7_8_z_up r 8 2 h41 h42)

theorem seed14295 (r : Model) : Yes (asgn r) (seeds 14295) :=
  moveClause r 14295 (sparseMask 0x550218021a021c021e022202c202d403260328032a032c033003ce03d003e208860888088a088e0898089a089c089e08a008f609090918091a091c092009260928092a092e096e09e30aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq1092 r) rfl
  let h10 := pos h (eq1093 r) rfl
  let h11 := pos h (eq1094 r) rfl
  let h12 := pos h (eq1096 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1166 r) rfl
  let h15 := pos h (eq1167 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq272 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq1172 r) rfl
  let h28 := pos h (eq1173 r) rfl
  let h29 := pos h (eq1174 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq354 r) rfl
  let h32 := pos h (eq488 r) rfl
  let h33 := pos h (eq489 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq363 r) rfl
  let h36 := pos h (eq498 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 1 2 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_8_9_up r 2 h9 h10 h11 h12)
    (cut1_9_z_8p r 9 h13 h14 h15 h16)
    (cut2_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_9_z_8p r 1 h27 h28 h29 h30)
    (cut8_1_z_9p r 2 h31)
    (cut8_2_z_up r 2 1 h32 h33)
    (cut8_9_z_up r 2 8 h34)
    (cut9_1_z_up r 8 9 h35)
    (cut9_2_z_up r 8 1 h36)
    (cut9_8_z_up r 8 2 h37)

theorem seed14296 (r : Model) : Yes (asgn r) (seeds 14296) :=
  moveClause r 14296 (sparseMask 0x5f0218021a021c021e022002c003260328032a032c032e03ce03d008860888088a088c0898089a089c089e08a0097d0988098a098c0990099409960998099c09d009e30aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq408 r) rfl
  let h9 := pos h (eq1092 r) rfl
  let h10 := pos h (eq1093 r) rfl
  let h11 := pos h (eq1094 r) rfl
  let h12 := pos h (eq1095 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1223 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq272 r) rfl
  let h21 := pos h (eq273 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1228 r) rfl
  let h29 := pos h (eq1229 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq353 r) rfl
  let h32 := pos h (eq488 r) rfl
  let h33 := pos h (eq489 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 1 2 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_2_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_8_10_up r 2 h9 h10 h11 h12)
    (cut1_10_z_8p r 10 h13 h14 h15 h16)
    (cut2_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_10_z_8p r 1 h27 h28 h29 h30)
    (cut8_1_z_10p r 2 h31)
    (cut8_2_z_up r 2 1 h32 h33)
    (cut8_10_z_up r 2 8 h34)
    (cut10_1_z_up r 8 10)
    (cut10_2_z_up r 8 1)
    (cut10_8_z_up r 8 2)

theorem seed14297 (r : Model) : Yes (asgn r) (seeds 14297) :=
  moveClause r 14297 (sparseMask 0x370218021c021e0220022202920294029802d40326032a032c032e033003a003a203a603e206f9071007120714071807260728072a072e079e0918091c091e092009260928092a092c092e095c095e096009e30aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq406 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq1165 r) rfl
  let h10 := pos h (eq1167 r) rfl
  let h11 := pos h (eq1168 r) rfl
  let h12 := pos h (eq1169 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq271 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq916 r) rfl
  let h28 := pos h (eq917 r) rfl
  let h29 := pos h (eq918 r) rfl
  let h30 := pos h (eq920 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq333 r) rfl
  let h37 := pos h (eq465 r) rfl
  let h38 := pos h (eq466 r) rfl
  let h39 := pos h (eq468 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 1 2 9 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_2_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_9_6_up r 2 h9 h10 h11 h12)
    (cut1_6_z_9p r 6 h13 h14 h15 h16)
    (cut2_1_z_6p r 1 h17 h18 h19 h20 h21)
    (cut2_9_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_6_z_9p r 1 h27 h28 h29 h30)
    (cut9_1_z_up r 2 6 h31)
    (cut9_2_z_up r 2 1 h32)
    (cut9_6_z_up r 2 9 h33)
    (cut6_1_9_up r 6 h34 h35 h36)
    (cut6_2_9_up r 1 h37 h38 h39)
    (cut6_9_z_up r 9 2 h40 h41 h42)

theorem seed14298 (r : Model) : Yes (asgn r) (seeds 14298) :=
  moveClause r 14298 (sparseMask 0x410218021a021e0220022202aa02ae02d403260328032c032e033003b803bc03e207c107d607d807da07de07ea07ec07ee07f208560918091a091e092009260928092a092c092e0966096809e30aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq1165 r) rfl
  let h10 := pos h (eq1166 r) rfl
  let h11 := pos h (eq1168 r) rfl
  let h12 := pos h (eq1169 r) rfl
  let h13 := pos h (eq1004 r) rfl
  let h14 := pos h (eq1005 r) rfl
  let h15 := pos h (eq1006 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq1014 r) rfl
  let h28 := pos h (eq1015 r) rfl
  let h29 := pos h (eq1016 r) rfl
  let h30 := pos h (eq1018 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq342 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq477 r) rfl
  let h37 := pos h (eq479 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 1 2 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_2_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_9_7_up r 2 h9 h10 h11 h12)
    (cut1_7_z_9p r 7 h13 h14 h15 h16)
    (cut2_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut2_9_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_7_z_9p r 1 h27 h28 h29 h30)
    (cut9_1_z_up r 2 7 h31)
    (cut9_2_z_up r 2 1 h32)
    (cut9_7_z_up r 2 9 h33)
    (cut7_1_9_up r 7 h34 h35)
    (cut7_2_9_up r 1 h36 h37)
    (cut7_9_z_up r 9 2 h38 h39)

theorem seed14299 (r : Model) : Yes (asgn r) (seeds 14299) :=
  moveClause r 14299 (sparseMask 0x4b0218021a021c0220022202c202d403260328032a032e033003d003e2087308860888088a088e0898089a089c08a008f60918091a091c092009260928092a092c092e096e09e30aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq1165 r) rfl
  let h10 := pos h (eq1166 r) rfl
  let h11 := pos h (eq1167 r) rfl
  let h12 := pos h (eq1169 r) rfl
  let h13 := pos h (eq1092 r) rfl
  let h14 := pos h (eq1093 r) rfl
  let h15 := pos h (eq1094 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1103 r) rfl
  let h30 := pos h (eq1105 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq489 r) rfl
  let h36 := pos h (eq1208 r) rfl
  fourTest r.q 1 2 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_2_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_9_8_up r 2 h9 h10 h11 h12)
    (cut1_8_z_9p r 8 h13 h14 h15 h16)
    (cut2_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut2_9_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_8_z_9p r 1 h27 h28 h29 h30)
    (cut9_1_z_up r 2 8 h31)
    (cut9_2_z_up r 2 1 h32)
    (cut9_8_z_up r 2 9 h33)
    (cut8_1_9_up r 8 h34)
    (cut8_2_9_up r 1 h35)
    (cut8_9_z_up r 9 2 h36)

theorem seed14300 (r : Model) : Yes (asgn r) (seeds 14300) :=
  moveClause r 14300 (sparseMask 0x370218021c021e022002220292029402960326032a032c032e033003a003a203a406ff071007120714071607260728072a072c0988098c098e0990099409960998099a099c09c209c409c609e30ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq406 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq1221 r) rfl
  let h10 := pos h (eq1223 r) rfl
  let h11 := pos h (eq1224 r) rfl
  let h12 := pos h (eq1225 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq908 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq271 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  let h26 := pos h (eq1231 r) rfl
  let h27 := pos h (eq916 r) rfl
  let h28 := pos h (eq917 r) rfl
  let h29 := pos h (eq918 r) rfl
  let h30 := pos h (eq919 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq331 r) rfl
  let h33 := pos h (eq332 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 1 2 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_2_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_10_6_up r 2 h9 h10 h11 h12)
    (cut1_6_z_10p r 6 h13 h14 h15 h16)
    (cut2_1_z_6p r 1 h17 h18 h19 h20 h21)
    (cut2_10_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_6_z_10p r 1 h27 h28 h29 h30)
    (cut10_1_z_up r 2 6)
    (cut10_2_z_up r 2 1)
    (cut10_6_z_up r 2 10)
    (cut6_1_10_up r 6 h31 h32 h33)
    (cut6_2_10_up r 1 h34 h35 h36)
    (cut6_10_z_up r 10 2 h37 h38 h39)

theorem seed14301 (r : Model) : Yes (asgn r) (seeds 14301) :=
  moveClause r 14301 (sparseMask 0x410218021a021e0220022202aa02ac03260328032c032e033003b803ba07c707d607d807da07dc07ea07ec07ee07f00988098a098e0990099409960998099a099c09ca09cc09e30ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq407 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq1221 r) rfl
  let h10 := pos h (eq1222 r) rfl
  let h11 := pos h (eq1224 r) rfl
  let h12 := pos h (eq1225 r) rfl
  let h13 := pos h (eq1004 r) rfl
  let h14 := pos h (eq1005 r) rfl
  let h15 := pos h (eq1006 r) rfl
  let h16 := pos h (eq1007 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq272 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  let h26 := pos h (eq1231 r) rfl
  let h27 := pos h (eq1014 r) rfl
  let h28 := pos h (eq1015 r) rfl
  let h29 := pos h (eq1016 r) rfl
  let h30 := pos h (eq1017 r) rfl
  let h31 := pos h (eq342 r) rfl
  let h32 := pos h (eq343 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 1 2 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_2_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_10_7_up r 2 h9 h10 h11 h12)
    (cut1_7_z_10p r 7 h13 h14 h15 h16)
    (cut2_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut2_10_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_7_z_10p r 1 h27 h28 h29 h30)
    (cut10_1_z_up r 2 7)
    (cut10_2_z_up r 2 1)
    (cut10_7_z_up r 2 10)
    (cut7_1_10_up r 7 h31 h32)
    (cut7_2_10_up r 1 h33 h34)
    (cut7_10_z_up r 10 2 h35 h36)

theorem seed14302 (r : Model) : Yes (asgn r) (seeds 14302) :=
  moveClause r 14302 (sparseMask 0x4b0218021a021c0220022202c003260328032a032e033003ce087908860888088a088c0898089a089c089e0988098a098c0990099409960998099a099c09d009e30ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq408 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq1221 r) rfl
  let h10 := pos h (eq1222 r) rfl
  let h11 := pos h (eq1223 r) rfl
  let h12 := pos h (eq1225 r) rfl
  let h13 := pos h (eq1092 r) rfl
  let h14 := pos h (eq1093 r) rfl
  let h15 := pos h (eq1094 r) rfl
  let h16 := pos h (eq1095 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq273 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  let h26 := pos h (eq1231 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1103 r) rfl
  let h30 := pos h (eq1104 r) rfl
  let h31 := pos h (eq353 r) rfl
  let h32 := pos h (eq488 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 1 2 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_2_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_10_8_up r 2 h9 h10 h11 h12)
    (cut1_8_z_10p r 8 h13 h14 h15 h16)
    (cut2_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut2_10_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_8_z_10p r 1 h27 h28 h29 h30)
    (cut10_1_z_up r 2 8)
    (cut10_2_z_up r 2 1)
    (cut10_8_z_up r 2 10)
    (cut8_1_10_up r 8 h31)
    (cut8_2_10_up r 1 h32)
    (cut8_10_z_up r 10 2 h33)

theorem seed14303 (r : Model) : Yes (asgn r) (seeds 14303) :=
  moveClause r 14303 (sparseMask 0x550218021a021c021e022203260328032a032c0330090f0918091a091c091e09260928092a092c0988098a098c098e099409960998099a099c09e30ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1267 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq404 r) rfl
  let h5 := pos h (eq405 r) rfl
  let h6 := pos h (eq406 r) rfl
  let h7 := pos h (eq407 r) rfl
  let h8 := pos h (eq409 r) rfl
  let h9 := pos h (eq1221 r) rfl
  let h10 := pos h (eq1222 r) rfl
  let h11 := pos h (eq1223 r) rfl
  let h12 := pos h (eq1224 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1166 r) rfl
  let h15 := pos h (eq1167 r) rfl
  let h16 := pos h (eq1168 r) rfl
  let h17 := pos h (eq269 r) rfl
  let h18 := pos h (eq270 r) rfl
  let h19 := pos h (eq271 r) rfl
  let h20 := pos h (eq272 r) rfl
  let h21 := pos h (eq274 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  let h26 := pos h (eq1231 r) rfl
  let h27 := pos h (eq1172 r) rfl
  let h28 := pos h (eq1173 r) rfl
  let h29 := pos h (eq1174 r) rfl
  let h30 := pos h (eq1175 r) rfl
  fourTest r.q 1 2 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_2_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_10_9_up r 2 h9 h10 h11 h12)
    (cut1_9_z_10p r 9 h13 h14 h15 h16)
    (cut2_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut2_10_z_up r 1 2 h22 h23 h24 h25 h26)
    (cut2_9_z_10p r 1 h27 h28 h29 h30)
    (cut10_1_z_up r 2 9)
    (cut10_2_z_up r 2 1)
    (cut10_9_z_up r 2 10)
    (cut9_1_10_up r 9)
    (cut9_2_10_up r 1)
    (cut9_10_z_up r 10 2)

theorem seed14304 (r : Model) : Yes (asgn r) (seeds 14304) :=
  moveClause r 14304 (sparseMask 0x2d0040004a0054005e006800c800cc00d000d400d800dc01340138013c0140014401e801ee01f401fa0200023c023e0240024202440278027a027c027e02800404040a04100416041c042204360438043a043c043e048e0490049204940496060c06120618061e0624063406360638063a063c066406660668066a066c09e909f90b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq540 r) rfl
  let h5 := pos h (eq541 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq33 r) rfl
  let h10 := pos h (eq38 r) rfl
  let h11 := pos h (eq43 r) rfl
  let h12 := pos h (eq48 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq797 r) rfl
  let h17 := pos h (eq798 r) rfl
  let h18 := pos h (eq799 r) rfl
  let h19 := pos h (eq287 r) rfl
  let h20 := pos h (eq288 r) rfl
  let h21 := pos h (eq289 r) rfl
  let h22 := pos h (eq290 r) rfl
  let h23 := pos h (eq291 r) rfl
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
  let h35 := pos h (eq245 r) rfl
  let h36 := pos h (eq248 r) rfl
  let h37 := pos h (eq251 r) rfl
  let h38 := pos h (eq254 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq317 r) rfl
  let h52 := pos h (eq318 r) rfl
  let h53 := pos h (eq319 r) rfl
  let h54 := pos h (eq320 r) rfl
  let h55 := pos h (eq321 r) rfl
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
  fourTest r.q 1 3 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_5_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_5_up r 3 h9 h10 h11 h12 h13)
    (cut1_5_z_up r 5 0 h14 h15 h16 h17 h18)
    (cut3_1_z_5p r 1 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_5_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_5p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut0_5_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut5_1_z_up r 0 5 h51 h52 h53 h54 h55)
    (cut5_3_z_up r 0 1 h56 h57 h58 h59 h60)
    (cut5_0_z_up r 0 3 h61 h62 h63 h64 h65)

theorem seed14305 (r : Model) : Yes (asgn r) (seeds 14305) :=
  moveClause r 14305 (sparseMask 0x360037004a0054005e006800c800cc00d000d400d800dc016001640168016c01e201ee01f401fa0200023a023e02400242024402920294029602980404040a04100416041c042204340438043a043c043e04a804aa04ac04ae06ea06f006f606fc070207100712071407160718073c073e07400742074409e909f90bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq541 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq38 r) rfl
  let h11 := pos h (eq43 r) rfl
  let h12 := pos h (eq48 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq905 r) rfl
  let h15 := pos h (eq906 r) rfl
  let h16 := pos h (eq907 r) rfl
  let h17 := pos h (eq908 r) rfl
  let h18 := pos h (eq909 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq288 r) rfl
  let h21 := pos h (eq289 r) rfl
  let h22 := pos h (eq290 r) rfl
  let h23 := pos h (eq291 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq248 r) rfl
  let h37 := pos h (eq251 r) rfl
  let h38 := pos h (eq254 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  let h55 := pos h (eq597 r) rfl
  let h56 := pos h (eq598 r) rfl
  let h57 := pos h (eq599 r) rfl
  let h58 := pos h (eq600 r) rfl
  let h59 := pos h (eq177 r) rfl
  let h60 := pos h (eq179 r) rfl
  let h61 := pos h (eq181 r) rfl
  let h62 := pos h (eq183 r) rfl
  fourTest r.q 1 3 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_6_up r 3 h9 h10 h11 h12 h13)
    (cut1_6_z_up r 6 0 h14 h15 h16 h17 h18)
    (cut3_1_z_6p r 1 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_6_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_6p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut0_6_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut6_1_z_up r 0 6 h51 h52 h53 h54)
    (cut6_3_z_up r 0 1 h55 h56 h57 h58)
    (cut6_0_z_up r 0 3 h59 h60 h61 h62)

theorem seed14306 (r : Model) : Yes (asgn r) (seeds 14306) :=
  moveClause r 14306 (sparseMask 0x36004000410054005e006800c800cc00d000d400d800dc0186018a018e01e201e801f401fa0200023a023c02400242024402aa02ac02ae0404040a04100416041c042204340436043a043c043e04c004c204c407b407b807be07c407ca07d607d807da07dc07de07fe080008020804080609e909f90c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq33 r) rfl
  let h11 := pos h (eq43 r) rfl
  let h12 := pos h (eq48 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq1004 r) rfl
  let h15 := pos h (eq1005 r) rfl
  let h16 := pos h (eq1006 r) rfl
  let h17 := pos h (eq1007 r) rfl
  let h18 := pos h (eq1008 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq289 r) rfl
  let h22 := pos h (eq290 r) rfl
  let h23 := pos h (eq291 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq245 r) rfl
  let h37 := pos h (eq251 r) rfl
  let h38 := pos h (eq254 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq342 r) rfl
  let h52 := pos h (eq343 r) rfl
  let h53 := pos h (eq344 r) rfl
  let h54 := pos h (eq609 r) rfl
  let h55 := pos h (eq610 r) rfl
  let h56 := pos h (eq611 r) rfl
  let h57 := pos h (eq196 r) rfl
  let h58 := pos h (eq198 r) rfl
  let h59 := pos h (eq200 r) rfl
  fourTest r.q 1 3 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_7_up r 3 h9 h10 h11 h12 h13)
    (cut1_7_z_up r 7 0 h14 h15 h16 h17 h18)
    (cut3_1_z_7p r 1 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_7_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_7p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut0_7_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut7_1_z_up r 0 7 h51 h52 h53)
    (cut7_3_z_up r 0 1 h54 h55 h56)
    (cut7_0_z_up r 0 3 h57 h58 h59)

theorem seed14307 (r : Model) : Yes (asgn r) (seeds 14307) :=
  moveClause r 14307 (sparseMask 0x360040004a004b005e006800c800cc00d000d400d800dc01a601aa01e201e801ee01fa0200023a023c023e0242024402c002c20404040a04100416041c0422043404360438043c043e04d604d80868086c08700876087c08860888088a088c088e08aa08ac08ae08b008b209e909f90c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq33 r) rfl
  let h11 := pos h (eq38 r) rfl
  let h12 := pos h (eq48 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq1092 r) rfl
  let h15 := pos h (eq1093 r) rfl
  let h16 := pos h (eq1094 r) rfl
  let h17 := pos h (eq1095 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq290 r) rfl
  let h23 := pos h (eq291 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq245 r) rfl
  let h37 := pos h (eq248 r) rfl
  let h38 := pos h (eq254 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq353 r) rfl
  let h52 := pos h (eq354 r) rfl
  let h53 := pos h (eq620 r) rfl
  let h54 := pos h (eq621 r) rfl
  let h55 := pos h (eq212 r) rfl
  let h56 := pos h (eq214 r) rfl
  fourTest r.q 1 3 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_8_up r 3 h9 h10 h11 h12 h13)
    (cut1_8_z_up r 8 0 h14 h15 h16 h17 h18)
    (cut3_1_z_8p r 1 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_8_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_8p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut0_8_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut8_1_z_up r 0 8 h51 h52)
    (cut8_3_z_up r 0 1 h53 h54)
    (cut8_0_z_up r 0 3 h55 h56)

theorem seed14308 (r : Model) : Yes (asgn r) (seeds 14308) :=
  moveClause r 14308 (sparseMask 0x360040004a00540055006800c800cc00d000d400d800dc01c001e201e801ee01f40200023a023c023e0240024402d40404040a04100416041c0422043404360438043a043e04ea090009040908090c09120918091a091c091e0920093409360938093a093c09e909f90c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq33 r) rfl
  let h11 := pos h (eq38 r) rfl
  let h12 := pos h (eq43 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq1165 r) rfl
  let h15 := pos h (eq1166 r) rfl
  let h16 := pos h (eq1167 r) rfl
  let h17 := pos h (eq1168 r) rfl
  let h18 := pos h (eq1169 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq289 r) rfl
  let h23 := pos h (eq291 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq245 r) rfl
  let h37 := pos h (eq248 r) rfl
  let h38 := pos h (eq251 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq363 r) rfl
  let h52 := pos h (eq630 r) rfl
  let h53 := pos h (eq225 r) rfl
  fourTest r.q 1 3 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_9_up r 3 h9 h10 h11 h12 h13)
    (cut1_9_z_up r 9 0 h14 h15 h16 h17 h18)
    (cut3_1_z_9p r 1 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_9_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_9p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut0_9_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut9_1_z_up r 0 9 h51)
    (cut9_3_z_up r 0 1 h52)
    (cut9_0_z_up r 0 3 h53)

theorem seed14309 (r : Model) : Yes (asgn r) (seeds 14309) :=
  moveClause r 14309 (sparseMask 0x360040004a0054005e005f00c800cc00d000d400d800dc01e201e801ee01f401fa023a023c023e024002420404040a04100416041c0422043404360438043a043c09740978097c098009840988098a098c098e099009a009a209a409a609a809e909f90ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq543 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq33 r) rfl
  let h11 := pos h (eq38 r) rfl
  let h12 := pos h (eq43 r) rfl
  let h13 := pos h (eq48 r) rfl
  let h14 := pos h (eq1221 r) rfl
  let h15 := pos h (eq1222 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq289 r) rfl
  let h23 := pos h (eq290 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq245 r) rfl
  let h37 := pos h (eq248 r) rfl
  let h38 := pos h (eq251 r) rfl
  let h39 := pos h (eq254 r) rfl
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
  fourTest r.q 1 3 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_10_up r 3 h9 h10 h11 h12 h13)
    (cut1_10_z_up r 10 0 h14 h15 h16 h17 h18)
    (cut3_1_z_10p r 1 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_10_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_10p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut0_10_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut10_1_z_up r 0 10)
    (cut10_3_z_up r 0 1)
    (cut10_0_z_up r 0 3)

theorem seed14310 (r : Model) : Yes (asgn r) (seeds 14310) :=
  moveClause r 14310 (sparseMask 0x370218021c021e02200222023a023e02400242024402920294029602980326032a032c032e03300348034a034c034e0350035203a003a203a403a604340438043a043c043e04500452045404560458045a04a804aa04ac04ae0710071207140716071807260728072a072c072e073c073e07400742074409f90a970ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq541 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq406 r) rfl
  let h11 := pos h (eq407 r) rfl
  let h12 := pos h (eq408 r) rfl
  let h13 := pos h (eq409 r) rfl
  let h14 := pos h (eq905 r) rfl
  let h15 := pos h (eq906 r) rfl
  let h16 := pos h (eq907 r) rfl
  let h17 := pos h (eq908 r) rfl
  let h18 := pos h (eq909 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq288 r) rfl
  let h21 := pos h (eq289 r) rfl
  let h22 := pos h (eq290 r) rfl
  let h23 := pos h (eq291 r) rfl
  let h24 := pos h (eq421 r) rfl
  let h25 := pos h (eq422 r) rfl
  let h26 := pos h (eq423 r) rfl
  let h27 := pos h (eq424 r) rfl
  let h28 := pos h (eq425 r) rfl
  let h29 := pos h (eq426 r) rfl
  let h30 := pos h (eq927 r) rfl
  let h31 := pos h (eq928 r) rfl
  let h32 := pos h (eq929 r) rfl
  let h33 := pos h (eq930 r) rfl
  let h34 := pos h (eq931 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq271 r) rfl
  let h37 := pos h (eq272 r) rfl
  let h38 := pos h (eq273 r) rfl
  let h39 := pos h (eq274 r) rfl
  let h40 := pos h (eq553 r) rfl
  let h41 := pos h (eq554 r) rfl
  let h42 := pos h (eq555 r) rfl
  let h43 := pos h (eq556 r) rfl
  let h44 := pos h (eq557 r) rfl
  let h45 := pos h (eq558 r) rfl
  let h46 := pos h (eq916 r) rfl
  let h47 := pos h (eq917 r) rfl
  let h48 := pos h (eq918 r) rfl
  let h49 := pos h (eq919 r) rfl
  let h50 := pos h (eq920 r) rfl
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  let h55 := pos h (eq597 r) rfl
  let h56 := pos h (eq598 r) rfl
  let h57 := pos h (eq599 r) rfl
  let h58 := pos h (eq600 r) rfl
  let h59 := pos h (eq465 r) rfl
  let h60 := pos h (eq466 r) rfl
  let h61 := pos h (eq467 r) rfl
  let h62 := pos h (eq468 r) rfl
  fourTest r.q 1 3 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_6_up r 3 h9 h10 h11 h12 h13)
    (cut1_6_z_up r 6 2 h14 h15 h16 h17 h18)
    (cut3_1_z_6p r 1 h19 h20 h21 h22 h23)
    (cut3_2_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_6_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_6p r 3 h35 h36 h37 h38 h39)
    (cut2_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut2_6_z_up r 3 2 h46 h47 h48 h49 h50)
    (cut6_1_z_up r 2 6 h51 h52 h53 h54)
    (cut6_3_z_up r 2 1 h55 h56 h57 h58)
    (cut6_2_z_up r 2 3 h59 h60 h61 h62)

theorem seed14311 (r : Model) : Yes (asgn r) (seeds 14311) :=
  moveClause r 14311 (sparseMask 0x410218021a021e02200222023a023c02400242024402aa02ac02ae03260328032c032e03300348034a034c034e0350035203b803ba03bc04340436043a043c043e04500452045404560458045a04c004c204c407d607d807da07dc07de07ea07ec07ee07f007f207fe080008020804080609f90aa10ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq405 r) rfl
  let h11 := pos h (eq407 r) rfl
  let h12 := pos h (eq408 r) rfl
  let h13 := pos h (eq409 r) rfl
  let h14 := pos h (eq1004 r) rfl
  let h15 := pos h (eq1005 r) rfl
  let h16 := pos h (eq1006 r) rfl
  let h17 := pos h (eq1007 r) rfl
  let h18 := pos h (eq1008 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq289 r) rfl
  let h22 := pos h (eq290 r) rfl
  let h23 := pos h (eq291 r) rfl
  let h24 := pos h (eq421 r) rfl
  let h25 := pos h (eq422 r) rfl
  let h26 := pos h (eq423 r) rfl
  let h27 := pos h (eq424 r) rfl
  let h28 := pos h (eq425 r) rfl
  let h29 := pos h (eq426 r) rfl
  let h30 := pos h (eq1024 r) rfl
  let h31 := pos h (eq1025 r) rfl
  let h32 := pos h (eq1026 r) rfl
  let h33 := pos h (eq1027 r) rfl
  let h34 := pos h (eq1028 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq270 r) rfl
  let h37 := pos h (eq272 r) rfl
  let h38 := pos h (eq273 r) rfl
  let h39 := pos h (eq274 r) rfl
  let h40 := pos h (eq553 r) rfl
  let h41 := pos h (eq554 r) rfl
  let h42 := pos h (eq555 r) rfl
  let h43 := pos h (eq556 r) rfl
  let h44 := pos h (eq557 r) rfl
  let h45 := pos h (eq558 r) rfl
  let h46 := pos h (eq1014 r) rfl
  let h47 := pos h (eq1015 r) rfl
  let h48 := pos h (eq1016 r) rfl
  let h49 := pos h (eq1017 r) rfl
  let h50 := pos h (eq1018 r) rfl
  let h51 := pos h (eq342 r) rfl
  let h52 := pos h (eq343 r) rfl
  let h53 := pos h (eq344 r) rfl
  let h54 := pos h (eq609 r) rfl
  let h55 := pos h (eq610 r) rfl
  let h56 := pos h (eq611 r) rfl
  let h57 := pos h (eq477 r) rfl
  let h58 := pos h (eq478 r) rfl
  let h59 := pos h (eq479 r) rfl
  fourTest r.q 1 3 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_7_up r 3 h9 h10 h11 h12 h13)
    (cut1_7_z_up r 7 2 h14 h15 h16 h17 h18)
    (cut3_1_z_7p r 1 h19 h20 h21 h22 h23)
    (cut3_2_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_7_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_7p r 3 h35 h36 h37 h38 h39)
    (cut2_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut2_7_z_up r 3 2 h46 h47 h48 h49 h50)
    (cut7_1_z_up r 2 7 h51 h52 h53)
    (cut7_3_z_up r 2 1 h54 h55 h56)
    (cut7_2_z_up r 2 3 h57 h58 h59)

theorem seed14312 (r : Model) : Yes (asgn r) (seeds 14312) :=
  moveClause r 14312 (sparseMask 0x4b0218021a021c02200222023a023c023e0242024402c002c203260328032a032e03300348034a034c034e0350035203ce03d0043404360438043c043e04500452045404560458045a04d604d808860888088a088c088e0898089a089c089e08a008aa08ac08ae08b008b209f90aa90ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq405 r) rfl
  let h11 := pos h (eq406 r) rfl
  let h12 := pos h (eq408 r) rfl
  let h13 := pos h (eq409 r) rfl
  let h14 := pos h (eq1092 r) rfl
  let h15 := pos h (eq1093 r) rfl
  let h16 := pos h (eq1094 r) rfl
  let h17 := pos h (eq1095 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq290 r) rfl
  let h23 := pos h (eq291 r) rfl
  let h24 := pos h (eq421 r) rfl
  let h25 := pos h (eq422 r) rfl
  let h26 := pos h (eq423 r) rfl
  let h27 := pos h (eq424 r) rfl
  let h28 := pos h (eq425 r) rfl
  let h29 := pos h (eq426 r) rfl
  let h30 := pos h (eq1110 r) rfl
  let h31 := pos h (eq1111 r) rfl
  let h32 := pos h (eq1112 r) rfl
  let h33 := pos h (eq1113 r) rfl
  let h34 := pos h (eq1114 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq270 r) rfl
  let h37 := pos h (eq271 r) rfl
  let h38 := pos h (eq273 r) rfl
  let h39 := pos h (eq274 r) rfl
  let h40 := pos h (eq553 r) rfl
  let h41 := pos h (eq554 r) rfl
  let h42 := pos h (eq555 r) rfl
  let h43 := pos h (eq556 r) rfl
  let h44 := pos h (eq557 r) rfl
  let h45 := pos h (eq558 r) rfl
  let h46 := pos h (eq1101 r) rfl
  let h47 := pos h (eq1102 r) rfl
  let h48 := pos h (eq1103 r) rfl
  let h49 := pos h (eq1104 r) rfl
  let h50 := pos h (eq1105 r) rfl
  let h51 := pos h (eq353 r) rfl
  let h52 := pos h (eq354 r) rfl
  let h53 := pos h (eq620 r) rfl
  let h54 := pos h (eq621 r) rfl
  let h55 := pos h (eq488 r) rfl
  let h56 := pos h (eq489 r) rfl
  fourTest r.q 1 3 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_8_up r 3 h9 h10 h11 h12 h13)
    (cut1_8_z_up r 8 2 h14 h15 h16 h17 h18)
    (cut3_1_z_8p r 1 h19 h20 h21 h22 h23)
    (cut3_2_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_8_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_8p r 3 h35 h36 h37 h38 h39)
    (cut2_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut2_8_z_up r 3 2 h46 h47 h48 h49 h50)
    (cut8_1_z_up r 2 8 h51 h52)
    (cut8_3_z_up r 2 1 h53 h54)
    (cut8_2_z_up r 2 3 h55 h56)

theorem seed14313 (r : Model) : Yes (asgn r) (seeds 14313) :=
  moveClause r 14313 (sparseMask 0x550218021a021c021e0222023a023c023e0240024402d403260328032a032c03300348034a034c034e0350035203e2043404360438043a043e04500452045404560458045a04ea0918091a091c091e092009260928092a092c092e093409360938093a093c09f90aaf0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq405 r) rfl
  let h11 := pos h (eq406 r) rfl
  let h12 := pos h (eq407 r) rfl
  let h13 := pos h (eq409 r) rfl
  let h14 := pos h (eq1165 r) rfl
  let h15 := pos h (eq1166 r) rfl
  let h16 := pos h (eq1167 r) rfl
  let h17 := pos h (eq1168 r) rfl
  let h18 := pos h (eq1169 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq289 r) rfl
  let h23 := pos h (eq291 r) rfl
  let h24 := pos h (eq421 r) rfl
  let h25 := pos h (eq422 r) rfl
  let h26 := pos h (eq423 r) rfl
  let h27 := pos h (eq424 r) rfl
  let h28 := pos h (eq425 r) rfl
  let h29 := pos h (eq426 r) rfl
  let h30 := pos h (eq1179 r) rfl
  let h31 := pos h (eq1180 r) rfl
  let h32 := pos h (eq1181 r) rfl
  let h33 := pos h (eq1182 r) rfl
  let h34 := pos h (eq1183 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq270 r) rfl
  let h37 := pos h (eq271 r) rfl
  let h38 := pos h (eq272 r) rfl
  let h39 := pos h (eq274 r) rfl
  let h40 := pos h (eq553 r) rfl
  let h41 := pos h (eq554 r) rfl
  let h42 := pos h (eq555 r) rfl
  let h43 := pos h (eq556 r) rfl
  let h44 := pos h (eq557 r) rfl
  let h45 := pos h (eq558 r) rfl
  let h46 := pos h (eq1172 r) rfl
  let h47 := pos h (eq1173 r) rfl
  let h48 := pos h (eq1174 r) rfl
  let h49 := pos h (eq1175 r) rfl
  let h50 := pos h (eq1176 r) rfl
  let h51 := pos h (eq363 r) rfl
  let h52 := pos h (eq630 r) rfl
  let h53 := pos h (eq498 r) rfl
  fourTest r.q 1 3 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_9_up r 3 h9 h10 h11 h12 h13)
    (cut1_9_z_up r 9 2 h14 h15 h16 h17 h18)
    (cut3_1_z_9p r 1 h19 h20 h21 h22 h23)
    (cut3_2_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_9_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_9p r 3 h35 h36 h37 h38 h39)
    (cut2_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut2_9_z_up r 3 2 h46 h47 h48 h49 h50)
    (cut9_1_z_up r 2 9 h51)
    (cut9_3_z_up r 2 1 h52)
    (cut9_2_z_up r 2 3 h53)

theorem seed14314 (r : Model) : Yes (asgn r) (seeds 14314) :=
  moveClause r 14314 (sparseMask 0x5f0218021a021c021e0220023a023c023e0240024203260328032a032c032e0348034a034c034e03500352043404360438043a043c04500452045404560458045a0988098a098c098e0990099409960998099a099c09a009a209a409a609a809f90ab30ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq543 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq405 r) rfl
  let h11 := pos h (eq406 r) rfl
  let h12 := pos h (eq407 r) rfl
  let h13 := pos h (eq408 r) rfl
  let h14 := pos h (eq1221 r) rfl
  let h15 := pos h (eq1222 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq289 r) rfl
  let h23 := pos h (eq290 r) rfl
  let h24 := pos h (eq421 r) rfl
  let h25 := pos h (eq422 r) rfl
  let h26 := pos h (eq423 r) rfl
  let h27 := pos h (eq424 r) rfl
  let h28 := pos h (eq425 r) rfl
  let h29 := pos h (eq426 r) rfl
  let h30 := pos h (eq1233 r) rfl
  let h31 := pos h (eq1234 r) rfl
  let h32 := pos h (eq1235 r) rfl
  let h33 := pos h (eq1236 r) rfl
  let h34 := pos h (eq1237 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq270 r) rfl
  let h37 := pos h (eq271 r) rfl
  let h38 := pos h (eq272 r) rfl
  let h39 := pos h (eq273 r) rfl
  let h40 := pos h (eq553 r) rfl
  let h41 := pos h (eq554 r) rfl
  let h42 := pos h (eq555 r) rfl
  let h43 := pos h (eq556 r) rfl
  let h44 := pos h (eq557 r) rfl
  let h45 := pos h (eq558 r) rfl
  let h46 := pos h (eq1227 r) rfl
  let h47 := pos h (eq1228 r) rfl
  let h48 := pos h (eq1229 r) rfl
  let h49 := pos h (eq1230 r) rfl
  let h50 := pos h (eq1231 r) rfl
  fourTest r.q 1 3 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_10_up r 3 h9 h10 h11 h12 h13)
    (cut1_10_z_up r 10 2 h14 h15 h16 h17 h18)
    (cut3_1_z_10p r 1 h19 h20 h21 h22 h23)
    (cut3_2_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_10_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_10p r 3 h35 h36 h37 h38 h39)
    (cut2_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut2_10_z_up r 3 2 h46 h47 h48 h49 h50)
    (cut10_1_z_up r 2 10)
    (cut10_3_z_up r 2 1)
    (cut10_2_z_up r 2 3)

theorem seed14315 (r : Model) : Yes (asgn r) (seeds 14315) :=
  moveClause r 14315 (sparseMask 0x2d023c023e024002420244025e02600262026402660278027a027c027e028004360438043a043c043e0472047404760478047a047c048e0490049204940496053e0540054205440546057405760578057a057c057e05900592059405960598063406360638063a063c066406660668066a066c067c067e06800682068409f90adf0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq540 r) rfl
  let h5 := pos h (eq541 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq672 r) rfl
  let h10 := pos h (eq673 r) rfl
  let h11 := pos h (eq674 r) rfl
  let h12 := pos h (eq675 r) rfl
  let h13 := pos h (eq676 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq797 r) rfl
  let h17 := pos h (eq798 r) rfl
  let h18 := pos h (eq799 r) rfl
  let h19 := pos h (eq287 r) rfl
  let h20 := pos h (eq288 r) rfl
  let h21 := pos h (eq289 r) rfl
  let h22 := pos h (eq290 r) rfl
  let h23 := pos h (eq291 r) rfl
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
  let h35 := pos h (eq304 r) rfl
  let h36 := pos h (eq305 r) rfl
  let h37 := pos h (eq306 r) rfl
  let h38 := pos h (eq307 r) rfl
  let h39 := pos h (eq308 r) rfl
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
  let h51 := pos h (eq317 r) rfl
  let h52 := pos h (eq318 r) rfl
  let h53 := pos h (eq319 r) rfl
  let h54 := pos h (eq320 r) rfl
  let h55 := pos h (eq321 r) rfl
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
  fourTest r.q 1 3 4 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_5_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_5_up r 3 h9 h10 h11 h12 h13)
    (cut1_5_z_up r 5 4 h14 h15 h16 h17 h18)
    (cut3_1_z_5p r 1 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_5_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_5p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut4_5_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut5_1_z_up r 4 5 h51 h52 h53 h54 h55)
    (cut5_3_z_up r 4 1 h56 h57 h58 h59 h60)
    (cut5_4_z_up r 4 3 h61 h62 h63 h64 h65)

theorem seed14316 (r : Model) : Yes (asgn r) (seeds 14316) :=
  moveClause r 14316 (sparseMask 0x37023a023e024002420244025c0260026202640266029202940296029804340438043a043c043e0472047404760478047a047c04a804aa04ac04ae053c0540054205440546057405760578057a057c057e05aa05ac05ae05b007100712071407160718073c073e0740074207440752075407560758075a09f90adf0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq541 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq671 r) rfl
  let h10 := pos h (eq673 r) rfl
  let h11 := pos h (eq674 r) rfl
  let h12 := pos h (eq675 r) rfl
  let h13 := pos h (eq676 r) rfl
  let h14 := pos h (eq905 r) rfl
  let h15 := pos h (eq906 r) rfl
  let h16 := pos h (eq907 r) rfl
  let h17 := pos h (eq908 r) rfl
  let h18 := pos h (eq909 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq288 r) rfl
  let h21 := pos h (eq289 r) rfl
  let h22 := pos h (eq290 r) rfl
  let h23 := pos h (eq291 r) rfl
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
  let h35 := pos h (eq303 r) rfl
  let h36 := pos h (eq305 r) rfl
  let h37 := pos h (eq306 r) rfl
  let h38 := pos h (eq307 r) rfl
  let h39 := pos h (eq308 r) rfl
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
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  let h55 := pos h (eq597 r) rfl
  let h56 := pos h (eq598 r) rfl
  let h57 := pos h (eq599 r) rfl
  let h58 := pos h (eq600 r) rfl
  let h59 := pos h (eq726 r) rfl
  let h60 := pos h (eq727 r) rfl
  let h61 := pos h (eq728 r) rfl
  let h62 := pos h (eq729 r) rfl
  fourTest r.q 1 3 4 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_6_up r 3 h9 h10 h11 h12 h13)
    (cut1_6_z_up r 6 4 h14 h15 h16 h17 h18)
    (cut3_1_z_6p r 1 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_6_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_6p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut4_6_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut6_1_z_up r 4 6 h51 h52 h53 h54)
    (cut6_3_z_up r 4 1 h55 h56 h57 h58)
    (cut6_4_z_up r 4 3 h59 h60 h61 h62)

theorem seed14317 (r : Model) : Yes (asgn r) (seeds 14317) :=
  moveClause r 14317 (sparseMask 0x41023a023c024002420244025c025e02620264026602aa02ac02ae04340436043a043c043e0472047404760478047a047c04c004c204c4053c053e054205440546057405760578057a057c057e05c205c405c607d607d807da07dc07de07fe08000802080408060812081408160818081a09f90adf0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq671 r) rfl
  let h10 := pos h (eq672 r) rfl
  let h11 := pos h (eq674 r) rfl
  let h12 := pos h (eq675 r) rfl
  let h13 := pos h (eq676 r) rfl
  let h14 := pos h (eq1004 r) rfl
  let h15 := pos h (eq1005 r) rfl
  let h16 := pos h (eq1006 r) rfl
  let h17 := pos h (eq1007 r) rfl
  let h18 := pos h (eq1008 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq289 r) rfl
  let h22 := pos h (eq290 r) rfl
  let h23 := pos h (eq291 r) rfl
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
  let h35 := pos h (eq303 r) rfl
  let h36 := pos h (eq304 r) rfl
  let h37 := pos h (eq306 r) rfl
  let h38 := pos h (eq307 r) rfl
  let h39 := pos h (eq308 r) rfl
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
  let h51 := pos h (eq342 r) rfl
  let h52 := pos h (eq343 r) rfl
  let h53 := pos h (eq344 r) rfl
  let h54 := pos h (eq609 r) rfl
  let h55 := pos h (eq610 r) rfl
  let h56 := pos h (eq611 r) rfl
  let h57 := pos h (eq738 r) rfl
  let h58 := pos h (eq739 r) rfl
  let h59 := pos h (eq740 r) rfl
  fourTest r.q 1 3 4 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_7_up r 3 h9 h10 h11 h12 h13)
    (cut1_7_z_up r 7 4 h14 h15 h16 h17 h18)
    (cut3_1_z_7p r 1 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_7_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_7p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut4_7_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut7_1_z_up r 4 7 h51 h52 h53)
    (cut7_3_z_up r 4 1 h54 h55 h56)
    (cut7_4_z_up r 4 3 h57 h58 h59)

theorem seed14318 (r : Model) : Yes (asgn r) (seeds 14318) :=
  moveClause r 14318 (sparseMask 0x4b023a023c023e02420244025c025e02600264026602c002c2043404360438043c043e0472047404760478047a047c04d604d8053c053e054005440546057405760578057a057c057e05d805da08860888088a088c088e08aa08ac08ae08b008b208bc08be08c008c208c409f90adf0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq671 r) rfl
  let h10 := pos h (eq672 r) rfl
  let h11 := pos h (eq673 r) rfl
  let h12 := pos h (eq675 r) rfl
  let h13 := pos h (eq676 r) rfl
  let h14 := pos h (eq1092 r) rfl
  let h15 := pos h (eq1093 r) rfl
  let h16 := pos h (eq1094 r) rfl
  let h17 := pos h (eq1095 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq290 r) rfl
  let h23 := pos h (eq291 r) rfl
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
  let h35 := pos h (eq303 r) rfl
  let h36 := pos h (eq304 r) rfl
  let h37 := pos h (eq305 r) rfl
  let h38 := pos h (eq307 r) rfl
  let h39 := pos h (eq308 r) rfl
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
  let h51 := pos h (eq353 r) rfl
  let h52 := pos h (eq354 r) rfl
  let h53 := pos h (eq620 r) rfl
  let h54 := pos h (eq621 r) rfl
  let h55 := pos h (eq749 r) rfl
  let h56 := pos h (eq750 r) rfl
  fourTest r.q 1 3 4 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_8_up r 3 h9 h10 h11 h12 h13)
    (cut1_8_z_up r 8 4 h14 h15 h16 h17 h18)
    (cut3_1_z_8p r 1 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_8_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_8p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut4_8_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut8_1_z_up r 4 8 h51 h52)
    (cut8_3_z_up r 4 1 h53 h54)
    (cut8_4_z_up r 4 3 h55 h56)

theorem seed14319 (r : Model) : Yes (asgn r) (seeds 14319) :=
  moveClause r 14319 (sparseMask 0x55023a023c023e02400244025c025e02600262026602d4043404360438043a043e0472047404760478047a047c04ea053c053e054005420546057405760578057a057c057e05ec0918091a091c091e0920093409360938093a093c0942094409460948094a09f90adf0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq671 r) rfl
  let h10 := pos h (eq672 r) rfl
  let h11 := pos h (eq673 r) rfl
  let h12 := pos h (eq674 r) rfl
  let h13 := pos h (eq676 r) rfl
  let h14 := pos h (eq1165 r) rfl
  let h15 := pos h (eq1166 r) rfl
  let h16 := pos h (eq1167 r) rfl
  let h17 := pos h (eq1168 r) rfl
  let h18 := pos h (eq1169 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq289 r) rfl
  let h23 := pos h (eq291 r) rfl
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
  let h35 := pos h (eq303 r) rfl
  let h36 := pos h (eq304 r) rfl
  let h37 := pos h (eq305 r) rfl
  let h38 := pos h (eq306 r) rfl
  let h39 := pos h (eq308 r) rfl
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
  let h51 := pos h (eq363 r) rfl
  let h52 := pos h (eq630 r) rfl
  let h53 := pos h (eq759 r) rfl
  fourTest r.q 1 3 4 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_9_up r 3 h9 h10 h11 h12 h13)
    (cut1_9_z_up r 9 4 h14 h15 h16 h17 h18)
    (cut3_1_z_9p r 1 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_9_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_9p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut4_9_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut9_1_z_up r 4 9 h51)
    (cut9_3_z_up r 4 1 h52)
    (cut9_4_z_up r 4 3 h53)

theorem seed14320 (r : Model) : Yes (asgn r) (seeds 14320) :=
  moveClause r 14320 (sparseMask 0x5f023a023c023e02400242025c025e026002620264043404360438043a043c0472047404760478047a047c053c053e054005420544057405760578057a057c057e0988098a098c098e099009a009a209a409a609a809ac09ae09b009b209b409f90adf0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq543 r) rfl
  let h9 := pos h (eq671 r) rfl
  let h10 := pos h (eq672 r) rfl
  let h11 := pos h (eq673 r) rfl
  let h12 := pos h (eq674 r) rfl
  let h13 := pos h (eq675 r) rfl
  let h14 := pos h (eq1221 r) rfl
  let h15 := pos h (eq1222 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq286 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq289 r) rfl
  let h23 := pos h (eq290 r) rfl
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
  let h35 := pos h (eq303 r) rfl
  let h36 := pos h (eq304 r) rfl
  let h37 := pos h (eq305 r) rfl
  let h38 := pos h (eq306 r) rfl
  let h39 := pos h (eq307 r) rfl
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
  fourTest r.q 1 3 4 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_4_10_up r 3 h9 h10 h11 h12 h13)
    (cut1_10_z_up r 10 4 h14 h15 h16 h17 h18)
    (cut3_1_z_10p r 1 h19 h20 h21 h22 h23)
    (cut3_4_z_up r 1 3 h24 h25 h26 h27 h28 h29)
    (cut3_10_z_up r 1 4 h30 h31 h32 h33 h34)
    (cut4_1_z_10p r 3 h35 h36 h37 h38 h39)
    (cut4_3_z_up r 3 1 h40 h41 h42 h43 h44 h45)
    (cut4_10_z_up r 3 4 h46 h47 h48 h49 h50)
    (cut10_1_z_up r 4 10)
    (cut10_3_z_up r 4 1)
    (cut10_4_z_up r 4 3)

theorem seed14321 (r : Model) : Yes (asgn r) (seeds 14321) :=
  moveClause r 14321 (sparseMask 0x37023a023e024002420244027a027c027e0280029202940296029804340438043a043c043e048e049004920494049604a804aa04ac04ae06360638063a063c066406660668066a066c069406960698069a06e70712071407160718073e0740074207440768076a076c076e09f90aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq541 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq796 r) rfl
  let h10 := pos h (eq797 r) rfl
  let h11 := pos h (eq798 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq288 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq930 r) rfl
  let h30 := pos h (eq931 r) rfl
  let h31 := pos h (eq318 r) rfl
  let h32 := pos h (eq319 r) rfl
  let h33 := pos h (eq320 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq949 r) rfl
  let h41 := pos h (eq950 r) rfl
  let h42 := pos h (eq951 r) rfl
  let h43 := pos h (eq952 r) rfl
  let h44 := pos h (eq330 r) rfl
  let h45 := pos h (eq331 r) rfl
  let h46 := pos h (eq332 r) rfl
  let h47 := pos h (eq333 r) rfl
  let h48 := pos h (eq597 r) rfl
  let h49 := pos h (eq598 r) rfl
  let h50 := pos h (eq599 r) rfl
  let h51 := pos h (eq600 r) rfl
  let h52 := pos h (eq843 r) rfl
  let h53 := pos h (eq844 r) rfl
  let h54 := pos h (eq845 r) rfl
  let h55 := pos h (eq846 r) rfl
  fourTest r.q 1 3 5 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_6_up r 3 h9 h10 h11 h12)
    (cut1_6_z_5p r 6 h13 h14 h15 h16)
    (cut3_1_z_6p r 1 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_6_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_6p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 1 h35 h36 h37 h38 h39)
    (cut5_6_z_up r 3 5 h40 h41 h42 h43)
    (cut6_1_z_up r 5 6 h44 h45 h46 h47)
    (cut6_3_z_up r 5 1 h48 h49 h50 h51)
    (cut6_5_z_up r 5 3 h52 h53 h54 h55)

theorem seed14322 (r : Model) : Yes (asgn r) (seeds 14322) :=
  moveClause r 14322 (sparseMask 0x41023a023c0240024202440278027c027e028002aa02ac02ae04340436043a043c043e048e049004920494049604c004c204c406340638063a063c066406660668066a066c06aa06ac06ae07b107d807da07dc07de080008020804080608260828082a082c09f90aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq797 r) rfl
  let h11 := pos h (eq798 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq1025 r) rfl
  let h28 := pos h (eq1026 r) rfl
  let h29 := pos h (eq1027 r) rfl
  let h30 := pos h (eq1028 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq319 r) rfl
  let h33 := pos h (eq320 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq1044 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  let h44 := pos h (eq342 r) rfl
  let h45 := pos h (eq343 r) rfl
  let h46 := pos h (eq344 r) rfl
  let h47 := pos h (eq609 r) rfl
  let h48 := pos h (eq610 r) rfl
  let h49 := pos h (eq611 r) rfl
  let h50 := pos h (eq854 r) rfl
  let h51 := pos h (eq855 r) rfl
  let h52 := pos h (eq856 r) rfl
  fourTest r.q 1 3 5 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_7_up r 3 h9 h10 h11 h12)
    (cut1_7_z_5p r 7 h13 h14 h15 h16)
    (cut3_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_7_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_7p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 1 h35 h36 h37 h38 h39)
    (cut5_7_z_up r 3 5 h40 h41 h42 h43)
    (cut7_1_z_up r 5 7 h44 h45 h46)
    (cut7_3_z_up r 5 1 h47 h48 h49)
    (cut7_5_z_up r 5 3 h50 h51 h52)

theorem seed14323 (r : Model) : Yes (asgn r) (seeds 14323) :=
  moveClause r 14323 (sparseMask 0x4b023a023c023e024202440278027a027e028002c002c2043404360438043c043e048e049004920494049604d604d806340636063a063c066406660668066a066c06be06c008650888088a088c088e08ac08ae08b008b208ce08d008d208d409f90aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq796 r) rfl
  let h11 := pos h (eq798 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq1111 r) rfl
  let h28 := pos h (eq1112 r) rfl
  let h29 := pos h (eq1113 r) rfl
  let h30 := pos h (eq1114 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq318 r) rfl
  let h33 := pos h (eq320 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq353 r) rfl
  let h45 := pos h (eq354 r) rfl
  let h46 := pos h (eq620 r) rfl
  let h47 := pos h (eq621 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 1 3 5 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_8_up r 3 h9 h10 h11 h12)
    (cut1_8_z_5p r 8 h13 h14 h15 h16)
    (cut3_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_8_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_8p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 1 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 3 5 h40 h41 h42 h43)
    (cut8_1_z_up r 5 8 h44 h45)
    (cut8_3_z_up r 5 1 h46 h47)
    (cut8_5_z_up r 5 3 h48 h49)

theorem seed14324 (r : Model) : Yes (asgn r) (seeds 14324) :=
  moveClause r 14324 (sparseMask 0x55023a023c023e024002440278027a027c028002d4043404360438043a043e048e049004920494049604ea063406360638063c066406660668066a066c06d008fd091a091c091e092009360938093a093c095009520954095609f90aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq796 r) rfl
  let h11 := pos h (eq797 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq289 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq1180 r) rfl
  let h28 := pos h (eq1181 r) rfl
  let h29 := pos h (eq1182 r) rfl
  let h30 := pos h (eq1183 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq318 r) rfl
  let h33 := pos h (eq319 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq1193 r) rfl
  let h41 := pos h (eq1194 r) rfl
  let h42 := pos h (eq1195 r) rfl
  let h43 := pos h (eq1196 r) rfl
  let h44 := pos h (eq363 r) rfl
  let h45 := pos h (eq630 r) rfl
  let h46 := pos h (eq873 r) rfl
  fourTest r.q 1 3 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_9_up r 3 h9 h10 h11 h12)
    (cut1_9_z_5p r 9 h13 h14 h15 h16)
    (cut3_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_9_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_9p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 1 h35 h36 h37 h38 h39)
    (cut5_9_z_up r 3 5 h40 h41 h42 h43)
    (cut9_1_z_up r 5 9 h44)
    (cut9_3_z_up r 5 1 h45)
    (cut9_5_z_up r 5 3 h46)

theorem seed14325 (r : Model) : Yes (asgn r) (seeds 14325) :=
  moveClause r 14325 (sparseMask 0x5f023a023c023e024002420278027a027c027e043404360438043a043c048e0490049204940496063406360638063a066406660668066a066c0971098a098c098e099009a209a409a609a809b809ba09bc09be09f90aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq543 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq796 r) rfl
  let h11 := pos h (eq797 r) rfl
  let h12 := pos h (eq798 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq289 r) rfl
  let h21 := pos h (eq290 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq1234 r) rfl
  let h28 := pos h (eq1235 r) rfl
  let h29 := pos h (eq1236 r) rfl
  let h30 := pos h (eq1237 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq318 r) rfl
  let h33 := pos h (eq319 r) rfl
  let h34 := pos h (eq320 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 1 3 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_10_up r 3 h9 h10 h11 h12)
    (cut1_10_z_5p r 10 h13 h14 h15 h16)
    (cut3_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_10_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_10p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 1 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 3 5 h40 h41 h42 h43)
    (cut10_1_z_up r 5 10)
    (cut10_3_z_up r 5 1)
    (cut10_5_z_up r 5 3)

theorem seed14326 (r : Model) : Yes (asgn r) (seeds 14326) :=
  moveClause r 14326 (sparseMask 0x41023a023c02400242024402940296029802aa02ac02ae04340436043a043c043e04a804aa04ac04ae04c004c204c40710071407160718073c073e074007420744077c077e078007b507d607da07dc07de07fe0802080408060838083a083c09f90af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq907 r) rfl
  let h11 := pos h (eq908 r) rfl
  let h12 := pos h (eq909 r) rfl
  let h13 := pos h (eq1004 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq927 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq930 r) rfl
  let h26 := pos h (eq931 r) rfl
  let h27 := pos h (eq1024 r) rfl
  let h28 := pos h (eq1026 r) rfl
  let h29 := pos h (eq1027 r) rfl
  let h30 := pos h (eq1028 r) rfl
  let h31 := pos h (eq331 r) rfl
  let h32 := pos h (eq332 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq600 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq342 r) rfl
  let h42 := pos h (eq343 r) rfl
  let h43 := pos h (eq344 r) rfl
  let h44 := pos h (eq609 r) rfl
  let h45 := pos h (eq610 r) rfl
  let h46 := pos h (eq611 r) rfl
  let h47 := pos h (eq959 r) rfl
  let h48 := pos h (eq960 r) rfl
  let h49 := pos h (eq961 r) rfl
  fourTest r.q 1 3 6 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_7_up r 3 h9 h10 h11 h12)
    (cut1_7_z_6p r 7 h13 h14 h15 h16)
    (cut3_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut3_6_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_7_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_7p r 3 h31 h32 h33)
    (cut6_3_z_up r 3 1 h34 h35 h36 h37)
    (cut6_7_z_up r 3 6 h38 h39 h40)
    (cut7_1_z_up r 6 7 h41 h42 h43)
    (cut7_3_z_up r 6 1 h44 h45 h46)
    (cut7_6_z_up r 6 3 h47 h48 h49)

theorem seed14327 (r : Model) : Yes (asgn r) (seeds 14327) :=
  moveClause r 14327 (sparseMask 0x4b023a023c023e0242024402920296029802c002c2043404360438043c043e04a804aa04ac04ae04d604d80710071207160718073c073e074007420744078e079008690886088a088c088e08aa08ae08b008b208de08e008e209f90af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq906 r) rfl
  let h11 := pos h (eq908 r) rfl
  let h12 := pos h (eq909 r) rfl
  let h13 := pos h (eq1092 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq927 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq930 r) rfl
  let h26 := pos h (eq931 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1112 r) rfl
  let h29 := pos h (eq1113 r) rfl
  let h30 := pos h (eq1114 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq332 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq600 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq353 r) rfl
  let h42 := pos h (eq354 r) rfl
  let h43 := pos h (eq620 r) rfl
  let h44 := pos h (eq621 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 1 3 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_8_up r 3 h9 h10 h11 h12)
    (cut1_8_z_6p r 8 h13 h14 h15 h16)
    (cut3_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut3_6_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_8_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_8p r 3 h31 h32 h33)
    (cut6_3_z_up r 3 1 h34 h35 h36 h37)
    (cut6_8_z_up r 3 6 h38 h39 h40)
    (cut8_1_z_up r 6 8 h41 h42)
    (cut8_3_z_up r 6 1 h43 h44)
    (cut8_6_z_up r 6 3 h45 h46)

theorem seed14328 (r : Model) : Yes (asgn r) (seeds 14328) :=
  moveClause r 14328 (sparseMask 0x55023a023c023e0240024402920294029802d4043404360438043a043e04a804aa04ac04ae04ea0710071207140718073c073e074007420744079e09010918091c091e092009340938093a093c095c095e096009f90af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq906 r) rfl
  let h11 := pos h (eq907 r) rfl
  let h12 := pos h (eq909 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq289 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq927 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq930 r) rfl
  let h26 := pos h (eq931 r) rfl
  let h27 := pos h (eq1179 r) rfl
  let h28 := pos h (eq1181 r) rfl
  let h29 := pos h (eq1182 r) rfl
  let h30 := pos h (eq1183 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq331 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq600 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq363 r) rfl
  let h42 := pos h (eq630 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 1 3 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_9_up r 3 h9 h10 h11 h12)
    (cut1_9_z_6p r 9 h13 h14 h15 h16)
    (cut3_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut3_6_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_9_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_9p r 3 h31 h32 h33)
    (cut6_3_z_up r 3 1 h34 h35 h36 h37)
    (cut6_9_z_up r 3 6 h38 h39 h40)
    (cut9_1_z_up r 6 9 h41)
    (cut9_3_z_up r 6 1 h42)
    (cut9_6_z_up r 6 3 h43)

theorem seed14329 (r : Model) : Yes (asgn r) (seeds 14329) :=
  moveClause r 14329 (sparseMask 0x5f023a023c023e02400242029202940296043404360438043a043c04a804aa04ac04ae0710071207140716073c073e07400742074409750988098c098e099009a009a409a609a809c209c409c609f90af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq543 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq906 r) rfl
  let h11 := pos h (eq907 r) rfl
  let h12 := pos h (eq908 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq289 r) rfl
  let h21 := pos h (eq290 r) rfl
  let h22 := pos h (eq927 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq930 r) rfl
  let h26 := pos h (eq931 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1235 r) rfl
  let h29 := pos h (eq1236 r) rfl
  let h30 := pos h (eq1237 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq331 r) rfl
  let h33 := pos h (eq332 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq600 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 1 3 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_10_up r 3 h9 h10 h11 h12)
    (cut1_10_z_6p r 10 h13 h14 h15 h16)
    (cut3_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut3_6_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_10_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_10p r 3 h31 h32 h33)
    (cut6_3_z_up r 3 1 h34 h35 h36 h37)
    (cut6_10_z_up r 3 6 h38 h39 h40)
    (cut10_1_z_up r 6 10)
    (cut10_3_z_up r 6 1)
    (cut10_6_z_up r 6 3)

theorem seed14330 (r : Model) : Yes (asgn r) (seeds 14330) :=
  moveClause r 14330 (sparseMask 0x4b023a023c023e0242024402ac02ae02c002c2043404360438043c043e04c004c204c404d604d807d607d807dc07de07fe08000802080408060848084a086d08860888088c088e08aa08ac08b008b208ec08ee09f90b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq1004 r) rfl
  let h10 := pos h (eq1005 r) rfl
  let h11 := pos h (eq1007 r) rfl
  let h12 := pos h (eq1008 r) rfl
  let h13 := pos h (eq1092 r) rfl
  let h14 := pos h (eq1093 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1025 r) rfl
  let h24 := pos h (eq1026 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1113 r) rfl
  let h30 := pos h (eq1114 r) rfl
  let h31 := pos h (eq343 r) rfl
  let h32 := pos h (eq344 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq353 r) rfl
  let h39 := pos h (eq354 r) rfl
  let h40 := pos h (eq620 r) rfl
  let h41 := pos h (eq621 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 1 3 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_7_8_up r 3 h9 h10 h11 h12)
    (cut1_8_z_7p r 8 h13 h14 h15 h16)
    (cut3_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut3_7_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_8_z_7p r 1 h27 h28 h29 h30)
    (cut7_1_z_8p r 3 h31 h32)
    (cut7_3_z_up r 3 1 h33 h34 h35)
    (cut7_8_z_up r 3 7 h36 h37)
    (cut8_1_z_up r 7 8 h38 h39)
    (cut8_3_z_up r 7 1 h40 h41)
    (cut8_7_z_up r 7 3 h42 h43)

theorem seed14331 (r : Model) : Yes (asgn r) (seeds 14331) :=
  moveClause r 14331 (sparseMask 0x55023a023c023e0240024402aa02ae02d4043404360438043a043e04c004c204c404ea07d607d807da07de07fe0800080208040806085609050918091a091e092009340936093a093c0966096809f90b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq1004 r) rfl
  let h10 := pos h (eq1005 r) rfl
  let h11 := pos h (eq1006 r) rfl
  let h12 := pos h (eq1008 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1166 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq289 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1025 r) rfl
  let h24 := pos h (eq1026 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq1179 r) rfl
  let h28 := pos h (eq1180 r) rfl
  let h29 := pos h (eq1182 r) rfl
  let h30 := pos h (eq1183 r) rfl
  let h31 := pos h (eq342 r) rfl
  let h32 := pos h (eq344 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq363 r) rfl
  let h39 := pos h (eq630 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 1 3 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_7_9_up r 3 h9 h10 h11 h12)
    (cut1_9_z_7p r 9 h13 h14 h15 h16)
    (cut3_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut3_7_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_9_z_7p r 1 h27 h28 h29 h30)
    (cut7_1_z_9p r 3 h31 h32)
    (cut7_3_z_up r 3 1 h33 h34 h35)
    (cut7_9_z_up r 3 7 h36 h37)
    (cut9_1_z_up r 7 9 h38)
    (cut9_3_z_up r 7 1 h39)
    (cut9_7_z_up r 7 3 h40)

theorem seed14332 (r : Model) : Yes (asgn r) (seeds 14332) :=
  moveClause r 14332 (sparseMask 0x5f023a023c023e0240024202aa02ac043404360438043a043c04c004c204c407d607d807da07dc07fe080008020804080609790988098a098e099009a009a209a609a809ca09cc09f90b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq543 r) rfl
  let h9 := pos h (eq1004 r) rfl
  let h10 := pos h (eq1005 r) rfl
  let h11 := pos h (eq1006 r) rfl
  let h12 := pos h (eq1007 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq289 r) rfl
  let h21 := pos h (eq290 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1025 r) rfl
  let h24 := pos h (eq1026 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1234 r) rfl
  let h29 := pos h (eq1236 r) rfl
  let h30 := pos h (eq1237 r) rfl
  let h31 := pos h (eq342 r) rfl
  let h32 := pos h (eq343 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 1 3 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_7_10_up r 3 h9 h10 h11 h12)
    (cut1_10_z_7p r 10 h13 h14 h15 h16)
    (cut3_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut3_7_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_10_z_7p r 1 h27 h28 h29 h30)
    (cut7_1_z_10p r 3 h31 h32)
    (cut7_3_z_up r 3 1 h33 h34 h35)
    (cut7_10_z_up r 3 7 h36 h37)
    (cut10_1_z_up r 7 10)
    (cut10_3_z_up r 7 1)
    (cut10_7_z_up r 7 3)

theorem seed14333 (r : Model) : Yes (asgn r) (seeds 14333) :=
  moveClause r 14333 (sparseMask 0x41023a023c02400242024402ac02ae02c002c204340436043a043c043e04c204c404d604d807bb07d607d807dc07de07fe0800080408060848084a08860888088c088e08aa08ac08ae08b008b208ec08ee09f90b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq1092 r) rfl
  let h10 := pos h (eq1093 r) rfl
  let h11 := pos h (eq1095 r) rfl
  let h12 := pos h (eq1096 r) rfl
  let h13 := pos h (eq1004 r) rfl
  let h14 := pos h (eq1005 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq1024 r) rfl
  let h28 := pos h (eq1025 r) rfl
  let h29 := pos h (eq1027 r) rfl
  let h30 := pos h (eq1028 r) rfl
  let h31 := pos h (eq353 r) rfl
  let h32 := pos h (eq354 r) rfl
  let h33 := pos h (eq620 r) rfl
  let h34 := pos h (eq621 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq343 r) rfl
  let h38 := pos h (eq344 r) rfl
  let h39 := pos h (eq610 r) rfl
  let h40 := pos h (eq611 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 1 3 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_3_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_8_7_up r 3 h9 h10 h11 h12)
    (cut1_7_z_8p r 7 h13 h14 h15 h16)
    (cut3_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_7_z_8p r 1 h27 h28 h29 h30)
    (cut8_1_z_up r 3 7 h31 h32)
    (cut8_3_z_up r 3 1 h33 h34)
    (cut8_7_z_up r 3 8 h35 h36)
    (cut7_1_8_up r 7 h37 h38)
    (cut7_3_8_up r 1 h39 h40)
    (cut7_8_z_up r 8 3 h41 h42)

theorem seed14334 (r : Model) : Yes (asgn r) (seeds 14334) :=
  moveClause r 14334 (sparseMask 0x55023a023c023e0240024402c202d4043404360438043a043e04d604d804ea08860888088a088e08aa08ac08ae08b008b208f609090918091a091c0920093409360938093c096e09f90b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq1092 r) rfl
  let h10 := pos h (eq1093 r) rfl
  let h11 := pos h (eq1094 r) rfl
  let h12 := pos h (eq1096 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1166 r) rfl
  let h15 := pos h (eq1167 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq289 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq1179 r) rfl
  let h28 := pos h (eq1180 r) rfl
  let h29 := pos h (eq1181 r) rfl
  let h30 := pos h (eq1183 r) rfl
  let h31 := pos h (eq354 r) rfl
  let h32 := pos h (eq620 r) rfl
  let h33 := pos h (eq621 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq363 r) rfl
  let h36 := pos h (eq630 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 1 3 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_8_9_up r 3 h9 h10 h11 h12)
    (cut1_9_z_8p r 9 h13 h14 h15 h16)
    (cut3_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_9_z_8p r 1 h27 h28 h29 h30)
    (cut8_1_z_9p r 3 h31)
    (cut8_3_z_up r 3 1 h32 h33)
    (cut8_9_z_up r 3 8 h34)
    (cut9_1_z_up r 8 9 h35)
    (cut9_3_z_up r 8 1 h36)
    (cut9_8_z_up r 8 3 h37)

theorem seed14335 (r : Model) : Yes (asgn r) (seeds 14335) :=
  moveClause r 14335 (sparseMask 0x5f023a023c023e0240024202c0043404360438043a043c04d604d808860888088a088c08aa08ac08ae08b008b2097d0988098a098c099009a009a209a409a809d009f90b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq543 r) rfl
  let h9 := pos h (eq1092 r) rfl
  let h10 := pos h (eq1093 r) rfl
  let h11 := pos h (eq1094 r) rfl
  let h12 := pos h (eq1095 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1223 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq289 r) rfl
  let h21 := pos h (eq290 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1234 r) rfl
  let h29 := pos h (eq1235 r) rfl
  let h30 := pos h (eq1237 r) rfl
  let h31 := pos h (eq353 r) rfl
  let h32 := pos h (eq620 r) rfl
  let h33 := pos h (eq621 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 1 3 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_8_10_up r 3 h9 h10 h11 h12)
    (cut1_10_z_8p r 10 h13 h14 h15 h16)
    (cut3_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_10_z_8p r 1 h27 h28 h29 h30)
    (cut8_1_z_10p r 3 h31)
    (cut8_3_z_up r 3 1 h32 h33)
    (cut8_10_z_up r 3 8 h34)
    (cut10_1_z_up r 8 10)
    (cut10_3_z_up r 8 1)
    (cut10_8_z_up r 8 3)

theorem seed14336 (r : Model) : Yes (asgn r) (seeds 14336) :=
  moveClause r 14336 (sparseMask 0x37023a023e02400242024402920294029802d404340438043a043c043e04a804aa04ae04ea06f90710071207140718073c073e07400744079e0918091c091e0920093409360938093a093c095c095e096009f90b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq541 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq1165 r) rfl
  let h10 := pos h (eq1167 r) rfl
  let h11 := pos h (eq1168 r) rfl
  let h12 := pos h (eq1169 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq288 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq927 r) rfl
  let h28 := pos h (eq928 r) rfl
  let h29 := pos h (eq929 r) rfl
  let h30 := pos h (eq931 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq333 r) rfl
  let h37 := pos h (eq597 r) rfl
  let h38 := pos h (eq598 r) rfl
  let h39 := pos h (eq600 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 1 3 9 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_3_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_9_6_up r 3 h9 h10 h11 h12)
    (cut1_6_z_9p r 6 h13 h14 h15 h16)
    (cut3_1_z_6p r 1 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_6_z_9p r 1 h27 h28 h29 h30)
    (cut9_1_z_up r 3 6 h31)
    (cut9_3_z_up r 3 1 h32)
    (cut9_6_z_up r 3 9 h33)
    (cut6_1_9_up r 6 h34 h35 h36)
    (cut6_3_9_up r 1 h37 h38 h39)
    (cut6_9_z_up r 9 3 h40 h41 h42)

theorem seed14337 (r : Model) : Yes (asgn r) (seeds 14337) :=
  moveClause r 14337 (sparseMask 0x41023a023c02400242024402aa02ae02d404340436043a043c043e04c004c404ea07c107d607d807da07de07fe08000802080608560918091a091e0920093409360938093a093c0966096809f90b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq1165 r) rfl
  let h10 := pos h (eq1166 r) rfl
  let h11 := pos h (eq1168 r) rfl
  let h12 := pos h (eq1169 r) rfl
  let h13 := pos h (eq1004 r) rfl
  let h14 := pos h (eq1005 r) rfl
  let h15 := pos h (eq1006 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq1024 r) rfl
  let h28 := pos h (eq1025 r) rfl
  let h29 := pos h (eq1026 r) rfl
  let h30 := pos h (eq1028 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq342 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq609 r) rfl
  let h37 := pos h (eq611 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 1 3 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_3_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_9_7_up r 3 h9 h10 h11 h12)
    (cut1_7_z_9p r 7 h13 h14 h15 h16)
    (cut3_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_7_z_9p r 1 h27 h28 h29 h30)
    (cut9_1_z_up r 3 7 h31)
    (cut9_3_z_up r 3 1 h32)
    (cut9_7_z_up r 3 9 h33)
    (cut7_1_9_up r 7 h34 h35)
    (cut7_3_9_up r 1 h36 h37)
    (cut7_9_z_up r 9 3 h38 h39)

theorem seed14338 (r : Model) : Yes (asgn r) (seeds 14338) :=
  moveClause r 14338 (sparseMask 0x4b023a023c023e0242024402c202d4043404360438043c043e04d804ea087308860888088a088e08aa08ac08ae08b208f60918091a091c0920093409360938093a093c096e09f90b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq1165 r) rfl
  let h10 := pos h (eq1166 r) rfl
  let h11 := pos h (eq1167 r) rfl
  let h12 := pos h (eq1169 r) rfl
  let h13 := pos h (eq1092 r) rfl
  let h14 := pos h (eq1093 r) rfl
  let h15 := pos h (eq1094 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1112 r) rfl
  let h30 := pos h (eq1114 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq621 r) rfl
  let h36 := pos h (eq1208 r) rfl
  fourTest r.q 1 3 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_3_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_9_8_up r 3 h9 h10 h11 h12)
    (cut1_8_z_9p r 8 h13 h14 h15 h16)
    (cut3_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_8_z_9p r 1 h27 h28 h29 h30)
    (cut9_1_z_up r 3 8 h31)
    (cut9_3_z_up r 3 1 h32)
    (cut9_8_z_up r 3 9 h33)
    (cut8_1_9_up r 8 h34)
    (cut8_3_9_up r 1 h35)
    (cut8_9_z_up r 9 3 h36)

theorem seed14339 (r : Model) : Yes (asgn r) (seeds 14339) :=
  moveClause r 14339 (sparseMask 0x5f023a023c023e02400242043404360438043a043c04ea0918091a091c091e093409360938093a093c09810988098a098c098e09a009a209a409a609f90b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq543 r) rfl
  let h9 := pos h (eq1165 r) rfl
  let h10 := pos h (eq1166 r) rfl
  let h11 := pos h (eq1167 r) rfl
  let h12 := pos h (eq1168 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1223 r) rfl
  let h16 := pos h (eq1224 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq289 r) rfl
  let h21 := pos h (eq290 r) rfl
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
  fourTest r.q 1 3 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_3_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_9_10_up r 3 h9 h10 h11 h12)
    (cut1_10_z_9p r 10 h13 h14 h15 h16)
    (cut3_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_10_z_9p r 1 h27 h28 h29 h30)
    (cut9_1_z_10p r 3)
    (cut9_3_z_up r 3 1 h31)
    (cut9_10_z_up r 3 9)
    (cut10_1_z_up r 9 10)
    (cut10_3_z_up r 9 1)
    (cut10_9_z_up r 9 3)

theorem seed14340 (r : Model) : Yes (asgn r) (seeds 14340) :=
  moveClause r 14340 (sparseMask 0x37023a023e02400242024402920294029604340438043a043c043e04a804aa04ac06ff0710071207140716073c073e074007420988098c098e099009a009a209a409a609a809c209c409c609f90b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq541 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq1221 r) rfl
  let h10 := pos h (eq1223 r) rfl
  let h11 := pos h (eq1224 r) rfl
  let h12 := pos h (eq1225 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq908 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq288 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  let h26 := pos h (eq1237 r) rfl
  let h27 := pos h (eq927 r) rfl
  let h28 := pos h (eq928 r) rfl
  let h29 := pos h (eq929 r) rfl
  let h30 := pos h (eq930 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq331 r) rfl
  let h33 := pos h (eq332 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 1 3 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_3_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_10_6_up r 3 h9 h10 h11 h12)
    (cut1_6_z_10p r 6 h13 h14 h15 h16)
    (cut3_1_z_6p r 1 h17 h18 h19 h20 h21)
    (cut3_10_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_6_z_10p r 1 h27 h28 h29 h30)
    (cut10_1_z_up r 3 6)
    (cut10_3_z_up r 3 1)
    (cut10_6_z_up r 3 10)
    (cut6_1_10_up r 6 h31 h32 h33)
    (cut6_3_10_up r 1 h34 h35 h36)
    (cut6_10_z_up r 10 3 h37 h38 h39)

theorem seed14341 (r : Model) : Yes (asgn r) (seeds 14341) :=
  moveClause r 14341 (sparseMask 0x41023a023c02400242024402aa02ac04340436043a043c043e04c004c207c707d607d807da07dc07fe0800080208040988098a098e099009a009a209a409a609a809ca09cc09f90b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq542 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq1221 r) rfl
  let h10 := pos h (eq1222 r) rfl
  let h11 := pos h (eq1224 r) rfl
  let h12 := pos h (eq1225 r) rfl
  let h13 := pos h (eq1004 r) rfl
  let h14 := pos h (eq1005 r) rfl
  let h15 := pos h (eq1006 r) rfl
  let h16 := pos h (eq1007 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq289 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  let h26 := pos h (eq1237 r) rfl
  let h27 := pos h (eq1024 r) rfl
  let h28 := pos h (eq1025 r) rfl
  let h29 := pos h (eq1026 r) rfl
  let h30 := pos h (eq1027 r) rfl
  let h31 := pos h (eq342 r) rfl
  let h32 := pos h (eq343 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 1 3 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_3_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_10_7_up r 3 h9 h10 h11 h12)
    (cut1_7_z_10p r 7 h13 h14 h15 h16)
    (cut3_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut3_10_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_7_z_10p r 1 h27 h28 h29 h30)
    (cut10_1_z_up r 3 7)
    (cut10_3_z_up r 3 1)
    (cut10_7_z_up r 3 10)
    (cut7_1_10_up r 7 h31 h32)
    (cut7_3_10_up r 1 h33 h34)
    (cut7_10_z_up r 10 3 h35 h36)

theorem seed14342 (r : Model) : Yes (asgn r) (seeds 14342) :=
  moveClause r 14342 (sparseMask 0x4b023a023c023e0242024402c0043404360438043c043e04d6087908860888088a088c08aa08ac08ae08b00988098a098c099009a009a209a409a609a809d009f90b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq543 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq1221 r) rfl
  let h10 := pos h (eq1222 r) rfl
  let h11 := pos h (eq1223 r) rfl
  let h12 := pos h (eq1225 r) rfl
  let h13 := pos h (eq1092 r) rfl
  let h14 := pos h (eq1093 r) rfl
  let h15 := pos h (eq1094 r) rfl
  let h16 := pos h (eq1095 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq290 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  let h26 := pos h (eq1237 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1112 r) rfl
  let h30 := pos h (eq1113 r) rfl
  let h31 := pos h (eq353 r) rfl
  let h32 := pos h (eq620 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 1 3 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_3_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_10_8_up r 3 h9 h10 h11 h12)
    (cut1_8_z_10p r 8 h13 h14 h15 h16)
    (cut3_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut3_10_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_8_z_10p r 1 h27 h28 h29 h30)
    (cut10_1_z_up r 3 8)
    (cut10_3_z_up r 3 1)
    (cut10_8_z_up r 3 10)
    (cut8_1_10_up r 8 h31)
    (cut8_3_10_up r 1 h32)
    (cut8_10_z_up r 10 3 h33)

theorem seed14343 (r : Model) : Yes (asgn r) (seeds 14343) :=
  moveClause r 14343 (sparseMask 0x55023a023c023e02400244043404360438043a043e090f0918091a091c091e093409360938093a0988098a098c098e09a009a209a409a609a809f90b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1278 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq539 r) rfl
  let h5 := pos h (eq540 r) rfl
  let h6 := pos h (eq541 r) rfl
  let h7 := pos h (eq542 r) rfl
  let h8 := pos h (eq544 r) rfl
  let h9 := pos h (eq1221 r) rfl
  let h10 := pos h (eq1222 r) rfl
  let h11 := pos h (eq1223 r) rfl
  let h12 := pos h (eq1224 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1166 r) rfl
  let h15 := pos h (eq1167 r) rfl
  let h16 := pos h (eq1168 r) rfl
  let h17 := pos h (eq286 r) rfl
  let h18 := pos h (eq287 r) rfl
  let h19 := pos h (eq288 r) rfl
  let h20 := pos h (eq289 r) rfl
  let h21 := pos h (eq291 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  let h26 := pos h (eq1237 r) rfl
  let h27 := pos h (eq1179 r) rfl
  let h28 := pos h (eq1180 r) rfl
  let h29 := pos h (eq1181 r) rfl
  let h30 := pos h (eq1182 r) rfl
  fourTest r.q 1 3 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_3_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_10_9_up r 3 h9 h10 h11 h12)
    (cut1_9_z_10p r 9 h13 h14 h15 h16)
    (cut3_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut3_10_z_up r 1 3 h22 h23 h24 h25 h26)
    (cut3_9_z_10p r 1 h27 h28 h29 h30)
    (cut10_1_z_up r 3 9)
    (cut10_3_z_up r 3 1)
    (cut10_9_z_up r 3 10)
    (cut9_1_10_up r 9)
    (cut9_3_10_up r 1)
    (cut9_10_z_up r 10 3)

theorem seed14344 (r : Model) : Yes (asgn r) (seeds 14344) :=
  moveClause r 14344 (sparseMask 0x2d0040004a0054005e006801020106010a010e0112011601340138013c0140014401e801ee01f401fa0200025e02600262026402660278027a027c027e0280050c05120518051e0524052a053e054005420544054605900592059405960598060c06120618061e0624063406360638063a063c067c067e06800682068409fd0a0d0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq672 r) rfl
  let h5 := pos h (eq673 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq33 r) rfl
  let h10 := pos h (eq38 r) rfl
  let h11 := pos h (eq43 r) rfl
  let h12 := pos h (eq48 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq797 r) rfl
  let h17 := pos h (eq798 r) rfl
  let h18 := pos h (eq799 r) rfl
  let h19 := pos h (eq304 r) rfl
  let h20 := pos h (eq305 r) rfl
  let h21 := pos h (eq306 r) rfl
  let h22 := pos h (eq307 r) rfl
  let h23 := pos h (eq308 r) rfl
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
  let h35 := pos h (eq245 r) rfl
  let h36 := pos h (eq248 r) rfl
  let h37 := pos h (eq251 r) rfl
  let h38 := pos h (eq254 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq317 r) rfl
  let h52 := pos h (eq318 r) rfl
  let h53 := pos h (eq319 r) rfl
  let h54 := pos h (eq320 r) rfl
  let h55 := pos h (eq321 r) rfl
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
  fourTest r.q 1 4 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_5_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_5_up r 4 h9 h10 h11 h12 h13)
    (cut1_5_z_up r 5 0 h14 h15 h16 h17 h18)
    (cut4_1_z_5p r 1 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_5_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_5p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut0_5_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut5_1_z_up r 0 5 h51 h52 h53 h54 h55)
    (cut5_4_z_up r 0 1 h56 h57 h58 h59 h60)
    (cut5_0_z_up r 0 4 h61 h62 h63 h64 h65)

theorem seed14345 (r : Model) : Yes (asgn r) (seeds 14345) :=
  moveClause r 14345 (sparseMask 0x360037004a0054005e006801020106010a010e01120116016001640168016c01e201ee01f401fa0200025c02600262026402660292029402960298050c05120518051e0524052a053c054005420544054605aa05ac05ae05b006ea06f006f606fc0702071007120714071607180752075407560758075a09fd0a0d0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq673 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq38 r) rfl
  let h11 := pos h (eq43 r) rfl
  let h12 := pos h (eq48 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq905 r) rfl
  let h15 := pos h (eq906 r) rfl
  let h16 := pos h (eq907 r) rfl
  let h17 := pos h (eq908 r) rfl
  let h18 := pos h (eq909 r) rfl
  let h19 := pos h (eq303 r) rfl
  let h20 := pos h (eq305 r) rfl
  let h21 := pos h (eq306 r) rfl
  let h22 := pos h (eq307 r) rfl
  let h23 := pos h (eq308 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq248 r) rfl
  let h37 := pos h (eq251 r) rfl
  let h38 := pos h (eq254 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  let h55 := pos h (eq726 r) rfl
  let h56 := pos h (eq727 r) rfl
  let h57 := pos h (eq728 r) rfl
  let h58 := pos h (eq729 r) rfl
  let h59 := pos h (eq177 r) rfl
  let h60 := pos h (eq179 r) rfl
  let h61 := pos h (eq181 r) rfl
  let h62 := pos h (eq183 r) rfl
  fourTest r.q 1 4 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_6_up r 4 h9 h10 h11 h12 h13)
    (cut1_6_z_up r 6 0 h14 h15 h16 h17 h18)
    (cut4_1_z_6p r 1 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_6_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_6p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut0_6_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut6_1_z_up r 0 6 h51 h52 h53 h54)
    (cut6_4_z_up r 0 1 h55 h56 h57 h58)
    (cut6_0_z_up r 0 4 h59 h60 h61 h62)

theorem seed14346 (r : Model) : Yes (asgn r) (seeds 14346) :=
  moveClause r 14346 (sparseMask 0x36004000410054005e006801020106010a010e011201160186018a018e01e201e801f401fa0200025c025e02620264026602aa02ac02ae050c05120518051e0524052a053c053e05420544054605c205c405c607b407b807be07c407ca07d607d807da07dc07de0812081408160818081a09fd0a0d0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq33 r) rfl
  let h11 := pos h (eq43 r) rfl
  let h12 := pos h (eq48 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq1004 r) rfl
  let h15 := pos h (eq1005 r) rfl
  let h16 := pos h (eq1006 r) rfl
  let h17 := pos h (eq1007 r) rfl
  let h18 := pos h (eq1008 r) rfl
  let h19 := pos h (eq303 r) rfl
  let h20 := pos h (eq304 r) rfl
  let h21 := pos h (eq306 r) rfl
  let h22 := pos h (eq307 r) rfl
  let h23 := pos h (eq308 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq245 r) rfl
  let h37 := pos h (eq251 r) rfl
  let h38 := pos h (eq254 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq342 r) rfl
  let h52 := pos h (eq343 r) rfl
  let h53 := pos h (eq344 r) rfl
  let h54 := pos h (eq738 r) rfl
  let h55 := pos h (eq739 r) rfl
  let h56 := pos h (eq740 r) rfl
  let h57 := pos h (eq196 r) rfl
  let h58 := pos h (eq198 r) rfl
  let h59 := pos h (eq200 r) rfl
  fourTest r.q 1 4 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_7_up r 4 h9 h10 h11 h12 h13)
    (cut1_7_z_up r 7 0 h14 h15 h16 h17 h18)
    (cut4_1_z_7p r 1 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_7_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_7p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut0_7_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut7_1_z_up r 0 7 h51 h52 h53)
    (cut7_4_z_up r 0 1 h54 h55 h56)
    (cut7_0_z_up r 0 4 h57 h58 h59)

theorem seed14347 (r : Model) : Yes (asgn r) (seeds 14347) :=
  moveClause r 14347 (sparseMask 0x360040004a004b005e006801020106010a010e0112011601a601aa01e201e801ee01fa0200025c025e02600264026602c002c2050c05120518051e0524052a053c053e05400544054605d805da0868086c08700876087c08860888088a088c088e08bc08be08c008c208c409fd0a0d0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq33 r) rfl
  let h11 := pos h (eq38 r) rfl
  let h12 := pos h (eq48 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq1092 r) rfl
  let h15 := pos h (eq1093 r) rfl
  let h16 := pos h (eq1094 r) rfl
  let h17 := pos h (eq1095 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq303 r) rfl
  let h20 := pos h (eq304 r) rfl
  let h21 := pos h (eq305 r) rfl
  let h22 := pos h (eq307 r) rfl
  let h23 := pos h (eq308 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq245 r) rfl
  let h37 := pos h (eq248 r) rfl
  let h38 := pos h (eq254 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq353 r) rfl
  let h52 := pos h (eq354 r) rfl
  let h53 := pos h (eq749 r) rfl
  let h54 := pos h (eq750 r) rfl
  let h55 := pos h (eq212 r) rfl
  let h56 := pos h (eq214 r) rfl
  fourTest r.q 1 4 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_8_up r 4 h9 h10 h11 h12 h13)
    (cut1_8_z_up r 8 0 h14 h15 h16 h17 h18)
    (cut4_1_z_8p r 1 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_8_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_8p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut0_8_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut8_1_z_up r 0 8 h51 h52)
    (cut8_4_z_up r 0 1 h53 h54)
    (cut8_0_z_up r 0 4 h55 h56)

theorem seed14348 (r : Model) : Yes (asgn r) (seeds 14348) :=
  moveClause r 14348 (sparseMask 0x360040004a00540055006801020106010a010e0112011601c001e201e801ee01f40200025c025e02600262026602d4050c05120518051e0524052a053c053e05400542054605ec090009040908090c09120918091a091c091e09200942094409460948094a09fd0a0d0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq33 r) rfl
  let h11 := pos h (eq38 r) rfl
  let h12 := pos h (eq43 r) rfl
  let h13 := pos h (eq53 r) rfl
  let h14 := pos h (eq1165 r) rfl
  let h15 := pos h (eq1166 r) rfl
  let h16 := pos h (eq1167 r) rfl
  let h17 := pos h (eq1168 r) rfl
  let h18 := pos h (eq1169 r) rfl
  let h19 := pos h (eq303 r) rfl
  let h20 := pos h (eq304 r) rfl
  let h21 := pos h (eq305 r) rfl
  let h22 := pos h (eq306 r) rfl
  let h23 := pos h (eq308 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq245 r) rfl
  let h37 := pos h (eq248 r) rfl
  let h38 := pos h (eq251 r) rfl
  let h39 := pos h (eq257 r) rfl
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
  let h51 := pos h (eq363 r) rfl
  let h52 := pos h (eq759 r) rfl
  let h53 := pos h (eq225 r) rfl
  fourTest r.q 1 4 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_9_up r 4 h9 h10 h11 h12 h13)
    (cut1_9_z_up r 9 0 h14 h15 h16 h17 h18)
    (cut4_1_z_9p r 1 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_9_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_9p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut0_9_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut9_1_z_up r 0 9 h51)
    (cut9_4_z_up r 0 1 h52)
    (cut9_0_z_up r 0 4 h53)

theorem seed14349 (r : Model) : Yes (asgn r) (seeds 14349) :=
  moveClause r 14349 (sparseMask 0x360040004a0054005e005f01020106010a010e0112011601e201e801ee01f401fa025c025e026002620264050c05120518051e0524052a053c053e05400542054409740978097c098009840988098a098c098e099009ac09ae09b009b209b409fd0a0d0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq675 r) rfl
  let h9 := pos h (eq28 r) rfl
  let h10 := pos h (eq33 r) rfl
  let h11 := pos h (eq38 r) rfl
  let h12 := pos h (eq43 r) rfl
  let h13 := pos h (eq48 r) rfl
  let h14 := pos h (eq1221 r) rfl
  let h15 := pos h (eq1222 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq303 r) rfl
  let h20 := pos h (eq304 r) rfl
  let h21 := pos h (eq305 r) rfl
  let h22 := pos h (eq306 r) rfl
  let h23 := pos h (eq307 r) rfl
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
  let h35 := pos h (eq242 r) rfl
  let h36 := pos h (eq245 r) rfl
  let h37 := pos h (eq248 r) rfl
  let h38 := pos h (eq251 r) rfl
  let h39 := pos h (eq254 r) rfl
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
  fourTest r.q 1 4 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_0_10_up r 4 h9 h10 h11 h12 h13)
    (cut1_10_z_up r 10 0 h14 h15 h16 h17 h18)
    (cut4_1_z_10p r 1 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_10_z_up r 1 0 h30 h31 h32 h33 h34)
    (cut0_1_z_10p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut0_10_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut10_1_z_up r 0 10)
    (cut10_4_z_up r 0 1)
    (cut10_0_z_up r 0 4)

theorem seed14350 (r : Model) : Yes (asgn r) (seeds 14350) :=
  moveClause r 14350 (sparseMask 0x370218021c021e02200222025c026002620264026602920294029602980326032a032c032e0330036a036c036e03700372037403a003a203a403a6053c05400542054405460558055a055c055e0560056205aa05ac05ae05b00710071207140716071807260728072a072c072e0752075407560758075a0a0d0a970b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq673 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq406 r) rfl
  let h11 := pos h (eq407 r) rfl
  let h12 := pos h (eq408 r) rfl
  let h13 := pos h (eq409 r) rfl
  let h14 := pos h (eq905 r) rfl
  let h15 := pos h (eq906 r) rfl
  let h16 := pos h (eq907 r) rfl
  let h17 := pos h (eq908 r) rfl
  let h18 := pos h (eq909 r) rfl
  let h19 := pos h (eq303 r) rfl
  let h20 := pos h (eq305 r) rfl
  let h21 := pos h (eq306 r) rfl
  let h22 := pos h (eq307 r) rfl
  let h23 := pos h (eq308 r) rfl
  let h24 := pos h (eq438 r) rfl
  let h25 := pos h (eq439 r) rfl
  let h26 := pos h (eq440 r) rfl
  let h27 := pos h (eq441 r) rfl
  let h28 := pos h (eq442 r) rfl
  let h29 := pos h (eq443 r) rfl
  let h30 := pos h (eq938 r) rfl
  let h31 := pos h (eq939 r) rfl
  let h32 := pos h (eq940 r) rfl
  let h33 := pos h (eq941 r) rfl
  let h34 := pos h (eq942 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq271 r) rfl
  let h37 := pos h (eq272 r) rfl
  let h38 := pos h (eq273 r) rfl
  let h39 := pos h (eq274 r) rfl
  let h40 := pos h (eq685 r) rfl
  let h41 := pos h (eq686 r) rfl
  let h42 := pos h (eq687 r) rfl
  let h43 := pos h (eq688 r) rfl
  let h44 := pos h (eq689 r) rfl
  let h45 := pos h (eq690 r) rfl
  let h46 := pos h (eq916 r) rfl
  let h47 := pos h (eq917 r) rfl
  let h48 := pos h (eq918 r) rfl
  let h49 := pos h (eq919 r) rfl
  let h50 := pos h (eq920 r) rfl
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  let h55 := pos h (eq726 r) rfl
  let h56 := pos h (eq727 r) rfl
  let h57 := pos h (eq728 r) rfl
  let h58 := pos h (eq729 r) rfl
  let h59 := pos h (eq465 r) rfl
  let h60 := pos h (eq466 r) rfl
  let h61 := pos h (eq467 r) rfl
  let h62 := pos h (eq468 r) rfl
  fourTest r.q 1 4 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_6_up r 4 h9 h10 h11 h12 h13)
    (cut1_6_z_up r 6 2 h14 h15 h16 h17 h18)
    (cut4_1_z_6p r 1 h19 h20 h21 h22 h23)
    (cut4_2_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_6_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_6p r 4 h35 h36 h37 h38 h39)
    (cut2_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut2_6_z_up r 4 2 h46 h47 h48 h49 h50)
    (cut6_1_z_up r 2 6 h51 h52 h53 h54)
    (cut6_4_z_up r 2 1 h55 h56 h57 h58)
    (cut6_2_z_up r 2 4 h59 h60 h61 h62)

theorem seed14351 (r : Model) : Yes (asgn r) (seeds 14351) :=
  moveClause r 14351 (sparseMask 0x410218021a021e02200222025c025e02620264026602aa02ac02ae03260328032c032e0330036a036c036e03700372037403b803ba03bc053c053e0542054405460558055a055c055e0560056205c205c405c607d607d807da07dc07de07ea07ec07ee07f007f20812081408160818081a0a0d0aa10b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq405 r) rfl
  let h11 := pos h (eq407 r) rfl
  let h12 := pos h (eq408 r) rfl
  let h13 := pos h (eq409 r) rfl
  let h14 := pos h (eq1004 r) rfl
  let h15 := pos h (eq1005 r) rfl
  let h16 := pos h (eq1006 r) rfl
  let h17 := pos h (eq1007 r) rfl
  let h18 := pos h (eq1008 r) rfl
  let h19 := pos h (eq303 r) rfl
  let h20 := pos h (eq304 r) rfl
  let h21 := pos h (eq306 r) rfl
  let h22 := pos h (eq307 r) rfl
  let h23 := pos h (eq308 r) rfl
  let h24 := pos h (eq438 r) rfl
  let h25 := pos h (eq439 r) rfl
  let h26 := pos h (eq440 r) rfl
  let h27 := pos h (eq441 r) rfl
  let h28 := pos h (eq442 r) rfl
  let h29 := pos h (eq443 r) rfl
  let h30 := pos h (eq1034 r) rfl
  let h31 := pos h (eq1035 r) rfl
  let h32 := pos h (eq1036 r) rfl
  let h33 := pos h (eq1037 r) rfl
  let h34 := pos h (eq1038 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq270 r) rfl
  let h37 := pos h (eq272 r) rfl
  let h38 := pos h (eq273 r) rfl
  let h39 := pos h (eq274 r) rfl
  let h40 := pos h (eq685 r) rfl
  let h41 := pos h (eq686 r) rfl
  let h42 := pos h (eq687 r) rfl
  let h43 := pos h (eq688 r) rfl
  let h44 := pos h (eq689 r) rfl
  let h45 := pos h (eq690 r) rfl
  let h46 := pos h (eq1014 r) rfl
  let h47 := pos h (eq1015 r) rfl
  let h48 := pos h (eq1016 r) rfl
  let h49 := pos h (eq1017 r) rfl
  let h50 := pos h (eq1018 r) rfl
  let h51 := pos h (eq342 r) rfl
  let h52 := pos h (eq343 r) rfl
  let h53 := pos h (eq344 r) rfl
  let h54 := pos h (eq738 r) rfl
  let h55 := pos h (eq739 r) rfl
  let h56 := pos h (eq740 r) rfl
  let h57 := pos h (eq477 r) rfl
  let h58 := pos h (eq478 r) rfl
  let h59 := pos h (eq479 r) rfl
  fourTest r.q 1 4 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_7_up r 4 h9 h10 h11 h12 h13)
    (cut1_7_z_up r 7 2 h14 h15 h16 h17 h18)
    (cut4_1_z_7p r 1 h19 h20 h21 h22 h23)
    (cut4_2_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_7_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_7p r 4 h35 h36 h37 h38 h39)
    (cut2_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut2_7_z_up r 4 2 h46 h47 h48 h49 h50)
    (cut7_1_z_up r 2 7 h51 h52 h53)
    (cut7_4_z_up r 2 1 h54 h55 h56)
    (cut7_2_z_up r 2 4 h57 h58 h59)

theorem seed14352 (r : Model) : Yes (asgn r) (seeds 14352) :=
  moveClause r 14352 (sparseMask 0x4b0218021a021c02200222025c025e02600264026602c002c203260328032a032e0330036a036c036e03700372037403ce03d0053c053e0540054405460558055a055c055e0560056205d805da08860888088a088c088e0898089a089c089e08a008bc08be08c008c208c40a0d0aa90b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq405 r) rfl
  let h11 := pos h (eq406 r) rfl
  let h12 := pos h (eq408 r) rfl
  let h13 := pos h (eq409 r) rfl
  let h14 := pos h (eq1092 r) rfl
  let h15 := pos h (eq1093 r) rfl
  let h16 := pos h (eq1094 r) rfl
  let h17 := pos h (eq1095 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq303 r) rfl
  let h20 := pos h (eq304 r) rfl
  let h21 := pos h (eq305 r) rfl
  let h22 := pos h (eq307 r) rfl
  let h23 := pos h (eq308 r) rfl
  let h24 := pos h (eq438 r) rfl
  let h25 := pos h (eq439 r) rfl
  let h26 := pos h (eq440 r) rfl
  let h27 := pos h (eq441 r) rfl
  let h28 := pos h (eq442 r) rfl
  let h29 := pos h (eq443 r) rfl
  let h30 := pos h (eq1119 r) rfl
  let h31 := pos h (eq1120 r) rfl
  let h32 := pos h (eq1121 r) rfl
  let h33 := pos h (eq1122 r) rfl
  let h34 := pos h (eq1123 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq270 r) rfl
  let h37 := pos h (eq271 r) rfl
  let h38 := pos h (eq273 r) rfl
  let h39 := pos h (eq274 r) rfl
  let h40 := pos h (eq685 r) rfl
  let h41 := pos h (eq686 r) rfl
  let h42 := pos h (eq687 r) rfl
  let h43 := pos h (eq688 r) rfl
  let h44 := pos h (eq689 r) rfl
  let h45 := pos h (eq690 r) rfl
  let h46 := pos h (eq1101 r) rfl
  let h47 := pos h (eq1102 r) rfl
  let h48 := pos h (eq1103 r) rfl
  let h49 := pos h (eq1104 r) rfl
  let h50 := pos h (eq1105 r) rfl
  let h51 := pos h (eq353 r) rfl
  let h52 := pos h (eq354 r) rfl
  let h53 := pos h (eq749 r) rfl
  let h54 := pos h (eq750 r) rfl
  let h55 := pos h (eq488 r) rfl
  let h56 := pos h (eq489 r) rfl
  fourTest r.q 1 4 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_8_up r 4 h9 h10 h11 h12 h13)
    (cut1_8_z_up r 8 2 h14 h15 h16 h17 h18)
    (cut4_1_z_8p r 1 h19 h20 h21 h22 h23)
    (cut4_2_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_8_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_8p r 4 h35 h36 h37 h38 h39)
    (cut2_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut2_8_z_up r 4 2 h46 h47 h48 h49 h50)
    (cut8_1_z_up r 2 8 h51 h52)
    (cut8_4_z_up r 2 1 h53 h54)
    (cut8_2_z_up r 2 4 h55 h56)

theorem seed14353 (r : Model) : Yes (asgn r) (seeds 14353) :=
  moveClause r 14353 (sparseMask 0x550218021a021c021e0222025c025e02600262026602d403260328032a032c0330036a036c036e03700372037403e2053c053e0540054205460558055a055c055e0560056205ec0918091a091c091e092009260928092a092c092e0942094409460948094a0a0d0aaf0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq405 r) rfl
  let h11 := pos h (eq406 r) rfl
  let h12 := pos h (eq407 r) rfl
  let h13 := pos h (eq409 r) rfl
  let h14 := pos h (eq1165 r) rfl
  let h15 := pos h (eq1166 r) rfl
  let h16 := pos h (eq1167 r) rfl
  let h17 := pos h (eq1168 r) rfl
  let h18 := pos h (eq1169 r) rfl
  let h19 := pos h (eq303 r) rfl
  let h20 := pos h (eq304 r) rfl
  let h21 := pos h (eq305 r) rfl
  let h22 := pos h (eq306 r) rfl
  let h23 := pos h (eq308 r) rfl
  let h24 := pos h (eq438 r) rfl
  let h25 := pos h (eq439 r) rfl
  let h26 := pos h (eq440 r) rfl
  let h27 := pos h (eq441 r) rfl
  let h28 := pos h (eq442 r) rfl
  let h29 := pos h (eq443 r) rfl
  let h30 := pos h (eq1186 r) rfl
  let h31 := pos h (eq1187 r) rfl
  let h32 := pos h (eq1188 r) rfl
  let h33 := pos h (eq1189 r) rfl
  let h34 := pos h (eq1190 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq270 r) rfl
  let h37 := pos h (eq271 r) rfl
  let h38 := pos h (eq272 r) rfl
  let h39 := pos h (eq274 r) rfl
  let h40 := pos h (eq685 r) rfl
  let h41 := pos h (eq686 r) rfl
  let h42 := pos h (eq687 r) rfl
  let h43 := pos h (eq688 r) rfl
  let h44 := pos h (eq689 r) rfl
  let h45 := pos h (eq690 r) rfl
  let h46 := pos h (eq1172 r) rfl
  let h47 := pos h (eq1173 r) rfl
  let h48 := pos h (eq1174 r) rfl
  let h49 := pos h (eq1175 r) rfl
  let h50 := pos h (eq1176 r) rfl
  let h51 := pos h (eq363 r) rfl
  let h52 := pos h (eq759 r) rfl
  let h53 := pos h (eq498 r) rfl
  fourTest r.q 1 4 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_9_up r 4 h9 h10 h11 h12 h13)
    (cut1_9_z_up r 9 2 h14 h15 h16 h17 h18)
    (cut4_1_z_9p r 1 h19 h20 h21 h22 h23)
    (cut4_2_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_9_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_9p r 4 h35 h36 h37 h38 h39)
    (cut2_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut2_9_z_up r 4 2 h46 h47 h48 h49 h50)
    (cut9_1_z_up r 2 9 h51)
    (cut9_4_z_up r 2 1 h52)
    (cut9_2_z_up r 2 4 h53)

theorem seed14354 (r : Model) : Yes (asgn r) (seeds 14354) :=
  moveClause r 14354 (sparseMask 0x5f0218021a021c021e0220025c025e02600262026403260328032a032c032e036a036c036e037003720374053c053e0540054205440558055a055c055e056005620988098a098c098e0990099409960998099a099c09ac09ae09b009b209b40a0d0ab30b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq675 r) rfl
  let h9 := pos h (eq404 r) rfl
  let h10 := pos h (eq405 r) rfl
  let h11 := pos h (eq406 r) rfl
  let h12 := pos h (eq407 r) rfl
  let h13 := pos h (eq408 r) rfl
  let h14 := pos h (eq1221 r) rfl
  let h15 := pos h (eq1222 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq303 r) rfl
  let h20 := pos h (eq304 r) rfl
  let h21 := pos h (eq305 r) rfl
  let h22 := pos h (eq306 r) rfl
  let h23 := pos h (eq307 r) rfl
  let h24 := pos h (eq438 r) rfl
  let h25 := pos h (eq439 r) rfl
  let h26 := pos h (eq440 r) rfl
  let h27 := pos h (eq441 r) rfl
  let h28 := pos h (eq442 r) rfl
  let h29 := pos h (eq443 r) rfl
  let h30 := pos h (eq1239 r) rfl
  let h31 := pos h (eq1240 r) rfl
  let h32 := pos h (eq1241 r) rfl
  let h33 := pos h (eq1242 r) rfl
  let h34 := pos h (eq1243 r) rfl
  let h35 := pos h (eq269 r) rfl
  let h36 := pos h (eq270 r) rfl
  let h37 := pos h (eq271 r) rfl
  let h38 := pos h (eq272 r) rfl
  let h39 := pos h (eq273 r) rfl
  let h40 := pos h (eq685 r) rfl
  let h41 := pos h (eq686 r) rfl
  let h42 := pos h (eq687 r) rfl
  let h43 := pos h (eq688 r) rfl
  let h44 := pos h (eq689 r) rfl
  let h45 := pos h (eq690 r) rfl
  let h46 := pos h (eq1227 r) rfl
  let h47 := pos h (eq1228 r) rfl
  let h48 := pos h (eq1229 r) rfl
  let h49 := pos h (eq1230 r) rfl
  let h50 := pos h (eq1231 r) rfl
  fourTest r.q 1 4 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_2_10_up r 4 h9 h10 h11 h12 h13)
    (cut1_10_z_up r 10 2 h14 h15 h16 h17 h18)
    (cut4_1_z_10p r 1 h19 h20 h21 h22 h23)
    (cut4_2_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_10_z_up r 1 2 h30 h31 h32 h33 h34)
    (cut2_1_z_10p r 4 h35 h36 h37 h38 h39)
    (cut2_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut2_10_z_up r 4 2 h46 h47 h48 h49 h50)
    (cut10_1_z_up r 2 10)
    (cut10_4_z_up r 2 1)
    (cut10_2_z_up r 2 4)

theorem seed14355 (r : Model) : Yes (asgn r) (seeds 14355) :=
  moveClause r 14355 (sparseMask 0x2d023c023e024002420244025e02600262026402660278027a027c027e028004360438043a043c043e0472047404760478047a047c048e0490049204940496053e0540054205440546057405760578057a057c057e05900592059405960598063406360638063a063c066406660668066a066c067c067e0680068206840a0d0aed0b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq672 r) rfl
  let h5 := pos h (eq673 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq540 r) rfl
  let h10 := pos h (eq541 r) rfl
  let h11 := pos h (eq542 r) rfl
  let h12 := pos h (eq543 r) rfl
  let h13 := pos h (eq544 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq797 r) rfl
  let h17 := pos h (eq798 r) rfl
  let h18 := pos h (eq799 r) rfl
  let h19 := pos h (eq304 r) rfl
  let h20 := pos h (eq305 r) rfl
  let h21 := pos h (eq306 r) rfl
  let h22 := pos h (eq307 r) rfl
  let h23 := pos h (eq308 r) rfl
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
  let h35 := pos h (eq287 r) rfl
  let h36 := pos h (eq288 r) rfl
  let h37 := pos h (eq289 r) rfl
  let h38 := pos h (eq290 r) rfl
  let h39 := pos h (eq291 r) rfl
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
  let h51 := pos h (eq317 r) rfl
  let h52 := pos h (eq318 r) rfl
  let h53 := pos h (eq319 r) rfl
  let h54 := pos h (eq320 r) rfl
  let h55 := pos h (eq321 r) rfl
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
  fourTest r.q 1 4 3 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_5_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_5_up r 4 h9 h10 h11 h12 h13)
    (cut1_5_z_up r 5 3 h14 h15 h16 h17 h18)
    (cut4_1_z_5p r 1 h19 h20 h21 h22 h23)
    (cut4_3_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_5_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_5p r 4 h35 h36 h37 h38 h39)
    (cut3_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut3_5_z_up r 4 3 h46 h47 h48 h49 h50)
    (cut5_1_z_up r 3 5 h51 h52 h53 h54 h55)
    (cut5_4_z_up r 3 1 h56 h57 h58 h59 h60)
    (cut5_3_z_up r 3 4 h61 h62 h63 h64 h65)

theorem seed14356 (r : Model) : Yes (asgn r) (seeds 14356) :=
  moveClause r 14356 (sparseMask 0x41023a023c024002420244025c025e02620264026602aa02ac02ae04340436043a043c043e0472047404760478047a047c04c004c204c4053c053e054205440546057405760578057a057c057e05c205c405c607d607d807da07dc07de07fe08000802080408060812081408160818081a0a0d0b030b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq539 r) rfl
  let h10 := pos h (eq540 r) rfl
  let h11 := pos h (eq542 r) rfl
  let h12 := pos h (eq543 r) rfl
  let h13 := pos h (eq544 r) rfl
  let h14 := pos h (eq1004 r) rfl
  let h15 := pos h (eq1005 r) rfl
  let h16 := pos h (eq1006 r) rfl
  let h17 := pos h (eq1007 r) rfl
  let h18 := pos h (eq1008 r) rfl
  let h19 := pos h (eq303 r) rfl
  let h20 := pos h (eq304 r) rfl
  let h21 := pos h (eq306 r) rfl
  let h22 := pos h (eq307 r) rfl
  let h23 := pos h (eq308 r) rfl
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
  let h35 := pos h (eq286 r) rfl
  let h36 := pos h (eq287 r) rfl
  let h37 := pos h (eq289 r) rfl
  let h38 := pos h (eq290 r) rfl
  let h39 := pos h (eq291 r) rfl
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
  let h51 := pos h (eq342 r) rfl
  let h52 := pos h (eq343 r) rfl
  let h53 := pos h (eq344 r) rfl
  let h54 := pos h (eq738 r) rfl
  let h55 := pos h (eq739 r) rfl
  let h56 := pos h (eq740 r) rfl
  let h57 := pos h (eq609 r) rfl
  let h58 := pos h (eq610 r) rfl
  let h59 := pos h (eq611 r) rfl
  fourTest r.q 1 4 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_7_up r 4 h9 h10 h11 h12 h13)
    (cut1_7_z_up r 7 3 h14 h15 h16 h17 h18)
    (cut4_1_z_7p r 1 h19 h20 h21 h22 h23)
    (cut4_3_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_7_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_7p r 4 h35 h36 h37 h38 h39)
    (cut3_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut3_7_z_up r 4 3 h46 h47 h48 h49 h50)
    (cut7_1_z_up r 3 7 h51 h52 h53)
    (cut7_4_z_up r 3 1 h54 h55 h56)
    (cut7_3_z_up r 3 4 h57 h58 h59)

theorem seed14357 (r : Model) : Yes (asgn r) (seeds 14357) :=
  moveClause r 14357 (sparseMask 0x4b023a023c023e02420244025c025e02600264026602c002c2043404360438043c043e0472047404760478047a047c04d604d8053c053e054005440546057405760578057a057c057e05d805da08860888088a088c088e08aa08ac08ae08b008b208bc08be08c008c208c40a0d0b0b0b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq539 r) rfl
  let h10 := pos h (eq540 r) rfl
  let h11 := pos h (eq541 r) rfl
  let h12 := pos h (eq543 r) rfl
  let h13 := pos h (eq544 r) rfl
  let h14 := pos h (eq1092 r) rfl
  let h15 := pos h (eq1093 r) rfl
  let h16 := pos h (eq1094 r) rfl
  let h17 := pos h (eq1095 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq303 r) rfl
  let h20 := pos h (eq304 r) rfl
  let h21 := pos h (eq305 r) rfl
  let h22 := pos h (eq307 r) rfl
  let h23 := pos h (eq308 r) rfl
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
  let h35 := pos h (eq286 r) rfl
  let h36 := pos h (eq287 r) rfl
  let h37 := pos h (eq288 r) rfl
  let h38 := pos h (eq290 r) rfl
  let h39 := pos h (eq291 r) rfl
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
  let h51 := pos h (eq353 r) rfl
  let h52 := pos h (eq354 r) rfl
  let h53 := pos h (eq749 r) rfl
  let h54 := pos h (eq750 r) rfl
  let h55 := pos h (eq620 r) rfl
  let h56 := pos h (eq621 r) rfl
  fourTest r.q 1 4 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_8_up r 4 h9 h10 h11 h12 h13)
    (cut1_8_z_up r 8 3 h14 h15 h16 h17 h18)
    (cut4_1_z_8p r 1 h19 h20 h21 h22 h23)
    (cut4_3_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_8_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_8p r 4 h35 h36 h37 h38 h39)
    (cut3_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut3_8_z_up r 4 3 h46 h47 h48 h49 h50)
    (cut8_1_z_up r 3 8 h51 h52)
    (cut8_4_z_up r 3 1 h53 h54)
    (cut8_3_z_up r 3 4 h55 h56)

theorem seed14358 (r : Model) : Yes (asgn r) (seeds 14358) :=
  moveClause r 14358 (sparseMask 0x55023a023c023e02400244025c025e02600262026602d4043404360438043a043e0472047404760478047a047c04ea053c053e054005420546057405760578057a057c057e05ec0918091a091c091e0920093409360938093a093c0942094409460948094a0a0d0b110b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq539 r) rfl
  let h10 := pos h (eq540 r) rfl
  let h11 := pos h (eq541 r) rfl
  let h12 := pos h (eq542 r) rfl
  let h13 := pos h (eq544 r) rfl
  let h14 := pos h (eq1165 r) rfl
  let h15 := pos h (eq1166 r) rfl
  let h16 := pos h (eq1167 r) rfl
  let h17 := pos h (eq1168 r) rfl
  let h18 := pos h (eq1169 r) rfl
  let h19 := pos h (eq303 r) rfl
  let h20 := pos h (eq304 r) rfl
  let h21 := pos h (eq305 r) rfl
  let h22 := pos h (eq306 r) rfl
  let h23 := pos h (eq308 r) rfl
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
  let h35 := pos h (eq286 r) rfl
  let h36 := pos h (eq287 r) rfl
  let h37 := pos h (eq288 r) rfl
  let h38 := pos h (eq289 r) rfl
  let h39 := pos h (eq291 r) rfl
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
  let h51 := pos h (eq363 r) rfl
  let h52 := pos h (eq759 r) rfl
  let h53 := pos h (eq630 r) rfl
  fourTest r.q 1 4 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_9_up r 4 h9 h10 h11 h12 h13)
    (cut1_9_z_up r 9 3 h14 h15 h16 h17 h18)
    (cut4_1_z_9p r 1 h19 h20 h21 h22 h23)
    (cut4_3_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_9_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_9p r 4 h35 h36 h37 h38 h39)
    (cut3_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut3_9_z_up r 4 3 h46 h47 h48 h49 h50)
    (cut9_1_z_up r 3 9 h51)
    (cut9_4_z_up r 3 1 h52)
    (cut9_3_z_up r 3 4 h53)

theorem seed14359 (r : Model) : Yes (asgn r) (seeds 14359) :=
  moveClause r 14359 (sparseMask 0x5f023a023c023e02400242025c025e026002620264043404360438043a043c0472047404760478047a047c053c053e054005420544057405760578057a057c057e0988098a098c098e099009a009a209a409a609a809ac09ae09b009b209b40a0d0b150b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq675 r) rfl
  let h9 := pos h (eq539 r) rfl
  let h10 := pos h (eq540 r) rfl
  let h11 := pos h (eq541 r) rfl
  let h12 := pos h (eq542 r) rfl
  let h13 := pos h (eq543 r) rfl
  let h14 := pos h (eq1221 r) rfl
  let h15 := pos h (eq1222 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq303 r) rfl
  let h20 := pos h (eq304 r) rfl
  let h21 := pos h (eq305 r) rfl
  let h22 := pos h (eq306 r) rfl
  let h23 := pos h (eq307 r) rfl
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
  let h35 := pos h (eq286 r) rfl
  let h36 := pos h (eq287 r) rfl
  let h37 := pos h (eq288 r) rfl
  let h38 := pos h (eq289 r) rfl
  let h39 := pos h (eq290 r) rfl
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
  fourTest r.q 1 4 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_3_10_up r 4 h9 h10 h11 h12 h13)
    (cut1_10_z_up r 10 3 h14 h15 h16 h17 h18)
    (cut4_1_z_10p r 1 h19 h20 h21 h22 h23)
    (cut4_3_z_up r 1 4 h24 h25 h26 h27 h28 h29)
    (cut4_10_z_up r 1 3 h30 h31 h32 h33 h34)
    (cut3_1_z_10p r 4 h35 h36 h37 h38 h39)
    (cut3_4_z_up r 4 1 h40 h41 h42 h43 h44 h45)
    (cut3_10_z_up r 4 3 h46 h47 h48 h49 h50)
    (cut10_1_z_up r 3 10)
    (cut10_4_z_up r 3 1)
    (cut10_3_z_up r 3 4)

theorem seed14360 (r : Model) : Yes (asgn r) (seeds 14360) :=
  moveClause r 14360 (sparseMask 0x37025c0260026202640266027a027c027e02800292029402960298053c05400542054405460590059205940596059805aa05ac05ae05b006360638063a063c067c067e068006820684069406960698069a06e70712071407160718075407560758075a0768076a076c076e0a0d0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq673 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq796 r) rfl
  let h10 := pos h (eq797 r) rfl
  let h11 := pos h (eq798 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq305 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq831 r) rfl
  let h23 := pos h (eq832 r) rfl
  let h24 := pos h (eq833 r) rfl
  let h25 := pos h (eq834 r) rfl
  let h26 := pos h (eq835 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq942 r) rfl
  let h31 := pos h (eq318 r) rfl
  let h32 := pos h (eq319 r) rfl
  let h33 := pos h (eq320 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq713 r) rfl
  let h36 := pos h (eq714 r) rfl
  let h37 := pos h (eq715 r) rfl
  let h38 := pos h (eq716 r) rfl
  let h39 := pos h (eq717 r) rfl
  let h40 := pos h (eq949 r) rfl
  let h41 := pos h (eq950 r) rfl
  let h42 := pos h (eq951 r) rfl
  let h43 := pos h (eq952 r) rfl
  let h44 := pos h (eq330 r) rfl
  let h45 := pos h (eq331 r) rfl
  let h46 := pos h (eq332 r) rfl
  let h47 := pos h (eq333 r) rfl
  let h48 := pos h (eq726 r) rfl
  let h49 := pos h (eq727 r) rfl
  let h50 := pos h (eq728 r) rfl
  let h51 := pos h (eq729 r) rfl
  let h52 := pos h (eq843 r) rfl
  let h53 := pos h (eq844 r) rfl
  let h54 := pos h (eq845 r) rfl
  let h55 := pos h (eq846 r) rfl
  fourTest r.q 1 4 5 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_6_up r 4 h9 h10 h11 h12)
    (cut1_6_z_5p r 6 h13 h14 h15 h16)
    (cut4_1_z_6p r 1 h17 h18 h19 h20 h21)
    (cut4_5_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_6_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_6p r 4 h31 h32 h33 h34)
    (cut5_4_z_up r 4 1 h35 h36 h37 h38 h39)
    (cut5_6_z_up r 4 5 h40 h41 h42 h43)
    (cut6_1_z_up r 5 6 h44 h45 h46 h47)
    (cut6_4_z_up r 5 1 h48 h49 h50 h51)
    (cut6_5_z_up r 5 4 h52 h53 h54 h55)

theorem seed14361 (r : Model) : Yes (asgn r) (seeds 14361) :=
  moveClause r 14361 (sparseMask 0x41025c025e0262026402660278027c027e028002aa02ac02ae053c053e0542054405460590059205940596059805c205c405c606340638063a063c067c067e06800682068406aa06ac06ae07b107d807da07dc07de081408160818081a08260828082a082c0a0d0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq797 r) rfl
  let h11 := pos h (eq798 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq831 r) rfl
  let h23 := pos h (eq832 r) rfl
  let h24 := pos h (eq833 r) rfl
  let h25 := pos h (eq834 r) rfl
  let h26 := pos h (eq835 r) rfl
  let h27 := pos h (eq1035 r) rfl
  let h28 := pos h (eq1036 r) rfl
  let h29 := pos h (eq1037 r) rfl
  let h30 := pos h (eq1038 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq319 r) rfl
  let h33 := pos h (eq320 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq713 r) rfl
  let h36 := pos h (eq714 r) rfl
  let h37 := pos h (eq715 r) rfl
  let h38 := pos h (eq716 r) rfl
  let h39 := pos h (eq717 r) rfl
  let h40 := pos h (eq1044 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  let h44 := pos h (eq342 r) rfl
  let h45 := pos h (eq343 r) rfl
  let h46 := pos h (eq344 r) rfl
  let h47 := pos h (eq738 r) rfl
  let h48 := pos h (eq739 r) rfl
  let h49 := pos h (eq740 r) rfl
  let h50 := pos h (eq854 r) rfl
  let h51 := pos h (eq855 r) rfl
  let h52 := pos h (eq856 r) rfl
  fourTest r.q 1 4 5 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_7_up r 4 h9 h10 h11 h12)
    (cut1_7_z_5p r 7 h13 h14 h15 h16)
    (cut4_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut4_5_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_7_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_7p r 4 h31 h32 h33 h34)
    (cut5_4_z_up r 4 1 h35 h36 h37 h38 h39)
    (cut5_7_z_up r 4 5 h40 h41 h42 h43)
    (cut7_1_z_up r 5 7 h44 h45 h46)
    (cut7_4_z_up r 5 1 h47 h48 h49)
    (cut7_5_z_up r 5 4 h50 h51 h52)

theorem seed14362 (r : Model) : Yes (asgn r) (seeds 14362) :=
  moveClause r 14362 (sparseMask 0x4b025c025e0260026402660278027a027e028002c002c2053c053e0540054405460590059205940596059805d805da06340636063a063c067c067e06800682068406be06c008650888088a088c088e08be08c008c208c408ce08d008d208d40a0d0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq796 r) rfl
  let h11 := pos h (eq798 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq831 r) rfl
  let h23 := pos h (eq832 r) rfl
  let h24 := pos h (eq833 r) rfl
  let h25 := pos h (eq834 r) rfl
  let h26 := pos h (eq835 r) rfl
  let h27 := pos h (eq1120 r) rfl
  let h28 := pos h (eq1121 r) rfl
  let h29 := pos h (eq1122 r) rfl
  let h30 := pos h (eq1123 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq318 r) rfl
  let h33 := pos h (eq320 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq713 r) rfl
  let h36 := pos h (eq714 r) rfl
  let h37 := pos h (eq715 r) rfl
  let h38 := pos h (eq716 r) rfl
  let h39 := pos h (eq717 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq353 r) rfl
  let h45 := pos h (eq354 r) rfl
  let h46 := pos h (eq749 r) rfl
  let h47 := pos h (eq750 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 1 4 5 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_8_up r 4 h9 h10 h11 h12)
    (cut1_8_z_5p r 8 h13 h14 h15 h16)
    (cut4_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut4_5_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_8_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_8p r 4 h31 h32 h33 h34)
    (cut5_4_z_up r 4 1 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 4 5 h40 h41 h42 h43)
    (cut8_1_z_up r 5 8 h44 h45)
    (cut8_4_z_up r 5 1 h46 h47)
    (cut8_5_z_up r 5 4 h48 h49)

theorem seed14363 (r : Model) : Yes (asgn r) (seeds 14363) :=
  moveClause r 14363 (sparseMask 0x55025c025e0260026202660278027a027c028002d4053c053e0540054205460590059205940596059805ec063406360638063c067c067e06800682068406d008fd091a091c091e0920094409460948094a09500952095409560a0d0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq796 r) rfl
  let h11 := pos h (eq797 r) rfl
  let h12 := pos h (eq799 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq306 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq831 r) rfl
  let h23 := pos h (eq832 r) rfl
  let h24 := pos h (eq833 r) rfl
  let h25 := pos h (eq834 r) rfl
  let h26 := pos h (eq835 r) rfl
  let h27 := pos h (eq1187 r) rfl
  let h28 := pos h (eq1188 r) rfl
  let h29 := pos h (eq1189 r) rfl
  let h30 := pos h (eq1190 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq318 r) rfl
  let h33 := pos h (eq319 r) rfl
  let h34 := pos h (eq321 r) rfl
  let h35 := pos h (eq713 r) rfl
  let h36 := pos h (eq714 r) rfl
  let h37 := pos h (eq715 r) rfl
  let h38 := pos h (eq716 r) rfl
  let h39 := pos h (eq717 r) rfl
  let h40 := pos h (eq1193 r) rfl
  let h41 := pos h (eq1194 r) rfl
  let h42 := pos h (eq1195 r) rfl
  let h43 := pos h (eq1196 r) rfl
  let h44 := pos h (eq363 r) rfl
  let h45 := pos h (eq759 r) rfl
  let h46 := pos h (eq873 r) rfl
  fourTest r.q 1 4 5 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_9_up r 4 h9 h10 h11 h12)
    (cut1_9_z_5p r 9 h13 h14 h15 h16)
    (cut4_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut4_5_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_9_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_9p r 4 h31 h32 h33 h34)
    (cut5_4_z_up r 4 1 h35 h36 h37 h38 h39)
    (cut5_9_z_up r 4 5 h40 h41 h42 h43)
    (cut9_1_z_up r 5 9 h44)
    (cut9_4_z_up r 5 1 h45)
    (cut9_5_z_up r 5 4 h46)

theorem seed14364 (r : Model) : Yes (asgn r) (seeds 14364) :=
  moveClause r 14364 (sparseMask 0x5f025c025e0260026202640278027a027c027e053c053e05400542054405900592059405960598063406360638063a067c067e0680068206840971098a098c098e099009ae09b009b209b409b809ba09bc09be0a0d0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq675 r) rfl
  let h9 := pos h (eq795 r) rfl
  let h10 := pos h (eq796 r) rfl
  let h11 := pos h (eq797 r) rfl
  let h12 := pos h (eq798 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq306 r) rfl
  let h21 := pos h (eq307 r) rfl
  let h22 := pos h (eq831 r) rfl
  let h23 := pos h (eq832 r) rfl
  let h24 := pos h (eq833 r) rfl
  let h25 := pos h (eq834 r) rfl
  let h26 := pos h (eq835 r) rfl
  let h27 := pos h (eq1240 r) rfl
  let h28 := pos h (eq1241 r) rfl
  let h29 := pos h (eq1242 r) rfl
  let h30 := pos h (eq1243 r) rfl
  let h31 := pos h (eq317 r) rfl
  let h32 := pos h (eq318 r) rfl
  let h33 := pos h (eq319 r) rfl
  let h34 := pos h (eq320 r) rfl
  let h35 := pos h (eq713 r) rfl
  let h36 := pos h (eq714 r) rfl
  let h37 := pos h (eq715 r) rfl
  let h38 := pos h (eq716 r) rfl
  let h39 := pos h (eq717 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 1 4 5 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_5_10_up r 4 h9 h10 h11 h12)
    (cut1_10_z_5p r 10 h13 h14 h15 h16)
    (cut4_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut4_5_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_10_z_5p r 1 h27 h28 h29 h30)
    (cut5_1_z_10p r 4 h31 h32 h33 h34)
    (cut5_4_z_up r 4 1 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 4 5 h40 h41 h42 h43)
    (cut10_1_z_up r 5 10)
    (cut10_4_z_up r 5 1)
    (cut10_5_z_up r 5 4)

theorem seed14365 (r : Model) : Yes (asgn r) (seeds 14365) :=
  moveClause r 14365 (sparseMask 0x41025c025e02620264026602940296029802aa02ac02ae053c053e05420544054605aa05ac05ae05b005c205c405c607100714071607180752075407560758075a077c077e078007b507d607da07dc07de081208160818081a0838083a083c0a0d0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq907 r) rfl
  let h11 := pos h (eq908 r) rfl
  let h12 := pos h (eq909 r) rfl
  let h13 := pos h (eq1004 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq938 r) rfl
  let h23 := pos h (eq939 r) rfl
  let h24 := pos h (eq940 r) rfl
  let h25 := pos h (eq941 r) rfl
  let h26 := pos h (eq942 r) rfl
  let h27 := pos h (eq1034 r) rfl
  let h28 := pos h (eq1036 r) rfl
  let h29 := pos h (eq1037 r) rfl
  let h30 := pos h (eq1038 r) rfl
  let h31 := pos h (eq331 r) rfl
  let h32 := pos h (eq332 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq728 r) rfl
  let h37 := pos h (eq729 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq342 r) rfl
  let h42 := pos h (eq343 r) rfl
  let h43 := pos h (eq344 r) rfl
  let h44 := pos h (eq738 r) rfl
  let h45 := pos h (eq739 r) rfl
  let h46 := pos h (eq740 r) rfl
  let h47 := pos h (eq959 r) rfl
  let h48 := pos h (eq960 r) rfl
  let h49 := pos h (eq961 r) rfl
  fourTest r.q 1 4 6 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_7_up r 4 h9 h10 h11 h12)
    (cut1_7_z_6p r 7 h13 h14 h15 h16)
    (cut4_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut4_6_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_7_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_7p r 4 h31 h32 h33)
    (cut6_4_z_up r 4 1 h34 h35 h36 h37)
    (cut6_7_z_up r 4 6 h38 h39 h40)
    (cut7_1_z_up r 6 7 h41 h42 h43)
    (cut7_4_z_up r 6 1 h44 h45 h46)
    (cut7_6_z_up r 6 4 h47 h48 h49)

theorem seed14366 (r : Model) : Yes (asgn r) (seeds 14366) :=
  moveClause r 14366 (sparseMask 0x4b025c025e02600264026602920296029802c002c2053c053e05400544054605aa05ac05ae05b005d805da07100712071607180752075407560758075a078e079008690886088a088c088e08bc08c008c208c408de08e008e20a0d0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq906 r) rfl
  let h11 := pos h (eq908 r) rfl
  let h12 := pos h (eq909 r) rfl
  let h13 := pos h (eq1092 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq938 r) rfl
  let h23 := pos h (eq939 r) rfl
  let h24 := pos h (eq940 r) rfl
  let h25 := pos h (eq941 r) rfl
  let h26 := pos h (eq942 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1121 r) rfl
  let h29 := pos h (eq1122 r) rfl
  let h30 := pos h (eq1123 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq332 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq728 r) rfl
  let h37 := pos h (eq729 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq353 r) rfl
  let h42 := pos h (eq354 r) rfl
  let h43 := pos h (eq749 r) rfl
  let h44 := pos h (eq750 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 1 4 6 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_8_up r 4 h9 h10 h11 h12)
    (cut1_8_z_6p r 8 h13 h14 h15 h16)
    (cut4_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut4_6_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_8_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_8p r 4 h31 h32 h33)
    (cut6_4_z_up r 4 1 h34 h35 h36 h37)
    (cut6_8_z_up r 4 6 h38 h39 h40)
    (cut8_1_z_up r 6 8 h41 h42)
    (cut8_4_z_up r 6 1 h43 h44)
    (cut8_6_z_up r 6 4 h45 h46)

theorem seed14367 (r : Model) : Yes (asgn r) (seeds 14367) :=
  moveClause r 14367 (sparseMask 0x55025c025e02600262026602920294029802d4053c053e05400542054605aa05ac05ae05b005ec07100712071407180752075407560758075a079e09010918091c091e0920094209460948094a095c095e09600a0d0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq906 r) rfl
  let h11 := pos h (eq907 r) rfl
  let h12 := pos h (eq909 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq306 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq938 r) rfl
  let h23 := pos h (eq939 r) rfl
  let h24 := pos h (eq940 r) rfl
  let h25 := pos h (eq941 r) rfl
  let h26 := pos h (eq942 r) rfl
  let h27 := pos h (eq1186 r) rfl
  let h28 := pos h (eq1188 r) rfl
  let h29 := pos h (eq1189 r) rfl
  let h30 := pos h (eq1190 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq331 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq728 r) rfl
  let h37 := pos h (eq729 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq363 r) rfl
  let h42 := pos h (eq759 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 1 4 6 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_9_up r 4 h9 h10 h11 h12)
    (cut1_9_z_6p r 9 h13 h14 h15 h16)
    (cut4_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut4_6_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_9_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_9p r 4 h31 h32 h33)
    (cut6_4_z_up r 4 1 h34 h35 h36 h37)
    (cut6_9_z_up r 4 6 h38 h39 h40)
    (cut9_1_z_up r 6 9 h41)
    (cut9_4_z_up r 6 1 h42)
    (cut9_6_z_up r 6 4 h43)

theorem seed14368 (r : Model) : Yes (asgn r) (seeds 14368) :=
  moveClause r 14368 (sparseMask 0x5f025c025e026002620264029202940296053c053e05400542054405aa05ac05ae05b007100712071407160752075407560758075a09750988098c098e099009ac09b009b209b409c209c409c60a0d0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq675 r) rfl
  let h9 := pos h (eq905 r) rfl
  let h10 := pos h (eq906 r) rfl
  let h11 := pos h (eq907 r) rfl
  let h12 := pos h (eq908 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq306 r) rfl
  let h21 := pos h (eq307 r) rfl
  let h22 := pos h (eq938 r) rfl
  let h23 := pos h (eq939 r) rfl
  let h24 := pos h (eq940 r) rfl
  let h25 := pos h (eq941 r) rfl
  let h26 := pos h (eq942 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1241 r) rfl
  let h29 := pos h (eq1242 r) rfl
  let h30 := pos h (eq1243 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq331 r) rfl
  let h33 := pos h (eq332 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq728 r) rfl
  let h37 := pos h (eq729 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 1 4 6 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_6_10_up r 4 h9 h10 h11 h12)
    (cut1_10_z_6p r 10 h13 h14 h15 h16)
    (cut4_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut4_6_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_10_z_6p r 1 h27 h28 h29 h30)
    (cut6_1_z_10p r 4 h31 h32 h33)
    (cut6_4_z_up r 4 1 h34 h35 h36 h37)
    (cut6_10_z_up r 4 6 h38 h39 h40)
    (cut10_1_z_up r 6 10)
    (cut10_4_z_up r 6 1)
    (cut10_6_z_up r 6 4)

theorem seed14369 (r : Model) : Yes (asgn r) (seeds 14369) :=
  moveClause r 14369 (sparseMask 0x4b025c025e02600264026602ac02ae02c002c2053c053e05400544054605c205c405c605d805da07d607d807dc07de0812081408160818081a0848084a086d08860888088c088e08bc08be08c208c408ec08ee0a0d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq1004 r) rfl
  let h10 := pos h (eq1005 r) rfl
  let h11 := pos h (eq1007 r) rfl
  let h12 := pos h (eq1008 r) rfl
  let h13 := pos h (eq1092 r) rfl
  let h14 := pos h (eq1093 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1122 r) rfl
  let h30 := pos h (eq1123 r) rfl
  let h31 := pos h (eq343 r) rfl
  let h32 := pos h (eq344 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq353 r) rfl
  let h39 := pos h (eq354 r) rfl
  let h40 := pos h (eq749 r) rfl
  let h41 := pos h (eq750 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 1 4 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_7_8_up r 4 h9 h10 h11 h12)
    (cut1_8_z_7p r 8 h13 h14 h15 h16)
    (cut4_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_8_z_7p r 1 h27 h28 h29 h30)
    (cut7_1_z_8p r 4 h31 h32)
    (cut7_4_z_up r 4 1 h33 h34 h35)
    (cut7_8_z_up r 4 7 h36 h37)
    (cut8_1_z_up r 7 8 h38 h39)
    (cut8_4_z_up r 7 1 h40 h41)
    (cut8_7_z_up r 7 4 h42 h43)

theorem seed14370 (r : Model) : Yes (asgn r) (seeds 14370) :=
  moveClause r 14370 (sparseMask 0x55025c025e02600262026602aa02ae02d4053c053e05400542054605c205c405c605ec07d607d807da07de0812081408160818081a085609050918091a091e0920094209440948094a096609680a0d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq1004 r) rfl
  let h10 := pos h (eq1005 r) rfl
  let h11 := pos h (eq1006 r) rfl
  let h12 := pos h (eq1008 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1166 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq306 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq1186 r) rfl
  let h28 := pos h (eq1187 r) rfl
  let h29 := pos h (eq1189 r) rfl
  let h30 := pos h (eq1190 r) rfl
  let h31 := pos h (eq342 r) rfl
  let h32 := pos h (eq344 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq363 r) rfl
  let h39 := pos h (eq759 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 1 4 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_7_9_up r 4 h9 h10 h11 h12)
    (cut1_9_z_7p r 9 h13 h14 h15 h16)
    (cut4_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_9_z_7p r 1 h27 h28 h29 h30)
    (cut7_1_z_9p r 4 h31 h32)
    (cut7_4_z_up r 4 1 h33 h34 h35)
    (cut7_9_z_up r 4 7 h36 h37)
    (cut9_1_z_up r 7 9 h38)
    (cut9_4_z_up r 7 1 h39)
    (cut9_7_z_up r 7 4 h40)

theorem seed14371 (r : Model) : Yes (asgn r) (seeds 14371) :=
  moveClause r 14371 (sparseMask 0x5f025c025e02600262026402aa02ac053c053e05400542054405c205c405c607d607d807da07dc0812081408160818081a09790988098a098e099009ac09ae09b209b409ca09cc0a0d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq675 r) rfl
  let h9 := pos h (eq1004 r) rfl
  let h10 := pos h (eq1005 r) rfl
  let h11 := pos h (eq1006 r) rfl
  let h12 := pos h (eq1007 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq306 r) rfl
  let h21 := pos h (eq307 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1240 r) rfl
  let h29 := pos h (eq1242 r) rfl
  let h30 := pos h (eq1243 r) rfl
  let h31 := pos h (eq342 r) rfl
  let h32 := pos h (eq343 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 1 4 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_7_10_up r 4 h9 h10 h11 h12)
    (cut1_10_z_7p r 10 h13 h14 h15 h16)
    (cut4_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_10_z_7p r 1 h27 h28 h29 h30)
    (cut7_1_z_10p r 4 h31 h32)
    (cut7_4_z_up r 4 1 h33 h34 h35)
    (cut7_10_z_up r 4 7 h36 h37)
    (cut10_1_z_up r 7 10)
    (cut10_4_z_up r 7 1)
    (cut10_7_z_up r 7 4)

theorem seed14372 (r : Model) : Yes (asgn r) (seeds 14372) :=
  moveClause r 14372 (sparseMask 0x37025c026002620264026602920296029802c002c2053c054005420544054605aa05ae05b005d805da06f30710071207160718075207540758075a078e07900886088a088c088e08bc08be08c008c208c408de08e008e20a0d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq673 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq1092 r) rfl
  let h10 := pos h (eq1094 r) rfl
  let h11 := pos h (eq1095 r) rfl
  let h12 := pos h (eq1096 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq305 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq938 r) rfl
  let h28 := pos h (eq939 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq942 r) rfl
  let h31 := pos h (eq353 r) rfl
  let h32 := pos h (eq354 r) rfl
  let h33 := pos h (eq749 r) rfl
  let h34 := pos h (eq750 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq330 r) rfl
  let h38 := pos h (eq332 r) rfl
  let h39 := pos h (eq333 r) rfl
  let h40 := pos h (eq726 r) rfl
  let h41 := pos h (eq728 r) rfl
  let h42 := pos h (eq729 r) rfl
  let h43 := pos h (eq1136 r) rfl
  let h44 := pos h (eq1137 r) rfl
  let h45 := pos h (eq1138 r) rfl
  fourTest r.q 1 4 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_4_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_8_6_up r 4 h9 h10 h11 h12)
    (cut1_6_z_8p r 6 h13 h14 h15 h16)
    (cut4_1_z_6p r 1 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_6_z_8p r 1 h27 h28 h29 h30)
    (cut8_1_z_up r 4 6 h31 h32)
    (cut8_4_z_up r 4 1 h33 h34)
    (cut8_6_z_up r 4 8 h35 h36)
    (cut6_1_8_up r 6 h37 h38 h39)
    (cut6_4_8_up r 1 h40 h41 h42)
    (cut6_8_z_up r 8 4 h43 h44 h45)

theorem seed14373 (r : Model) : Yes (asgn r) (seeds 14373) :=
  moveClause r 14373 (sparseMask 0x41025c025e02620264026602ac02ae02c002c2053c053e05420544054605c405c605d805da07bb07d607d807dc07de081208140818081a0848084a08860888088c088e08bc08be08c008c208c408ec08ee0a0d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq1092 r) rfl
  let h10 := pos h (eq1093 r) rfl
  let h11 := pos h (eq1095 r) rfl
  let h12 := pos h (eq1096 r) rfl
  let h13 := pos h (eq1004 r) rfl
  let h14 := pos h (eq1005 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq1034 r) rfl
  let h28 := pos h (eq1035 r) rfl
  let h29 := pos h (eq1037 r) rfl
  let h30 := pos h (eq1038 r) rfl
  let h31 := pos h (eq353 r) rfl
  let h32 := pos h (eq354 r) rfl
  let h33 := pos h (eq749 r) rfl
  let h34 := pos h (eq750 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq343 r) rfl
  let h38 := pos h (eq344 r) rfl
  let h39 := pos h (eq739 r) rfl
  let h40 := pos h (eq740 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 1 4 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_4_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_8_7_up r 4 h9 h10 h11 h12)
    (cut1_7_z_8p r 7 h13 h14 h15 h16)
    (cut4_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_7_z_8p r 1 h27 h28 h29 h30)
    (cut8_1_z_up r 4 7 h31 h32)
    (cut8_4_z_up r 4 1 h33 h34)
    (cut8_7_z_up r 4 8 h35 h36)
    (cut7_1_8_up r 7 h37 h38)
    (cut7_4_8_up r 1 h39 h40)
    (cut7_8_z_up r 8 4 h41 h42)

theorem seed14374 (r : Model) : Yes (asgn r) (seeds 14374) :=
  moveClause r 14374 (sparseMask 0x55025c025e02600262026602c202d4053c053e05400542054605d805da05ec08860888088a088e08bc08be08c008c208c408f609090918091a091c0920094209440946094a096e0a0d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq1092 r) rfl
  let h10 := pos h (eq1093 r) rfl
  let h11 := pos h (eq1094 r) rfl
  let h12 := pos h (eq1096 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1166 r) rfl
  let h15 := pos h (eq1167 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq306 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq1186 r) rfl
  let h28 := pos h (eq1187 r) rfl
  let h29 := pos h (eq1188 r) rfl
  let h30 := pos h (eq1190 r) rfl
  let h31 := pos h (eq354 r) rfl
  let h32 := pos h (eq749 r) rfl
  let h33 := pos h (eq750 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq363 r) rfl
  let h36 := pos h (eq759 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 1 4 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_8_9_up r 4 h9 h10 h11 h12)
    (cut1_9_z_8p r 9 h13 h14 h15 h16)
    (cut4_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_9_z_8p r 1 h27 h28 h29 h30)
    (cut8_1_z_9p r 4 h31)
    (cut8_4_z_up r 4 1 h32 h33)
    (cut8_9_z_up r 4 8 h34)
    (cut9_1_z_up r 8 9 h35)
    (cut9_4_z_up r 8 1 h36)
    (cut9_8_z_up r 8 4 h37)

theorem seed14375 (r : Model) : Yes (asgn r) (seeds 14375) :=
  moveClause r 14375 (sparseMask 0x5f025c025e02600262026402c0053c053e05400542054405d805da08860888088a088c08bc08be08c008c208c4097d0988098a098c099009ac09ae09b009b409d00a0d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq675 r) rfl
  let h9 := pos h (eq1092 r) rfl
  let h10 := pos h (eq1093 r) rfl
  let h11 := pos h (eq1094 r) rfl
  let h12 := pos h (eq1095 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1223 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq306 r) rfl
  let h21 := pos h (eq307 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1240 r) rfl
  let h29 := pos h (eq1241 r) rfl
  let h30 := pos h (eq1243 r) rfl
  let h31 := pos h (eq353 r) rfl
  let h32 := pos h (eq749 r) rfl
  let h33 := pos h (eq750 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 1 4 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_8_10_up r 4 h9 h10 h11 h12)
    (cut1_10_z_8p r 10 h13 h14 h15 h16)
    (cut4_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_10_z_8p r 1 h27 h28 h29 h30)
    (cut8_1_z_10p r 4 h31)
    (cut8_4_z_up r 4 1 h32 h33)
    (cut8_10_z_up r 4 8 h34)
    (cut10_1_z_up r 8 10)
    (cut10_4_z_up r 8 1)
    (cut10_8_z_up r 8 4)

theorem seed14376 (r : Model) : Yes (asgn r) (seeds 14376) :=
  moveClause r 14376 (sparseMask 0x37025c026002620264026602920294029802d4053c054005420544054605aa05ac05b005ec06f90710071207140718075207540756075a079e0918091c091e09200942094409460948094a095c095e09600a0d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq673 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq1165 r) rfl
  let h10 := pos h (eq1167 r) rfl
  let h11 := pos h (eq1168 r) rfl
  let h12 := pos h (eq1169 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq305 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq938 r) rfl
  let h28 := pos h (eq939 r) rfl
  let h29 := pos h (eq940 r) rfl
  let h30 := pos h (eq942 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq333 r) rfl
  let h37 := pos h (eq726 r) rfl
  let h38 := pos h (eq727 r) rfl
  let h39 := pos h (eq729 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 1 4 9 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_4_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_9_6_up r 4 h9 h10 h11 h12)
    (cut1_6_z_9p r 6 h13 h14 h15 h16)
    (cut4_1_z_6p r 1 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_6_z_9p r 1 h27 h28 h29 h30)
    (cut9_1_z_up r 4 6 h31)
    (cut9_4_z_up r 4 1 h32)
    (cut9_6_z_up r 4 9 h33)
    (cut6_1_9_up r 6 h34 h35 h36)
    (cut6_4_9_up r 1 h37 h38 h39)
    (cut6_9_z_up r 9 4 h40 h41 h42)

theorem seed14377 (r : Model) : Yes (asgn r) (seeds 14377) :=
  moveClause r 14377 (sparseMask 0x41025c025e02620264026602aa02ae02d4053c053e05420544054605c205c605ec07c107d607d807da07de081208140816081a08560918091a091e09200942094409460948094a096609680a0d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq1165 r) rfl
  let h10 := pos h (eq1166 r) rfl
  let h11 := pos h (eq1168 r) rfl
  let h12 := pos h (eq1169 r) rfl
  let h13 := pos h (eq1004 r) rfl
  let h14 := pos h (eq1005 r) rfl
  let h15 := pos h (eq1006 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq1034 r) rfl
  let h28 := pos h (eq1035 r) rfl
  let h29 := pos h (eq1036 r) rfl
  let h30 := pos h (eq1038 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq342 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq738 r) rfl
  let h37 := pos h (eq740 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 1 4 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_4_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_9_7_up r 4 h9 h10 h11 h12)
    (cut1_7_z_9p r 7 h13 h14 h15 h16)
    (cut4_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_7_z_9p r 1 h27 h28 h29 h30)
    (cut9_1_z_up r 4 7 h31)
    (cut9_4_z_up r 4 1 h32)
    (cut9_7_z_up r 4 9 h33)
    (cut7_1_9_up r 7 h34 h35)
    (cut7_4_9_up r 1 h36 h37)
    (cut7_9_z_up r 9 4 h38 h39)

theorem seed14378 (r : Model) : Yes (asgn r) (seeds 14378) :=
  moveClause r 14378 (sparseMask 0x4b025c025e02600264026602c202d4053c053e05400544054605da05ec087308860888088a088e08bc08be08c008c408f60918091a091c09200942094409460948094a096e0a0d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq1165 r) rfl
  let h10 := pos h (eq1166 r) rfl
  let h11 := pos h (eq1167 r) rfl
  let h12 := pos h (eq1169 r) rfl
  let h13 := pos h (eq1092 r) rfl
  let h14 := pos h (eq1093 r) rfl
  let h15 := pos h (eq1094 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1121 r) rfl
  let h30 := pos h (eq1123 r) rfl
  let h31 := pos h (eq363 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq750 r) rfl
  let h36 := pos h (eq1208 r) rfl
  fourTest r.q 1 4 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_4_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_9_8_up r 4 h9 h10 h11 h12)
    (cut1_8_z_9p r 8 h13 h14 h15 h16)
    (cut4_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_8_z_9p r 1 h27 h28 h29 h30)
    (cut9_1_z_up r 4 8 h31)
    (cut9_4_z_up r 4 1 h32)
    (cut9_8_z_up r 4 9 h33)
    (cut8_1_9_up r 8 h34)
    (cut8_4_9_up r 1 h35)
    (cut8_9_z_up r 9 4 h36)

theorem seed14379 (r : Model) : Yes (asgn r) (seeds 14379) :=
  moveClause r 14379 (sparseMask 0x5f025c025e026002620264053c053e05400542054405ec0918091a091c091e0942094409460948094a09810988098a098c098e09ac09ae09b009b20a0d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq675 r) rfl
  let h9 := pos h (eq1165 r) rfl
  let h10 := pos h (eq1166 r) rfl
  let h11 := pos h (eq1167 r) rfl
  let h12 := pos h (eq1168 r) rfl
  let h13 := pos h (eq1221 r) rfl
  let h14 := pos h (eq1222 r) rfl
  let h15 := pos h (eq1223 r) rfl
  let h16 := pos h (eq1224 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq306 r) rfl
  let h21 := pos h (eq307 r) rfl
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
  fourTest r.q 1 4 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_4_10_up r 1 h4 h5 h6 h7 h8)
    (cut1_9_10_up r 4 h9 h10 h11 h12)
    (cut1_10_z_9p r 10 h13 h14 h15 h16)
    (cut4_1_z_10p r 1 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_10_z_9p r 1 h27 h28 h29 h30)
    (cut9_1_z_10p r 4)
    (cut9_4_z_up r 4 1 h31)
    (cut9_10_z_up r 4 9)
    (cut10_1_z_up r 9 10)
    (cut10_4_z_up r 9 1)
    (cut10_9_z_up r 9 4)

theorem seed14380 (r : Model) : Yes (asgn r) (seeds 14380) :=
  moveClause r 14380 (sparseMask 0x37025c0260026202640266029202940296053c054005420544054605aa05ac05ae06ff071007120714071607520754075607580988098c098e099009ac09ae09b009b209b409c209c409c60a0d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq673 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq1221 r) rfl
  let h10 := pos h (eq1223 r) rfl
  let h11 := pos h (eq1224 r) rfl
  let h12 := pos h (eq1225 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq908 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq305 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  let h26 := pos h (eq1243 r) rfl
  let h27 := pos h (eq938 r) rfl
  let h28 := pos h (eq939 r) rfl
  let h29 := pos h (eq940 r) rfl
  let h30 := pos h (eq941 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq331 r) rfl
  let h33 := pos h (eq332 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq728 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 1 4 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_4_6_up r 1 h4 h5 h6 h7 h8)
    (cut1_10_6_up r 4 h9 h10 h11 h12)
    (cut1_6_z_10p r 6 h13 h14 h15 h16)
    (cut4_1_z_6p r 1 h17 h18 h19 h20 h21)
    (cut4_10_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_6_z_10p r 1 h27 h28 h29 h30)
    (cut10_1_z_up r 4 6)
    (cut10_4_z_up r 4 1)
    (cut10_6_z_up r 4 10)
    (cut6_1_10_up r 6 h31 h32 h33)
    (cut6_4_10_up r 1 h34 h35 h36)
    (cut6_10_z_up r 10 4 h37 h38 h39)

theorem seed14381 (r : Model) : Yes (asgn r) (seeds 14381) :=
  moveClause r 14381 (sparseMask 0x41025c025e02620264026602aa02ac053c053e05420544054605c205c407c707d607d807da07dc08120814081608180988098a098e099009ac09ae09b009b209b409ca09cc0a0d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq674 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq1221 r) rfl
  let h10 := pos h (eq1222 r) rfl
  let h11 := pos h (eq1224 r) rfl
  let h12 := pos h (eq1225 r) rfl
  let h13 := pos h (eq1004 r) rfl
  let h14 := pos h (eq1005 r) rfl
  let h15 := pos h (eq1006 r) rfl
  let h16 := pos h (eq1007 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq306 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  let h26 := pos h (eq1243 r) rfl
  let h27 := pos h (eq1034 r) rfl
  let h28 := pos h (eq1035 r) rfl
  let h29 := pos h (eq1036 r) rfl
  let h30 := pos h (eq1037 r) rfl
  let h31 := pos h (eq342 r) rfl
  let h32 := pos h (eq343 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 1 4 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_4_7_up r 1 h4 h5 h6 h7 h8)
    (cut1_10_7_up r 4 h9 h10 h11 h12)
    (cut1_7_z_10p r 7 h13 h14 h15 h16)
    (cut4_1_z_7p r 1 h17 h18 h19 h20 h21)
    (cut4_10_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_7_z_10p r 1 h27 h28 h29 h30)
    (cut10_1_z_up r 4 7)
    (cut10_4_z_up r 4 1)
    (cut10_7_z_up r 4 10)
    (cut7_1_10_up r 7 h31 h32)
    (cut7_4_10_up r 1 h33 h34)
    (cut7_10_z_up r 10 4 h35 h36)

theorem seed14382 (r : Model) : Yes (asgn r) (seeds 14382) :=
  moveClause r 14382 (sparseMask 0x4b025c025e02600264026602c0053c053e05400544054605d8087908860888088a088c08bc08be08c008c20988098a098c099009ac09ae09b009b209b409d00a0d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq675 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq1221 r) rfl
  let h10 := pos h (eq1222 r) rfl
  let h11 := pos h (eq1223 r) rfl
  let h12 := pos h (eq1225 r) rfl
  let h13 := pos h (eq1092 r) rfl
  let h14 := pos h (eq1093 r) rfl
  let h15 := pos h (eq1094 r) rfl
  let h16 := pos h (eq1095 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq307 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  let h26 := pos h (eq1243 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1121 r) rfl
  let h30 := pos h (eq1122 r) rfl
  let h31 := pos h (eq353 r) rfl
  let h32 := pos h (eq749 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 1 4 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_4_8_up r 1 h4 h5 h6 h7 h8)
    (cut1_10_8_up r 4 h9 h10 h11 h12)
    (cut1_8_z_10p r 8 h13 h14 h15 h16)
    (cut4_1_z_8p r 1 h17 h18 h19 h20 h21)
    (cut4_10_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_8_z_10p r 1 h27 h28 h29 h30)
    (cut10_1_z_up r 4 8)
    (cut10_4_z_up r 4 1)
    (cut10_8_z_up r 4 10)
    (cut8_1_10_up r 8 h31)
    (cut8_4_10_up r 1 h32)
    (cut8_10_z_up r 10 4 h33)

theorem seed14383 (r : Model) : Yes (asgn r) (seeds 14383) :=
  moveClause r 14383 (sparseMask 0x55025c025e026002620266053c053e054005420546090f0918091a091c091e09420944094609480988098a098c098e09ac09ae09b009b209b40a0d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1288 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq671 r) rfl
  let h5 := pos h (eq672 r) rfl
  let h6 := pos h (eq673 r) rfl
  let h7 := pos h (eq674 r) rfl
  let h8 := pos h (eq676 r) rfl
  let h9 := pos h (eq1221 r) rfl
  let h10 := pos h (eq1222 r) rfl
  let h11 := pos h (eq1223 r) rfl
  let h12 := pos h (eq1224 r) rfl
  let h13 := pos h (eq1165 r) rfl
  let h14 := pos h (eq1166 r) rfl
  let h15 := pos h (eq1167 r) rfl
  let h16 := pos h (eq1168 r) rfl
  let h17 := pos h (eq303 r) rfl
  let h18 := pos h (eq304 r) rfl
  let h19 := pos h (eq305 r) rfl
  let h20 := pos h (eq306 r) rfl
  let h21 := pos h (eq308 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  let h26 := pos h (eq1243 r) rfl
  let h27 := pos h (eq1186 r) rfl
  let h28 := pos h (eq1187 r) rfl
  let h29 := pos h (eq1188 r) rfl
  let h30 := pos h (eq1189 r) rfl
  fourTest r.q 1 4 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut1_4_9_up r 1 h4 h5 h6 h7 h8)
    (cut1_10_9_up r 4 h9 h10 h11 h12)
    (cut1_9_z_10p r 9 h13 h14 h15 h16)
    (cut4_1_z_9p r 1 h17 h18 h19 h20 h21)
    (cut4_10_z_up r 1 4 h22 h23 h24 h25 h26)
    (cut4_9_z_10p r 1 h27 h28 h29 h30)
    (cut10_1_z_up r 4 9)
    (cut10_4_z_up r 4 1)
    (cut10_9_z_up r 4 10)
    (cut9_1_10_up r 9)
    (cut9_4_10_up r 1)
    (cut9_10_z_up r 10 4)

theorem seed14384 (r : Model) : Yes (asgn r) (seeds 14384) :=
  moveClause r 14384 (sparseMask 0x330037004a0054005e006801340138013c01400144016001640168016c01ee01f401fa0200027a027c027e02800292029402960298060c06120618061e062406360638063a063c069406960698069a06f006f606fc0702071007120714071607180768076a076c076e0a1d0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq796 r) rfl
  let h5 := pos h (eq797 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq38 r) rfl
  let h9 := pos h (eq43 r) rfl
  let h10 := pos h (eq48 r) rfl
  let h11 := pos h (eq53 r) rfl
  let h12 := pos h (eq905 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq318 r) rfl
  let h18 := pos h (eq319 r) rfl
  let h19 := pos h (eq320 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq949 r) rfl
  let h27 := pos h (eq950 r) rfl
  let h28 := pos h (eq951 r) rfl
  let h29 := pos h (eq952 r) rfl
  let h30 := pos h (eq248 r) rfl
  let h31 := pos h (eq251 r) rfl
  let h32 := pos h (eq254 r) rfl
  let h33 := pos h (eq257 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq889 r) rfl
  let h40 := pos h (eq892 r) rfl
  let h41 := pos h (eq895 r) rfl
  let h42 := pos h (eq898 r) rfl
  let h43 := pos h (eq330 r) rfl
  let h44 := pos h (eq331 r) rfl
  let h45 := pos h (eq332 r) rfl
  let h46 := pos h (eq333 r) rfl
  let h47 := pos h (eq843 r) rfl
  let h48 := pos h (eq844 r) rfl
  let h49 := pos h (eq845 r) rfl
  let h50 := pos h (eq846 r) rfl
  let h51 := pos h (eq177 r) rfl
  let h52 := pos h (eq179 r) rfl
  let h53 := pos h (eq181 r) rfl
  let h54 := pos h (eq183 r) rfl
  fourTest r.q 1 5 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_6_up r 1 h4 h5 h6 h7)
    (cut1_0_6_5p r h8 h9 h10 h11)
    (cut1_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut5_1_z_6p r 1 h17 h18 h19 h20)
    (cut5_0_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_6_z_up r 1 0 h26 h27 h28 h29)
    (cut0_1_5_6p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut0_6_5_up r 0 h39 h40 h41 h42)
    (cut6_1_z_up r 0 6 h43 h44 h45 h46)
    (cut6_5_z_up r 0 1 h47 h48 h49 h50)
    (cut6_0_z_up r 0 5 h51 h52 h53 h54)

theorem seed14385 (r : Model) : Yes (asgn r) (seeds 14385) :=
  moveClause r 14385 (sparseMask 0x33004000410054005e006801340138013c014001440186018a018e01e801f401fa02000278027c027e028002aa02ac02ae060c06120618061e062406340638063a063c06aa06ac06ae07b807be07c407ca07d607d807da07dc07de08260828082a082c0a1d0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq797 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq33 r) rfl
  let h9 := pos h (eq43 r) rfl
  let h10 := pos h (eq48 r) rfl
  let h11 := pos h (eq53 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq319 r) rfl
  let h19 := pos h (eq320 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq1044 r) rfl
  let h27 := pos h (eq1045 r) rfl
  let h28 := pos h (eq1046 r) rfl
  let h29 := pos h (eq1047 r) rfl
  let h30 := pos h (eq245 r) rfl
  let h31 := pos h (eq251 r) rfl
  let h32 := pos h (eq254 r) rfl
  let h33 := pos h (eq257 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq989 r) rfl
  let h40 := pos h (eq992 r) rfl
  let h41 := pos h (eq995 r) rfl
  let h42 := pos h (eq998 r) rfl
  let h43 := pos h (eq342 r) rfl
  let h44 := pos h (eq343 r) rfl
  let h45 := pos h (eq344 r) rfl
  let h46 := pos h (eq854 r) rfl
  let h47 := pos h (eq855 r) rfl
  let h48 := pos h (eq856 r) rfl
  let h49 := pos h (eq196 r) rfl
  let h50 := pos h (eq198 r) rfl
  let h51 := pos h (eq200 r) rfl
  fourTest r.q 1 5 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_7_up r 1 h4 h5 h6 h7)
    (cut1_0_7_5p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut5_1_z_7p r 1 h17 h18 h19 h20)
    (cut5_0_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_7_z_up r 1 0 h26 h27 h28 h29)
    (cut0_1_5_7p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut0_7_5_up r 0 h39 h40 h41 h42)
    (cut7_1_z_up r 0 7 h43 h44 h45)
    (cut7_5_z_up r 0 1 h46 h47 h48)
    (cut7_0_z_up r 0 5 h49 h50 h51)

theorem seed14386 (r : Model) : Yes (asgn r) (seeds 14386) :=
  moveClause r 14386 (sparseMask 0x330040004a004b005e006801340138013c0140014401a601aa01e801ee01fa02000278027a027e028002c002c2060c06120618061e062406340636063a063c06be06c0086c08700876087c08860888088a088c088e08ce08d008d208d40a1d0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq33 r) rfl
  let h9 := pos h (eq38 r) rfl
  let h10 := pos h (eq48 r) rfl
  let h11 := pos h (eq53 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq318 r) rfl
  let h19 := pos h (eq320 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1130 r) rfl
  let h29 := pos h (eq1131 r) rfl
  let h30 := pos h (eq245 r) rfl
  let h31 := pos h (eq248 r) rfl
  let h32 := pos h (eq254 r) rfl
  let h33 := pos h (eq257 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq1079 r) rfl
  let h40 := pos h (eq1081 r) rfl
  let h41 := pos h (eq1084 r) rfl
  let h42 := pos h (eq1087 r) rfl
  let h43 := pos h (eq353 r) rfl
  let h44 := pos h (eq354 r) rfl
  let h45 := pos h (eq864 r) rfl
  let h46 := pos h (eq865 r) rfl
  let h47 := pos h (eq212 r) rfl
  let h48 := pos h (eq214 r) rfl
  fourTest r.q 1 5 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_8_up r 1 h4 h5 h6 h7)
    (cut1_0_8_5p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 0 h12 h13 h14 h15 h16)
    (cut5_1_z_8p r 1 h17 h18 h19 h20)
    (cut5_0_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_8_z_up r 1 0 h26 h27 h28 h29)
    (cut0_1_5_8p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut0_8_5_up r 0 h39 h40 h41 h42)
    (cut8_1_z_up r 0 8 h43 h44)
    (cut8_5_z_up r 0 1 h45 h46)
    (cut8_0_z_up r 0 5 h47 h48)

theorem seed14387 (r : Model) : Yes (asgn r) (seeds 14387) :=
  moveClause r 14387 (sparseMask 0x330040004a00540055006801340138013c0140014401c001e801ee01f402000278027a027c028002d4060c06120618061e0624063406360638063c06d009040908090c09120918091a091c091e092009500952095409560a1d0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq33 r) rfl
  let h9 := pos h (eq38 r) rfl
  let h10 := pos h (eq43 r) rfl
  let h11 := pos h (eq53 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq318 r) rfl
  let h19 := pos h (eq319 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1195 r) rfl
  let h29 := pos h (eq1196 r) rfl
  let h30 := pos h (eq245 r) rfl
  let h31 := pos h (eq248 r) rfl
  let h32 := pos h (eq251 r) rfl
  let h33 := pos h (eq257 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq1155 r) rfl
  let h40 := pos h (eq1157 r) rfl
  let h41 := pos h (eq1159 r) rfl
  let h42 := pos h (eq1162 r) rfl
  let h43 := pos h (eq363 r) rfl
  let h44 := pos h (eq873 r) rfl
  let h45 := pos h (eq225 r) rfl
  fourTest r.q 1 5 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_9_up r 1 h4 h5 h6 h7)
    (cut1_0_9_5p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut5_1_z_9p r 1 h17 h18 h19 h20)
    (cut5_0_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_9_z_up r 1 0 h26 h27 h28 h29)
    (cut0_1_5_9p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut0_9_5_up r 0 h39 h40 h41 h42)
    (cut9_1_z_up r 0 9 h43)
    (cut9_5_z_up r 0 1 h44)
    (cut9_0_z_up r 0 5 h45)

theorem seed14388 (r : Model) : Yes (asgn r) (seeds 14388) :=
  moveClause r 14388 (sparseMask 0x330040004a0054005e005f01340138013c0140014401e801ee01f401fa0278027a027c027e060c06120618061e0624063406360638063a0978097c098009840988098a098c098e099009b809ba09bc09be0a1d0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq798 r) rfl
  let h8 := pos h (eq33 r) rfl
  let h9 := pos h (eq38 r) rfl
  let h10 := pos h (eq43 r) rfl
  let h11 := pos h (eq48 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq318 r) rfl
  let h19 := pos h (eq319 r) rfl
  let h20 := pos h (eq320 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1247 r) rfl
  let h29 := pos h (eq1248 r) rfl
  let h30 := pos h (eq245 r) rfl
  let h31 := pos h (eq248 r) rfl
  let h32 := pos h (eq251 r) rfl
  let h33 := pos h (eq254 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq1213 r) rfl
  let h40 := pos h (eq1215 r) rfl
  let h41 := pos h (eq1217 r) rfl
  let h42 := pos h (eq1219 r) rfl
  fourTest r.q 1 5 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_10_up r 1 h4 h5 h6 h7)
    (cut1_0_10_5p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 0 h12 h13 h14 h15 h16)
    (cut5_1_z_10p r 1 h17 h18 h19 h20)
    (cut5_0_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_10_z_up r 1 0 h26 h27 h28 h29)
    (cut0_1_5_10p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut0_10_5_up r 0 h39 h40 h41 h42)
    (cut10_1_z_up r 0 10)
    (cut10_5_z_up r 0 1)
    (cut10_0_z_up r 0 5)

theorem seed14389 (r : Model) : Yes (asgn r) (seeds 14389) :=
  moveClause r 14389 (sparseMask 0x41021a021e022002220278027c027e028002aa02ac02ae02f30328032c032e033003860388038a038c038e03b803ba03bc06340638063a063c064c064e06500652065406aa06ac06ae07d607d807da07dc07de07ec07ee07f007f208260828082a082c0a1d0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq797 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq405 r) rfl
  let h9 := pos h (eq407 r) rfl
  let h10 := pos h (eq408 r) rfl
  let h11 := pos h (eq409 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq319 r) rfl
  let h19 := pos h (eq320 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq453 r) rfl
  let h23 := pos h (eq454 r) rfl
  let h24 := pos h (eq455 r) rfl
  let h25 := pos h (eq456 r) rfl
  let h26 := pos h (eq1044 r) rfl
  let h27 := pos h (eq1045 r) rfl
  let h28 := pos h (eq1046 r) rfl
  let h29 := pos h (eq1047 r) rfl
  let h30 := pos h (eq270 r) rfl
  let h31 := pos h (eq272 r) rfl
  let h32 := pos h (eq273 r) rfl
  let h33 := pos h (eq274 r) rfl
  let h34 := pos h (eq807 r) rfl
  let h35 := pos h (eq808 r) rfl
  let h36 := pos h (eq809 r) rfl
  let h37 := pos h (eq810 r) rfl
  let h38 := pos h (eq811 r) rfl
  let h39 := pos h (eq1015 r) rfl
  let h40 := pos h (eq1016 r) rfl
  let h41 := pos h (eq1017 r) rfl
  let h42 := pos h (eq1018 r) rfl
  let h43 := pos h (eq342 r) rfl
  let h44 := pos h (eq343 r) rfl
  let h45 := pos h (eq344 r) rfl
  let h46 := pos h (eq854 r) rfl
  let h47 := pos h (eq855 r) rfl
  let h48 := pos h (eq856 r) rfl
  let h49 := pos h (eq477 r) rfl
  let h50 := pos h (eq478 r) rfl
  let h51 := pos h (eq479 r) rfl
  fourTest r.q 1 5 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_7_up r 1 h4 h5 h6 h7)
    (cut1_2_7_5p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 2 h12 h13 h14 h15 h16)
    (cut5_1_z_7p r 1 h17 h18 h19 h20)
    (cut5_2_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_7_z_up r 1 2 h26 h27 h28 h29)
    (cut2_1_5_7p r h30 h31 h32 h33)
    (cut2_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut2_7_5_up r 2 h39 h40 h41 h42)
    (cut7_1_z_up r 2 7 h43 h44 h45)
    (cut7_5_z_up r 2 1 h46 h47 h48)
    (cut7_2_z_up r 2 5 h49 h50 h51)

theorem seed14390 (r : Model) : Yes (asgn r) (seeds 14390) :=
  moveClause r 14390 (sparseMask 0x4b021a021c022002220278027a027e028002c002c202f30328032a032e033003860388038a038c038e03ce03d006340636063a063c064c064e06500652065406be06c008860888088a088c088e089a089c089e08a008ce08d008d208d40a1d0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq405 r) rfl
  let h9 := pos h (eq406 r) rfl
  let h10 := pos h (eq408 r) rfl
  let h11 := pos h (eq409 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq318 r) rfl
  let h19 := pos h (eq320 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq453 r) rfl
  let h23 := pos h (eq454 r) rfl
  let h24 := pos h (eq455 r) rfl
  let h25 := pos h (eq456 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1130 r) rfl
  let h29 := pos h (eq1131 r) rfl
  let h30 := pos h (eq270 r) rfl
  let h31 := pos h (eq271 r) rfl
  let h32 := pos h (eq273 r) rfl
  let h33 := pos h (eq274 r) rfl
  let h34 := pos h (eq807 r) rfl
  let h35 := pos h (eq808 r) rfl
  let h36 := pos h (eq809 r) rfl
  let h37 := pos h (eq810 r) rfl
  let h38 := pos h (eq811 r) rfl
  let h39 := pos h (eq1102 r) rfl
  let h40 := pos h (eq1103 r) rfl
  let h41 := pos h (eq1104 r) rfl
  let h42 := pos h (eq1105 r) rfl
  let h43 := pos h (eq353 r) rfl
  let h44 := pos h (eq354 r) rfl
  let h45 := pos h (eq864 r) rfl
  let h46 := pos h (eq865 r) rfl
  let h47 := pos h (eq488 r) rfl
  let h48 := pos h (eq489 r) rfl
  fourTest r.q 1 5 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_8_up r 1 h4 h5 h6 h7)
    (cut1_2_8_5p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 2 h12 h13 h14 h15 h16)
    (cut5_1_z_8p r 1 h17 h18 h19 h20)
    (cut5_2_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_8_z_up r 1 2 h26 h27 h28 h29)
    (cut2_1_5_8p r h30 h31 h32 h33)
    (cut2_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut2_8_5_up r 2 h39 h40 h41 h42)
    (cut8_1_z_up r 2 8 h43 h44)
    (cut8_5_z_up r 2 1 h45 h46)
    (cut8_2_z_up r 2 5 h47 h48)

theorem seed14391 (r : Model) : Yes (asgn r) (seeds 14391) :=
  moveClause r 14391 (sparseMask 0x55021a021c021e02220278027a027c028002d402f30328032a032c033003860388038a038c038e03e2063406360638063c064c064e06500652065406d00918091a091c091e09200928092a092c092e09500952095409560a1d0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq405 r) rfl
  let h9 := pos h (eq406 r) rfl
  let h10 := pos h (eq407 r) rfl
  let h11 := pos h (eq409 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq318 r) rfl
  let h19 := pos h (eq319 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq453 r) rfl
  let h23 := pos h (eq454 r) rfl
  let h24 := pos h (eq455 r) rfl
  let h25 := pos h (eq456 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1195 r) rfl
  let h29 := pos h (eq1196 r) rfl
  let h30 := pos h (eq270 r) rfl
  let h31 := pos h (eq271 r) rfl
  let h32 := pos h (eq272 r) rfl
  let h33 := pos h (eq274 r) rfl
  let h34 := pos h (eq807 r) rfl
  let h35 := pos h (eq808 r) rfl
  let h36 := pos h (eq809 r) rfl
  let h37 := pos h (eq810 r) rfl
  let h38 := pos h (eq811 r) rfl
  let h39 := pos h (eq1173 r) rfl
  let h40 := pos h (eq1174 r) rfl
  let h41 := pos h (eq1175 r) rfl
  let h42 := pos h (eq1176 r) rfl
  let h43 := pos h (eq363 r) rfl
  let h44 := pos h (eq873 r) rfl
  let h45 := pos h (eq498 r) rfl
  fourTest r.q 1 5 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_9_up r 1 h4 h5 h6 h7)
    (cut1_2_9_5p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 2 h12 h13 h14 h15 h16)
    (cut5_1_z_9p r 1 h17 h18 h19 h20)
    (cut5_2_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_9_z_up r 1 2 h26 h27 h28 h29)
    (cut2_1_5_9p r h30 h31 h32 h33)
    (cut2_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut2_9_5_up r 2 h39 h40 h41 h42)
    (cut9_1_z_up r 2 9 h43)
    (cut9_5_z_up r 2 1 h44)
    (cut9_2_z_up r 2 5 h45)

theorem seed14392 (r : Model) : Yes (asgn r) (seeds 14392) :=
  moveClause r 14392 (sparseMask 0x5f021a021c021e02200278027a027c027e02f30328032a032c032e03860388038a038c038e063406360638063a064c064e0650065206540988098a098c098e099009960998099a099c09b809ba09bc09be0a1d0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq798 r) rfl
  let h8 := pos h (eq405 r) rfl
  let h9 := pos h (eq406 r) rfl
  let h10 := pos h (eq407 r) rfl
  let h11 := pos h (eq408 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq318 r) rfl
  let h19 := pos h (eq319 r) rfl
  let h20 := pos h (eq320 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq453 r) rfl
  let h23 := pos h (eq454 r) rfl
  let h24 := pos h (eq455 r) rfl
  let h25 := pos h (eq456 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1247 r) rfl
  let h29 := pos h (eq1248 r) rfl
  let h30 := pos h (eq270 r) rfl
  let h31 := pos h (eq271 r) rfl
  let h32 := pos h (eq272 r) rfl
  let h33 := pos h (eq273 r) rfl
  let h34 := pos h (eq807 r) rfl
  let h35 := pos h (eq808 r) rfl
  let h36 := pos h (eq809 r) rfl
  let h37 := pos h (eq810 r) rfl
  let h38 := pos h (eq811 r) rfl
  let h39 := pos h (eq1228 r) rfl
  let h40 := pos h (eq1229 r) rfl
  let h41 := pos h (eq1230 r) rfl
  let h42 := pos h (eq1231 r) rfl
  fourTest r.q 1 5 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_10_up r 1 h4 h5 h6 h7)
    (cut1_2_10_5p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 2 h12 h13 h14 h15 h16)
    (cut5_1_z_10p r 1 h17 h18 h19 h20)
    (cut5_2_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_10_z_up r 1 2 h26 h27 h28 h29)
    (cut2_1_5_10p r h30 h31 h32 h33)
    (cut2_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut2_10_5_up r 2 h39 h40 h41 h42)
    (cut10_1_z_up r 2 10)
    (cut10_5_z_up r 2 1)
    (cut10_2_z_up r 2 5)

theorem seed14393 (r : Model) : Yes (asgn r) (seeds 14393) :=
  moveClause r 14393 (sparseMask 0x37023e024002420244027a027c027e0280029202940296029804010438043a043c043e048e049004920494049604a804aa04ac04ae06360638063a063c066406660668066a066c069406960698069a07100712071407160718073e0740074207440768076a076c076e0a1d0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq796 r) rfl
  let h5 := pos h (eq797 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq541 r) rfl
  let h9 := pos h (eq542 r) rfl
  let h10 := pos h (eq543 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq905 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq318 r) rfl
  let h18 := pos h (eq319 r) rfl
  let h19 := pos h (eq320 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq587 r) rfl
  let h25 := pos h (eq588 r) rfl
  let h26 := pos h (eq949 r) rfl
  let h27 := pos h (eq950 r) rfl
  let h28 := pos h (eq951 r) rfl
  let h29 := pos h (eq952 r) rfl
  let h30 := pos h (eq288 r) rfl
  let h31 := pos h (eq289 r) rfl
  let h32 := pos h (eq290 r) rfl
  let h33 := pos h (eq291 r) rfl
  let h34 := pos h (eq819 r) rfl
  let h35 := pos h (eq820 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq928 r) rfl
  let h40 := pos h (eq929 r) rfl
  let h41 := pos h (eq930 r) rfl
  let h42 := pos h (eq931 r) rfl
  let h43 := pos h (eq330 r) rfl
  let h44 := pos h (eq331 r) rfl
  let h45 := pos h (eq332 r) rfl
  let h46 := pos h (eq333 r) rfl
  let h47 := pos h (eq843 r) rfl
  let h48 := pos h (eq844 r) rfl
  let h49 := pos h (eq845 r) rfl
  let h50 := pos h (eq846 r) rfl
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  fourTest r.q 1 5 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_6_up r 1 h4 h5 h6 h7)
    (cut1_3_6_5p r h8 h9 h10 h11)
    (cut1_6_z_up r 6 3 h12 h13 h14 h15 h16)
    (cut5_1_z_6p r 1 h17 h18 h19 h20)
    (cut5_3_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_6_z_up r 1 3 h26 h27 h28 h29)
    (cut3_1_5_6p r h30 h31 h32 h33)
    (cut3_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut3_6_5_up r 3 h39 h40 h41 h42)
    (cut6_1_z_up r 3 6 h43 h44 h45 h46)
    (cut6_5_z_up r 3 1 h47 h48 h49 h50)
    (cut6_3_z_up r 3 5 h51 h52 h53 h54)

theorem seed14394 (r : Model) : Yes (asgn r) (seeds 14394) :=
  moveClause r 14394 (sparseMask 0x41023c0240024202440278027c027e028002aa02ac02ae04010436043a043c043e048e049004920494049604c004c204c406340638063a063c066406660668066a066c06aa06ac06ae07d607d807da07dc07de080008020804080608260828082a082c0a1d0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq797 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq540 r) rfl
  let h9 := pos h (eq542 r) rfl
  let h10 := pos h (eq543 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq319 r) rfl
  let h19 := pos h (eq320 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq587 r) rfl
  let h25 := pos h (eq588 r) rfl
  let h26 := pos h (eq1044 r) rfl
  let h27 := pos h (eq1045 r) rfl
  let h28 := pos h (eq1046 r) rfl
  let h29 := pos h (eq1047 r) rfl
  let h30 := pos h (eq287 r) rfl
  let h31 := pos h (eq289 r) rfl
  let h32 := pos h (eq290 r) rfl
  let h33 := pos h (eq291 r) rfl
  let h34 := pos h (eq819 r) rfl
  let h35 := pos h (eq820 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq1025 r) rfl
  let h40 := pos h (eq1026 r) rfl
  let h41 := pos h (eq1027 r) rfl
  let h42 := pos h (eq1028 r) rfl
  let h43 := pos h (eq342 r) rfl
  let h44 := pos h (eq343 r) rfl
  let h45 := pos h (eq344 r) rfl
  let h46 := pos h (eq854 r) rfl
  let h47 := pos h (eq855 r) rfl
  let h48 := pos h (eq856 r) rfl
  let h49 := pos h (eq609 r) rfl
  let h50 := pos h (eq610 r) rfl
  let h51 := pos h (eq611 r) rfl
  fourTest r.q 1 5 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_7_up r 1 h4 h5 h6 h7)
    (cut1_3_7_5p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 3 h12 h13 h14 h15 h16)
    (cut5_1_z_7p r 1 h17 h18 h19 h20)
    (cut5_3_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_7_z_up r 1 3 h26 h27 h28 h29)
    (cut3_1_5_7p r h30 h31 h32 h33)
    (cut3_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut3_7_5_up r 3 h39 h40 h41 h42)
    (cut7_1_z_up r 3 7 h43 h44 h45)
    (cut7_5_z_up r 3 1 h46 h47 h48)
    (cut7_3_z_up r 3 5 h49 h50 h51)

theorem seed14395 (r : Model) : Yes (asgn r) (seeds 14395) :=
  moveClause r 14395 (sparseMask 0x4b023c023e024202440278027a027e028002c002c2040104360438043c043e048e049004920494049604d604d806340636063a063c066406660668066a066c06be06c008860888088a088c088e08ac08ae08b008b208ce08d008d208d40a1d0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq540 r) rfl
  let h9 := pos h (eq541 r) rfl
  let h10 := pos h (eq543 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1094 r) rfl
  let h15 := pos h (eq1095 r) rfl
  let h16 := pos h (eq1096 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq318 r) rfl
  let h19 := pos h (eq320 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq587 r) rfl
  let h25 := pos h (eq588 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1130 r) rfl
  let h29 := pos h (eq1131 r) rfl
  let h30 := pos h (eq287 r) rfl
  let h31 := pos h (eq288 r) rfl
  let h32 := pos h (eq290 r) rfl
  let h33 := pos h (eq291 r) rfl
  let h34 := pos h (eq819 r) rfl
  let h35 := pos h (eq820 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq1111 r) rfl
  let h40 := pos h (eq1112 r) rfl
  let h41 := pos h (eq1113 r) rfl
  let h42 := pos h (eq1114 r) rfl
  let h43 := pos h (eq353 r) rfl
  let h44 := pos h (eq354 r) rfl
  let h45 := pos h (eq864 r) rfl
  let h46 := pos h (eq865 r) rfl
  let h47 := pos h (eq620 r) rfl
  let h48 := pos h (eq621 r) rfl
  fourTest r.q 1 5 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_8_up r 1 h4 h5 h6 h7)
    (cut1_3_8_5p r h8 h9 h10 h11)
    (cut1_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut5_1_z_8p r 1 h17 h18 h19 h20)
    (cut5_3_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_8_z_up r 1 3 h26 h27 h28 h29)
    (cut3_1_5_8p r h30 h31 h32 h33)
    (cut3_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut3_8_5_up r 3 h39 h40 h41 h42)
    (cut8_1_z_up r 3 8 h43 h44)
    (cut8_5_z_up r 3 1 h45 h46)
    (cut8_3_z_up r 3 5 h47 h48)

theorem seed14396 (r : Model) : Yes (asgn r) (seeds 14396) :=
  moveClause r 14396 (sparseMask 0x55023c023e024002440278027a027c028002d4040104360438043a043e048e049004920494049604ea063406360638063c066406660668066a066c06d00918091a091c091e092009360938093a093c09500952095409560a1d0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq540 r) rfl
  let h9 := pos h (eq541 r) rfl
  let h10 := pos h (eq542 r) rfl
  let h11 := pos h (eq544 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1167 r) rfl
  let h15 := pos h (eq1168 r) rfl
  let h16 := pos h (eq1169 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq318 r) rfl
  let h19 := pos h (eq319 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq587 r) rfl
  let h25 := pos h (eq588 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1195 r) rfl
  let h29 := pos h (eq1196 r) rfl
  let h30 := pos h (eq287 r) rfl
  let h31 := pos h (eq288 r) rfl
  let h32 := pos h (eq289 r) rfl
  let h33 := pos h (eq291 r) rfl
  let h34 := pos h (eq819 r) rfl
  let h35 := pos h (eq820 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq1180 r) rfl
  let h40 := pos h (eq1181 r) rfl
  let h41 := pos h (eq1182 r) rfl
  let h42 := pos h (eq1183 r) rfl
  let h43 := pos h (eq363 r) rfl
  let h44 := pos h (eq873 r) rfl
  let h45 := pos h (eq630 r) rfl
  fourTest r.q 1 5 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_9_up r 1 h4 h5 h6 h7)
    (cut1_3_9_5p r h8 h9 h10 h11)
    (cut1_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut5_1_z_9p r 1 h17 h18 h19 h20)
    (cut5_3_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_9_z_up r 1 3 h26 h27 h28 h29)
    (cut3_1_5_9p r h30 h31 h32 h33)
    (cut3_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut3_9_5_up r 3 h39 h40 h41 h42)
    (cut9_1_z_up r 3 9 h43)
    (cut9_5_z_up r 3 1 h44)
    (cut9_3_z_up r 3 5 h45)

theorem seed14397 (r : Model) : Yes (asgn r) (seeds 14397) :=
  moveClause r 14397 (sparseMask 0x5f023c023e024002420278027a027c027e040104360438043a043c048e0490049204940496063406360638063a066406660668066a066c0988098a098c098e099009a209a409a609a809b809ba09bc09be0a1d0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq796 r) rfl
  let h6 := pos h (eq797 r) rfl
  let h7 := pos h (eq798 r) rfl
  let h8 := pos h (eq540 r) rfl
  let h9 := pos h (eq541 r) rfl
  let h10 := pos h (eq542 r) rfl
  let h11 := pos h (eq543 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1223 r) rfl
  let h15 := pos h (eq1224 r) rfl
  let h16 := pos h (eq1225 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq318 r) rfl
  let h19 := pos h (eq319 r) rfl
  let h20 := pos h (eq320 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq587 r) rfl
  let h25 := pos h (eq588 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1247 r) rfl
  let h29 := pos h (eq1248 r) rfl
  let h30 := pos h (eq287 r) rfl
  let h31 := pos h (eq288 r) rfl
  let h32 := pos h (eq289 r) rfl
  let h33 := pos h (eq290 r) rfl
  let h34 := pos h (eq819 r) rfl
  let h35 := pos h (eq820 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq1234 r) rfl
  let h40 := pos h (eq1235 r) rfl
  let h41 := pos h (eq1236 r) rfl
  let h42 := pos h (eq1237 r) rfl
  fourTest r.q 1 5 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_10_up r 1 h4 h5 h6 h7)
    (cut1_3_10_5p r h8 h9 h10 h11)
    (cut1_10_z_up r 10 3 h12 h13 h14 h15 h16)
    (cut5_1_z_10p r 1 h17 h18 h19 h20)
    (cut5_3_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_10_z_up r 1 3 h26 h27 h28 h29)
    (cut3_1_5_10p r h30 h31 h32 h33)
    (cut3_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut3_10_5_up r 3 h39 h40 h41 h42)
    (cut10_1_z_up r 3 10)
    (cut10_5_z_up r 3 1)
    (cut10_3_z_up r 3 5)

theorem seed14398 (r : Model) : Yes (asgn r) (seeds 14398) :=
  moveClause r 14398 (sparseMask 0x370260026202640266027a027c027e02800292029402960298050905400542054405460590059205940596059805aa05ac05ae05b006360638063a063c067c067e068006820684069406960698069a07100712071407160718075407560758075a0768076a076c076e0a1d0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq796 r) rfl
  let h5 := pos h (eq797 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq673 r) rfl
  let h9 := pos h (eq674 r) rfl
  let h10 := pos h (eq675 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq905 r) rfl
  let h13 := pos h (eq906 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq318 r) rfl
  let h18 := pos h (eq319 r) rfl
  let h19 := pos h (eq320 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq713 r) rfl
  let h22 := pos h (eq714 r) rfl
  let h23 := pos h (eq715 r) rfl
  let h24 := pos h (eq716 r) rfl
  let h25 := pos h (eq717 r) rfl
  let h26 := pos h (eq949 r) rfl
  let h27 := pos h (eq950 r) rfl
  let h28 := pos h (eq951 r) rfl
  let h29 := pos h (eq952 r) rfl
  let h30 := pos h (eq305 r) rfl
  let h31 := pos h (eq306 r) rfl
  let h32 := pos h (eq307 r) rfl
  let h33 := pos h (eq308 r) rfl
  let h34 := pos h (eq831 r) rfl
  let h35 := pos h (eq832 r) rfl
  let h36 := pos h (eq833 r) rfl
  let h37 := pos h (eq834 r) rfl
  let h38 := pos h (eq835 r) rfl
  let h39 := pos h (eq939 r) rfl
  let h40 := pos h (eq940 r) rfl
  let h41 := pos h (eq941 r) rfl
  let h42 := pos h (eq942 r) rfl
  let h43 := pos h (eq330 r) rfl
  let h44 := pos h (eq331 r) rfl
  let h45 := pos h (eq332 r) rfl
  let h46 := pos h (eq333 r) rfl
  let h47 := pos h (eq843 r) rfl
  let h48 := pos h (eq844 r) rfl
  let h49 := pos h (eq845 r) rfl
  let h50 := pos h (eq846 r) rfl
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  fourTest r.q 1 5 4 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_6_up r 1 h4 h5 h6 h7)
    (cut1_4_6_5p r h8 h9 h10 h11)
    (cut1_6_z_up r 6 4 h12 h13 h14 h15 h16)
    (cut5_1_z_6p r 1 h17 h18 h19 h20)
    (cut5_4_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_6_z_up r 1 4 h26 h27 h28 h29)
    (cut4_1_5_6p r h30 h31 h32 h33)
    (cut4_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut4_6_5_up r 4 h39 h40 h41 h42)
    (cut6_1_z_up r 4 6 h43 h44 h45 h46)
    (cut6_5_z_up r 4 1 h47 h48 h49 h50)
    (cut6_4_z_up r 4 5 h51 h52 h53 h54)

theorem seed14399 (r : Model) : Yes (asgn r) (seeds 14399) :=
  moveClause r 14399 (sparseMask 0x41025e0262026402660278027c027e028002aa02ac02ae0509053e0542054405460590059205940596059805c205c405c606340638063a063c067c067e06800682068406aa06ac06ae07d607d807da07dc07de081408160818081a08260828082a082c0a1d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1296 r) rfl
  let h2 := neg h (eq646 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq795 r) rfl
  let h5 := pos h (eq797 r) rfl
  let h6 := pos h (eq798 r) rfl
  let h7 := pos h (eq799 r) rfl
  let h8 := pos h (eq672 r) rfl
  let h9 := pos h (eq674 r) rfl
  let h10 := pos h (eq675 r) rfl
  let h11 := pos h (eq676 r) rfl
  let h12 := pos h (eq1004 r) rfl
  let h13 := pos h (eq1005 r) rfl
  let h14 := pos h (eq1006 r) rfl
  let h15 := pos h (eq1007 r) rfl
  let h16 := pos h (eq1008 r) rfl
  let h17 := pos h (eq317 r) rfl
  let h18 := pos h (eq319 r) rfl
  let h19 := pos h (eq320 r) rfl
  let h20 := pos h (eq321 r) rfl
  let h21 := pos h (eq713 r) rfl
  let h22 := pos h (eq714 r) rfl
  let h23 := pos h (eq715 r) rfl
  let h24 := pos h (eq716 r) rfl
  let h25 := pos h (eq717 r) rfl
  let h26 := pos h (eq1044 r) rfl
  let h27 := pos h (eq1045 r) rfl
  let h28 := pos h (eq1046 r) rfl
  let h29 := pos h (eq1047 r) rfl
  let h30 := pos h (eq304 r) rfl
  let h31 := pos h (eq306 r) rfl
  let h32 := pos h (eq307 r) rfl
  let h33 := pos h (eq308 r) rfl
  let h34 := pos h (eq831 r) rfl
  let h35 := pos h (eq832 r) rfl
  let h36 := pos h (eq833 r) rfl
  let h37 := pos h (eq834 r) rfl
  let h38 := pos h (eq835 r) rfl
  let h39 := pos h (eq1035 r) rfl
  let h40 := pos h (eq1036 r) rfl
  let h41 := pos h (eq1037 r) rfl
  let h42 := pos h (eq1038 r) rfl
  let h43 := pos h (eq342 r) rfl
  let h44 := pos h (eq343 r) rfl
  let h45 := pos h (eq344 r) rfl
  let h46 := pos h (eq854 r) rfl
  let h47 := pos h (eq855 r) rfl
  let h48 := pos h (eq856 r) rfl
  let h49 := pos h (eq738 r) rfl
  let h50 := pos h (eq739 r) rfl
  let h51 := pos h (eq740 r) rfl
  fourTest r.q 1 5 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut1_5_7_up r 1 h4 h5 h6 h7)
    (cut1_4_7_5p r h8 h9 h10 h11)
    (cut1_7_z_up r 7 4 h12 h13 h14 h15 h16)
    (cut5_1_z_7p r 1 h17 h18 h19 h20)
    (cut5_4_z_up r 1 5 h21 h22 h23 h24 h25)
    (cut5_7_z_up r 1 4 h26 h27 h28 h29)
    (cut4_1_5_7p r h30 h31 h32 h33)
    (cut4_5_z_up r 5 1 h34 h35 h36 h37 h38)
    (cut4_7_5_up r 4 h39 h40 h41 h42)
    (cut7_1_z_up r 4 7 h43 h44 h45)
    (cut7_5_z_up r 4 1 h46 h47 h48)
    (cut7_4_z_up r 4 5 h49 h50 h51)

end ElevenFiveSAT
