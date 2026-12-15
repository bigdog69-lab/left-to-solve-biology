import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed15520 (r : Model) : Yes (asgn r) (seeds 15520) :=
  moveClause r 15520 (sparseMask 0x5b00ff0106010a010e011601340138013c014401c005120518051e052a0590059205940596059805ec060c061206180624067c067e06800682068406d0090009040908090c0912094409460948094a09500952095409560b710b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq1187 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq132 r) rfl
  let h9 := pos h (eq134 r) rfl
  let h10 := pos h (eq136 r) rfl
  let h11 := pos h (eq140 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq650 r) rfl
  let h21 := pos h (eq653 r) rfl
  let h22 := pos h (eq656 r) rfl
  let h23 := pos h (eq662 r) rfl
  let h24 := pos h (eq1153 r) rfl
  let h25 := pos h (eq1155 r) rfl
  let h26 := pos h (eq1157 r) rfl
  let h27 := pos h (eq1159 r) rfl
  let h28 := pos h (eq1162 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq778 r) rfl
  let h31 := pos h (eq781 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq713 r) rfl
  let h34 := pos h (eq714 r) rfl
  let h35 := pos h (eq715 r) rfl
  let h36 := pos h (eq716 r) rfl
  let h37 := pos h (eq717 r) rfl
  let h38 := pos h (eq1193 r) rfl
  let h39 := pos h (eq1194 r) rfl
  let h40 := pos h (eq1195 r) rfl
  let h41 := pos h (eq1196 r) rfl
  let h42 := pos h (eq155 r) rfl
  let h43 := pos h (eq157 r) rfl
  let h44 := pos h (eq159 r) rfl
  let h45 := pos h (eq163 r) rfl
  fourTest r.q 4 9 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_5_up r 4 h4 h5 h6 h7)
    (cut4_0_5_9p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 0 h12 h13 h14 h15 h16)
    (cut9_4_z_up r 4 5 h17)
    (cut9_0_z_up r 4 9 h18)
    (cut9_5_z_up r 4 0 h19)
    (cut0_4_9_5p r h20 h21 h22 h23)
    (cut0_9_z_up r 9 4 h24 h25 h26 h27 h28)
    (cut0_5_9_up r 0 h29 h30 h31 h32)
    (cut5_4_z_up r 0 5 h33 h34 h35 h36 h37)
    (cut5_9_z_up r 0 4 h38 h39 h40 h41)
    (cut5_0_z_9p r 0 h42 h43 h44 h45)

theorem seed15521 (r : Model) : Yes (asgn r) (seeds 15521) :=
  moveClause r 15521 (sparseMask 0x5b01020103010a010e011601600164016c01c0050c0518051e052a05aa05ac05ae05b005ec06ea06f006f607020752075407560758075a079e090009040908090c0912094209460948094a095c095e09600b710bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq130 r) rfl
  let h9 := pos h (eq134 r) rfl
  let h10 := pos h (eq136 r) rfl
  let h11 := pos h (eq140 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq647 r) rfl
  let h21 := pos h (eq653 r) rfl
  let h22 := pos h (eq656 r) rfl
  let h23 := pos h (eq662 r) rfl
  let h24 := pos h (eq1153 r) rfl
  let h25 := pos h (eq1155 r) rfl
  let h26 := pos h (eq1157 r) rfl
  let h27 := pos h (eq1159 r) rfl
  let h28 := pos h (eq1162 r) rfl
  let h29 := pos h (eq886 r) rfl
  let h30 := pos h (eq889 r) rfl
  let h31 := pos h (eq892 r) rfl
  let h32 := pos h (eq898 r) rfl
  let h33 := pos h (eq726 r) rfl
  let h34 := pos h (eq727 r) rfl
  let h35 := pos h (eq728 r) rfl
  let h36 := pos h (eq729 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq177 r) rfl
  let h41 := pos h (eq179 r) rfl
  let h42 := pos h (eq183 r) rfl
  fourTest r.q 4 9 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_6_up r 4 h4 h5 h6 h7)
    (cut4_0_6_9p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut9_4_z_up r 4 6 h17)
    (cut9_0_z_up r 4 9 h18)
    (cut9_6_z_up r 4 0 h19)
    (cut0_4_9_6p r h20 h21 h22 h23)
    (cut0_9_z_up r 9 4 h24 h25 h26 h27 h28)
    (cut0_6_9_up r 0 h29 h30 h31 h32)
    (cut6_4_z_up r 0 6 h33 h34 h35 h36)
    (cut6_9_z_up r 0 4 h37 h38 h39)
    (cut6_0_z_9p r 0 h40 h41 h42)

theorem seed15522 (r : Model) : Yes (asgn r) (seeds 15522) :=
  moveClause r 15522 (sparseMask 0x5b010201060107010e01160186018e01c0050c0512051e052a05c205c405c605ec07b407b807be07ca0812081408160818081a0856090009040908090c0912094209440948094a096609680b710c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq130 r) rfl
  let h9 := pos h (eq132 r) rfl
  let h10 := pos h (eq136 r) rfl
  let h11 := pos h (eq140 r) rfl
  let h12 := pos h (eq1034 r) rfl
  let h13 := pos h (eq1035 r) rfl
  let h14 := pos h (eq1036 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq647 r) rfl
  let h21 := pos h (eq650 r) rfl
  let h22 := pos h (eq656 r) rfl
  let h23 := pos h (eq662 r) rfl
  let h24 := pos h (eq1153 r) rfl
  let h25 := pos h (eq1155 r) rfl
  let h26 := pos h (eq1157 r) rfl
  let h27 := pos h (eq1159 r) rfl
  let h28 := pos h (eq1162 r) rfl
  let h29 := pos h (eq987 r) rfl
  let h30 := pos h (eq989 r) rfl
  let h31 := pos h (eq992 r) rfl
  let h32 := pos h (eq998 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq196 r) rfl
  let h39 := pos h (eq200 r) rfl
  fourTest r.q 4 9 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_7_up r 4 h4 h5 h6 h7)
    (cut4_0_7_9p r h8 h9 h10 h11)
    (cut4_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut9_4_z_up r 4 7 h17)
    (cut9_0_z_up r 4 9 h18)
    (cut9_7_z_up r 4 0 h19)
    (cut0_4_9_7p r h20 h21 h22 h23)
    (cut0_9_z_up r 9 4 h24 h25 h26 h27 h28)
    (cut0_7_9_up r 0 h29 h30 h31 h32)
    (cut7_4_z_up r 0 7 h33 h34 h35)
    (cut7_9_z_up r 0 4 h36 h37)
    (cut7_0_z_9p r 0 h38 h39)

theorem seed15523 (r : Model) : Yes (asgn r) (seeds 15523) :=
  moveClause r 15523 (sparseMask 0xff01f7025e0260026202660278027a027c028002d4053e0540054205460590059205940596059805ec063406360638063c067c067e06800682068406d00918091a091c091e0920094409460948094a09500952095409560a1d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq1187 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq304 r) rfl
  let h9 := pos h (eq305 r) rfl
  let h10 := pos h (eq306 r) rfl
  let h11 := pos h (eq308 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq673 r) rfl
  let h22 := pos h (eq674 r) rfl
  let h23 := pos h (eq676 r) rfl
  let h24 := pos h (eq1165 r) rfl
  let h25 := pos h (eq1166 r) rfl
  let h26 := pos h (eq1167 r) rfl
  let h27 := pos h (eq1168 r) rfl
  let h28 := pos h (eq1169 r) rfl
  let h29 := pos h (eq795 r) rfl
  let h30 := pos h (eq796 r) rfl
  let h31 := pos h (eq797 r) rfl
  let h32 := pos h (eq799 r) rfl
  let h33 := pos h (eq713 r) rfl
  let h34 := pos h (eq714 r) rfl
  let h35 := pos h (eq715 r) rfl
  let h36 := pos h (eq716 r) rfl
  let h37 := pos h (eq717 r) rfl
  let h38 := pos h (eq1193 r) rfl
  let h39 := pos h (eq1194 r) rfl
  let h40 := pos h (eq1195 r) rfl
  let h41 := pos h (eq1196 r) rfl
  let h42 := pos h (eq317 r) rfl
  let h43 := pos h (eq318 r) rfl
  let h44 := pos h (eq319 r) rfl
  let h45 := pos h (eq321 r) rfl
  fourTest r.q 4 9 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_5_up r 4 h4 h5 h6 h7)
    (cut4_1_5_9p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 1 h12 h13 h14 h15 h16)
    (cut9_4_z_up r 4 5 h17)
    (cut9_1_z_up r 4 9 h18)
    (cut9_5_z_up r 4 1 h19)
    (cut1_4_9_5p r h20 h21 h22 h23)
    (cut1_9_z_up r 9 4 h24 h25 h26 h27 h28)
    (cut1_5_9_up r 1 h29 h30 h31 h32)
    (cut5_4_z_up r 1 5 h33 h34 h35 h36 h37)
    (cut5_9_z_up r 1 4 h38 h39 h40 h41)
    (cut5_1_z_9p r 1 h42 h43 h44 h45)

theorem seed15524 (r : Model) : Yes (asgn r) (seeds 15524) :=
  moveClause r 15524 (sparseMask 0x10301f7025c02600262026602920294029802d4053c05400542054605aa05ac05ae05b005ec07100712071407180752075407560758075a079e0918091a091c091e0920094209460948094a095c095e09600a2b0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq303 r) rfl
  let h9 := pos h (eq305 r) rfl
  let h10 := pos h (eq306 r) rfl
  let h11 := pos h (eq308 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq671 r) rfl
  let h21 := pos h (eq673 r) rfl
  let h22 := pos h (eq674 r) rfl
  let h23 := pos h (eq676 r) rfl
  let h24 := pos h (eq1165 r) rfl
  let h25 := pos h (eq1166 r) rfl
  let h26 := pos h (eq1167 r) rfl
  let h27 := pos h (eq1168 r) rfl
  let h28 := pos h (eq1169 r) rfl
  let h29 := pos h (eq905 r) rfl
  let h30 := pos h (eq906 r) rfl
  let h31 := pos h (eq907 r) rfl
  let h32 := pos h (eq909 r) rfl
  let h33 := pos h (eq726 r) rfl
  let h34 := pos h (eq727 r) rfl
  let h35 := pos h (eq728 r) rfl
  let h36 := pos h (eq729 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq330 r) rfl
  let h41 := pos h (eq331 r) rfl
  let h42 := pos h (eq333 r) rfl
  fourTest r.q 4 9 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_6_up r 4 h4 h5 h6 h7)
    (cut4_1_6_9p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 1 h12 h13 h14 h15 h16)
    (cut9_4_z_up r 4 6 h17)
    (cut9_1_z_up r 4 9 h18)
    (cut9_6_z_up r 4 1 h19)
    (cut1_4_9_6p r h20 h21 h22 h23)
    (cut1_9_z_up r 9 4 h24 h25 h26 h27 h28)
    (cut1_6_9_up r 1 h29 h30 h31 h32)
    (cut6_4_z_up r 1 6 h33 h34 h35 h36)
    (cut6_9_z_up r 1 4 h37 h38 h39)
    (cut6_1_z_9p r 1 h40 h41 h42)

theorem seed15525 (r : Model) : Yes (asgn r) (seeds 15525) :=
  moveClause r 15525 (sparseMask 0xff030b036c036e0370037403860388038a038e03e2055a055c055e05620590059205940596059805ec064c064e06500654067c067e06800682068406d009260928092a092c092e094409460948094a09500952095409560a8b0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq1187 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq439 r) rfl
  let h9 := pos h (eq440 r) rfl
  let h10 := pos h (eq441 r) rfl
  let h11 := pos h (eq443 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq686 r) rfl
  let h21 := pos h (eq687 r) rfl
  let h22 := pos h (eq688 r) rfl
  let h23 := pos h (eq690 r) rfl
  let h24 := pos h (eq1172 r) rfl
  let h25 := pos h (eq1173 r) rfl
  let h26 := pos h (eq1174 r) rfl
  let h27 := pos h (eq1175 r) rfl
  let h28 := pos h (eq1176 r) rfl
  let h29 := pos h (eq807 r) rfl
  let h30 := pos h (eq808 r) rfl
  let h31 := pos h (eq809 r) rfl
  let h32 := pos h (eq811 r) rfl
  let h33 := pos h (eq713 r) rfl
  let h34 := pos h (eq714 r) rfl
  let h35 := pos h (eq715 r) rfl
  let h36 := pos h (eq716 r) rfl
  let h37 := pos h (eq717 r) rfl
  let h38 := pos h (eq1193 r) rfl
  let h39 := pos h (eq1194 r) rfl
  let h40 := pos h (eq1195 r) rfl
  let h41 := pos h (eq1196 r) rfl
  let h42 := pos h (eq452 r) rfl
  let h43 := pos h (eq453 r) rfl
  let h44 := pos h (eq454 r) rfl
  let h45 := pos h (eq456 r) rfl
  fourTest r.q 4 9 2 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_5_up r 4 h4 h5 h6 h7)
    (cut4_2_5_9p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 2 h12 h13 h14 h15 h16)
    (cut9_4_z_up r 4 5 h17)
    (cut9_2_z_up r 4 9 h18)
    (cut9_5_z_up r 4 2 h19)
    (cut2_4_9_5p r h20 h21 h22 h23)
    (cut2_9_z_up r 9 4 h24 h25 h26 h27 h28)
    (cut2_5_9_up r 2 h29 h30 h31 h32)
    (cut5_4_z_up r 2 5 h33 h34 h35 h36 h37)
    (cut5_9_z_up r 2 4 h38 h39 h40 h41)
    (cut5_2_z_9p r 2 h42 h43 h44 h45)

theorem seed15526 (r : Model) : Yes (asgn r) (seeds 15526) :=
  moveClause r 15526 (sparseMask 0x103030b036a036e0370037403a003a203a603e20558055c055e056205aa05ac05ae05b005ec07260728072a072e0752075407560758075a079e09260928092a092c092e094209460948094a095c095e09600a970b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq438 r) rfl
  let h9 := pos h (eq440 r) rfl
  let h10 := pos h (eq441 r) rfl
  let h11 := pos h (eq443 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq685 r) rfl
  let h21 := pos h (eq687 r) rfl
  let h22 := pos h (eq688 r) rfl
  let h23 := pos h (eq690 r) rfl
  let h24 := pos h (eq1172 r) rfl
  let h25 := pos h (eq1173 r) rfl
  let h26 := pos h (eq1174 r) rfl
  let h27 := pos h (eq1175 r) rfl
  let h28 := pos h (eq1176 r) rfl
  let h29 := pos h (eq916 r) rfl
  let h30 := pos h (eq917 r) rfl
  let h31 := pos h (eq918 r) rfl
  let h32 := pos h (eq920 r) rfl
  let h33 := pos h (eq726 r) rfl
  let h34 := pos h (eq727 r) rfl
  let h35 := pos h (eq728 r) rfl
  let h36 := pos h (eq729 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq465 r) rfl
  let h41 := pos h (eq466 r) rfl
  let h42 := pos h (eq468 r) rfl
  fourTest r.q 4 9 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_6_up r 4 h4 h5 h6 h7)
    (cut4_2_6_9p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 2 h12 h13 h14 h15 h16)
    (cut9_4_z_up r 4 6 h17)
    (cut9_2_z_up r 4 9 h18)
    (cut9_6_z_up r 4 2 h19)
    (cut2_4_9_6p r h20 h21 h22 h23)
    (cut2_9_z_up r 9 4 h24 h25 h26 h27 h28)
    (cut2_6_9_up r 2 h29 h30 h31 h32)
    (cut6_4_z_up r 2 6 h33 h34 h35 h36)
    (cut6_9_z_up r 2 4 h37 h38 h39)
    (cut6_2_z_9p r 2 h40 h41 h42)

theorem seed15527 (r : Model) : Yes (asgn r) (seeds 15527) :=
  moveClause r 15527 (sparseMask 0x107030b036a036c0370037403b803bc03e20558055a055e056205c205c405c605ec07ea07ec07ee07f20812081408160818081a085609260928092a092c092e094209440948094a096609680aa10b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq438 r) rfl
  let h9 := pos h (eq439 r) rfl
  let h10 := pos h (eq441 r) rfl
  let h11 := pos h (eq443 r) rfl
  let h12 := pos h (eq1034 r) rfl
  let h13 := pos h (eq1035 r) rfl
  let h14 := pos h (eq1036 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq685 r) rfl
  let h21 := pos h (eq686 r) rfl
  let h22 := pos h (eq688 r) rfl
  let h23 := pos h (eq690 r) rfl
  let h24 := pos h (eq1172 r) rfl
  let h25 := pos h (eq1173 r) rfl
  let h26 := pos h (eq1174 r) rfl
  let h27 := pos h (eq1175 r) rfl
  let h28 := pos h (eq1176 r) rfl
  let h29 := pos h (eq1014 r) rfl
  let h30 := pos h (eq1015 r) rfl
  let h31 := pos h (eq1016 r) rfl
  let h32 := pos h (eq1018 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq477 r) rfl
  let h39 := pos h (eq479 r) rfl
  fourTest r.q 4 9 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_7_up r 4 h4 h5 h6 h7)
    (cut4_2_7_9p r h8 h9 h10 h11)
    (cut4_7_z_up r 7 2 h12 h13 h14 h15 h16)
    (cut9_4_z_up r 4 7 h17)
    (cut9_2_z_up r 4 9 h18)
    (cut9_7_z_up r 4 2 h19)
    (cut2_4_9_7p r h20 h21 h22 h23)
    (cut2_9_z_up r 9 4 h24 h25 h26 h27 h28)
    (cut2_7_9_up r 2 h29 h30 h31 h32)
    (cut7_4_z_up r 2 7 h33 h34 h35)
    (cut7_9_z_up r 2 4 h36 h37)
    (cut7_2_z_9p r 2 h38 h39)

theorem seed15528 (r : Model) : Yes (asgn r) (seeds 15528) :=
  moveClause r 15528 (sparseMask 0xff0419047404760478047c048e04900492049604ea05760578057a057e0590059205940596059805ec066406660668066c067c067e06800682068406d0093409360938093a093c094409460948094a09500952095409560aed0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq1187 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq571 r) rfl
  let h9 := pos h (eq572 r) rfl
  let h10 := pos h (eq573 r) rfl
  let h11 := pos h (eq575 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq700 r) rfl
  let h21 := pos h (eq701 r) rfl
  let h22 := pos h (eq702 r) rfl
  let h23 := pos h (eq704 r) rfl
  let h24 := pos h (eq1179 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq819 r) rfl
  let h30 := pos h (eq820 r) rfl
  let h31 := pos h (eq821 r) rfl
  let h32 := pos h (eq823 r) rfl
  let h33 := pos h (eq713 r) rfl
  let h34 := pos h (eq714 r) rfl
  let h35 := pos h (eq715 r) rfl
  let h36 := pos h (eq716 r) rfl
  let h37 := pos h (eq717 r) rfl
  let h38 := pos h (eq1193 r) rfl
  let h39 := pos h (eq1194 r) rfl
  let h40 := pos h (eq1195 r) rfl
  let h41 := pos h (eq1196 r) rfl
  let h42 := pos h (eq584 r) rfl
  let h43 := pos h (eq585 r) rfl
  let h44 := pos h (eq586 r) rfl
  let h45 := pos h (eq588 r) rfl
  fourTest r.q 4 9 3 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_5_up r 4 h4 h5 h6 h7)
    (cut4_3_5_9p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 3 h12 h13 h14 h15 h16)
    (cut9_4_z_up r 4 5 h17)
    (cut9_3_z_up r 4 9 h18)
    (cut9_5_z_up r 4 3 h19)
    (cut3_4_9_5p r h20 h21 h22 h23)
    (cut3_9_z_up r 9 4 h24 h25 h26 h27 h28)
    (cut3_5_9_up r 3 h29 h30 h31 h32)
    (cut5_4_z_up r 3 5 h33 h34 h35 h36 h37)
    (cut5_9_z_up r 3 4 h38 h39 h40 h41)
    (cut5_3_z_9p r 3 h42 h43 h44 h45)

theorem seed15529 (r : Model) : Yes (asgn r) (seeds 15529) :=
  moveClause r 15529 (sparseMask 0x1030419047204760478047c04a804aa04ae04ea05740578057a057e05aa05ac05ae05b005ec073c073e074007440752075407560758075a079e093409360938093a093c094209460948094a095c095e09600af90b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq570 r) rfl
  let h9 := pos h (eq572 r) rfl
  let h10 := pos h (eq573 r) rfl
  let h11 := pos h (eq575 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq699 r) rfl
  let h21 := pos h (eq701 r) rfl
  let h22 := pos h (eq702 r) rfl
  let h23 := pos h (eq704 r) rfl
  let h24 := pos h (eq1179 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq927 r) rfl
  let h30 := pos h (eq928 r) rfl
  let h31 := pos h (eq929 r) rfl
  let h32 := pos h (eq931 r) rfl
  let h33 := pos h (eq726 r) rfl
  let h34 := pos h (eq727 r) rfl
  let h35 := pos h (eq728 r) rfl
  let h36 := pos h (eq729 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq597 r) rfl
  let h41 := pos h (eq598 r) rfl
  let h42 := pos h (eq600 r) rfl
  fourTest r.q 4 9 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_6_up r 4 h4 h5 h6 h7)
    (cut4_3_6_9p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 3 h12 h13 h14 h15 h16)
    (cut9_4_z_up r 4 6 h17)
    (cut9_3_z_up r 4 9 h18)
    (cut9_6_z_up r 4 3 h19)
    (cut3_4_9_6p r h20 h21 h22 h23)
    (cut3_9_z_up r 9 4 h24 h25 h26 h27 h28)
    (cut3_6_9_up r 3 h29 h30 h31 h32)
    (cut6_4_z_up r 3 6 h33 h34 h35 h36)
    (cut6_9_z_up r 3 4 h37 h38 h39)
    (cut6_3_z_9p r 3 h40 h41 h42)

theorem seed15530 (r : Model) : Yes (asgn r) (seeds 15530) :=
  moveClause r 15530 (sparseMask 0x1070419047204740478047c04c004c404ea05740576057a057e05c205c405c605ec07fe0800080208060812081408160818081a0856093409360938093a093c094209440948094a096609680b030b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq570 r) rfl
  let h9 := pos h (eq571 r) rfl
  let h10 := pos h (eq573 r) rfl
  let h11 := pos h (eq575 r) rfl
  let h12 := pos h (eq1034 r) rfl
  let h13 := pos h (eq1035 r) rfl
  let h14 := pos h (eq1036 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq699 r) rfl
  let h21 := pos h (eq700 r) rfl
  let h22 := pos h (eq702 r) rfl
  let h23 := pos h (eq704 r) rfl
  let h24 := pos h (eq1179 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq1024 r) rfl
  let h30 := pos h (eq1025 r) rfl
  let h31 := pos h (eq1026 r) rfl
  let h32 := pos h (eq1028 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq609 r) rfl
  let h39 := pos h (eq611 r) rfl
  fourTest r.q 4 9 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_7_up r 4 h4 h5 h6 h7)
    (cut4_3_7_9p r h8 h9 h10 h11)
    (cut4_7_z_up r 7 3 h12 h13 h14 h15 h16)
    (cut9_4_z_up r 4 7 h17)
    (cut9_3_z_up r 4 9 h18)
    (cut9_7_z_up r 4 3 h19)
    (cut3_4_9_7p r h20 h21 h22 h23)
    (cut3_9_z_up r 9 4 h24 h25 h26 h27 h28)
    (cut3_7_9_up r 3 h29 h30 h31 h32)
    (cut7_4_z_up r 3 7 h33 h34 h35)
    (cut7_9_z_up r 3 4 h36 h37)
    (cut7_3_z_9p r 3 h38 h39)

theorem seed15531 (r : Model) : Yes (asgn r) (seeds 15531) :=
  moveClause r 15531 (sparseMask 0x10b0419047204740476047c04d804ea057405760578057e05d805da05ec08aa08ac08ae08b208bc08be08c008c208c408f6093409360938093a093c094209440946094a096e0b0b0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1188 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq570 r) rfl
  let h9 := pos h (eq571 r) rfl
  let h10 := pos h (eq572 r) rfl
  let h11 := pos h (eq575 r) rfl
  let h12 := pos h (eq1119 r) rfl
  let h13 := pos h (eq1120 r) rfl
  let h14 := pos h (eq1121 r) rfl
  let h15 := pos h (eq1122 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq1148 r) rfl
  let h20 := pos h (eq699 r) rfl
  let h21 := pos h (eq700 r) rfl
  let h22 := pos h (eq701 r) rfl
  let h23 := pos h (eq704 r) rfl
  let h24 := pos h (eq1179 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq1110 r) rfl
  let h30 := pos h (eq1111 r) rfl
  let h31 := pos h (eq1112 r) rfl
  let h32 := pos h (eq1114 r) rfl
  let h33 := pos h (eq749 r) rfl
  let h34 := pos h (eq750 r) rfl
  let h35 := pos h (eq1208 r) rfl
  let h36 := pos h (eq621 r) rfl
  fourTest r.q 4 9 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_8_up r 4 h4 h5 h6 h7)
    (cut4_3_8_9p r h8 h9 h10 h11)
    (cut4_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut9_4_z_up r 4 8 h17)
    (cut9_3_z_up r 4 9 h18)
    (cut9_8_z_up r 4 3 h19)
    (cut3_4_9_8p r h20 h21 h22 h23)
    (cut3_9_z_up r 9 4 h24 h25 h26 h27 h28)
    (cut3_8_9_up r 3 h29 h30 h31 h32)
    (cut8_4_z_up r 3 8 h33 h34)
    (cut8_9_z_up r 3 4 h35)
    (cut8_3_z_9p r 3 h36)

theorem seed15532 (r : Model) : Yes (asgn r) (seeds 15532) :=
  moveClause r 15532 (sparseMask 0xff059205940596059805aa05ac05b005ec0609067e06800682068406940696069a06d006f907540756075a0768076a076e079e094409460948094a095209540956095c095e09600b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq1187 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq939 r) rfl
  let h9 := pos h (eq940 r) rfl
  let h10 := pos h (eq942 r) rfl
  let h11 := pos h (eq832 r) rfl
  let h12 := pos h (eq833 r) rfl
  let h13 := pos h (eq834 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq726 r) rfl
  let h19 := pos h (eq727 r) rfl
  let h20 := pos h (eq729 r) rfl
  let h21 := pos h (eq1199 r) rfl
  let h22 := pos h (eq1200 r) rfl
  let h23 := pos h (eq1201 r) rfl
  let h24 := pos h (eq843 r) rfl
  let h25 := pos h (eq844 r) rfl
  let h26 := pos h (eq846 r) rfl
  let h27 := pos h (eq714 r) rfl
  let h28 := pos h (eq715 r) rfl
  let h29 := pos h (eq716 r) rfl
  let h30 := pos h (eq717 r) rfl
  let h31 := pos h (eq1194 r) rfl
  let h32 := pos h (eq1195 r) rfl
  let h33 := pos h (eq1196 r) rfl
  let h34 := pos h (eq949 r) rfl
  let h35 := pos h (eq950 r) rfl
  let h36 := pos h (eq952 r) rfl
  fourTest r.q 4 9 6 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_9_5_up r 4 h4 h5 h6 h7)
    (cut4_6_5_9p r h8 h9 h10)
    (cut4_5_z_6p r 5 h11 h12 h13 h14)
    (cut9_4_z_up r 4 5 h15)
    (cut9_6_z_up r 4 9 h16)
    (cut9_5_z_up r 4 6 h17)
    (cut6_4_9_up r 5 h18 h19 h20)
    (cut6_9_z_up r 9 4 h21 h22 h23)
    (cut6_5_9_up r 6 h24 h25 h26)
    (cut5_4_6_up r 5 h27 h28 h29 h30)
    (cut5_9_6_up r 4 h31 h32 h33)
    (cut5_6_z_9p r 6 h34 h35 h36)

theorem seed15533 (r : Model) : Yes (asgn r) (seeds 15533) :=
  moveClause r 15533 (sparseMask 0x10705ac05b005c205c405c605ec06f907520756075a077c0780079e07b5081208160818081a0838083c0856094209440948094a095c095e0960096609680b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq938 r) rfl
  let h9 := pos h (eq940 r) rfl
  let h10 := pos h (eq942 r) rfl
  let h11 := pos h (eq1034 r) rfl
  let h12 := pos h (eq1036 r) rfl
  let h13 := pos h (eq1037 r) rfl
  let h14 := pos h (eq1038 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq727 r) rfl
  let h19 := pos h (eq729 r) rfl
  let h20 := pos h (eq1199 r) rfl
  let h21 := pos h (eq1200 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq1053 r) rfl
  let h24 := pos h (eq1055 r) rfl
  let h25 := pos h (eq738 r) rfl
  let h26 := pos h (eq739 r) rfl
  let h27 := pos h (eq740 r) rfl
  let h28 := pos h (eq1204 r) rfl
  let h29 := pos h (eq1205 r) rfl
  let h30 := pos h (eq959 r) rfl
  let h31 := pos h (eq961 r) rfl
  fourTest r.q 4 9 6 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_7_up r 4 h4 h5 h6 h7)
    (cut4_6_7_9p r h8 h9 h10)
    (cut4_7_z_6p r 7 h11 h12 h13 h14)
    (cut9_4_z_up r 4 7 h15)
    (cut9_6_z_up r 4 9 h16)
    (cut9_7_z_up r 4 6 h17)
    (cut6_4_9_7p r h18 h19)
    (cut6_9_z_up r 9 4 h20 h21 h22)
    (cut6_7_9_up r 6 h23 h24)
    (cut7_4_z_up r 6 7 h25 h26 h27)
    (cut7_9_z_up r 6 4 h28 h29)
    (cut7_6_z_9p r 6 h30 h31)

theorem seed15534 (r : Model) : Yes (asgn r) (seeds 15534) :=
  moveClause r 15534 (sparseMask 0x11305aa05ac06f9075207540756079e0942094409460948095c095e0960097509ac09b009b209b409c209c40b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1188 r) rfl
  let h7 := pos h (eq1189 r) rfl
  let h8 := pos h (eq938 r) rfl
  let h9 := pos h (eq939 r) rfl
  let h10 := pos h (eq940 r) rfl
  let h11 := pos h (eq1239 r) rfl
  let h12 := pos h (eq1241 r) rfl
  let h13 := pos h (eq1242 r) rfl
  let h14 := pos h (eq1243 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq726 r) rfl
  let h17 := pos h (eq727 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1251 r) rfl
  fourTest r.q 4 9 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_10_up r 4 h4 h5 h6 h7)
    (cut4_6_10_9p r h8 h9 h10)
    (cut4_10_z_6p r 10 h11 h12 h13 h14)
    (cut9_4_z_10p r 4)
    (cut9_6_z_up r 4 9 h15)
    (cut9_10_z_up r 4 6)
    (cut6_4_9_10p r h16 h17)
    (cut6_9_z_up r 9 4 h18 h19 h20)
    (cut6_10_9_up r 6 h21 h22)
    (cut10_4_z_up r 6 10)
    (cut10_9_z_up r 6 4)
    (cut10_6_z_up r 6 9)

theorem seed15535 (r : Model) : Yes (asgn r) (seeds 15535) :=
  moveClause r 15535 (sparseMask 0xff059005940596059805c205c605ec060f067c06800682068406aa06ae06d007c108140816081a08260828082c0856094409460948094a095009540956096609680b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq1187 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq1035 r) rfl
  let h9 := pos h (eq1036 r) rfl
  let h10 := pos h (eq1038 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq833 r) rfl
  let h13 := pos h (eq834 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq738 r) rfl
  let h19 := pos h (eq740 r) rfl
  let h20 := pos h (eq1204 r) rfl
  let h21 := pos h (eq1205 r) rfl
  let h22 := pos h (eq854 r) rfl
  let h23 := pos h (eq856 r) rfl
  let h24 := pos h (eq713 r) rfl
  let h25 := pos h (eq715 r) rfl
  let h26 := pos h (eq716 r) rfl
  let h27 := pos h (eq717 r) rfl
  let h28 := pos h (eq1193 r) rfl
  let h29 := pos h (eq1195 r) rfl
  let h30 := pos h (eq1196 r) rfl
  let h31 := pos h (eq1044 r) rfl
  let h32 := pos h (eq1045 r) rfl
  let h33 := pos h (eq1047 r) rfl
  fourTest r.q 4 9 7 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_9_5_up r 4 h4 h5 h6 h7)
    (cut4_7_5_9p r h8 h9 h10)
    (cut4_5_z_7p r 5 h11 h12 h13 h14)
    (cut9_4_z_up r 4 5 h15)
    (cut9_7_z_up r 4 9 h16)
    (cut9_5_z_up r 4 7 h17)
    (cut7_4_9_up r 5 h18 h19)
    (cut7_9_z_up r 9 4 h20 h21)
    (cut7_5_9_up r 7 h22 h23)
    (cut5_4_7_up r 5 h24 h25 h26 h27)
    (cut5_9_7_up r 4 h28 h29 h30)
    (cut5_7_z_9p r 7 h31 h32 h33)

theorem seed15536 (r : Model) : Yes (asgn r) (seeds 15536) :=
  moveClause r 15536 (sparseMask 0x10305ac05ae05b005c205c605ec06ed075207560758075a077c0780079e07c108120816081a0838083c0856094209460948094a095e0960096609680b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1036 r) rfl
  let h10 := pos h (eq1038 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq940 r) rfl
  let h13 := pos h (eq941 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq738 r) rfl
  let h19 := pos h (eq740 r) rfl
  let h20 := pos h (eq1204 r) rfl
  let h21 := pos h (eq1205 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq961 r) rfl
  let h24 := pos h (eq727 r) rfl
  let h25 := pos h (eq728 r) rfl
  let h26 := pos h (eq729 r) rfl
  let h27 := pos h (eq1200 r) rfl
  let h28 := pos h (eq1201 r) rfl
  let h29 := pos h (eq1053 r) rfl
  let h30 := pos h (eq1055 r) rfl
  fourTest r.q 4 9 7 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_9_6_up r 4 h4 h5 h6 h7)
    (cut4_7_6_9p r h8 h9 h10)
    (cut4_6_z_7p r 6 h11 h12 h13 h14)
    (cut9_4_z_up r 4 6 h15)
    (cut9_7_z_up r 4 9 h16)
    (cut9_6_z_up r 4 7 h17)
    (cut7_4_9_up r 6 h18 h19)
    (cut7_9_z_up r 9 4 h20 h21)
    (cut7_6_9_up r 7 h22 h23)
    (cut6_4_7_up r 6 h24 h25 h26)
    (cut6_9_7_up r 4 h27 h28)
    (cut6_7_z_9p r 7 h29 h30)

theorem seed15537 (r : Model) : Yes (asgn r) (seeds 15537) :=
  moveClause r 15537 (sparseMask 0x11305c207c10812081408160856094209440946094809660968097909ac09ae09b209b409ca0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1188 r) rfl
  let h7 := pos h (eq1189 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1239 r) rfl
  let h12 := pos h (eq1240 r) rfl
  let h13 := pos h (eq1242 r) rfl
  let h14 := pos h (eq1243 r) rfl
  let h15 := pos h (eq1068 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1205 r) rfl
  let h19 := pos h (eq1254 r) rfl
  fourTest r.q 4 9 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_10_up r 4 h4 h5 h6 h7)
    (cut4_7_10_9p r h8 h9 h10)
    (cut4_10_z_7p r 10 h11 h12 h13 h14)
    (cut9_4_z_10p r 4)
    (cut9_7_z_up r 4 9 h15)
    (cut9_10_z_up r 4 7)
    (cut7_4_9_10p r h16)
    (cut7_9_z_up r 9 4 h17 h18)
    (cut7_10_9_up r 7 h19)
    (cut10_4_z_up r 7 10)
    (cut10_9_z_up r 7 4)
    (cut10_7_z_up r 7 9)

theorem seed15538 (r : Model) : Yes (asgn r) (seeds 15538) :=
  moveClause r 15538 (sparseMask 0xff059005920596059805da05ec0615067c067e0682068406c006d0087308be08c008c408ce08d008d408f6094409460948094a095009520956096e0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq1187 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq832 r) rfl
  let h13 := pos h (eq834 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq1208 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq713 r) rfl
  let h22 := pos h (eq714 r) rfl
  let h23 := pos h (eq716 r) rfl
  let h24 := pos h (eq717 r) rfl
  let h25 := pos h (eq1193 r) rfl
  let h26 := pos h (eq1194 r) rfl
  let h27 := pos h (eq1196 r) rfl
  let h28 := pos h (eq1128 r) rfl
  let h29 := pos h (eq1129 r) rfl
  let h30 := pos h (eq1131 r) rfl
  fourTest r.q 4 9 8 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_9_5_up r 4 h4 h5 h6 h7)
    (cut4_8_5_9p r h8 h9 h10)
    (cut4_5_z_8p r 5 h11 h12 h13 h14)
    (cut9_4_z_up r 4 5 h15)
    (cut9_8_z_up r 4 9 h16)
    (cut9_5_z_up r 4 8 h17)
    (cut8_4_9_up r 5 h18)
    (cut8_9_z_up r 9 4 h19)
    (cut8_5_9_up r 8 h20)
    (cut5_4_8_up r 5 h21 h22 h23 h24)
    (cut5_9_8_up r 4 h25 h26 h27)
    (cut5_8_z_9p r 8 h28 h29 h30)

theorem seed15539 (r : Model) : Yes (asgn r) (seeds 15539) :=
  moveClause r 15539 (sparseMask 0x10305aa05ae05b005da05ec06f3075207540758075a0790079e087308bc08c008c408de08e208f6094209460948094a095c0960096e0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq1119 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq941 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq1208 r) rfl
  let h20 := pos h (eq969 r) rfl
  let h21 := pos h (eq726 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1201 r) rfl
  let h26 := pos h (eq1136 r) rfl
  let h27 := pos h (eq1138 r) rfl
  fourTest r.q 4 9 8 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_9_6_up r 4 h4 h5 h6 h7)
    (cut4_8_6_9p r h8 h9 h10)
    (cut4_6_z_8p r 6 h11 h12 h13 h14)
    (cut9_4_z_up r 4 6 h15)
    (cut9_8_z_up r 4 9 h16)
    (cut9_6_z_up r 4 8 h17)
    (cut8_4_9_up r 6 h18)
    (cut8_9_z_up r 9 4 h19)
    (cut8_6_9_up r 8 h20)
    (cut6_4_8_up r 6 h21 h22 h23)
    (cut6_9_8_up r 4 h24 h25)
    (cut6_8_z_9p r 8 h26 h27)

theorem seed15540 (r : Model) : Yes (asgn r) (seeds 15540) :=
  moveClause r 15540 (sparseMask 0x10705c405c605da05ec07bb081208140818081a084a0856087308bc08be08c408ee08f6094209440948094a0968096e0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq1119 r) rfl
  let h9 := pos h (eq1120 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq1034 r) rfl
  let h12 := pos h (eq1035 r) rfl
  let h13 := pos h (eq1037 r) rfl
  let h14 := pos h (eq1038 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq1208 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq739 r) rfl
  let h22 := pos h (eq740 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1144 r) rfl
  fourTest r.q 4 9 8 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_9_7_up r 4 h4 h5 h6 h7)
    (cut4_8_7_9p r h8 h9 h10)
    (cut4_7_z_8p r 7 h11 h12 h13 h14)
    (cut9_4_z_up r 4 7 h15)
    (cut9_8_z_up r 4 9 h16)
    (cut9_7_z_up r 4 8 h17)
    (cut8_4_9_up r 7 h18)
    (cut8_9_z_up r 9 4 h19)
    (cut8_7_9_up r 8 h20)
    (cut7_4_8_up r 7 h21 h22)
    (cut7_9_8_up r 4 h23)
    (cut7_8_z_9p r 8 h24)

theorem seed15541 (r : Model) : Yes (asgn r) (seeds 15541) :=
  moveClause r 15541 (sparseMask 0x113087308bc08be08c008f60942094409460948096e097d09ac09ae09b009b40b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1188 r) rfl
  let h7 := pos h (eq1189 r) rfl
  let h8 := pos h (eq1119 r) rfl
  let h9 := pos h (eq1120 r) rfl
  let h10 := pos h (eq1121 r) rfl
  let h11 := pos h (eq1239 r) rfl
  let h12 := pos h (eq1240 r) rfl
  let h13 := pos h (eq1241 r) rfl
  let h14 := pos h (eq1243 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fourTest r.q 4 9 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_9_10_up r 4 h4 h5 h6 h7)
    (cut4_8_10_9p r h8 h9 h10)
    (cut4_10_z_8p r 10 h11 h12 h13 h14)
    (cut9_4_z_10p r 4)
    (cut9_8_z_up r 4 9 h15)
    (cut9_10_z_up r 4 8)
    (cut8_4_9_10p r )
    (cut8_9_z_up r 9 4 h16)
    (cut8_10_9_up r 8)
    (cut10_4_z_up r 8 10)
    (cut10_9_z_up r 8 4)
    (cut10_8_z_up r 8 9)

theorem seed15542 (r : Model) : Yes (asgn r) (seeds 15542) :=
  moveClause r 15542 (sparseMask 0xff059005920594059605ec0621067c067e06800682094409460948094a095009520954098109ae09b009b209b809ba09bc0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq1187 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq1240 r) rfl
  let h9 := pos h (eq1241 r) rfl
  let h10 := pos h (eq1242 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq832 r) rfl
  let h13 := pos h (eq833 r) rfl
  let h14 := pos h (eq834 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq713 r) rfl
  let h17 := pos h (eq714 r) rfl
  let h18 := pos h (eq715 r) rfl
  let h19 := pos h (eq716 r) rfl
  let h20 := pos h (eq1193 r) rfl
  let h21 := pos h (eq1194 r) rfl
  let h22 := pos h (eq1195 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1247 r) rfl
  fourTest r.q 4 9 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_9_5_up r 4 h4 h5 h6 h7)
    (cut4_10_5_9p r h8 h9 h10)
    (cut4_5_z_10p r 5 h11 h12 h13 h14)
    (cut9_4_z_up r 4 5 h15)
    (cut9_10_z_up r 4 9)
    (cut9_5_z_10p r 4)
    (cut10_4_z_up r 9 5)
    (cut10_9_z_up r 9 4)
    (cut10_5_z_up r 9 10)
    (cut5_4_10_up r 5 h16 h17 h18 h19)
    (cut5_9_10_up r 4 h20 h21 h22)
    (cut5_10_z_9p r 10 h23 h24 h25)

theorem seed15543 (r : Model) : Yes (asgn r) (seeds 15543) :=
  moveClause r 15543 (sparseMask 0x10305aa05ac05ae05ec06ff0752075407560758094209460948094a095c095e098109ac09b009b209c209c40b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1188 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq1239 r) rfl
  let h9 := pos h (eq1241 r) rfl
  let h10 := pos h (eq1242 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq940 r) rfl
  let h14 := pos h (eq941 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq726 r) rfl
  let h17 := pos h (eq727 r) rfl
  let h18 := pos h (eq728 r) rfl
  let h19 := pos h (eq1199 r) rfl
  let h20 := pos h (eq1200 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1251 r) rfl
  fourTest r.q 4 9 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_9_6_up r 4 h4 h5 h6 h7)
    (cut4_10_6_9p r h8 h9 h10)
    (cut4_6_z_10p r 6 h11 h12 h13 h14)
    (cut9_4_z_up r 4 6 h15)
    (cut9_10_z_up r 4 9)
    (cut9_6_z_10p r 4)
    (cut10_4_z_up r 9 6)
    (cut10_9_z_up r 9 4)
    (cut10_6_z_up r 9 10)
    (cut6_4_10_up r 6 h16 h17 h18)
    (cut6_9_10_up r 4 h19 h20)
    (cut6_10_z_9p r 10 h21 h22)

theorem seed15544 (r : Model) : Yes (asgn r) (seeds 15544) :=
  moveClause r 15544 (sparseMask 0x10705c205c405ec07c70812081408160818094209440948094a0966098109ac09ae09b209ca0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1189 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq1239 r) rfl
  let h9 := pos h (eq1240 r) rfl
  let h10 := pos h (eq1242 r) rfl
  let h11 := pos h (eq1034 r) rfl
  let h12 := pos h (eq1035 r) rfl
  let h13 := pos h (eq1036 r) rfl
  let h14 := pos h (eq1037 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq1204 r) rfl
  let h19 := pos h (eq1254 r) rfl
  fourTest r.q 4 9 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_9_7_up r 4 h4 h5 h6 h7)
    (cut4_10_7_9p r h8 h9 h10)
    (cut4_7_z_10p r 7 h11 h12 h13 h14)
    (cut9_4_z_up r 4 7 h15)
    (cut9_10_z_up r 4 9)
    (cut9_7_z_10p r 4)
    (cut10_4_z_up r 9 7)
    (cut10_9_z_up r 9 4)
    (cut10_7_z_up r 9 10)
    (cut7_4_10_up r 7 h16 h17)
    (cut7_9_10_up r 4 h18)
    (cut7_10_z_9p r 10 h19)

theorem seed15545 (r : Model) : Yes (asgn r) (seeds 15545) :=
  moveClause r 15545 (sparseMask 0x10b05d805ec087908bc08be08c008c2094209440946094a098109ac09ae09b00b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq1186 r) rfl
  let h5 := pos h (eq1187 r) rfl
  let h6 := pos h (eq1188 r) rfl
  let h7 := pos h (eq1190 r) rfl
  let h8 := pos h (eq1239 r) rfl
  let h9 := pos h (eq1240 r) rfl
  let h10 := pos h (eq1241 r) rfl
  let h11 := pos h (eq1119 r) rfl
  let h12 := pos h (eq1120 r) rfl
  let h13 := pos h (eq1121 r) rfl
  let h14 := pos h (eq1122 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq749 r) rfl
  fourTest r.q 4 9 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_9_8_up r 4 h4 h5 h6 h7)
    (cut4_10_8_9p r h8 h9 h10)
    (cut4_8_z_10p r 8 h11 h12 h13 h14)
    (cut9_4_z_up r 4 8 h15)
    (cut9_10_z_up r 4 9)
    (cut9_8_z_10p r 4)
    (cut10_4_z_up r 9 8)
    (cut10_9_z_up r 9 4)
    (cut10_8_z_up r 9 10)
    (cut8_4_10_up r 8 h16)
    (cut8_9_10_up r 4)
    (cut8_10_z_9p r 10)

theorem seed15546 (r : Model) : Yes (asgn r) (seeds 15546) :=
  moveClause r 15546 (sparseMask 0x6500ff0106010a010e011201340138013c014005120518051e052405900592059405960598060c06120618061e067c067e06800682068409740978097c0980098409ae09b009b209b409b809ba09bc09be0b750b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq1240 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq132 r) rfl
  let h9 := pos h (eq134 r) rfl
  let h10 := pos h (eq136 r) rfl
  let h11 := pos h (eq138 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq650 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq1211 r) rfl
  let h22 := pos h (eq1213 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1217 r) rfl
  let h25 := pos h (eq1219 r) rfl
  let h26 := pos h (eq775 r) rfl
  let h27 := pos h (eq778 r) rfl
  let h28 := pos h (eq781 r) rfl
  let h29 := pos h (eq784 r) rfl
  let h30 := pos h (eq713 r) rfl
  let h31 := pos h (eq714 r) rfl
  let h32 := pos h (eq715 r) rfl
  let h33 := pos h (eq716 r) rfl
  let h34 := pos h (eq717 r) rfl
  let h35 := pos h (eq1245 r) rfl
  let h36 := pos h (eq1246 r) rfl
  let h37 := pos h (eq1247 r) rfl
  let h38 := pos h (eq1248 r) rfl
  let h39 := pos h (eq155 r) rfl
  let h40 := pos h (eq157 r) rfl
  let h41 := pos h (eq159 r) rfl
  let h42 := pos h (eq161 r) rfl
  fourTest r.q 4 10 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_5_up r 4 h4 h5 h6 h7)
    (cut4_0_5_10p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 0 h12 h13 h14 h15 h16)
    (cut10_4_z_up r 4 5)
    (cut10_0_z_up r 4 10)
    (cut10_5_z_up r 4 0)
    (cut0_4_10_5p r h17 h18 h19 h20)
    (cut0_10_z_up r 10 4 h21 h22 h23 h24 h25)
    (cut0_5_10_up r 0 h26 h27 h28 h29)
    (cut5_4_z_up r 0 5 h30 h31 h32 h33 h34)
    (cut5_10_z_up r 0 4 h35 h36 h37 h38)
    (cut5_0_z_10p r 0 h39 h40 h41 h42)

theorem seed15547 (r : Model) : Yes (asgn r) (seeds 15547) :=
  moveClause r 15547 (sparseMask 0x6501020103010a010e0112016001640168050c0518051e052405aa05ac05ae05b006ea06f006f606fc0752075407560758075a09740978097c0980098409ac09b009b209b409c209c409c60b750bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq130 r) rfl
  let h9 := pos h (eq134 r) rfl
  let h10 := pos h (eq136 r) rfl
  let h11 := pos h (eq138 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq1211 r) rfl
  let h22 := pos h (eq1213 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1217 r) rfl
  let h25 := pos h (eq1219 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq726 r) rfl
  let h31 := pos h (eq727 r) rfl
  let h32 := pos h (eq728 r) rfl
  let h33 := pos h (eq729 r) rfl
  let h34 := pos h (eq1250 r) rfl
  let h35 := pos h (eq1251 r) rfl
  let h36 := pos h (eq1252 r) rfl
  let h37 := pos h (eq177 r) rfl
  let h38 := pos h (eq179 r) rfl
  let h39 := pos h (eq181 r) rfl
  fourTest r.q 4 10 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_6_up r 4 h4 h5 h6 h7)
    (cut4_0_6_10p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut10_4_z_up r 4 6)
    (cut10_0_z_up r 4 10)
    (cut10_6_z_up r 4 0)
    (cut0_4_10_6p r h17 h18 h19 h20)
    (cut0_10_z_up r 10 4 h21 h22 h23 h24 h25)
    (cut0_6_10_up r 0 h26 h27 h28 h29)
    (cut6_4_z_up r 0 6 h30 h31 h32 h33)
    (cut6_10_z_up r 0 4 h34 h35 h36)
    (cut6_0_z_10p r 0 h37 h38 h39)

theorem seed15548 (r : Model) : Yes (asgn r) (seeds 15548) :=
  moveClause r 15548 (sparseMask 0xff01fd025e0260026202640278027a027c027e053e05400542054405900592059405960598063406360638063a067c067e0680068206840988098a098c098e099009ae09b009b209b409b809ba09bc09be0a1d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq1240 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq304 r) rfl
  let h9 := pos h (eq305 r) rfl
  let h10 := pos h (eq306 r) rfl
  let h11 := pos h (eq307 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq672 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq1221 r) rfl
  let h22 := pos h (eq1222 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1224 r) rfl
  let h25 := pos h (eq1225 r) rfl
  let h26 := pos h (eq795 r) rfl
  let h27 := pos h (eq796 r) rfl
  let h28 := pos h (eq797 r) rfl
  let h29 := pos h (eq798 r) rfl
  let h30 := pos h (eq713 r) rfl
  let h31 := pos h (eq714 r) rfl
  let h32 := pos h (eq715 r) rfl
  let h33 := pos h (eq716 r) rfl
  let h34 := pos h (eq717 r) rfl
  let h35 := pos h (eq1245 r) rfl
  let h36 := pos h (eq1246 r) rfl
  let h37 := pos h (eq1247 r) rfl
  let h38 := pos h (eq1248 r) rfl
  let h39 := pos h (eq317 r) rfl
  let h40 := pos h (eq318 r) rfl
  let h41 := pos h (eq319 r) rfl
  let h42 := pos h (eq320 r) rfl
  fourTest r.q 4 10 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_5_up r 4 h4 h5 h6 h7)
    (cut4_1_5_10p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 1 h12 h13 h14 h15 h16)
    (cut10_4_z_up r 4 5)
    (cut10_1_z_up r 4 10)
    (cut10_5_z_up r 4 1)
    (cut1_4_10_5p r h17 h18 h19 h20)
    (cut1_10_z_up r 10 4 h21 h22 h23 h24 h25)
    (cut1_5_10_up r 1 h26 h27 h28 h29)
    (cut5_4_z_up r 1 5 h30 h31 h32 h33 h34)
    (cut5_10_z_up r 1 4 h35 h36 h37 h38)
    (cut5_1_z_10p r 1 h39 h40 h41 h42)

theorem seed15549 (r : Model) : Yes (asgn r) (seeds 15549) :=
  moveClause r 15549 (sparseMask 0x10301fd025c026002620264029202940296053c05400542054405aa05ac05ae05b007100712071407160752075407560758075a0988098a098c098e099009ac09b009b209b409c209c409c60a2b0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq303 r) rfl
  let h9 := pos h (eq305 r) rfl
  let h10 := pos h (eq306 r) rfl
  let h11 := pos h (eq307 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq1221 r) rfl
  let h22 := pos h (eq1222 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1224 r) rfl
  let h25 := pos h (eq1225 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq726 r) rfl
  let h31 := pos h (eq727 r) rfl
  let h32 := pos h (eq728 r) rfl
  let h33 := pos h (eq729 r) rfl
  let h34 := pos h (eq1250 r) rfl
  let h35 := pos h (eq1251 r) rfl
  let h36 := pos h (eq1252 r) rfl
  let h37 := pos h (eq330 r) rfl
  let h38 := pos h (eq331 r) rfl
  let h39 := pos h (eq332 r) rfl
  fourTest r.q 4 10 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_6_up r 4 h4 h5 h6 h7)
    (cut4_1_6_10p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 1 h12 h13 h14 h15 h16)
    (cut10_4_z_up r 4 6)
    (cut10_1_z_up r 4 10)
    (cut10_6_z_up r 4 1)
    (cut1_4_10_6p r h17 h18 h19 h20)
    (cut1_10_z_up r 10 4 h21 h22 h23 h24 h25)
    (cut1_6_10_up r 1 h26 h27 h28 h29)
    (cut6_4_z_up r 1 6 h30 h31 h32 h33)
    (cut6_10_z_up r 1 4 h34 h35 h36)
    (cut6_1_z_10p r 1 h37 h38 h39)

theorem seed15550 (r : Model) : Yes (asgn r) (seeds 15550) :=
  moveClause r 15550 (sparseMask 0xff0311036c036e0370037203860388038a038c055a055c055e056005900592059405960598064c064e06500652067c067e068006820684099409960998099a099c09ae09b009b209b409b809ba09bc09be0a8b0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq1240 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq439 r) rfl
  let h9 := pos h (eq440 r) rfl
  let h10 := pos h (eq441 r) rfl
  let h11 := pos h (eq442 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq686 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq1227 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq807 r) rfl
  let h27 := pos h (eq808 r) rfl
  let h28 := pos h (eq809 r) rfl
  let h29 := pos h (eq810 r) rfl
  let h30 := pos h (eq713 r) rfl
  let h31 := pos h (eq714 r) rfl
  let h32 := pos h (eq715 r) rfl
  let h33 := pos h (eq716 r) rfl
  let h34 := pos h (eq717 r) rfl
  let h35 := pos h (eq1245 r) rfl
  let h36 := pos h (eq1246 r) rfl
  let h37 := pos h (eq1247 r) rfl
  let h38 := pos h (eq1248 r) rfl
  let h39 := pos h (eq452 r) rfl
  let h40 := pos h (eq453 r) rfl
  let h41 := pos h (eq454 r) rfl
  let h42 := pos h (eq455 r) rfl
  fourTest r.q 4 10 2 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_5_up r 4 h4 h5 h6 h7)
    (cut4_2_5_10p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 2 h12 h13 h14 h15 h16)
    (cut10_4_z_up r 4 5)
    (cut10_2_z_up r 4 10)
    (cut10_5_z_up r 4 2)
    (cut2_4_10_5p r h17 h18 h19 h20)
    (cut2_10_z_up r 10 4 h21 h22 h23 h24 h25)
    (cut2_5_10_up r 2 h26 h27 h28 h29)
    (cut5_4_z_up r 2 5 h30 h31 h32 h33 h34)
    (cut5_10_z_up r 2 4 h35 h36 h37 h38)
    (cut5_2_z_10p r 2 h39 h40 h41 h42)

theorem seed15551 (r : Model) : Yes (asgn r) (seeds 15551) :=
  moveClause r 15551 (sparseMask 0x1030311036a036e0370037203a003a203a40558055c055e056005aa05ac05ae05b007260728072a072c0752075407560758075a099409960998099a099c09ac09b009b209b409c209c409c60a970b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq438 r) rfl
  let h9 := pos h (eq440 r) rfl
  let h10 := pos h (eq441 r) rfl
  let h11 := pos h (eq442 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq1227 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq918 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq726 r) rfl
  let h31 := pos h (eq727 r) rfl
  let h32 := pos h (eq728 r) rfl
  let h33 := pos h (eq729 r) rfl
  let h34 := pos h (eq1250 r) rfl
  let h35 := pos h (eq1251 r) rfl
  let h36 := pos h (eq1252 r) rfl
  let h37 := pos h (eq465 r) rfl
  let h38 := pos h (eq466 r) rfl
  let h39 := pos h (eq467 r) rfl
  fourTest r.q 4 10 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_6_up r 4 h4 h5 h6 h7)
    (cut4_2_6_10p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 2 h12 h13 h14 h15 h16)
    (cut10_4_z_up r 4 6)
    (cut10_2_z_up r 4 10)
    (cut10_6_z_up r 4 2)
    (cut2_4_10_6p r h17 h18 h19 h20)
    (cut2_10_z_up r 10 4 h21 h22 h23 h24 h25)
    (cut2_6_10_up r 2 h26 h27 h28 h29)
    (cut6_4_z_up r 2 6 h30 h31 h32 h33)
    (cut6_10_z_up r 2 4 h34 h35 h36)
    (cut6_2_z_10p r 2 h37 h38 h39)

theorem seed15552 (r : Model) : Yes (asgn r) (seeds 15552) :=
  moveClause r 15552 (sparseMask 0x10b0311036a036c036e037203ce0558055a055c056005d805da0898089a089c089e08bc08be08c008c208c4099409960998099a099c09ac09ae09b009b409d00aa90b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1240 r) rfl
  let h6 := pos h (eq1241 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq438 r) rfl
  let h9 := pos h (eq439 r) rfl
  let h10 := pos h (eq440 r) rfl
  let h11 := pos h (eq442 r) rfl
  let h12 := pos h (eq1119 r) rfl
  let h13 := pos h (eq1120 r) rfl
  let h14 := pos h (eq1121 r) rfl
  let h15 := pos h (eq1122 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq687 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq1227 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq1101 r) rfl
  let h27 := pos h (eq1102 r) rfl
  let h28 := pos h (eq1103 r) rfl
  let h29 := pos h (eq1104 r) rfl
  let h30 := pos h (eq749 r) rfl
  let h31 := pos h (eq750 r) rfl
  let h32 := pos h (eq1257 r) rfl
  let h33 := pos h (eq488 r) rfl
  fourTest r.q 4 10 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_8_up r 4 h4 h5 h6 h7)
    (cut4_2_8_10p r h8 h9 h10 h11)
    (cut4_8_z_up r 8 2 h12 h13 h14 h15 h16)
    (cut10_4_z_up r 4 8)
    (cut10_2_z_up r 4 10)
    (cut10_8_z_up r 4 2)
    (cut2_4_10_8p r h17 h18 h19 h20)
    (cut2_10_z_up r 10 4 h21 h22 h23 h24 h25)
    (cut2_8_10_up r 2 h26 h27 h28 h29)
    (cut8_4_z_up r 2 8 h30 h31)
    (cut8_10_z_up r 2 4 h32)
    (cut8_2_z_10p r 2 h33)

theorem seed15553 (r : Model) : Yes (asgn r) (seeds 15553) :=
  moveClause r 15553 (sparseMask 0x10f0311036a036c036e03700558055a055c055e05ec09260928092a092c0942094409460948094a099409960998099a099c09ac09ae09b009b20aaf0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1240 r) rfl
  let h6 := pos h (eq1241 r) rfl
  let h7 := pos h (eq1242 r) rfl
  let h8 := pos h (eq438 r) rfl
  let h9 := pos h (eq439 r) rfl
  let h10 := pos h (eq440 r) rfl
  let h11 := pos h (eq441 r) rfl
  let h12 := pos h (eq1186 r) rfl
  let h13 := pos h (eq1187 r) rfl
  let h14 := pos h (eq1188 r) rfl
  let h15 := pos h (eq1189 r) rfl
  let h16 := pos h (eq1190 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq687 r) rfl
  let h20 := pos h (eq688 r) rfl
  let h21 := pos h (eq1227 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq1172 r) rfl
  let h27 := pos h (eq1173 r) rfl
  let h28 := pos h (eq1174 r) rfl
  let h29 := pos h (eq1175 r) rfl
  let h30 := pos h (eq759 r) rfl
  fourTest r.q 4 10 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_9_up r 4 h4 h5 h6 h7)
    (cut4_2_9_10p r h8 h9 h10 h11)
    (cut4_9_z_up r 9 2 h12 h13 h14 h15 h16)
    (cut10_4_z_up r 4 9)
    (cut10_2_z_up r 4 10)
    (cut10_9_z_up r 4 2)
    (cut2_4_10_9p r h17 h18 h19 h20)
    (cut2_10_z_up r 10 4 h21 h22 h23 h24 h25)
    (cut2_9_10_up r 2 h26 h27 h28 h29)
    (cut9_4_z_up r 2 9 h30)
    (cut9_10_z_up r 2 4)
    (cut9_2_z_10p r 2)

theorem seed15554 (r : Model) : Yes (asgn r) (seeds 15554) :=
  moveClause r 15554 (sparseMask 0xff041f047404760478047a048e04900492049405760578057a057c05900592059405960598066406660668066a067c067e06800682068409a009a209a409a609a809ae09b009b209b409b809ba09bc09be0aed0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq1240 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq571 r) rfl
  let h9 := pos h (eq572 r) rfl
  let h10 := pos h (eq573 r) rfl
  let h11 := pos h (eq574 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq700 r) rfl
  let h18 := pos h (eq701 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq819 r) rfl
  let h27 := pos h (eq820 r) rfl
  let h28 := pos h (eq821 r) rfl
  let h29 := pos h (eq822 r) rfl
  let h30 := pos h (eq713 r) rfl
  let h31 := pos h (eq714 r) rfl
  let h32 := pos h (eq715 r) rfl
  let h33 := pos h (eq716 r) rfl
  let h34 := pos h (eq717 r) rfl
  let h35 := pos h (eq1245 r) rfl
  let h36 := pos h (eq1246 r) rfl
  let h37 := pos h (eq1247 r) rfl
  let h38 := pos h (eq1248 r) rfl
  let h39 := pos h (eq584 r) rfl
  let h40 := pos h (eq585 r) rfl
  let h41 := pos h (eq586 r) rfl
  let h42 := pos h (eq587 r) rfl
  fourTest r.q 4 10 3 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_5_up r 4 h4 h5 h6 h7)
    (cut4_3_5_10p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 3 h12 h13 h14 h15 h16)
    (cut10_4_z_up r 4 5)
    (cut10_3_z_up r 4 10)
    (cut10_5_z_up r 4 3)
    (cut3_4_10_5p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 4 h21 h22 h23 h24 h25)
    (cut3_5_10_up r 3 h26 h27 h28 h29)
    (cut5_4_z_up r 3 5 h30 h31 h32 h33 h34)
    (cut5_10_z_up r 3 4 h35 h36 h37 h38)
    (cut5_3_z_10p r 3 h39 h40 h41 h42)

theorem seed15555 (r : Model) : Yes (asgn r) (seeds 15555) :=
  moveClause r 15555 (sparseMask 0x103041f047204760478047a04a804aa04ac05740578057a057c05aa05ac05ae05b0073c073e074007420752075407560758075a09a009a209a409a609a809ac09b009b209b409c209c409c60af90b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq570 r) rfl
  let h9 := pos h (eq572 r) rfl
  let h10 := pos h (eq573 r) rfl
  let h11 := pos h (eq574 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq701 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq930 r) rfl
  let h30 := pos h (eq726 r) rfl
  let h31 := pos h (eq727 r) rfl
  let h32 := pos h (eq728 r) rfl
  let h33 := pos h (eq729 r) rfl
  let h34 := pos h (eq1250 r) rfl
  let h35 := pos h (eq1251 r) rfl
  let h36 := pos h (eq1252 r) rfl
  let h37 := pos h (eq597 r) rfl
  let h38 := pos h (eq598 r) rfl
  let h39 := pos h (eq599 r) rfl
  fourTest r.q 4 10 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_6_up r 4 h4 h5 h6 h7)
    (cut4_3_6_10p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 3 h12 h13 h14 h15 h16)
    (cut10_4_z_up r 4 6)
    (cut10_3_z_up r 4 10)
    (cut10_6_z_up r 4 3)
    (cut3_4_10_6p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 4 h21 h22 h23 h24 h25)
    (cut3_6_10_up r 3 h26 h27 h28 h29)
    (cut6_4_z_up r 3 6 h30 h31 h32 h33)
    (cut6_10_z_up r 3 4 h34 h35 h36)
    (cut6_3_z_10p r 3 h37 h38 h39)

theorem seed15556 (r : Model) : Yes (asgn r) (seeds 15556) :=
  moveClause r 15556 (sparseMask 0x107041f047204740478047a04c004c205740576057a057c05c205c405c607fe0800080208040812081408160818081a09a009a209a409a609a809ac09ae09b209b409ca09cc0b030b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1240 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq570 r) rfl
  let h9 := pos h (eq571 r) rfl
  let h10 := pos h (eq573 r) rfl
  let h11 := pos h (eq574 r) rfl
  let h12 := pos h (eq1034 r) rfl
  let h13 := pos h (eq1035 r) rfl
  let h14 := pos h (eq1036 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq1024 r) rfl
  let h27 := pos h (eq1025 r) rfl
  let h28 := pos h (eq1026 r) rfl
  let h29 := pos h (eq1027 r) rfl
  let h30 := pos h (eq738 r) rfl
  let h31 := pos h (eq739 r) rfl
  let h32 := pos h (eq740 r) rfl
  let h33 := pos h (eq1254 r) rfl
  let h34 := pos h (eq1255 r) rfl
  let h35 := pos h (eq609 r) rfl
  let h36 := pos h (eq610 r) rfl
  fourTest r.q 4 10 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_7_up r 4 h4 h5 h6 h7)
    (cut4_3_7_10p r h8 h9 h10 h11)
    (cut4_7_z_up r 7 3 h12 h13 h14 h15 h16)
    (cut10_4_z_up r 4 7)
    (cut10_3_z_up r 4 10)
    (cut10_7_z_up r 4 3)
    (cut3_4_10_7p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 4 h21 h22 h23 h24 h25)
    (cut3_7_10_up r 3 h26 h27 h28 h29)
    (cut7_4_z_up r 3 7 h30 h31 h32)
    (cut7_10_z_up r 3 4 h33 h34)
    (cut7_3_z_10p r 3 h35 h36)

theorem seed15557 (r : Model) : Yes (asgn r) (seeds 15557) :=
  moveClause r 15557 (sparseMask 0x10b041f047204740476047a04d6057405760578057c05d805da08aa08ac08ae08b008bc08be08c008c208c409a009a209a409a609a809ac09ae09b009b409d00b0b0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1240 r) rfl
  let h6 := pos h (eq1241 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq570 r) rfl
  let h9 := pos h (eq571 r) rfl
  let h10 := pos h (eq572 r) rfl
  let h11 := pos h (eq574 r) rfl
  let h12 := pos h (eq1119 r) rfl
  let h13 := pos h (eq1120 r) rfl
  let h14 := pos h (eq1121 r) rfl
  let h15 := pos h (eq1122 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq701 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq1110 r) rfl
  let h27 := pos h (eq1111 r) rfl
  let h28 := pos h (eq1112 r) rfl
  let h29 := pos h (eq1113 r) rfl
  let h30 := pos h (eq749 r) rfl
  let h31 := pos h (eq750 r) rfl
  let h32 := pos h (eq1257 r) rfl
  let h33 := pos h (eq620 r) rfl
  fourTest r.q 4 10 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_8_up r 4 h4 h5 h6 h7)
    (cut4_3_8_10p r h8 h9 h10 h11)
    (cut4_8_z_up r 8 3 h12 h13 h14 h15 h16)
    (cut10_4_z_up r 4 8)
    (cut10_3_z_up r 4 10)
    (cut10_8_z_up r 4 3)
    (cut3_4_10_8p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 4 h21 h22 h23 h24 h25)
    (cut3_8_10_up r 3 h26 h27 h28 h29)
    (cut8_4_z_up r 3 8 h30 h31)
    (cut8_10_z_up r 3 4 h32)
    (cut8_3_z_10p r 3 h33)

theorem seed15558 (r : Model) : Yes (asgn r) (seeds 15558) :=
  moveClause r 15558 (sparseMask 0x10f041f0472047404760478057405760578057a05ec093409360938093a0942094409460948094a09a009a209a409a609a809ac09ae09b009b20b110b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1240 r) rfl
  let h6 := pos h (eq1241 r) rfl
  let h7 := pos h (eq1242 r) rfl
  let h8 := pos h (eq570 r) rfl
  let h9 := pos h (eq571 r) rfl
  let h10 := pos h (eq572 r) rfl
  let h11 := pos h (eq573 r) rfl
  let h12 := pos h (eq1186 r) rfl
  let h13 := pos h (eq1187 r) rfl
  let h14 := pos h (eq1188 r) rfl
  let h15 := pos h (eq1189 r) rfl
  let h16 := pos h (eq1190 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq701 r) rfl
  let h20 := pos h (eq702 r) rfl
  let h21 := pos h (eq1233 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq1237 r) rfl
  let h26 := pos h (eq1179 r) rfl
  let h27 := pos h (eq1180 r) rfl
  let h28 := pos h (eq1181 r) rfl
  let h29 := pos h (eq1182 r) rfl
  let h30 := pos h (eq759 r) rfl
  fourTest r.q 4 10 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_9_up r 4 h4 h5 h6 h7)
    (cut4_3_9_10p r h8 h9 h10 h11)
    (cut4_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut10_4_z_up r 4 9)
    (cut10_3_z_up r 4 10)
    (cut10_9_z_up r 4 3)
    (cut3_4_10_9p r h17 h18 h19 h20)
    (cut3_10_z_up r 10 4 h21 h22 h23 h24 h25)
    (cut3_9_10_up r 3 h26 h27 h28 h29)
    (cut9_4_z_up r 3 9 h30)
    (cut9_10_z_up r 3 4)
    (cut9_3_z_10p r 3)

theorem seed15559 (r : Model) : Yes (asgn r) (seeds 15559) :=
  moveClause r 15559 (sparseMask 0x10f05900592059405ec0621067c067e068008fd094409460948094a09500952095409ac09ae09b009b209b809ba09bc09be0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1240 r) rfl
  let h6 := pos h (eq1241 r) rfl
  let h7 := pos h (eq1242 r) rfl
  let h8 := pos h (eq831 r) rfl
  let h9 := pos h (eq832 r) rfl
  let h10 := pos h (eq833 r) rfl
  let h11 := pos h (eq1187 r) rfl
  let h12 := pos h (eq1188 r) rfl
  let h13 := pos h (eq1189 r) rfl
  let h14 := pos h (eq1190 r) rfl
  let h15 := pos h (eq713 r) rfl
  let h16 := pos h (eq714 r) rfl
  let h17 := pos h (eq715 r) rfl
  let h18 := pos h (eq1245 r) rfl
  let h19 := pos h (eq1246 r) rfl
  let h20 := pos h (eq1247 r) rfl
  let h21 := pos h (eq1248 r) rfl
  let h22 := pos h (eq1193 r) rfl
  let h23 := pos h (eq1194 r) rfl
  let h24 := pos h (eq1195 r) rfl
  let h25 := pos h (eq759 r) rfl
  fourTest r.q 4 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_9_up r 4 h4 h5 h6 h7)
    (cut4_5_9_10p r h8 h9 h10)
    (cut4_9_z_5p r 9 h11 h12 h13 h14)
    (cut10_4_z_up r 4 9)
    (cut10_5_z_up r 4 10)
    (cut10_9_z_up r 4 5)
    (cut5_4_10_9p r h15 h16 h17)
    (cut5_10_z_up r 10 4 h18 h19 h20 h21)
    (cut5_9_10_up r 5 h22 h23 h24)
    (cut9_4_z_up r 5 9 h25)
    (cut9_10_z_up r 5 4)
    (cut9_5_z_10p r 5)

theorem seed15560 (r : Model) : Yes (asgn r) (seeds 15560) :=
  moveClause r 15560 (sparseMask 0xff059205940596059805aa05ac05ae0609067e06800682068406940696069806ff0754075607580768076a076c09ae09b009b209b409ba09bc09be09c209c409c60b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq1240 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq939 r) rfl
  let h9 := pos h (eq940 r) rfl
  let h10 := pos h (eq941 r) rfl
  let h11 := pos h (eq832 r) rfl
  let h12 := pos h (eq833 r) rfl
  let h13 := pos h (eq834 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq726 r) rfl
  let h16 := pos h (eq727 r) rfl
  let h17 := pos h (eq728 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1252 r) rfl
  let h21 := pos h (eq843 r) rfl
  let h22 := pos h (eq844 r) rfl
  let h23 := pos h (eq845 r) rfl
  let h24 := pos h (eq714 r) rfl
  let h25 := pos h (eq715 r) rfl
  let h26 := pos h (eq716 r) rfl
  let h27 := pos h (eq717 r) rfl
  let h28 := pos h (eq1246 r) rfl
  let h29 := pos h (eq1247 r) rfl
  let h30 := pos h (eq1248 r) rfl
  let h31 := pos h (eq949 r) rfl
  let h32 := pos h (eq950 r) rfl
  let h33 := pos h (eq951 r) rfl
  fourTest r.q 4 10 6 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_10_5_up r 4 h4 h5 h6 h7)
    (cut4_6_5_10p r h8 h9 h10)
    (cut4_5_z_6p r 5 h11 h12 h13 h14)
    (cut10_4_z_up r 4 5)
    (cut10_6_z_up r 4 10)
    (cut10_5_z_up r 4 6)
    (cut6_4_10_up r 5 h15 h16 h17)
    (cut6_10_z_up r 10 4 h18 h19 h20)
    (cut6_5_10_up r 6 h21 h22 h23)
    (cut5_4_6_up r 5 h24 h25 h26 h27)
    (cut5_10_6_up r 4 h28 h29 h30)
    (cut5_6_z_10p r 6 h31 h32 h33)

theorem seed15561 (r : Model) : Yes (asgn r) (seeds 15561) :=
  moveClause r 15561 (sparseMask 0xff059005940596059805c205c4060f067c06800682068406aa06ac07c708140816081808260828082a09ae09b009b209b409b809bc09be09ca09cc0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq1240 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq1035 r) rfl
  let h9 := pos h (eq1036 r) rfl
  let h10 := pos h (eq1037 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq833 r) rfl
  let h13 := pos h (eq834 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq739 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq854 r) rfl
  let h20 := pos h (eq855 r) rfl
  let h21 := pos h (eq713 r) rfl
  let h22 := pos h (eq715 r) rfl
  let h23 := pos h (eq716 r) rfl
  let h24 := pos h (eq717 r) rfl
  let h25 := pos h (eq1245 r) rfl
  let h26 := pos h (eq1247 r) rfl
  let h27 := pos h (eq1248 r) rfl
  let h28 := pos h (eq1044 r) rfl
  let h29 := pos h (eq1045 r) rfl
  let h30 := pos h (eq1046 r) rfl
  fourTest r.q 4 10 7 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_10_5_up r 4 h4 h5 h6 h7)
    (cut4_7_5_10p r h8 h9 h10)
    (cut4_5_z_7p r 5 h11 h12 h13 h14)
    (cut10_4_z_up r 4 5)
    (cut10_7_z_up r 4 10)
    (cut10_5_z_up r 4 7)
    (cut7_4_10_up r 5 h15 h16)
    (cut7_10_z_up r 10 4 h17 h18)
    (cut7_5_10_up r 7 h19 h20)
    (cut5_4_7_up r 5 h21 h22 h23 h24)
    (cut5_10_7_up r 4 h25 h26 h27)
    (cut5_7_z_10p r 7 h28 h29 h30)

theorem seed15562 (r : Model) : Yes (asgn r) (seeds 15562) :=
  moveClause r 15562 (sparseMask 0x10305ac05ae05b005c205c406ed075207560758075a077c077e07c70812081608180838083a09ac09b009b209b409c409c609ca09cc0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1036 r) rfl
  let h10 := pos h (eq1037 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq940 r) rfl
  let h13 := pos h (eq941 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq739 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq959 r) rfl
  let h20 := pos h (eq960 r) rfl
  let h21 := pos h (eq727 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1251 r) rfl
  let h25 := pos h (eq1252 r) rfl
  let h26 := pos h (eq1053 r) rfl
  let h27 := pos h (eq1054 r) rfl
  fourTest r.q 4 10 7 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_10_6_up r 4 h4 h5 h6 h7)
    (cut4_7_6_10p r h8 h9 h10)
    (cut4_6_z_7p r 6 h11 h12 h13 h14)
    (cut10_4_z_up r 4 6)
    (cut10_7_z_up r 4 10)
    (cut10_6_z_up r 4 7)
    (cut7_4_10_up r 6 h15 h16)
    (cut7_10_z_up r 10 4 h17 h18)
    (cut7_6_10_up r 7 h19 h20)
    (cut6_4_7_up r 6 h21 h22 h23)
    (cut6_10_7_up r 4 h24 h25)
    (cut6_7_z_10p r 7 h26 h27)

theorem seed15563 (r : Model) : Yes (asgn r) (seeds 15563) :=
  moveClause r 15563 (sparseMask 0x10b05c405d805da07c70812081408180848086d08bc08be08c208c408ec09ac09ae09b009b409ca09cc09d00b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1240 r) rfl
  let h6 := pos h (eq1241 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1037 r) rfl
  let h11 := pos h (eq1119 r) rfl
  let h12 := pos h (eq1120 r) rfl
  let h13 := pos h (eq1122 r) rfl
  let h14 := pos h (eq1123 r) rfl
  let h15 := pos h (eq739 r) rfl
  let h16 := pos h (eq1254 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq1257 r) rfl
  let h22 := pos h (eq1061 r) rfl
  fourTest r.q 4 10 7 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_8_up r 4 h4 h5 h6 h7)
    (cut4_7_8_10p r h8 h9 h10)
    (cut4_8_z_7p r 8 h11 h12 h13 h14)
    (cut10_4_z_up r 4 8)
    (cut10_7_z_up r 4 10)
    (cut10_8_z_up r 4 7)
    (cut7_4_10_8p r h15)
    (cut7_10_z_up r 10 4 h16 h17)
    (cut7_8_10_up r 7 h18)
    (cut8_4_z_up r 7 8 h19 h20)
    (cut8_10_z_up r 7 4 h21)
    (cut8_7_z_10p r 7 h22)

theorem seed15564 (r : Model) : Yes (asgn r) (seeds 15564) :=
  moveClause r 15564 (sparseMask 0x10f05c205ec07c70812081408160905094209440948094a096609ac09ae09b009b209ca09cc0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1240 r) rfl
  let h6 := pos h (eq1241 r) rfl
  let h7 := pos h (eq1242 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1186 r) rfl
  let h12 := pos h (eq1187 r) rfl
  let h13 := pos h (eq1189 r) rfl
  let h14 := pos h (eq1190 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq1254 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq1204 r) rfl
  let h19 := pos h (eq759 r) rfl
  fourTest r.q 4 10 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_9_up r 4 h4 h5 h6 h7)
    (cut4_7_9_10p r h8 h9 h10)
    (cut4_9_z_7p r 9 h11 h12 h13 h14)
    (cut10_4_z_up r 4 9)
    (cut10_7_z_up r 4 10)
    (cut10_9_z_up r 4 7)
    (cut7_4_10_9p r h15)
    (cut7_10_z_up r 10 4 h16 h17)
    (cut7_9_10_up r 7 h18)
    (cut9_4_z_up r 7 9 h19)
    (cut9_10_z_up r 7 4)
    (cut9_7_z_10p r 7)

theorem seed15565 (r : Model) : Yes (asgn r) (seeds 15565) :=
  moveClause r 15565 (sparseMask 0xff059005920596059805d80615067c067e0682068406be087908be08c008c208ce08d008d209ae09b009b209b409b809ba09be09d00b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq1240 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1122 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq832 r) rfl
  let h13 := pos h (eq834 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1257 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq713 r) rfl
  let h19 := pos h (eq714 r) rfl
  let h20 := pos h (eq716 r) rfl
  let h21 := pos h (eq717 r) rfl
  let h22 := pos h (eq1245 r) rfl
  let h23 := pos h (eq1246 r) rfl
  let h24 := pos h (eq1248 r) rfl
  let h25 := pos h (eq1128 r) rfl
  let h26 := pos h (eq1129 r) rfl
  let h27 := pos h (eq1130 r) rfl
  fourTest r.q 4 10 8 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_10_5_up r 4 h4 h5 h6 h7)
    (cut4_8_5_10p r h8 h9 h10)
    (cut4_5_z_8p r 5 h11 h12 h13 h14)
    (cut10_4_z_up r 4 5)
    (cut10_8_z_up r 4 10)
    (cut10_5_z_up r 4 8)
    (cut8_4_10_up r 5 h15)
    (cut8_10_z_up r 10 4 h16)
    (cut8_5_10_up r 8 h17)
    (cut5_4_8_up r 5 h18 h19 h20 h21)
    (cut5_10_8_up r 4 h22 h23 h24)
    (cut5_8_z_10p r 8 h25 h26 h27)

theorem seed15566 (r : Model) : Yes (asgn r) (seeds 15566) :=
  moveClause r 15566 (sparseMask 0x10305aa05ae05b005d806f3075207540758075a078e087908bc08c008c208de08e009ac09b009b209b409c209c609d00b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq1119 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1122 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq941 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1257 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq726 r) rfl
  let h19 := pos h (eq728 r) rfl
  let h20 := pos h (eq729 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1252 r) rfl
  let h23 := pos h (eq1136 r) rfl
  let h24 := pos h (eq1137 r) rfl
  fourTest r.q 4 10 8 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_10_6_up r 4 h4 h5 h6 h7)
    (cut4_8_6_10p r h8 h9 h10)
    (cut4_6_z_8p r 6 h11 h12 h13 h14)
    (cut10_4_z_up r 4 6)
    (cut10_8_z_up r 4 10)
    (cut10_6_z_up r 4 8)
    (cut8_4_10_up r 6 h15)
    (cut8_10_z_up r 10 4 h16)
    (cut8_6_10_up r 8 h17)
    (cut6_4_8_up r 6 h18 h19 h20)
    (cut6_10_8_up r 4 h21 h22)
    (cut6_8_z_10p r 8 h23 h24)

theorem seed15567 (r : Model) : Yes (asgn r) (seeds 15567) :=
  moveClause r 15567 (sparseMask 0x10705c405c605d807bb081208140818081a0848087908bc08be08c208ec09ac09ae09b209b409cc09d00b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1240 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq1119 r) rfl
  let h9 := pos h (eq1120 r) rfl
  let h10 := pos h (eq1122 r) rfl
  let h11 := pos h (eq1034 r) rfl
  let h12 := pos h (eq1035 r) rfl
  let h13 := pos h (eq1037 r) rfl
  let h14 := pos h (eq1038 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1257 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq739 r) rfl
  let h19 := pos h (eq740 r) rfl
  let h20 := pos h (eq1255 r) rfl
  let h21 := pos h (eq1143 r) rfl
  fourTest r.q 4 10 8 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_10_7_up r 4 h4 h5 h6 h7)
    (cut4_8_7_10p r h8 h9 h10)
    (cut4_7_z_8p r 7 h11 h12 h13 h14)
    (cut10_4_z_up r 4 7)
    (cut10_8_z_up r 4 10)
    (cut10_7_z_up r 4 8)
    (cut8_4_10_up r 7 h15)
    (cut8_10_z_up r 10 4 h16)
    (cut8_7_10_up r 8 h17)
    (cut7_4_8_up r 7 h18 h19)
    (cut7_10_8_up r 4 h20)
    (cut7_8_z_10p r 8 h21)

theorem seed15568 (r : Model) : Yes (asgn r) (seeds 15568) :=
  moveClause r 15568 (sparseMask 0x10f05ec087908bc08be08c00909094209440946094a09ac09ae09b009b209d00b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1240 r) rfl
  let h6 := pos h (eq1241 r) rfl
  let h7 := pos h (eq1242 r) rfl
  let h8 := pos h (eq1119 r) rfl
  let h9 := pos h (eq1120 r) rfl
  let h10 := pos h (eq1121 r) rfl
  let h11 := pos h (eq1186 r) rfl
  let h12 := pos h (eq1187 r) rfl
  let h13 := pos h (eq1188 r) rfl
  let h14 := pos h (eq1190 r) rfl
  let h15 := pos h (eq1257 r) rfl
  let h16 := pos h (eq759 r) rfl
  fourTest r.q 4 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_10_9_up r 4 h4 h5 h6 h7)
    (cut4_8_9_10p r h8 h9 h10)
    (cut4_9_z_8p r 9 h11 h12 h13 h14)
    (cut10_4_z_up r 4 9)
    (cut10_8_z_up r 4 10)
    (cut10_9_z_up r 4 8)
    (cut8_4_10_9p r )
    (cut8_10_z_up r 10 4 h15)
    (cut8_9_10_up r 8)
    (cut9_4_z_up r 8 9 h16)
    (cut9_10_z_up r 8 4)
    (cut9_8_z_10p r 8)

theorem seed15569 (r : Model) : Yes (asgn r) (seeds 15569) :=
  moveClause r 15569 (sparseMask 0xff0590059205940598061b067c067e06800684090f09440946094809500952095409ae09b009b209b409b809ba09bc0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq1240 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq1187 r) rfl
  let h9 := pos h (eq1188 r) rfl
  let h10 := pos h (eq1189 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq832 r) rfl
  let h13 := pos h (eq833 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq713 r) rfl
  let h16 := pos h (eq714 r) rfl
  let h17 := pos h (eq715 r) rfl
  let h18 := pos h (eq717 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1193 r) rfl
  let h23 := pos h (eq1194 r) rfl
  let h24 := pos h (eq1195 r) rfl
  fourTest r.q 4 10 9 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_10_5_up r 4 h4 h5 h6 h7)
    (cut4_9_5_10p r h8 h9 h10)
    (cut4_5_z_9p r 5 h11 h12 h13 h14)
    (cut10_4_z_up r 4 5)
    (cut10_9_z_up r 4 10)
    (cut10_5_z_up r 4 9)
    (cut9_4_10_up r 5)
    (cut9_10_z_up r 10 4)
    (cut9_5_10_up r 9)
    (cut5_4_9_up r 5 h15 h16 h17 h18)
    (cut5_10_9_up r 4 h19 h20 h21)
    (cut5_9_z_10p r 9 h22 h23 h24)

theorem seed15570 (r : Model) : Yes (asgn r) (seeds 15570) :=
  moveClause r 15570 (sparseMask 0x10305aa05ac05b006f9075207540756075a090f094209460948095c095e09ac09b009b209b409c209c40b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1241 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq1186 r) rfl
  let h9 := pos h (eq1188 r) rfl
  let h10 := pos h (eq1189 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq940 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq726 r) rfl
  let h16 := pos h (eq727 r) rfl
  let h17 := pos h (eq729 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1199 r) rfl
  let h21 := pos h (eq1200 r) rfl
  fourTest r.q 4 10 9 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_10_6_up r 4 h4 h5 h6 h7)
    (cut4_9_6_10p r h8 h9 h10)
    (cut4_6_z_9p r 6 h11 h12 h13 h14)
    (cut10_4_z_up r 4 6)
    (cut10_9_z_up r 4 10)
    (cut10_6_z_up r 4 9)
    (cut9_4_10_up r 6)
    (cut9_10_z_up r 10 4)
    (cut9_6_10_up r 9)
    (cut6_4_9_up r 6 h15 h16 h17)
    (cut6_10_9_up r 4 h18 h19)
    (cut6_9_z_10p r 9 h20 h21)

theorem seed15571 (r : Model) : Yes (asgn r) (seeds 15571) :=
  moveClause r 15571 (sparseMask 0x10705c205c607c1081208140816081a090f094209440948096609ac09ae09b209b409ca0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1240 r) rfl
  let h6 := pos h (eq1242 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq1186 r) rfl
  let h9 := pos h (eq1187 r) rfl
  let h10 := pos h (eq1189 r) rfl
  let h11 := pos h (eq1034 r) rfl
  let h12 := pos h (eq1035 r) rfl
  let h13 := pos h (eq1036 r) rfl
  let h14 := pos h (eq1038 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq740 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fourTest r.q 4 10 9 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_10_7_up r 4 h4 h5 h6 h7)
    (cut4_9_7_10p r h8 h9 h10)
    (cut4_7_z_9p r 7 h11 h12 h13 h14)
    (cut10_4_z_up r 4 7)
    (cut10_9_z_up r 4 10)
    (cut10_7_z_up r 4 9)
    (cut9_4_10_up r 7)
    (cut9_10_z_up r 10 4)
    (cut9_7_10_up r 9)
    (cut7_4_9_up r 7 h15 h16)
    (cut7_10_9_up r 4 h17)
    (cut7_9_z_10p r 9 h18)

theorem seed15572 (r : Model) : Yes (asgn r) (seeds 15572) :=
  moveClause r 15572 (sparseMask 0x10b05da087308bc08be08c008c4090f09420944094609ac09ae09b009b40b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq1239 r) rfl
  let h5 := pos h (eq1240 r) rfl
  let h6 := pos h (eq1241 r) rfl
  let h7 := pos h (eq1243 r) rfl
  let h8 := pos h (eq1186 r) rfl
  let h9 := pos h (eq1187 r) rfl
  let h10 := pos h (eq1188 r) rfl
  let h11 := pos h (eq1119 r) rfl
  let h12 := pos h (eq1120 r) rfl
  let h13 := pos h (eq1121 r) rfl
  let h14 := pos h (eq1123 r) rfl
  let h15 := pos h (eq750 r) rfl
  fourTest r.q 4 10 9 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_10_8_up r 4 h4 h5 h6 h7)
    (cut4_9_8_10p r h8 h9 h10)
    (cut4_8_z_9p r 8 h11 h12 h13 h14)
    (cut10_4_z_up r 4 8)
    (cut10_9_z_up r 4 10)
    (cut10_8_z_up r 4 9)
    (cut9_4_10_up r 8)
    (cut9_10_z_up r 10 4)
    (cut9_8_10_up r 9)
    (cut8_4_9_up r 8 h15)
    (cut8_10_9_up r 4)
    (cut8_9_z_10p r 9)

theorem seed15573 (r : Model) : Yes (asgn r) (seeds 15573) :=
  moveClause r 15573 (sparseMask 0x330040004a0054005e006801310138013c01400144016001640168016c01e801ee01f401fa0200027a027c027e0280029202940296029806120618061e062406360638063a063c069406960698069a06f006f606fc0702071007120714071607180768076a076c076e09e10a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq157 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq318 r) rfl
  let h9 := pos h (eq319 r) rfl
  let h10 := pos h (eq320 r) rfl
  let h11 := pos h (eq321 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq778 r) rfl
  let h17 := pos h (eq781 r) rfl
  let h18 := pos h (eq784 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq248 r) rfl
  let h22 := pos h (eq251 r) rfl
  let h23 := pos h (eq254 r) rfl
  let h24 := pos h (eq257 r) rfl
  let h25 := pos h (eq889 r) rfl
  let h26 := pos h (eq892 r) rfl
  let h27 := pos h (eq895 r) rfl
  let h28 := pos h (eq898 r) rfl
  let h29 := pos h (eq796 r) rfl
  let h30 := pos h (eq797 r) rfl
  let h31 := pos h (eq798 r) rfl
  let h32 := pos h (eq799 r) rfl
  let h33 := pos h (eq33 r) rfl
  let h34 := pos h (eq38 r) rfl
  let h35 := pos h (eq43 r) rfl
  let h36 := pos h (eq48 r) rfl
  let h37 := pos h (eq53 r) rfl
  let h38 := pos h (eq905 r) rfl
  let h39 := pos h (eq906 r) rfl
  let h40 := pos h (eq907 r) rfl
  let h41 := pos h (eq908 r) rfl
  let h42 := pos h (eq909 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq177 r) rfl
  let h48 := pos h (eq179 r) rfl
  let h49 := pos h (eq181 r) rfl
  let h50 := pos h (eq183 r) rfl
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  fourTest r.q 5 0 1 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_6_up r 5 h4 h5 h6 h7)
    (cut5_1_6_up r 0 h8 h9 h10 h11)
    (cut5_6_z_up r 6 1 h12 h13 h14 h15)
    (cut0_5_z_6p r 5 h16 h17 h18 h19)
    (cut0_1_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_6_5_up r 1 h25 h26 h27 h28)
    (cut1_5_z_6p r 0 h29 h30 h31 h32)
    (cut1_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut1_6_z_up r 0 1 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 1 6 h43 h44 h45 h46)
    (cut6_0_z_up r 1 5 h47 h48 h49 h50)
    (cut6_1_z_up r 1 0 h51 h52 h53 h54)

theorem seed15574 (r : Model) : Yes (asgn r) (seeds 15574) :=
  moveClause r 15574 (sparseMask 0x330040004a0054005e006801340135013c014001440186018a018e01e801ee01f401fa02000278027c027e028002aa02ac02ae060c0618061e062406340638063a063c06aa06ac06ae07b807be07c407ca07d607d807da07dc07de08260828082a082c09e10a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq317 r) rfl
  let h9 := pos h (eq319 r) rfl
  let h10 := pos h (eq320 r) rfl
  let h11 := pos h (eq321 r) rfl
  let h12 := pos h (eq1044 r) rfl
  let h13 := pos h (eq1045 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq775 r) rfl
  let h17 := pos h (eq781 r) rfl
  let h18 := pos h (eq784 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq248 r) rfl
  let h22 := pos h (eq251 r) rfl
  let h23 := pos h (eq254 r) rfl
  let h24 := pos h (eq257 r) rfl
  let h25 := pos h (eq989 r) rfl
  let h26 := pos h (eq992 r) rfl
  let h27 := pos h (eq995 r) rfl
  let h28 := pos h (eq998 r) rfl
  let h29 := pos h (eq795 r) rfl
  let h30 := pos h (eq797 r) rfl
  let h31 := pos h (eq798 r) rfl
  let h32 := pos h (eq799 r) rfl
  let h33 := pos h (eq33 r) rfl
  let h34 := pos h (eq38 r) rfl
  let h35 := pos h (eq43 r) rfl
  let h36 := pos h (eq48 r) rfl
  let h37 := pos h (eq53 r) rfl
  let h38 := pos h (eq1004 r) rfl
  let h39 := pos h (eq1005 r) rfl
  let h40 := pos h (eq1006 r) rfl
  let h41 := pos h (eq1007 r) rfl
  let h42 := pos h (eq1008 r) rfl
  let h43 := pos h (eq854 r) rfl
  let h44 := pos h (eq855 r) rfl
  let h45 := pos h (eq856 r) rfl
  let h46 := pos h (eq196 r) rfl
  let h47 := pos h (eq198 r) rfl
  let h48 := pos h (eq200 r) rfl
  let h49 := pos h (eq342 r) rfl
  let h50 := pos h (eq343 r) rfl
  let h51 := pos h (eq344 r) rfl
  fourTest r.q 5 0 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_7_up r 5 h4 h5 h6 h7)
    (cut5_1_7_up r 0 h8 h9 h10 h11)
    (cut5_7_z_up r 7 1 h12 h13 h14 h15)
    (cut0_5_z_7p r 5 h16 h17 h18 h19)
    (cut0_1_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_7_5_up r 1 h25 h26 h27 h28)
    (cut1_5_z_7p r 0 h29 h30 h31 h32)
    (cut1_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut1_7_z_up r 0 1 h38 h39 h40 h41 h42)
    (cut7_5_z_up r 1 7 h43 h44 h45)
    (cut7_0_z_up r 1 5 h46 h47 h48)
    (cut7_1_z_up r 1 0 h49 h50 h51)

theorem seed15575 (r : Model) : Yes (asgn r) (seeds 15575) :=
  moveClause r 15575 (sparseMask 0x330040004a0054005e00680134013801390140014401a601aa01e801ee01f401fa02000278027a027e028002c002c2060c0612061e062406340636063a063c06be06c0086c08700876087c08860888088a088c088e08ce08d008d208d409e10a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq317 r) rfl
  let h9 := pos h (eq318 r) rfl
  let h10 := pos h (eq320 r) rfl
  let h11 := pos h (eq321 r) rfl
  let h12 := pos h (eq1128 r) rfl
  let h13 := pos h (eq1129 r) rfl
  let h14 := pos h (eq1130 r) rfl
  let h15 := pos h (eq1131 r) rfl
  let h16 := pos h (eq775 r) rfl
  let h17 := pos h (eq778 r) rfl
  let h18 := pos h (eq784 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq245 r) rfl
  let h21 := pos h (eq248 r) rfl
  let h22 := pos h (eq251 r) rfl
  let h23 := pos h (eq254 r) rfl
  let h24 := pos h (eq257 r) rfl
  let h25 := pos h (eq1079 r) rfl
  let h26 := pos h (eq1081 r) rfl
  let h27 := pos h (eq1084 r) rfl
  let h28 := pos h (eq1087 r) rfl
  let h29 := pos h (eq795 r) rfl
  let h30 := pos h (eq796 r) rfl
  let h31 := pos h (eq798 r) rfl
  let h32 := pos h (eq799 r) rfl
  let h33 := pos h (eq33 r) rfl
  let h34 := pos h (eq38 r) rfl
  let h35 := pos h (eq43 r) rfl
  let h36 := pos h (eq48 r) rfl
  let h37 := pos h (eq53 r) rfl
  let h38 := pos h (eq1092 r) rfl
  let h39 := pos h (eq1093 r) rfl
  let h40 := pos h (eq1094 r) rfl
  let h41 := pos h (eq1095 r) rfl
  let h42 := pos h (eq1096 r) rfl
  let h43 := pos h (eq864 r) rfl
  let h44 := pos h (eq865 r) rfl
  let h45 := pos h (eq212 r) rfl
  let h46 := pos h (eq214 r) rfl
  let h47 := pos h (eq353 r) rfl
  let h48 := pos h (eq354 r) rfl
  fourTest r.q 5 0 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_8_up r 5 h4 h5 h6 h7)
    (cut5_1_8_up r 0 h8 h9 h10 h11)
    (cut5_8_z_up r 8 1 h12 h13 h14 h15)
    (cut0_5_z_8p r 5 h16 h17 h18 h19)
    (cut0_1_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_8_5_up r 1 h25 h26 h27 h28)
    (cut1_5_z_8p r 0 h29 h30 h31 h32)
    (cut1_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut1_8_z_up r 0 1 h38 h39 h40 h41 h42)
    (cut8_5_z_up r 1 8 h43 h44)
    (cut8_0_z_up r 1 5 h45 h46)
    (cut8_1_z_up r 1 0 h47 h48)

theorem seed15576 (r : Model) : Yes (asgn r) (seeds 15576) :=
  moveClause r 15576 (sparseMask 0x3300920096009a009e00a201310138013c01400144016001640168016c02fc03020308030e03140388038a038c038e03a003a203a403a606120618061e0624064e065006520654069406960698069a06f006f606fc070207260728072a072c072e0768076a076c076e0a5d0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq157 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq453 r) rfl
  let h9 := pos h (eq454 r) rfl
  let h10 := pos h (eq455 r) rfl
  let h11 := pos h (eq456 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq778 r) rfl
  let h17 := pos h (eq781 r) rfl
  let h18 := pos h (eq784 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq389 r) rfl
  let h23 := pos h (eq392 r) rfl
  let h24 := pos h (eq395 r) rfl
  let h25 := pos h (eq889 r) rfl
  let h26 := pos h (eq892 r) rfl
  let h27 := pos h (eq895 r) rfl
  let h28 := pos h (eq898 r) rfl
  let h29 := pos h (eq808 r) rfl
  let h30 := pos h (eq809 r) rfl
  let h31 := pos h (eq810 r) rfl
  let h32 := pos h (eq811 r) rfl
  let h33 := pos h (eq74 r) rfl
  let h34 := pos h (eq76 r) rfl
  let h35 := pos h (eq78 r) rfl
  let h36 := pos h (eq80 r) rfl
  let h37 := pos h (eq82 r) rfl
  let h38 := pos h (eq916 r) rfl
  let h39 := pos h (eq917 r) rfl
  let h40 := pos h (eq918 r) rfl
  let h41 := pos h (eq919 r) rfl
  let h42 := pos h (eq920 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq177 r) rfl
  let h48 := pos h (eq179 r) rfl
  let h49 := pos h (eq181 r) rfl
  let h50 := pos h (eq183 r) rfl
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  fourTest r.q 5 0 2 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_6_up r 5 h4 h5 h6 h7)
    (cut5_2_6_up r 0 h8 h9 h10 h11)
    (cut5_6_z_up r 6 2 h12 h13 h14 h15)
    (cut0_5_z_6p r 5 h16 h17 h18 h19)
    (cut0_2_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_6_5_up r 2 h25 h26 h27 h28)
    (cut2_5_z_6p r 0 h29 h30 h31 h32)
    (cut2_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut2_6_z_up r 0 2 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 2 6 h43 h44 h45 h46)
    (cut6_0_z_up r 2 5 h47 h48 h49 h50)
    (cut6_2_z_up r 2 0 h51 h52 h53 h54)

theorem seed15577 (r : Model) : Yes (asgn r) (seeds 15577) :=
  moveClause r 15577 (sparseMask 0x3300920096009a009e00a201340135013c014001440186018a018e02fc03020308030e03140386038a038c038e03b803ba03bc060c0618061e0624064c06500652065406aa06ac06ae07b807be07c407ca07ea07ec07ee07f007f208260828082a082c0a5d0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq452 r) rfl
  let h9 := pos h (eq454 r) rfl
  let h10 := pos h (eq455 r) rfl
  let h11 := pos h (eq456 r) rfl
  let h12 := pos h (eq1044 r) rfl
  let h13 := pos h (eq1045 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq775 r) rfl
  let h17 := pos h (eq781 r) rfl
  let h18 := pos h (eq784 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq389 r) rfl
  let h23 := pos h (eq392 r) rfl
  let h24 := pos h (eq395 r) rfl
  let h25 := pos h (eq989 r) rfl
  let h26 := pos h (eq992 r) rfl
  let h27 := pos h (eq995 r) rfl
  let h28 := pos h (eq998 r) rfl
  let h29 := pos h (eq807 r) rfl
  let h30 := pos h (eq809 r) rfl
  let h31 := pos h (eq810 r) rfl
  let h32 := pos h (eq811 r) rfl
  let h33 := pos h (eq74 r) rfl
  let h34 := pos h (eq76 r) rfl
  let h35 := pos h (eq78 r) rfl
  let h36 := pos h (eq80 r) rfl
  let h37 := pos h (eq82 r) rfl
  let h38 := pos h (eq1014 r) rfl
  let h39 := pos h (eq1015 r) rfl
  let h40 := pos h (eq1016 r) rfl
  let h41 := pos h (eq1017 r) rfl
  let h42 := pos h (eq1018 r) rfl
  let h43 := pos h (eq854 r) rfl
  let h44 := pos h (eq855 r) rfl
  let h45 := pos h (eq856 r) rfl
  let h46 := pos h (eq196 r) rfl
  let h47 := pos h (eq198 r) rfl
  let h48 := pos h (eq200 r) rfl
  let h49 := pos h (eq477 r) rfl
  let h50 := pos h (eq478 r) rfl
  let h51 := pos h (eq479 r) rfl
  fourTest r.q 5 0 2 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_7_up r 5 h4 h5 h6 h7)
    (cut5_2_7_up r 0 h8 h9 h10 h11)
    (cut5_7_z_up r 7 2 h12 h13 h14 h15)
    (cut0_5_z_7p r 5 h16 h17 h18 h19)
    (cut0_2_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_7_5_up r 2 h25 h26 h27 h28)
    (cut2_5_z_7p r 0 h29 h30 h31 h32)
    (cut2_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut2_7_z_up r 0 2 h38 h39 h40 h41 h42)
    (cut7_5_z_up r 2 7 h43 h44 h45)
    (cut7_0_z_up r 2 5 h46 h47 h48)
    (cut7_2_z_up r 2 0 h49 h50 h51)

theorem seed15578 (r : Model) : Yes (asgn r) (seeds 15578) :=
  moveClause r 15578 (sparseMask 0x3300920096009a009e00a20134013801390140014401a601aa02fc03020308030e031403860388038c038e03ce03d0060c0612061e0624064c064e0652065406be06c0086c08700876087c0898089a089c089e08a008ce08d008d208d40a5d0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq452 r) rfl
  let h9 := pos h (eq453 r) rfl
  let h10 := pos h (eq455 r) rfl
  let h11 := pos h (eq456 r) rfl
  let h12 := pos h (eq1128 r) rfl
  let h13 := pos h (eq1129 r) rfl
  let h14 := pos h (eq1130 r) rfl
  let h15 := pos h (eq1131 r) rfl
  let h16 := pos h (eq775 r) rfl
  let h17 := pos h (eq778 r) rfl
  let h18 := pos h (eq784 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq389 r) rfl
  let h23 := pos h (eq392 r) rfl
  let h24 := pos h (eq395 r) rfl
  let h25 := pos h (eq1079 r) rfl
  let h26 := pos h (eq1081 r) rfl
  let h27 := pos h (eq1084 r) rfl
  let h28 := pos h (eq1087 r) rfl
  let h29 := pos h (eq807 r) rfl
  let h30 := pos h (eq808 r) rfl
  let h31 := pos h (eq810 r) rfl
  let h32 := pos h (eq811 r) rfl
  let h33 := pos h (eq74 r) rfl
  let h34 := pos h (eq76 r) rfl
  let h35 := pos h (eq78 r) rfl
  let h36 := pos h (eq80 r) rfl
  let h37 := pos h (eq82 r) rfl
  let h38 := pos h (eq1101 r) rfl
  let h39 := pos h (eq1102 r) rfl
  let h40 := pos h (eq1103 r) rfl
  let h41 := pos h (eq1104 r) rfl
  let h42 := pos h (eq1105 r) rfl
  let h43 := pos h (eq864 r) rfl
  let h44 := pos h (eq865 r) rfl
  let h45 := pos h (eq212 r) rfl
  let h46 := pos h (eq214 r) rfl
  let h47 := pos h (eq488 r) rfl
  let h48 := pos h (eq489 r) rfl
  fourTest r.q 5 0 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_8_up r 5 h4 h5 h6 h7)
    (cut5_2_8_up r 0 h8 h9 h10 h11)
    (cut5_8_z_up r 8 2 h12 h13 h14 h15)
    (cut0_5_z_8p r 5 h16 h17 h18 h19)
    (cut0_2_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_8_5_up r 2 h25 h26 h27 h28)
    (cut2_5_z_8p r 0 h29 h30 h31 h32)
    (cut2_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut2_8_z_up r 0 2 h38 h39 h40 h41 h42)
    (cut8_5_z_up r 2 8 h43 h44)
    (cut8_0_z_up r 2 5 h45 h46)
    (cut8_2_z_up r 2 0 h47 h48)

theorem seed15579 (r : Model) : Yes (asgn r) (seeds 15579) :=
  moveClause r 15579 (sparseMask 0x3300920096009a009e00a201340138013c013d014401c002fc03020308030e031403860388038a038e03e2060c061206180624064c064e0650065406d009040908090c091209260928092a092c092e09500952095409560a5d0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq159 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq452 r) rfl
  let h9 := pos h (eq453 r) rfl
  let h10 := pos h (eq454 r) rfl
  let h11 := pos h (eq456 r) rfl
  let h12 := pos h (eq1193 r) rfl
  let h13 := pos h (eq1194 r) rfl
  let h14 := pos h (eq1195 r) rfl
  let h15 := pos h (eq1196 r) rfl
  let h16 := pos h (eq775 r) rfl
  let h17 := pos h (eq778 r) rfl
  let h18 := pos h (eq781 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq383 r) rfl
  let h21 := pos h (eq386 r) rfl
  let h22 := pos h (eq389 r) rfl
  let h23 := pos h (eq392 r) rfl
  let h24 := pos h (eq395 r) rfl
  let h25 := pos h (eq1155 r) rfl
  let h26 := pos h (eq1157 r) rfl
  let h27 := pos h (eq1159 r) rfl
  let h28 := pos h (eq1162 r) rfl
  let h29 := pos h (eq807 r) rfl
  let h30 := pos h (eq808 r) rfl
  let h31 := pos h (eq809 r) rfl
  let h32 := pos h (eq811 r) rfl
  let h33 := pos h (eq74 r) rfl
  let h34 := pos h (eq76 r) rfl
  let h35 := pos h (eq78 r) rfl
  let h36 := pos h (eq80 r) rfl
  let h37 := pos h (eq82 r) rfl
  let h38 := pos h (eq1172 r) rfl
  let h39 := pos h (eq1173 r) rfl
  let h40 := pos h (eq1174 r) rfl
  let h41 := pos h (eq1175 r) rfl
  let h42 := pos h (eq1176 r) rfl
  let h43 := pos h (eq873 r) rfl
  let h44 := pos h (eq225 r) rfl
  let h45 := pos h (eq498 r) rfl
  fourTest r.q 5 0 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_9_up r 5 h4 h5 h6 h7)
    (cut5_2_9_up r 0 h8 h9 h10 h11)
    (cut5_9_z_up r 9 2 h12 h13 h14 h15)
    (cut0_5_z_9p r 5 h16 h17 h18 h19)
    (cut0_2_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_9_5_up r 2 h25 h26 h27 h28)
    (cut2_5_z_9p r 0 h29 h30 h31 h32)
    (cut2_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut2_9_z_up r 0 2 h38 h39 h40 h41 h42)
    (cut9_5_z_up r 2 9 h43)
    (cut9_0_z_up r 2 5 h44)
    (cut9_2_z_up r 2 0 h45)

theorem seed15580 (r : Model) : Yes (asgn r) (seeds 15580) :=
  moveClause r 15580 (sparseMask 0x3300cc00d000d400d800dc01310138013c01400144016001640168016c040a04100416041c0422049004920494049604a804aa04ac04ae06120618061e062406660668066a066c069406960698069a06f006f606fc0702073c073e0740074207440768076a076c076e0ac10af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq157 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq585 r) rfl
  let h9 := pos h (eq586 r) rfl
  let h10 := pos h (eq587 r) rfl
  let h11 := pos h (eq588 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq778 r) rfl
  let h17 := pos h (eq781 r) rfl
  let h18 := pos h (eq784 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq524 r) rfl
  let h23 := pos h (eq527 r) rfl
  let h24 := pos h (eq530 r) rfl
  let h25 := pos h (eq889 r) rfl
  let h26 := pos h (eq892 r) rfl
  let h27 := pos h (eq895 r) rfl
  let h28 := pos h (eq898 r) rfl
  let h29 := pos h (eq820 r) rfl
  let h30 := pos h (eq821 r) rfl
  let h31 := pos h (eq822 r) rfl
  let h32 := pos h (eq823 r) rfl
  let h33 := pos h (eq103 r) rfl
  let h34 := pos h (eq105 r) rfl
  let h35 := pos h (eq107 r) rfl
  let h36 := pos h (eq109 r) rfl
  let h37 := pos h (eq111 r) rfl
  let h38 := pos h (eq927 r) rfl
  let h39 := pos h (eq928 r) rfl
  let h40 := pos h (eq929 r) rfl
  let h41 := pos h (eq930 r) rfl
  let h42 := pos h (eq931 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq177 r) rfl
  let h48 := pos h (eq179 r) rfl
  let h49 := pos h (eq181 r) rfl
  let h50 := pos h (eq183 r) rfl
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  fourTest r.q 5 0 3 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_6_up r 5 h4 h5 h6 h7)
    (cut5_3_6_up r 0 h8 h9 h10 h11)
    (cut5_6_z_up r 6 3 h12 h13 h14 h15)
    (cut0_5_z_6p r 5 h16 h17 h18 h19)
    (cut0_3_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_6_5_up r 3 h25 h26 h27 h28)
    (cut3_5_z_6p r 0 h29 h30 h31 h32)
    (cut3_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut3_6_z_up r 0 3 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 3 6 h43 h44 h45 h46)
    (cut6_0_z_up r 3 5 h47 h48 h49 h50)
    (cut6_3_z_up r 3 0 h51 h52 h53 h54)

theorem seed15581 (r : Model) : Yes (asgn r) (seeds 15581) :=
  moveClause r 15581 (sparseMask 0x3300cc00d000d400d800dc01340135013c014001440186018a018e040a04100416041c0422048e04920494049604c004c204c4060c0618061e062406640668066a066c06aa06ac06ae07b807be07c407ca07fe080008020804080608260828082a082c0ac10b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq584 r) rfl
  let h9 := pos h (eq586 r) rfl
  let h10 := pos h (eq587 r) rfl
  let h11 := pos h (eq588 r) rfl
  let h12 := pos h (eq1044 r) rfl
  let h13 := pos h (eq1045 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq775 r) rfl
  let h17 := pos h (eq781 r) rfl
  let h18 := pos h (eq784 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq524 r) rfl
  let h23 := pos h (eq527 r) rfl
  let h24 := pos h (eq530 r) rfl
  let h25 := pos h (eq989 r) rfl
  let h26 := pos h (eq992 r) rfl
  let h27 := pos h (eq995 r) rfl
  let h28 := pos h (eq998 r) rfl
  let h29 := pos h (eq819 r) rfl
  let h30 := pos h (eq821 r) rfl
  let h31 := pos h (eq822 r) rfl
  let h32 := pos h (eq823 r) rfl
  let h33 := pos h (eq103 r) rfl
  let h34 := pos h (eq105 r) rfl
  let h35 := pos h (eq107 r) rfl
  let h36 := pos h (eq109 r) rfl
  let h37 := pos h (eq111 r) rfl
  let h38 := pos h (eq1024 r) rfl
  let h39 := pos h (eq1025 r) rfl
  let h40 := pos h (eq1026 r) rfl
  let h41 := pos h (eq1027 r) rfl
  let h42 := pos h (eq1028 r) rfl
  let h43 := pos h (eq854 r) rfl
  let h44 := pos h (eq855 r) rfl
  let h45 := pos h (eq856 r) rfl
  let h46 := pos h (eq196 r) rfl
  let h47 := pos h (eq198 r) rfl
  let h48 := pos h (eq200 r) rfl
  let h49 := pos h (eq609 r) rfl
  let h50 := pos h (eq610 r) rfl
  let h51 := pos h (eq611 r) rfl
  fourTest r.q 5 0 3 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_7_up r 5 h4 h5 h6 h7)
    (cut5_3_7_up r 0 h8 h9 h10 h11)
    (cut5_7_z_up r 7 3 h12 h13 h14 h15)
    (cut0_5_z_7p r 5 h16 h17 h18 h19)
    (cut0_3_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_7_5_up r 3 h25 h26 h27 h28)
    (cut3_5_z_7p r 0 h29 h30 h31 h32)
    (cut3_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut3_7_z_up r 0 3 h38 h39 h40 h41 h42)
    (cut7_5_z_up r 3 7 h43 h44 h45)
    (cut7_0_z_up r 3 5 h46 h47 h48)
    (cut7_3_z_up r 3 0 h49 h50 h51)

theorem seed15582 (r : Model) : Yes (asgn r) (seeds 15582) :=
  moveClause r 15582 (sparseMask 0x3300cc00d000d400d800dc0134013801390140014401a601aa040a04100416041c0422048e04900494049604d604d8060c0612061e062406640666066a066c06be06c0086c08700876087c08aa08ac08ae08b008b208ce08d008d208d40ac10b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq584 r) rfl
  let h9 := pos h (eq585 r) rfl
  let h10 := pos h (eq587 r) rfl
  let h11 := pos h (eq588 r) rfl
  let h12 := pos h (eq1128 r) rfl
  let h13 := pos h (eq1129 r) rfl
  let h14 := pos h (eq1130 r) rfl
  let h15 := pos h (eq1131 r) rfl
  let h16 := pos h (eq775 r) rfl
  let h17 := pos h (eq778 r) rfl
  let h18 := pos h (eq784 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq524 r) rfl
  let h23 := pos h (eq527 r) rfl
  let h24 := pos h (eq530 r) rfl
  let h25 := pos h (eq1079 r) rfl
  let h26 := pos h (eq1081 r) rfl
  let h27 := pos h (eq1084 r) rfl
  let h28 := pos h (eq1087 r) rfl
  let h29 := pos h (eq819 r) rfl
  let h30 := pos h (eq820 r) rfl
  let h31 := pos h (eq822 r) rfl
  let h32 := pos h (eq823 r) rfl
  let h33 := pos h (eq103 r) rfl
  let h34 := pos h (eq105 r) rfl
  let h35 := pos h (eq107 r) rfl
  let h36 := pos h (eq109 r) rfl
  let h37 := pos h (eq111 r) rfl
  let h38 := pos h (eq1110 r) rfl
  let h39 := pos h (eq1111 r) rfl
  let h40 := pos h (eq1112 r) rfl
  let h41 := pos h (eq1113 r) rfl
  let h42 := pos h (eq1114 r) rfl
  let h43 := pos h (eq864 r) rfl
  let h44 := pos h (eq865 r) rfl
  let h45 := pos h (eq212 r) rfl
  let h46 := pos h (eq214 r) rfl
  let h47 := pos h (eq620 r) rfl
  let h48 := pos h (eq621 r) rfl
  fourTest r.q 5 0 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_8_up r 5 h4 h5 h6 h7)
    (cut5_3_8_up r 0 h8 h9 h10 h11)
    (cut5_8_z_up r 8 3 h12 h13 h14 h15)
    (cut0_5_z_8p r 5 h16 h17 h18 h19)
    (cut0_3_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_8_5_up r 3 h25 h26 h27 h28)
    (cut3_5_z_8p r 0 h29 h30 h31 h32)
    (cut3_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut3_8_z_up r 0 3 h38 h39 h40 h41 h42)
    (cut8_5_z_up r 3 8 h43 h44)
    (cut8_0_z_up r 3 5 h45 h46)
    (cut8_3_z_up r 3 0 h47 h48)

theorem seed15583 (r : Model) : Yes (asgn r) (seeds 15583) :=
  moveClause r 15583 (sparseMask 0x3300cc00d000d400d800dc01340138013c013d014401c0040a04100416041c0422048e04900492049604ea060c061206180624066406660668066c06d009040908090c0912093409360938093a093c09500952095409560ac10b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq159 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq584 r) rfl
  let h9 := pos h (eq585 r) rfl
  let h10 := pos h (eq586 r) rfl
  let h11 := pos h (eq588 r) rfl
  let h12 := pos h (eq1193 r) rfl
  let h13 := pos h (eq1194 r) rfl
  let h14 := pos h (eq1195 r) rfl
  let h15 := pos h (eq1196 r) rfl
  let h16 := pos h (eq775 r) rfl
  let h17 := pos h (eq778 r) rfl
  let h18 := pos h (eq781 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq524 r) rfl
  let h23 := pos h (eq527 r) rfl
  let h24 := pos h (eq530 r) rfl
  let h25 := pos h (eq1155 r) rfl
  let h26 := pos h (eq1157 r) rfl
  let h27 := pos h (eq1159 r) rfl
  let h28 := pos h (eq1162 r) rfl
  let h29 := pos h (eq819 r) rfl
  let h30 := pos h (eq820 r) rfl
  let h31 := pos h (eq821 r) rfl
  let h32 := pos h (eq823 r) rfl
  let h33 := pos h (eq103 r) rfl
  let h34 := pos h (eq105 r) rfl
  let h35 := pos h (eq107 r) rfl
  let h36 := pos h (eq109 r) rfl
  let h37 := pos h (eq111 r) rfl
  let h38 := pos h (eq1179 r) rfl
  let h39 := pos h (eq1180 r) rfl
  let h40 := pos h (eq1181 r) rfl
  let h41 := pos h (eq1182 r) rfl
  let h42 := pos h (eq1183 r) rfl
  let h43 := pos h (eq873 r) rfl
  let h44 := pos h (eq225 r) rfl
  let h45 := pos h (eq630 r) rfl
  fourTest r.q 5 0 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_9_up r 5 h4 h5 h6 h7)
    (cut5_3_9_up r 0 h8 h9 h10 h11)
    (cut5_9_z_up r 9 3 h12 h13 h14 h15)
    (cut0_5_z_9p r 5 h16 h17 h18 h19)
    (cut0_3_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_9_5_up r 3 h25 h26 h27 h28)
    (cut3_5_z_9p r 0 h29 h30 h31 h32)
    (cut3_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut3_9_z_up r 0 3 h38 h39 h40 h41 h42)
    (cut9_5_z_up r 3 9 h43)
    (cut9_0_z_up r 3 5 h44)
    (cut9_3_z_up r 3 0 h45)

theorem seed15584 (r : Model) : Yes (asgn r) (seeds 15584) :=
  moveClause r 15584 (sparseMask 0x3300cc00d000d400d800dc01340138013c01400141040a04100416041c0422048e049004920494060c06120618061e066406660668066a0978097c0980098409a009a209a409a609a809b809ba09bc09be0ac10b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq159 r) rfl
  let h7 := pos h (eq161 r) rfl
  let h8 := pos h (eq584 r) rfl
  let h9 := pos h (eq585 r) rfl
  let h10 := pos h (eq586 r) rfl
  let h11 := pos h (eq587 r) rfl
  let h12 := pos h (eq1245 r) rfl
  let h13 := pos h (eq1246 r) rfl
  let h14 := pos h (eq1247 r) rfl
  let h15 := pos h (eq1248 r) rfl
  let h16 := pos h (eq775 r) rfl
  let h17 := pos h (eq778 r) rfl
  let h18 := pos h (eq781 r) rfl
  let h19 := pos h (eq784 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq524 r) rfl
  let h23 := pos h (eq527 r) rfl
  let h24 := pos h (eq530 r) rfl
  let h25 := pos h (eq1213 r) rfl
  let h26 := pos h (eq1215 r) rfl
  let h27 := pos h (eq1217 r) rfl
  let h28 := pos h (eq1219 r) rfl
  let h29 := pos h (eq819 r) rfl
  let h30 := pos h (eq820 r) rfl
  let h31 := pos h (eq821 r) rfl
  let h32 := pos h (eq822 r) rfl
  let h33 := pos h (eq103 r) rfl
  let h34 := pos h (eq105 r) rfl
  let h35 := pos h (eq107 r) rfl
  let h36 := pos h (eq109 r) rfl
  let h37 := pos h (eq111 r) rfl
  let h38 := pos h (eq1233 r) rfl
  let h39 := pos h (eq1234 r) rfl
  let h40 := pos h (eq1235 r) rfl
  let h41 := pos h (eq1236 r) rfl
  let h42 := pos h (eq1237 r) rfl
  fourTest r.q 5 0 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_10_up r 5 h4 h5 h6 h7)
    (cut5_3_10_up r 0 h8 h9 h10 h11)
    (cut5_10_z_up r 10 3 h12 h13 h14 h15)
    (cut0_5_z_10p r 5 h16 h17 h18 h19)
    (cut0_3_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_10_5_up r 3 h25 h26 h27 h28)
    (cut3_5_z_10p r 0 h29 h30 h31 h32)
    (cut3_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut3_10_z_up r 0 3 h38 h39 h40 h41 h42)
    (cut10_5_z_up r 3 10)
    (cut10_0_z_up r 3 5)
    (cut10_3_z_up r 3 0)

theorem seed15585 (r : Model) : Yes (asgn r) (seeds 15585) :=
  moveClause r 15585 (sparseMask 0x330106010a010e0112011601310138013c01400144016001640168016c05120518051e0524052a059205940596059805aa05ac05ae05b006120618061e0624067e068006820684069406960698069a06f006f606fc07020752075407560758075a0768076a076c076e0b230b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq157 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq714 r) rfl
  let h9 := pos h (eq715 r) rfl
  let h10 := pos h (eq716 r) rfl
  let h11 := pos h (eq717 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq778 r) rfl
  let h17 := pos h (eq781 r) rfl
  let h18 := pos h (eq784 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq650 r) rfl
  let h21 := pos h (eq653 r) rfl
  let h22 := pos h (eq656 r) rfl
  let h23 := pos h (eq659 r) rfl
  let h24 := pos h (eq662 r) rfl
  let h25 := pos h (eq889 r) rfl
  let h26 := pos h (eq892 r) rfl
  let h27 := pos h (eq895 r) rfl
  let h28 := pos h (eq898 r) rfl
  let h29 := pos h (eq832 r) rfl
  let h30 := pos h (eq833 r) rfl
  let h31 := pos h (eq834 r) rfl
  let h32 := pos h (eq835 r) rfl
  let h33 := pos h (eq132 r) rfl
  let h34 := pos h (eq134 r) rfl
  let h35 := pos h (eq136 r) rfl
  let h36 := pos h (eq138 r) rfl
  let h37 := pos h (eq140 r) rfl
  let h38 := pos h (eq938 r) rfl
  let h39 := pos h (eq939 r) rfl
  let h40 := pos h (eq940 r) rfl
  let h41 := pos h (eq941 r) rfl
  let h42 := pos h (eq942 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq177 r) rfl
  let h48 := pos h (eq179 r) rfl
  let h49 := pos h (eq181 r) rfl
  let h50 := pos h (eq183 r) rfl
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  fourTest r.q 5 0 4 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_6_up r 5 h4 h5 h6 h7)
    (cut5_4_6_up r 0 h8 h9 h10 h11)
    (cut5_6_z_up r 6 4 h12 h13 h14 h15)
    (cut0_5_z_6p r 5 h16 h17 h18 h19)
    (cut0_4_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_6_5_up r 4 h25 h26 h27 h28)
    (cut4_5_z_6p r 0 h29 h30 h31 h32)
    (cut4_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut4_6_z_up r 0 4 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 4 6 h43 h44 h45 h46)
    (cut6_0_z_up r 4 5 h47 h48 h49 h50)
    (cut6_4_z_up r 4 0 h51 h52 h53 h54)

theorem seed15586 (r : Model) : Yes (asgn r) (seeds 15586) :=
  moveClause r 15586 (sparseMask 0x330106010a010e0112011601340135013c014001440186018a018e05120518051e0524052a059005940596059805c205c405c6060c0618061e0624067c06800682068406aa06ac06ae07b807be07c407ca0812081408160818081a08260828082a082c0b230b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq713 r) rfl
  let h9 := pos h (eq715 r) rfl
  let h10 := pos h (eq716 r) rfl
  let h11 := pos h (eq717 r) rfl
  let h12 := pos h (eq1044 r) rfl
  let h13 := pos h (eq1045 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq775 r) rfl
  let h17 := pos h (eq781 r) rfl
  let h18 := pos h (eq784 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq650 r) rfl
  let h21 := pos h (eq653 r) rfl
  let h22 := pos h (eq656 r) rfl
  let h23 := pos h (eq659 r) rfl
  let h24 := pos h (eq662 r) rfl
  let h25 := pos h (eq989 r) rfl
  let h26 := pos h (eq992 r) rfl
  let h27 := pos h (eq995 r) rfl
  let h28 := pos h (eq998 r) rfl
  let h29 := pos h (eq831 r) rfl
  let h30 := pos h (eq833 r) rfl
  let h31 := pos h (eq834 r) rfl
  let h32 := pos h (eq835 r) rfl
  let h33 := pos h (eq132 r) rfl
  let h34 := pos h (eq134 r) rfl
  let h35 := pos h (eq136 r) rfl
  let h36 := pos h (eq138 r) rfl
  let h37 := pos h (eq140 r) rfl
  let h38 := pos h (eq1034 r) rfl
  let h39 := pos h (eq1035 r) rfl
  let h40 := pos h (eq1036 r) rfl
  let h41 := pos h (eq1037 r) rfl
  let h42 := pos h (eq1038 r) rfl
  let h43 := pos h (eq854 r) rfl
  let h44 := pos h (eq855 r) rfl
  let h45 := pos h (eq856 r) rfl
  let h46 := pos h (eq196 r) rfl
  let h47 := pos h (eq198 r) rfl
  let h48 := pos h (eq200 r) rfl
  let h49 := pos h (eq738 r) rfl
  let h50 := pos h (eq739 r) rfl
  let h51 := pos h (eq740 r) rfl
  fourTest r.q 5 0 4 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_7_up r 5 h4 h5 h6 h7)
    (cut5_4_7_up r 0 h8 h9 h10 h11)
    (cut5_7_z_up r 7 4 h12 h13 h14 h15)
    (cut0_5_z_7p r 5 h16 h17 h18 h19)
    (cut0_4_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_7_5_up r 4 h25 h26 h27 h28)
    (cut4_5_z_7p r 0 h29 h30 h31 h32)
    (cut4_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut4_7_z_up r 0 4 h38 h39 h40 h41 h42)
    (cut7_5_z_up r 4 7 h43 h44 h45)
    (cut7_0_z_up r 4 5 h46 h47 h48)
    (cut7_4_z_up r 4 0 h49 h50 h51)

theorem seed15587 (r : Model) : Yes (asgn r) (seeds 15587) :=
  moveClause r 15587 (sparseMask 0x330106010a010e011201160134013801390140014401a601aa05120518051e0524052a059005920596059805d805da060c0612061e0624067c067e0682068406be06c0086c08700876087c08bc08be08c008c208c408ce08d008d208d40b230b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq713 r) rfl
  let h9 := pos h (eq714 r) rfl
  let h10 := pos h (eq716 r) rfl
  let h11 := pos h (eq717 r) rfl
  let h12 := pos h (eq1128 r) rfl
  let h13 := pos h (eq1129 r) rfl
  let h14 := pos h (eq1130 r) rfl
  let h15 := pos h (eq1131 r) rfl
  let h16 := pos h (eq775 r) rfl
  let h17 := pos h (eq778 r) rfl
  let h18 := pos h (eq784 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq650 r) rfl
  let h21 := pos h (eq653 r) rfl
  let h22 := pos h (eq656 r) rfl
  let h23 := pos h (eq659 r) rfl
  let h24 := pos h (eq662 r) rfl
  let h25 := pos h (eq1079 r) rfl
  let h26 := pos h (eq1081 r) rfl
  let h27 := pos h (eq1084 r) rfl
  let h28 := pos h (eq1087 r) rfl
  let h29 := pos h (eq831 r) rfl
  let h30 := pos h (eq832 r) rfl
  let h31 := pos h (eq834 r) rfl
  let h32 := pos h (eq835 r) rfl
  let h33 := pos h (eq132 r) rfl
  let h34 := pos h (eq134 r) rfl
  let h35 := pos h (eq136 r) rfl
  let h36 := pos h (eq138 r) rfl
  let h37 := pos h (eq140 r) rfl
  let h38 := pos h (eq1119 r) rfl
  let h39 := pos h (eq1120 r) rfl
  let h40 := pos h (eq1121 r) rfl
  let h41 := pos h (eq1122 r) rfl
  let h42 := pos h (eq1123 r) rfl
  let h43 := pos h (eq864 r) rfl
  let h44 := pos h (eq865 r) rfl
  let h45 := pos h (eq212 r) rfl
  let h46 := pos h (eq214 r) rfl
  let h47 := pos h (eq749 r) rfl
  let h48 := pos h (eq750 r) rfl
  fourTest r.q 5 0 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_8_up r 5 h4 h5 h6 h7)
    (cut5_4_8_up r 0 h8 h9 h10 h11)
    (cut5_8_z_up r 8 4 h12 h13 h14 h15)
    (cut0_5_z_8p r 5 h16 h17 h18 h19)
    (cut0_4_5_up r 0 h20 h21 h22 h23 h24)
    (cut0_8_5_up r 4 h25 h26 h27 h28)
    (cut4_5_z_8p r 0 h29 h30 h31 h32)
    (cut4_0_z_5p r 0 h33 h34 h35 h36 h37)
    (cut4_8_z_up r 0 4 h38 h39 h40 h41 h42)
    (cut8_5_z_up r 4 8 h43 h44)
    (cut8_0_z_up r 4 5 h45 h46)
    (cut8_4_z_up r 4 0 h47 h48)

theorem seed15588 (r : Model) : Yes (asgn r) (seeds 15588) :=
  moveClause r 15588 (sparseMask 0x3301340135013c01400144016001640168016c0186018a018e060c0618061e062406960698069a06aa06ac06ae06f006f606fc0702076a076c076e077c077e078007b507be07c407ca0828082a082c0838083a083c0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq950 r) rfl
  let h9 := pos h (eq951 r) rfl
  let h10 := pos h (eq952 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq781 r) rfl
  let h16 := pos h (eq784 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq889 r) rfl
  let h19 := pos h (eq892 r) rfl
  let h20 := pos h (eq895 r) rfl
  let h21 := pos h (eq898 r) rfl
  let h22 := pos h (eq992 r) rfl
  let h23 := pos h (eq995 r) rfl
  let h24 := pos h (eq998 r) rfl
  let h25 := pos h (eq844 r) rfl
  let h26 := pos h (eq845 r) rfl
  let h27 := pos h (eq846 r) rfl
  let h28 := pos h (eq177 r) rfl
  let h29 := pos h (eq179 r) rfl
  let h30 := pos h (eq181 r) rfl
  let h31 := pos h (eq183 r) rfl
  let h32 := pos h (eq1053 r) rfl
  let h33 := pos h (eq1054 r) rfl
  let h34 := pos h (eq1055 r) rfl
  let h35 := pos h (eq854 r) rfl
  let h36 := pos h (eq855 r) rfl
  let h37 := pos h (eq856 r) rfl
  let h38 := pos h (eq196 r) rfl
  let h39 := pos h (eq198 r) rfl
  let h40 := pos h (eq200 r) rfl
  let h41 := pos h (eq959 r) rfl
  let h42 := pos h (eq960 r) rfl
  let h43 := pos h (eq961 r) rfl
  fourTest r.q 5 0 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_7_up r 5 h4 h5 h6 h7)
    (cut5_6_7_up r 0 h8 h9 h10)
    (cut5_7_z_6p r 7 h11 h12 h13)
    (cut0_5_z_7p r 5 h14 h15 h16 h17)
    (cut0_6_5_up r 0 h18 h19 h20 h21)
    (cut0_7_5_6p r h22 h23 h24)
    (cut6_5_z_7p r 0 h25 h26 h27)
    (cut6_0_z_up r 0 5 h28 h29 h30 h31)
    (cut6_7_z_up r 0 6 h32 h33 h34)
    (cut7_5_z_up r 6 7 h35 h36 h37)
    (cut7_0_z_up r 6 5 h38 h39 h40)
    (cut7_6_z_up r 6 0 h41 h42 h43)

theorem seed15589 (r : Model) : Yes (asgn r) (seeds 15589) :=
  moveClause r 15589 (sparseMask 0x3301340138013901400144016001640168016c01a601aa060c0612061e062406940698069a06be06c006f006f606fc07020768076c076e078e0790086908700876087c08d008d208d408de08e008e20bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq949 r) rfl
  let h9 := pos h (eq951 r) rfl
  let h10 := pos h (eq952 r) rfl
  let h11 := pos h (eq1129 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq778 r) rfl
  let h16 := pos h (eq784 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq889 r) rfl
  let h19 := pos h (eq892 r) rfl
  let h20 := pos h (eq895 r) rfl
  let h21 := pos h (eq898 r) rfl
  let h22 := pos h (eq1081 r) rfl
  let h23 := pos h (eq1084 r) rfl
  let h24 := pos h (eq1087 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq845 r) rfl
  let h27 := pos h (eq846 r) rfl
  let h28 := pos h (eq177 r) rfl
  let h29 := pos h (eq179 r) rfl
  let h30 := pos h (eq181 r) rfl
  let h31 := pos h (eq183 r) rfl
  let h32 := pos h (eq1136 r) rfl
  let h33 := pos h (eq1137 r) rfl
  let h34 := pos h (eq1138 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq212 r) rfl
  let h38 := pos h (eq214 r) rfl
  let h39 := pos h (eq968 r) rfl
  let h40 := pos h (eq969 r) rfl
  fourTest r.q 5 0 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_8_up r 5 h4 h5 h6 h7)
    (cut5_6_8_up r 0 h8 h9 h10)
    (cut5_8_z_6p r 8 h11 h12 h13)
    (cut0_5_z_8p r 5 h14 h15 h16 h17)
    (cut0_6_5_up r 0 h18 h19 h20 h21)
    (cut0_8_5_6p r h22 h23 h24)
    (cut6_5_z_8p r 0 h25 h26 h27)
    (cut6_0_z_up r 0 5 h28 h29 h30 h31)
    (cut6_8_z_up r 0 6 h32 h33 h34)
    (cut8_5_z_up r 6 8 h35 h36)
    (cut8_0_z_up r 6 5 h37 h38)
    (cut8_6_z_up r 6 0 h39 h40)

theorem seed15590 (r : Model) : Yes (asgn r) (seeds 15590) :=
  moveClause r 15590 (sparseMask 0x3301340138013c013d0144016001640168016c01c0060c06120618062406940696069a06d006f006f606fc07020768076a076e079e09010908090c0912095209540956095c095e09600bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq159 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq949 r) rfl
  let h9 := pos h (eq950 r) rfl
  let h10 := pos h (eq952 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq778 r) rfl
  let h16 := pos h (eq781 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq889 r) rfl
  let h19 := pos h (eq892 r) rfl
  let h20 := pos h (eq895 r) rfl
  let h21 := pos h (eq898 r) rfl
  let h22 := pos h (eq1157 r) rfl
  let h23 := pos h (eq1159 r) rfl
  let h24 := pos h (eq1162 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq846 r) rfl
  let h28 := pos h (eq177 r) rfl
  let h29 := pos h (eq179 r) rfl
  let h30 := pos h (eq181 r) rfl
  let h31 := pos h (eq183 r) rfl
  let h32 := pos h (eq1199 r) rfl
  let h33 := pos h (eq1200 r) rfl
  let h34 := pos h (eq1201 r) rfl
  let h35 := pos h (eq873 r) rfl
  let h36 := pos h (eq225 r) rfl
  let h37 := pos h (eq976 r) rfl
  fourTest r.q 5 0 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_9_up r 5 h4 h5 h6 h7)
    (cut5_6_9_up r 0 h8 h9 h10)
    (cut5_9_z_6p r 9 h11 h12 h13)
    (cut0_5_z_9p r 5 h14 h15 h16 h17)
    (cut0_6_5_up r 0 h18 h19 h20 h21)
    (cut0_9_5_6p r h22 h23 h24)
    (cut6_5_z_9p r 0 h25 h26 h27)
    (cut6_0_z_up r 0 5 h28 h29 h30 h31)
    (cut6_9_z_up r 0 6 h32 h33 h34)
    (cut9_5_z_up r 6 9 h35)
    (cut9_0_z_up r 6 5 h36)
    (cut9_6_z_up r 6 0 h37)

theorem seed15591 (r : Model) : Yes (asgn r) (seeds 15591) :=
  moveClause r 15591 (sparseMask 0x3301340138013c01400141016001640168016c060c06120618061e06940696069806f006f606fc07020768076a076c0975097c0980098409ba09bc09be09c209c409c60bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq159 r) rfl
  let h7 := pos h (eq161 r) rfl
  let h8 := pos h (eq949 r) rfl
  let h9 := pos h (eq950 r) rfl
  let h10 := pos h (eq951 r) rfl
  let h11 := pos h (eq1246 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq778 r) rfl
  let h16 := pos h (eq781 r) rfl
  let h17 := pos h (eq784 r) rfl
  let h18 := pos h (eq889 r) rfl
  let h19 := pos h (eq892 r) rfl
  let h20 := pos h (eq895 r) rfl
  let h21 := pos h (eq898 r) rfl
  let h22 := pos h (eq1215 r) rfl
  let h23 := pos h (eq1217 r) rfl
  let h24 := pos h (eq1219 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq177 r) rfl
  let h29 := pos h (eq179 r) rfl
  let h30 := pos h (eq181 r) rfl
  let h31 := pos h (eq183 r) rfl
  let h32 := pos h (eq1250 r) rfl
  let h33 := pos h (eq1251 r) rfl
  let h34 := pos h (eq1252 r) rfl
  fourTest r.q 5 0 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_10_up r 5 h4 h5 h6 h7)
    (cut5_6_10_up r 0 h8 h9 h10)
    (cut5_10_z_6p r 10 h11 h12 h13)
    (cut0_5_z_10p r 5 h14 h15 h16 h17)
    (cut0_6_5_up r 0 h18 h19 h20 h21)
    (cut0_10_5_6p r h22 h23 h24)
    (cut6_5_z_10p r 0 h25 h26 h27)
    (cut6_0_z_up r 0 5 h28 h29 h30 h31)
    (cut6_10_z_up r 0 6 h32 h33 h34)
    (cut10_5_z_up r 6 10)
    (cut10_0_z_up r 6 5)
    (cut10_6_z_up r 6 0)

theorem seed15592 (r : Model) : Yes (asgn r) (seeds 15592) :=
  moveClause r 15592 (sparseMask 0x3301310138013c0140014401640168016c0186018a018e06120618061e062406960698069a06aa06ac06ae06ed06f606fc0702076a076c076e077c077e078007b807be07c407ca0828082a082c0838083a083c0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq157 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq1045 r) rfl
  let h9 := pos h (eq1046 r) rfl
  let h10 := pos h (eq1047 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq778 r) rfl
  let h15 := pos h (eq781 r) rfl
  let h16 := pos h (eq784 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq989 r) rfl
  let h19 := pos h (eq992 r) rfl
  let h20 := pos h (eq995 r) rfl
  let h21 := pos h (eq998 r) rfl
  let h22 := pos h (eq892 r) rfl
  let h23 := pos h (eq895 r) rfl
  let h24 := pos h (eq898 r) rfl
  let h25 := pos h (eq854 r) rfl
  let h26 := pos h (eq855 r) rfl
  let h27 := pos h (eq856 r) rfl
  let h28 := pos h (eq196 r) rfl
  let h29 := pos h (eq198 r) rfl
  let h30 := pos h (eq200 r) rfl
  let h31 := pos h (eq959 r) rfl
  let h32 := pos h (eq960 r) rfl
  let h33 := pos h (eq961 r) rfl
  let h34 := pos h (eq844 r) rfl
  let h35 := pos h (eq845 r) rfl
  let h36 := pos h (eq846 r) rfl
  let h37 := pos h (eq179 r) rfl
  let h38 := pos h (eq181 r) rfl
  let h39 := pos h (eq183 r) rfl
  let h40 := pos h (eq1053 r) rfl
  let h41 := pos h (eq1054 r) rfl
  let h42 := pos h (eq1055 r) rfl
  fourTest r.q 5 0 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_0_6_up r 5 h4 h5 h6 h7)
    (cut5_7_6_up r 0 h8 h9 h10)
    (cut5_6_z_7p r 6 h11 h12 h13)
    (cut0_5_z_6p r 5 h14 h15 h16 h17)
    (cut0_7_5_up r 0 h18 h19 h20 h21)
    (cut0_6_5_7p r h22 h23 h24)
    (cut7_5_z_up r 0 6 h25 h26 h27)
    (cut7_0_z_up r 0 5 h28 h29 h30)
    (cut7_6_z_up r 0 7 h31 h32 h33)
    (cut6_5_7_up r 6 h34 h35 h36)
    (cut6_0_7_up r 5 h37 h38 h39)
    (cut6_7_z_up r 7 0 h40 h41 h42)

theorem seed15593 (r : Model) : Yes (asgn r) (seeds 15593) :=
  moveClause r 15593 (sparseMask 0x33013401380139014001440186018a018e01a601aa060c0612061e062406ac06ae06be06c007b807be07c407ca0826082a082c0848084a086c086d0876087c08ce08d208d408ec08ee0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq1044 r) rfl
  let h9 := pos h (eq1046 r) rfl
  let h10 := pos h (eq1047 r) rfl
  let h11 := pos h (eq1128 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq778 r) rfl
  let h16 := pos h (eq784 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq989 r) rfl
  let h19 := pos h (eq992 r) rfl
  let h20 := pos h (eq995 r) rfl
  let h21 := pos h (eq998 r) rfl
  let h22 := pos h (eq1079 r) rfl
  let h23 := pos h (eq1084 r) rfl
  let h24 := pos h (eq1087 r) rfl
  let h25 := pos h (eq855 r) rfl
  let h26 := pos h (eq856 r) rfl
  let h27 := pos h (eq196 r) rfl
  let h28 := pos h (eq198 r) rfl
  let h29 := pos h (eq200 r) rfl
  let h30 := pos h (eq1143 r) rfl
  let h31 := pos h (eq1144 r) rfl
  let h32 := pos h (eq864 r) rfl
  let h33 := pos h (eq865 r) rfl
  let h34 := pos h (eq212 r) rfl
  let h35 := pos h (eq214 r) rfl
  let h36 := pos h (eq1061 r) rfl
  let h37 := pos h (eq1062 r) rfl
  fourTest r.q 5 0 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_8_up r 5 h4 h5 h6 h7)
    (cut5_7_8_up r 0 h8 h9 h10)
    (cut5_8_z_7p r 8 h11 h12 h13)
    (cut0_5_z_8p r 5 h14 h15 h16 h17)
    (cut0_7_5_up r 0 h18 h19 h20 h21)
    (cut0_8_5_7p r h22 h23 h24)
    (cut7_5_z_8p r 0 h25 h26)
    (cut7_0_z_up r 0 5 h27 h28 h29)
    (cut7_8_z_up r 0 7 h30 h31)
    (cut8_5_z_up r 7 8 h32 h33)
    (cut8_0_z_up r 7 5 h34 h35)
    (cut8_7_z_up r 7 0 h36 h37)

theorem seed15594 (r : Model) : Yes (asgn r) (seeds 15594) :=
  moveClause r 15594 (sparseMask 0x3301340138013c013d01440186018a018e01c0060c06120618062406aa06ae06d007b807be07c407ca08260828082c085609040905090c0912095009540956096609680c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq159 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq1044 r) rfl
  let h9 := pos h (eq1045 r) rfl
  let h10 := pos h (eq1047 r) rfl
  let h11 := pos h (eq1193 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq778 r) rfl
  let h16 := pos h (eq781 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq989 r) rfl
  let h19 := pos h (eq992 r) rfl
  let h20 := pos h (eq995 r) rfl
  let h21 := pos h (eq998 r) rfl
  let h22 := pos h (eq1155 r) rfl
  let h23 := pos h (eq1159 r) rfl
  let h24 := pos h (eq1162 r) rfl
  let h25 := pos h (eq854 r) rfl
  let h26 := pos h (eq856 r) rfl
  let h27 := pos h (eq196 r) rfl
  let h28 := pos h (eq198 r) rfl
  let h29 := pos h (eq200 r) rfl
  let h30 := pos h (eq1204 r) rfl
  let h31 := pos h (eq1205 r) rfl
  let h32 := pos h (eq873 r) rfl
  let h33 := pos h (eq225 r) rfl
  let h34 := pos h (eq1068 r) rfl
  fourTest r.q 5 0 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_9_up r 5 h4 h5 h6 h7)
    (cut5_7_9_up r 0 h8 h9 h10)
    (cut5_9_z_7p r 9 h11 h12 h13)
    (cut0_5_z_9p r 5 h14 h15 h16 h17)
    (cut0_7_5_up r 0 h18 h19 h20 h21)
    (cut0_9_5_7p r h22 h23 h24)
    (cut7_5_z_9p r 0 h25 h26)
    (cut7_0_z_up r 0 5 h27 h28 h29)
    (cut7_9_z_up r 0 7 h30 h31)
    (cut9_5_z_up r 7 9 h32)
    (cut9_0_z_up r 7 5 h33)
    (cut9_7_z_up r 7 0 h34)

theorem seed15595 (r : Model) : Yes (asgn r) (seeds 15595) :=
  moveClause r 15595 (sparseMask 0x3301310138013c0140014401600168016c01a601aa06120618061e062406940698069a06be06c006f006f306fc07020768076c076e078e0790086c08700876087c08d008d208d408de08e008e20c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq157 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1130 r) rfl
  let h10 := pos h (eq1131 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq778 r) rfl
  let h15 := pos h (eq781 r) rfl
  let h16 := pos h (eq784 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq1079 r) rfl
  let h19 := pos h (eq1081 r) rfl
  let h20 := pos h (eq1084 r) rfl
  let h21 := pos h (eq1087 r) rfl
  let h22 := pos h (eq889 r) rfl
  let h23 := pos h (eq895 r) rfl
  let h24 := pos h (eq898 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq865 r) rfl
  let h27 := pos h (eq212 r) rfl
  let h28 := pos h (eq214 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq969 r) rfl
  let h31 := pos h (eq843 r) rfl
  let h32 := pos h (eq845 r) rfl
  let h33 := pos h (eq846 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq181 r) rfl
  let h36 := pos h (eq183 r) rfl
  let h37 := pos h (eq1136 r) rfl
  let h38 := pos h (eq1137 r) rfl
  let h39 := pos h (eq1138 r) rfl
  fourTest r.q 5 0 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_0_6_up r 5 h4 h5 h6 h7)
    (cut5_8_6_up r 0 h8 h9 h10)
    (cut5_6_z_8p r 6 h11 h12 h13)
    (cut0_5_z_6p r 5 h14 h15 h16 h17)
    (cut0_8_5_up r 0 h18 h19 h20 h21)
    (cut0_6_5_8p r h22 h23 h24)
    (cut8_5_z_up r 0 6 h25 h26)
    (cut8_0_z_up r 0 5 h27 h28)
    (cut8_6_z_up r 0 8 h29 h30)
    (cut6_5_8_up r 6 h31 h32 h33)
    (cut6_0_8_up r 5 h34 h35 h36)
    (cut6_8_z_up r 8 0 h37 h38 h39)

theorem seed15596 (r : Model) : Yes (asgn r) (seeds 15596) :=
  moveClause r 15596 (sparseMask 0x3301340135013c01400144018a018e01a601aa060c0618061e062406ac06ae06be06c007b807bb07c407ca0826082a082c0848084a086c08700876087c08ce08d208d408ec08ee0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq1128 r) rfl
  let h9 := pos h (eq1130 r) rfl
  let h10 := pos h (eq1131 r) rfl
  let h11 := pos h (eq1044 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq781 r) rfl
  let h16 := pos h (eq784 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq1079 r) rfl
  let h19 := pos h (eq1081 r) rfl
  let h20 := pos h (eq1084 r) rfl
  let h21 := pos h (eq1087 r) rfl
  let h22 := pos h (eq989 r) rfl
  let h23 := pos h (eq995 r) rfl
  let h24 := pos h (eq998 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq865 r) rfl
  let h27 := pos h (eq212 r) rfl
  let h28 := pos h (eq214 r) rfl
  let h29 := pos h (eq1061 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq855 r) rfl
  let h32 := pos h (eq856 r) rfl
  let h33 := pos h (eq198 r) rfl
  let h34 := pos h (eq200 r) rfl
  let h35 := pos h (eq1143 r) rfl
  let h36 := pos h (eq1144 r) rfl
  fourTest r.q 5 0 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_0_7_up r 5 h4 h5 h6 h7)
    (cut5_8_7_up r 0 h8 h9 h10)
    (cut5_7_z_8p r 7 h11 h12 h13)
    (cut0_5_z_7p r 5 h14 h15 h16 h17)
    (cut0_8_5_up r 0 h18 h19 h20 h21)
    (cut0_7_5_8p r h22 h23 h24)
    (cut8_5_z_up r 0 7 h25 h26)
    (cut8_0_z_up r 0 5 h27 h28)
    (cut8_7_z_up r 0 8 h29 h30)
    (cut7_5_8_up r 7 h31 h32)
    (cut7_0_8_up r 5 h33 h34)
    (cut7_8_z_up r 8 0 h35 h36)

theorem seed15597 (r : Model) : Yes (asgn r) (seeds 15597) :=
  moveClause r 15597 (sparseMask 0x3301340138013c0140014101a601aa060c06120618061e06be086c08700876087c08ce08d008d20978097c097d098409b809ba09be09d00c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq159 r) rfl
  let h7 := pos h (eq161 r) rfl
  let h8 := pos h (eq1128 r) rfl
  let h9 := pos h (eq1129 r) rfl
  let h10 := pos h (eq1130 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1246 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq778 r) rfl
  let h16 := pos h (eq781 r) rfl
  let h17 := pos h (eq784 r) rfl
  let h18 := pos h (eq1079 r) rfl
  let h19 := pos h (eq1081 r) rfl
  let h20 := pos h (eq1084 r) rfl
  let h21 := pos h (eq1087 r) rfl
  let h22 := pos h (eq1213 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1219 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq212 r) rfl
  let h27 := pos h (eq214 r) rfl
  let h28 := pos h (eq1257 r) rfl
  fourTest r.q 5 0 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_0_10_up r 5 h4 h5 h6 h7)
    (cut5_8_10_up r 0 h8 h9 h10)
    (cut5_10_z_8p r 10 h11 h12 h13)
    (cut0_5_z_10p r 5 h14 h15 h16 h17)
    (cut0_8_5_up r 0 h18 h19 h20 h21)
    (cut0_10_5_8p r h22 h23 h24)
    (cut8_5_z_10p r 0 h25)
    (cut8_0_z_up r 0 5 h26 h27)
    (cut8_10_z_up r 0 8 h28)
    (cut10_5_z_up r 8 10)
    (cut10_0_z_up r 8 5)
    (cut10_8_z_up r 8 0)

theorem seed15598 (r : Model) : Yes (asgn r) (seeds 15598) :=
  moveClause r 15598 (sparseMask 0x3301310138013c0140014401600164016c01c006120618061e062406940696069a06d006f006f606f907020768076a076e079e09040908090c0912095209540956095c095e09600c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq157 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq1194 r) rfl
  let h9 := pos h (eq1195 r) rfl
  let h10 := pos h (eq1196 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq778 r) rfl
  let h15 := pos h (eq781 r) rfl
  let h16 := pos h (eq784 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq1155 r) rfl
  let h19 := pos h (eq1157 r) rfl
  let h20 := pos h (eq1159 r) rfl
  let h21 := pos h (eq1162 r) rfl
  let h22 := pos h (eq889 r) rfl
  let h23 := pos h (eq892 r) rfl
  let h24 := pos h (eq898 r) rfl
  let h25 := pos h (eq873 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq976 r) rfl
  let h28 := pos h (eq843 r) rfl
  let h29 := pos h (eq844 r) rfl
  let h30 := pos h (eq846 r) rfl
  let h31 := pos h (eq177 r) rfl
  let h32 := pos h (eq179 r) rfl
  let h33 := pos h (eq183 r) rfl
  let h34 := pos h (eq1199 r) rfl
  let h35 := pos h (eq1200 r) rfl
  let h36 := pos h (eq1201 r) rfl
  fourTest r.q 5 0 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_0_6_up r 5 h4 h5 h6 h7)
    (cut5_9_6_up r 0 h8 h9 h10)
    (cut5_6_z_9p r 6 h11 h12 h13)
    (cut0_5_z_6p r 5 h14 h15 h16 h17)
    (cut0_9_5_up r 0 h18 h19 h20 h21)
    (cut0_6_5_9p r h22 h23 h24)
    (cut9_5_z_up r 0 6 h25)
    (cut9_0_z_up r 0 5 h26)
    (cut9_6_z_up r 0 9 h27)
    (cut6_5_9_up r 6 h28 h29 h30)
    (cut6_0_9_up r 5 h31 h32 h33)
    (cut6_9_z_up r 9 0 h34 h35 h36)

theorem seed15599 (r : Model) : Yes (asgn r) (seeds 15599) :=
  moveClause r 15599 (sparseMask 0x3301340135013c014001440186018e01c0060c0618061e062406aa06ae06d007b807be07c107ca08260828082c085609040908090c0912095009540956096609680c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq1193 r) rfl
  let h9 := pos h (eq1195 r) rfl
  let h10 := pos h (eq1196 r) rfl
  let h11 := pos h (eq1044 r) rfl
  let h12 := pos h (eq1045 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq781 r) rfl
  let h16 := pos h (eq784 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq1155 r) rfl
  let h19 := pos h (eq1157 r) rfl
  let h20 := pos h (eq1159 r) rfl
  let h21 := pos h (eq1162 r) rfl
  let h22 := pos h (eq989 r) rfl
  let h23 := pos h (eq992 r) rfl
  let h24 := pos h (eq998 r) rfl
  let h25 := pos h (eq873 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq856 r) rfl
  let h30 := pos h (eq196 r) rfl
  let h31 := pos h (eq200 r) rfl
  let h32 := pos h (eq1204 r) rfl
  let h33 := pos h (eq1205 r) rfl
  fourTest r.q 5 0 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_0_7_up r 5 h4 h5 h6 h7)
    (cut5_9_7_up r 0 h8 h9 h10)
    (cut5_7_z_9p r 7 h11 h12 h13)
    (cut0_5_z_7p r 5 h14 h15 h16 h17)
    (cut0_9_5_up r 0 h18 h19 h20 h21)
    (cut0_7_5_9p r h22 h23 h24)
    (cut9_5_z_up r 0 7 h25)
    (cut9_0_z_up r 0 5 h26)
    (cut9_7_z_up r 0 9 h27)
    (cut7_5_9_up r 7 h28 h29)
    (cut7_0_9_up r 5 h30 h31)
    (cut7_9_z_up r 9 0 h32 h33)

theorem seed15600 (r : Model) : Yes (asgn r) (seeds 15600) :=
  moveClause r 15600 (sparseMask 0x330134013801390140014401aa01c0060c0612061e062406c006d0086c08700873087c08ce08d008d408f609040908090c0912095009520956096e0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq1193 r) rfl
  let h9 := pos h (eq1194 r) rfl
  let h10 := pos h (eq1196 r) rfl
  let h11 := pos h (eq1128 r) rfl
  let h12 := pos h (eq1129 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq778 r) rfl
  let h16 := pos h (eq784 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq1155 r) rfl
  let h19 := pos h (eq1157 r) rfl
  let h20 := pos h (eq1159 r) rfl
  let h21 := pos h (eq1162 r) rfl
  let h22 := pos h (eq1079 r) rfl
  let h23 := pos h (eq1081 r) rfl
  let h24 := pos h (eq1087 r) rfl
  let h25 := pos h (eq873 r) rfl
  let h26 := pos h (eq225 r) rfl
  let h27 := pos h (eq1148 r) rfl
  let h28 := pos h (eq865 r) rfl
  let h29 := pos h (eq214 r) rfl
  let h30 := pos h (eq1208 r) rfl
  fourTest r.q 5 0 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_0_8_up r 5 h4 h5 h6 h7)
    (cut5_9_8_up r 0 h8 h9 h10)
    (cut5_8_z_9p r 8 h11 h12 h13)
    (cut0_5_z_8p r 5 h14 h15 h16 h17)
    (cut0_9_5_up r 0 h18 h19 h20 h21)
    (cut0_8_5_9p r h22 h23 h24)
    (cut9_5_z_up r 0 8 h25)
    (cut9_0_z_up r 0 5 h26)
    (cut9_8_z_up r 0 9 h27)
    (cut8_5_9_up r 8 h28)
    (cut8_0_9_up r 5 h29)
    (cut8_9_z_up r 9 0 h30)

theorem seed15601 (r : Model) : Yes (asgn r) (seeds 15601) :=
  moveClause r 15601 (sparseMask 0x3301310138013c0140014401600164016806120618061e062406940696069806f006f606fc06ff0768076a076c0978097c0980098409ba09bc09be09c209c409c60ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq157 r) rfl
  let h5 := pos h (eq159 r) rfl
  let h6 := pos h (eq161 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq1246 r) rfl
  let h9 := pos h (eq1247 r) rfl
  let h10 := pos h (eq1248 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq951 r) rfl
  let h14 := pos h (eq778 r) rfl
  let h15 := pos h (eq781 r) rfl
  let h16 := pos h (eq784 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq1213 r) rfl
  let h19 := pos h (eq1215 r) rfl
  let h20 := pos h (eq1217 r) rfl
  let h21 := pos h (eq1219 r) rfl
  let h22 := pos h (eq889 r) rfl
  let h23 := pos h (eq892 r) rfl
  let h24 := pos h (eq895 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq177 r) rfl
  let h29 := pos h (eq179 r) rfl
  let h30 := pos h (eq181 r) rfl
  let h31 := pos h (eq1250 r) rfl
  let h32 := pos h (eq1251 r) rfl
  let h33 := pos h (eq1252 r) rfl
  fourTest r.q 5 0 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_0_6_up r 5 h4 h5 h6 h7)
    (cut5_10_6_up r 0 h8 h9 h10)
    (cut5_6_z_10p r 6 h11 h12 h13)
    (cut0_5_z_6p r 5 h14 h15 h16 h17)
    (cut0_10_5_up r 0 h18 h19 h20 h21)
    (cut0_6_5_10p r h22 h23 h24)
    (cut10_5_z_up r 0 6)
    (cut10_0_z_up r 0 5)
    (cut10_6_z_up r 0 10)
    (cut6_5_10_up r 6 h25 h26 h27)
    (cut6_0_10_up r 5 h28 h29 h30)
    (cut6_10_z_up r 10 0 h31 h32 h33)

theorem seed15602 (r : Model) : Yes (asgn r) (seeds 15602) :=
  moveClause r 15602 (sparseMask 0x3301340138013c013d0144060c06120618062409040908090c090f0950095209540978097c0980098409b809ba09bc0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq27 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq155 r) rfl
  let h5 := pos h (eq157 r) rfl
  let h6 := pos h (eq159 r) rfl
  let h7 := pos h (eq163 r) rfl
  let h8 := pos h (eq1245 r) rfl
  let h9 := pos h (eq1246 r) rfl
  let h10 := pos h (eq1247 r) rfl
  let h11 := pos h (eq1193 r) rfl
  let h12 := pos h (eq1194 r) rfl
  let h13 := pos h (eq1195 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq778 r) rfl
  let h16 := pos h (eq781 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq1213 r) rfl
  let h19 := pos h (eq1215 r) rfl
  let h20 := pos h (eq1217 r) rfl
  let h21 := pos h (eq1219 r) rfl
  let h22 := pos h (eq1155 r) rfl
  let h23 := pos h (eq1157 r) rfl
  let h24 := pos h (eq1159 r) rfl
  fourTest r.q 5 0 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_0_9_up r 5 h4 h5 h6 h7)
    (cut5_10_9_up r 0 h8 h9 h10)
    (cut5_9_z_10p r 9 h11 h12 h13)
    (cut0_5_z_9p r 5 h14 h15 h16 h17)
    (cut0_10_5_up r 0 h18 h19 h20 h21)
    (cut0_9_5_10p r h22 h23 h24)
    (cut10_5_z_up r 0 9)
    (cut10_0_z_up r 0 5)
    (cut10_9_z_up r 0 10)
    (cut9_5_10_up r 9)
    (cut9_0_10_up r 5)
    (cut9_10_z_up r 10 0)

theorem seed15603 (r : Model) : Yes (asgn r) (seeds 15603) :=
  moveClause r 15603 (sparseMask 0x40004a0054005e006801310138013c01400144016001640168016c01df01e801ee01f401fa0200027a027c027e0280029202940296029806120618061e062406360638063a063c069406960698069a06ea06f006f606fc070207120714071607180768076a076c076e0a4f0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq318 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq157 r) rfl
  let h9 := pos h (eq159 r) rfl
  let h10 := pos h (eq161 r) rfl
  let h11 := pos h (eq163 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq796 r) rfl
  let h17 := pos h (eq797 r) rfl
  let h18 := pos h (eq798 r) rfl
  let h19 := pos h (eq799 r) rfl
  let h20 := pos h (eq33 r) rfl
  let h21 := pos h (eq38 r) rfl
  let h22 := pos h (eq43 r) rfl
  let h23 := pos h (eq48 r) rfl
  let h24 := pos h (eq53 r) rfl
  let h25 := pos h (eq906 r) rfl
  let h26 := pos h (eq907 r) rfl
  let h27 := pos h (eq908 r) rfl
  let h28 := pos h (eq909 r) rfl
  let h29 := pos h (eq778 r) rfl
  let h30 := pos h (eq781 r) rfl
  let h31 := pos h (eq784 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq245 r) rfl
  let h34 := pos h (eq248 r) rfl
  let h35 := pos h (eq251 r) rfl
  let h36 := pos h (eq254 r) rfl
  let h37 := pos h (eq257 r) rfl
  let h38 := pos h (eq886 r) rfl
  let h39 := pos h (eq889 r) rfl
  let h40 := pos h (eq892 r) rfl
  let h41 := pos h (eq895 r) rfl
  let h42 := pos h (eq898 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq330 r) rfl
  let h48 := pos h (eq331 r) rfl
  let h49 := pos h (eq332 r) rfl
  let h50 := pos h (eq333 r) rfl
  let h51 := pos h (eq177 r) rfl
  let h52 := pos h (eq179 r) rfl
  let h53 := pos h (eq181 r) rfl
  let h54 := pos h (eq183 r) rfl
  fourTest r.q 5 1 0 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_6_up r 5 h4 h5 h6 h7)
    (cut5_0_6_up r 1 h8 h9 h10 h11)
    (cut5_6_z_up r 6 0 h12 h13 h14 h15)
    (cut1_5_z_6p r 5 h16 h17 h18 h19)
    (cut1_0_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_6_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_6p r 1 h29 h30 h31 h32)
    (cut0_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut0_6_z_up r 1 0 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 0 6 h43 h44 h45 h46)
    (cut6_1_z_up r 0 5 h47 h48 h49 h50)
    (cut6_0_z_up r 0 1 h51 h52 h53 h54)

theorem seed15604 (r : Model) : Yes (asgn r) (seeds 15604) :=
  moveClause r 15604 (sparseMask 0x40004a0054005e006801340135013c014001440186018a018e01df01e801ee01f401fa02000278027c027e028002aa02ac02ae060c0618061e062406340638063a063c06aa06ac06ae07b407b807be07c407ca07d807da07dc07de08260828082a082c0a4f0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq155 r) rfl
  let h9 := pos h (eq159 r) rfl
  let h10 := pos h (eq161 r) rfl
  let h11 := pos h (eq163 r) rfl
  let h12 := pos h (eq1044 r) rfl
  let h13 := pos h (eq1045 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq795 r) rfl
  let h17 := pos h (eq797 r) rfl
  let h18 := pos h (eq798 r) rfl
  let h19 := pos h (eq799 r) rfl
  let h20 := pos h (eq33 r) rfl
  let h21 := pos h (eq38 r) rfl
  let h22 := pos h (eq43 r) rfl
  let h23 := pos h (eq48 r) rfl
  let h24 := pos h (eq53 r) rfl
  let h25 := pos h (eq1005 r) rfl
  let h26 := pos h (eq1006 r) rfl
  let h27 := pos h (eq1007 r) rfl
  let h28 := pos h (eq1008 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq781 r) rfl
  let h31 := pos h (eq784 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq245 r) rfl
  let h34 := pos h (eq248 r) rfl
  let h35 := pos h (eq251 r) rfl
  let h36 := pos h (eq254 r) rfl
  let h37 := pos h (eq257 r) rfl
  let h38 := pos h (eq987 r) rfl
  let h39 := pos h (eq989 r) rfl
  let h40 := pos h (eq992 r) rfl
  let h41 := pos h (eq995 r) rfl
  let h42 := pos h (eq998 r) rfl
  let h43 := pos h (eq854 r) rfl
  let h44 := pos h (eq855 r) rfl
  let h45 := pos h (eq856 r) rfl
  let h46 := pos h (eq342 r) rfl
  let h47 := pos h (eq343 r) rfl
  let h48 := pos h (eq344 r) rfl
  let h49 := pos h (eq196 r) rfl
  let h50 := pos h (eq198 r) rfl
  let h51 := pos h (eq200 r) rfl
  fourTest r.q 5 1 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_7_up r 5 h4 h5 h6 h7)
    (cut5_0_7_up r 1 h8 h9 h10 h11)
    (cut5_7_z_up r 7 0 h12 h13 h14 h15)
    (cut1_5_z_7p r 5 h16 h17 h18 h19)
    (cut1_0_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_7_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_7p r 1 h29 h30 h31 h32)
    (cut0_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut0_7_z_up r 1 0 h38 h39 h40 h41 h42)
    (cut7_5_z_up r 0 7 h43 h44 h45)
    (cut7_1_z_up r 0 5 h46 h47 h48)
    (cut7_0_z_up r 0 1 h49 h50 h51)

theorem seed15605 (r : Model) : Yes (asgn r) (seeds 15605) :=
  moveClause r 15605 (sparseMask 0x40004a0054005e00680134013801390140014401a601aa01df01e801ee01f401fa02000278027a027e028002c002c2060c0612061e062406340636063a063c06be06c00868086c08700876087c0888088a088c088e08ce08d008d208d40a4f0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq155 r) rfl
  let h9 := pos h (eq157 r) rfl
  let h10 := pos h (eq161 r) rfl
  let h11 := pos h (eq163 r) rfl
  let h12 := pos h (eq1128 r) rfl
  let h13 := pos h (eq1129 r) rfl
  let h14 := pos h (eq1130 r) rfl
  let h15 := pos h (eq1131 r) rfl
  let h16 := pos h (eq795 r) rfl
  let h17 := pos h (eq796 r) rfl
  let h18 := pos h (eq798 r) rfl
  let h19 := pos h (eq799 r) rfl
  let h20 := pos h (eq33 r) rfl
  let h21 := pos h (eq38 r) rfl
  let h22 := pos h (eq43 r) rfl
  let h23 := pos h (eq48 r) rfl
  let h24 := pos h (eq53 r) rfl
  let h25 := pos h (eq1093 r) rfl
  let h26 := pos h (eq1094 r) rfl
  let h27 := pos h (eq1095 r) rfl
  let h28 := pos h (eq1096 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq778 r) rfl
  let h31 := pos h (eq784 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq245 r) rfl
  let h34 := pos h (eq248 r) rfl
  let h35 := pos h (eq251 r) rfl
  let h36 := pos h (eq254 r) rfl
  let h37 := pos h (eq257 r) rfl
  let h38 := pos h (eq1077 r) rfl
  let h39 := pos h (eq1079 r) rfl
  let h40 := pos h (eq1081 r) rfl
  let h41 := pos h (eq1084 r) rfl
  let h42 := pos h (eq1087 r) rfl
  let h43 := pos h (eq864 r) rfl
  let h44 := pos h (eq865 r) rfl
  let h45 := pos h (eq353 r) rfl
  let h46 := pos h (eq354 r) rfl
  let h47 := pos h (eq212 r) rfl
  let h48 := pos h (eq214 r) rfl
  fourTest r.q 5 1 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_8_up r 5 h4 h5 h6 h7)
    (cut5_0_8_up r 1 h8 h9 h10 h11)
    (cut5_8_z_up r 8 0 h12 h13 h14 h15)
    (cut1_5_z_8p r 5 h16 h17 h18 h19)
    (cut1_0_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_8_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_8p r 1 h29 h30 h31 h32)
    (cut0_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut0_8_z_up r 1 0 h38 h39 h40 h41 h42)
    (cut8_5_z_up r 0 8 h43 h44)
    (cut8_1_z_up r 0 5 h45 h46)
    (cut8_0_z_up r 0 1 h47 h48)

theorem seed15606 (r : Model) : Yes (asgn r) (seeds 15606) :=
  moveClause r 15606 (sparseMask 0x13101df021a021c021e02200222027a027c027e028002920294029602980328032a032c032e03300388038a038c038e03a003a203a403a606360638063a063c064e065006520654069406960698069a071207140716071807260728072a072c072e0768076a076c076e09e30a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq318 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq453 r) rfl
  let h9 := pos h (eq454 r) rfl
  let h10 := pos h (eq455 r) rfl
  let h11 := pos h (eq456 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq796 r) rfl
  let h17 := pos h (eq797 r) rfl
  let h18 := pos h (eq798 r) rfl
  let h19 := pos h (eq799 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq407 r) rfl
  let h23 := pos h (eq408 r) rfl
  let h24 := pos h (eq409 r) rfl
  let h25 := pos h (eq906 r) rfl
  let h26 := pos h (eq907 r) rfl
  let h27 := pos h (eq908 r) rfl
  let h28 := pos h (eq909 r) rfl
  let h29 := pos h (eq808 r) rfl
  let h30 := pos h (eq809 r) rfl
  let h31 := pos h (eq810 r) rfl
  let h32 := pos h (eq811 r) rfl
  let h33 := pos h (eq270 r) rfl
  let h34 := pos h (eq271 r) rfl
  let h35 := pos h (eq272 r) rfl
  let h36 := pos h (eq273 r) rfl
  let h37 := pos h (eq274 r) rfl
  let h38 := pos h (eq916 r) rfl
  let h39 := pos h (eq917 r) rfl
  let h40 := pos h (eq918 r) rfl
  let h41 := pos h (eq919 r) rfl
  let h42 := pos h (eq920 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq330 r) rfl
  let h48 := pos h (eq331 r) rfl
  let h49 := pos h (eq332 r) rfl
  let h50 := pos h (eq333 r) rfl
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  fourTest r.q 5 1 2 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_6_up r 5 h4 h5 h6 h7)
    (cut5_2_6_up r 1 h8 h9 h10 h11)
    (cut5_6_z_up r 6 2 h12 h13 h14 h15)
    (cut1_5_z_6p r 5 h16 h17 h18 h19)
    (cut1_2_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_6_5_up r 2 h25 h26 h27 h28)
    (cut2_5_z_6p r 1 h29 h30 h31 h32)
    (cut2_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut2_6_z_up r 1 2 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 2 6 h43 h44 h45 h46)
    (cut6_1_z_up r 2 5 h47 h48 h49 h50)
    (cut6_2_z_up r 2 1 h51 h52 h53 h54)

theorem seed15607 (r : Model) : Yes (asgn r) (seeds 15607) :=
  moveClause r 15607 (sparseMask 0x13501df021a021c021e022002220278027c027e028002aa02ac02ae0328032a032c032e03300386038a038c038e03b803ba03bc06340638063a063c064c06500652065406aa06ac06ae07d807da07dc07de07ea07ec07ee07f007f208260828082a082c09e30aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq452 r) rfl
  let h9 := pos h (eq454 r) rfl
  let h10 := pos h (eq455 r) rfl
  let h11 := pos h (eq456 r) rfl
  let h12 := pos h (eq1044 r) rfl
  let h13 := pos h (eq1045 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq795 r) rfl
  let h17 := pos h (eq797 r) rfl
  let h18 := pos h (eq798 r) rfl
  let h19 := pos h (eq799 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq407 r) rfl
  let h23 := pos h (eq408 r) rfl
  let h24 := pos h (eq409 r) rfl
  let h25 := pos h (eq1005 r) rfl
  let h26 := pos h (eq1006 r) rfl
  let h27 := pos h (eq1007 r) rfl
  let h28 := pos h (eq1008 r) rfl
  let h29 := pos h (eq807 r) rfl
  let h30 := pos h (eq809 r) rfl
  let h31 := pos h (eq810 r) rfl
  let h32 := pos h (eq811 r) rfl
  let h33 := pos h (eq270 r) rfl
  let h34 := pos h (eq271 r) rfl
  let h35 := pos h (eq272 r) rfl
  let h36 := pos h (eq273 r) rfl
  let h37 := pos h (eq274 r) rfl
  let h38 := pos h (eq1014 r) rfl
  let h39 := pos h (eq1015 r) rfl
  let h40 := pos h (eq1016 r) rfl
  let h41 := pos h (eq1017 r) rfl
  let h42 := pos h (eq1018 r) rfl
  let h43 := pos h (eq854 r) rfl
  let h44 := pos h (eq855 r) rfl
  let h45 := pos h (eq856 r) rfl
  let h46 := pos h (eq342 r) rfl
  let h47 := pos h (eq343 r) rfl
  let h48 := pos h (eq344 r) rfl
  let h49 := pos h (eq477 r) rfl
  let h50 := pos h (eq478 r) rfl
  let h51 := pos h (eq479 r) rfl
  fourTest r.q 5 1 2 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_7_up r 5 h4 h5 h6 h7)
    (cut5_2_7_up r 1 h8 h9 h10 h11)
    (cut5_7_z_up r 7 2 h12 h13 h14 h15)
    (cut1_5_z_7p r 5 h16 h17 h18 h19)
    (cut1_2_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_7_5_up r 2 h25 h26 h27 h28)
    (cut2_5_z_7p r 1 h29 h30 h31 h32)
    (cut2_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut2_7_z_up r 1 2 h38 h39 h40 h41 h42)
    (cut7_5_z_up r 2 7 h43 h44 h45)
    (cut7_1_z_up r 2 5 h46 h47 h48)
    (cut7_2_z_up r 2 1 h49 h50 h51)

theorem seed15608 (r : Model) : Yes (asgn r) (seeds 15608) :=
  moveClause r 15608 (sparseMask 0x13901df021a021c021e022002220278027a027e028002c002c20328032a032c032e033003860388038c038e03ce03d006340636063a063c064c064e0652065406be06c00888088a088c088e0898089a089c089e08a008ce08d008d208d409e30aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq452 r) rfl
  let h9 := pos h (eq453 r) rfl
  let h10 := pos h (eq455 r) rfl
  let h11 := pos h (eq456 r) rfl
  let h12 := pos h (eq1128 r) rfl
  let h13 := pos h (eq1129 r) rfl
  let h14 := pos h (eq1130 r) rfl
  let h15 := pos h (eq1131 r) rfl
  let h16 := pos h (eq795 r) rfl
  let h17 := pos h (eq796 r) rfl
  let h18 := pos h (eq798 r) rfl
  let h19 := pos h (eq799 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq407 r) rfl
  let h23 := pos h (eq408 r) rfl
  let h24 := pos h (eq409 r) rfl
  let h25 := pos h (eq1093 r) rfl
  let h26 := pos h (eq1094 r) rfl
  let h27 := pos h (eq1095 r) rfl
  let h28 := pos h (eq1096 r) rfl
  let h29 := pos h (eq807 r) rfl
  let h30 := pos h (eq808 r) rfl
  let h31 := pos h (eq810 r) rfl
  let h32 := pos h (eq811 r) rfl
  let h33 := pos h (eq270 r) rfl
  let h34 := pos h (eq271 r) rfl
  let h35 := pos h (eq272 r) rfl
  let h36 := pos h (eq273 r) rfl
  let h37 := pos h (eq274 r) rfl
  let h38 := pos h (eq1101 r) rfl
  let h39 := pos h (eq1102 r) rfl
  let h40 := pos h (eq1103 r) rfl
  let h41 := pos h (eq1104 r) rfl
  let h42 := pos h (eq1105 r) rfl
  let h43 := pos h (eq864 r) rfl
  let h44 := pos h (eq865 r) rfl
  let h45 := pos h (eq353 r) rfl
  let h46 := pos h (eq354 r) rfl
  let h47 := pos h (eq488 r) rfl
  let h48 := pos h (eq489 r) rfl
  fourTest r.q 5 1 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_8_up r 5 h4 h5 h6 h7)
    (cut5_2_8_up r 1 h8 h9 h10 h11)
    (cut5_8_z_up r 8 2 h12 h13 h14 h15)
    (cut1_5_z_8p r 5 h16 h17 h18 h19)
    (cut1_2_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_8_5_up r 2 h25 h26 h27 h28)
    (cut2_5_z_8p r 1 h29 h30 h31 h32)
    (cut2_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut2_8_z_up r 1 2 h38 h39 h40 h41 h42)
    (cut8_5_z_up r 2 8 h43 h44)
    (cut8_1_z_up r 2 5 h45 h46)
    (cut8_2_z_up r 2 1 h47 h48)

theorem seed15609 (r : Model) : Yes (asgn r) (seeds 15609) :=
  moveClause r 15609 (sparseMask 0x13d01df021a021c021e022002220278027a027c028002d40328032a032c032e033003860388038a038e03e2063406360638063c064c064e0650065406d0091a091c091e092009260928092a092c092e095009520954095609e30aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq319 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq452 r) rfl
  let h9 := pos h (eq453 r) rfl
  let h10 := pos h (eq454 r) rfl
  let h11 := pos h (eq456 r) rfl
  let h12 := pos h (eq1193 r) rfl
  let h13 := pos h (eq1194 r) rfl
  let h14 := pos h (eq1195 r) rfl
  let h15 := pos h (eq1196 r) rfl
  let h16 := pos h (eq795 r) rfl
  let h17 := pos h (eq796 r) rfl
  let h18 := pos h (eq797 r) rfl
  let h19 := pos h (eq799 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq407 r) rfl
  let h23 := pos h (eq408 r) rfl
  let h24 := pos h (eq409 r) rfl
  let h25 := pos h (eq1166 r) rfl
  let h26 := pos h (eq1167 r) rfl
  let h27 := pos h (eq1168 r) rfl
  let h28 := pos h (eq1169 r) rfl
  let h29 := pos h (eq807 r) rfl
  let h30 := pos h (eq808 r) rfl
  let h31 := pos h (eq809 r) rfl
  let h32 := pos h (eq811 r) rfl
  let h33 := pos h (eq270 r) rfl
  let h34 := pos h (eq271 r) rfl
  let h35 := pos h (eq272 r) rfl
  let h36 := pos h (eq273 r) rfl
  let h37 := pos h (eq274 r) rfl
  let h38 := pos h (eq1172 r) rfl
  let h39 := pos h (eq1173 r) rfl
  let h40 := pos h (eq1174 r) rfl
  let h41 := pos h (eq1175 r) rfl
  let h42 := pos h (eq1176 r) rfl
  let h43 := pos h (eq873 r) rfl
  let h44 := pos h (eq363 r) rfl
  let h45 := pos h (eq498 r) rfl
  fourTest r.q 5 1 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_9_up r 5 h4 h5 h6 h7)
    (cut5_2_9_up r 1 h8 h9 h10 h11)
    (cut5_9_z_up r 9 2 h12 h13 h14 h15)
    (cut1_5_z_9p r 5 h16 h17 h18 h19)
    (cut1_2_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_9_5_up r 2 h25 h26 h27 h28)
    (cut2_5_z_9p r 1 h29 h30 h31 h32)
    (cut2_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut2_9_z_up r 1 2 h38 h39 h40 h41 h42)
    (cut9_5_z_up r 2 9 h43)
    (cut9_1_z_up r 2 5 h44)
    (cut9_2_z_up r 2 1 h45)

theorem seed15610 (r : Model) : Yes (asgn r) (seeds 15610) :=
  moveClause r 15610 (sparseMask 0x14101df021a021c021e022002220278027a027c027e0328032a032c032e033003860388038a038c063406360638063a064c064e06500652098a098c098e0990099409960998099a099c09b809ba09bc09be09e30ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq319 r) rfl
  let h7 := pos h (eq320 r) rfl
  let h8 := pos h (eq452 r) rfl
  let h9 := pos h (eq453 r) rfl
  let h10 := pos h (eq454 r) rfl
  let h11 := pos h (eq455 r) rfl
  let h12 := pos h (eq1245 r) rfl
  let h13 := pos h (eq1246 r) rfl
  let h14 := pos h (eq1247 r) rfl
  let h15 := pos h (eq1248 r) rfl
  let h16 := pos h (eq795 r) rfl
  let h17 := pos h (eq796 r) rfl
  let h18 := pos h (eq797 r) rfl
  let h19 := pos h (eq798 r) rfl
  let h20 := pos h (eq405 r) rfl
  let h21 := pos h (eq406 r) rfl
  let h22 := pos h (eq407 r) rfl
  let h23 := pos h (eq408 r) rfl
  let h24 := pos h (eq409 r) rfl
  let h25 := pos h (eq1222 r) rfl
  let h26 := pos h (eq1223 r) rfl
  let h27 := pos h (eq1224 r) rfl
  let h28 := pos h (eq1225 r) rfl
  let h29 := pos h (eq807 r) rfl
  let h30 := pos h (eq808 r) rfl
  let h31 := pos h (eq809 r) rfl
  let h32 := pos h (eq810 r) rfl
  let h33 := pos h (eq270 r) rfl
  let h34 := pos h (eq271 r) rfl
  let h35 := pos h (eq272 r) rfl
  let h36 := pos h (eq273 r) rfl
  let h37 := pos h (eq274 r) rfl
  let h38 := pos h (eq1227 r) rfl
  let h39 := pos h (eq1228 r) rfl
  let h40 := pos h (eq1229 r) rfl
  let h41 := pos h (eq1230 r) rfl
  let h42 := pos h (eq1231 r) rfl
  fourTest r.q 5 1 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_10_up r 5 h4 h5 h6 h7)
    (cut5_2_10_up r 1 h8 h9 h10 h11)
    (cut5_10_z_up r 10 2 h12 h13 h14 h15)
    (cut1_5_z_10p r 5 h16 h17 h18 h19)
    (cut1_2_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_10_5_up r 2 h25 h26 h27 h28)
    (cut2_5_z_10p r 1 h29 h30 h31 h32)
    (cut2_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut2_10_z_up r 1 2 h38 h39 h40 h41 h42)
    (cut10_5_z_up r 2 10)
    (cut10_1_z_up r 2 5)
    (cut10_2_z_up r 2 1)

theorem seed15611 (r : Model) : Yes (asgn r) (seeds 15611) :=
  moveClause r 15611 (sparseMask 0x13101df023c023e024002420244027a027c027e0280029202940296029804360438043a043c043e049004920494049604a804aa04ac04ae06360638063a063c06660668066a066c069406960698069a0712071407160718073c073e0740074207440768076a076c076e09f90af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq318 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq585 r) rfl
  let h9 := pos h (eq586 r) rfl
  let h10 := pos h (eq587 r) rfl
  let h11 := pos h (eq588 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq796 r) rfl
  let h17 := pos h (eq797 r) rfl
  let h18 := pos h (eq798 r) rfl
  let h19 := pos h (eq799 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq542 r) rfl
  let h23 := pos h (eq543 r) rfl
  let h24 := pos h (eq544 r) rfl
  let h25 := pos h (eq906 r) rfl
  let h26 := pos h (eq907 r) rfl
  let h27 := pos h (eq908 r) rfl
  let h28 := pos h (eq909 r) rfl
  let h29 := pos h (eq820 r) rfl
  let h30 := pos h (eq821 r) rfl
  let h31 := pos h (eq822 r) rfl
  let h32 := pos h (eq823 r) rfl
  let h33 := pos h (eq287 r) rfl
  let h34 := pos h (eq288 r) rfl
  let h35 := pos h (eq289 r) rfl
  let h36 := pos h (eq290 r) rfl
  let h37 := pos h (eq291 r) rfl
  let h38 := pos h (eq927 r) rfl
  let h39 := pos h (eq928 r) rfl
  let h40 := pos h (eq929 r) rfl
  let h41 := pos h (eq930 r) rfl
  let h42 := pos h (eq931 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq330 r) rfl
  let h48 := pos h (eq331 r) rfl
  let h49 := pos h (eq332 r) rfl
  let h50 := pos h (eq333 r) rfl
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  fourTest r.q 5 1 3 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_6_up r 5 h4 h5 h6 h7)
    (cut5_3_6_up r 1 h8 h9 h10 h11)
    (cut5_6_z_up r 6 3 h12 h13 h14 h15)
    (cut1_5_z_6p r 5 h16 h17 h18 h19)
    (cut1_3_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_6_5_up r 3 h25 h26 h27 h28)
    (cut3_5_z_6p r 1 h29 h30 h31 h32)
    (cut3_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut3_6_z_up r 1 3 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 3 6 h43 h44 h45 h46)
    (cut6_1_z_up r 3 5 h47 h48 h49 h50)
    (cut6_3_z_up r 3 1 h51 h52 h53 h54)

theorem seed15612 (r : Model) : Yes (asgn r) (seeds 15612) :=
  moveClause r 15612 (sparseMask 0x13501df023c023e0240024202440278027c027e028002aa02ac02ae04360438043a043c043e048e04920494049604c004c204c406340638063a063c06640668066a066c06aa06ac06ae07d807da07dc07de07fe080008020804080608260828082a082c09f90b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq584 r) rfl
  let h9 := pos h (eq586 r) rfl
  let h10 := pos h (eq587 r) rfl
  let h11 := pos h (eq588 r) rfl
  let h12 := pos h (eq1044 r) rfl
  let h13 := pos h (eq1045 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq795 r) rfl
  let h17 := pos h (eq797 r) rfl
  let h18 := pos h (eq798 r) rfl
  let h19 := pos h (eq799 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq542 r) rfl
  let h23 := pos h (eq543 r) rfl
  let h24 := pos h (eq544 r) rfl
  let h25 := pos h (eq1005 r) rfl
  let h26 := pos h (eq1006 r) rfl
  let h27 := pos h (eq1007 r) rfl
  let h28 := pos h (eq1008 r) rfl
  let h29 := pos h (eq819 r) rfl
  let h30 := pos h (eq821 r) rfl
  let h31 := pos h (eq822 r) rfl
  let h32 := pos h (eq823 r) rfl
  let h33 := pos h (eq287 r) rfl
  let h34 := pos h (eq288 r) rfl
  let h35 := pos h (eq289 r) rfl
  let h36 := pos h (eq290 r) rfl
  let h37 := pos h (eq291 r) rfl
  let h38 := pos h (eq1024 r) rfl
  let h39 := pos h (eq1025 r) rfl
  let h40 := pos h (eq1026 r) rfl
  let h41 := pos h (eq1027 r) rfl
  let h42 := pos h (eq1028 r) rfl
  let h43 := pos h (eq854 r) rfl
  let h44 := pos h (eq855 r) rfl
  let h45 := pos h (eq856 r) rfl
  let h46 := pos h (eq342 r) rfl
  let h47 := pos h (eq343 r) rfl
  let h48 := pos h (eq344 r) rfl
  let h49 := pos h (eq609 r) rfl
  let h50 := pos h (eq610 r) rfl
  let h51 := pos h (eq611 r) rfl
  fourTest r.q 5 1 3 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_7_up r 5 h4 h5 h6 h7)
    (cut5_3_7_up r 1 h8 h9 h10 h11)
    (cut5_7_z_up r 7 3 h12 h13 h14 h15)
    (cut1_5_z_7p r 5 h16 h17 h18 h19)
    (cut1_3_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_7_5_up r 3 h25 h26 h27 h28)
    (cut3_5_z_7p r 1 h29 h30 h31 h32)
    (cut3_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut3_7_z_up r 1 3 h38 h39 h40 h41 h42)
    (cut7_5_z_up r 3 7 h43 h44 h45)
    (cut7_1_z_up r 3 5 h46 h47 h48)
    (cut7_3_z_up r 3 1 h49 h50 h51)

theorem seed15613 (r : Model) : Yes (asgn r) (seeds 15613) :=
  moveClause r 15613 (sparseMask 0x13d01df023c023e0240024202440278027a027c028002d404360438043a043c043e048e04900492049604ea063406360638063c066406660668066c06d0091a091c091e0920093409360938093a093c095009520954095609f90b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq319 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq584 r) rfl
  let h9 := pos h (eq585 r) rfl
  let h10 := pos h (eq586 r) rfl
  let h11 := pos h (eq588 r) rfl
  let h12 := pos h (eq1193 r) rfl
  let h13 := pos h (eq1194 r) rfl
  let h14 := pos h (eq1195 r) rfl
  let h15 := pos h (eq1196 r) rfl
  let h16 := pos h (eq795 r) rfl
  let h17 := pos h (eq796 r) rfl
  let h18 := pos h (eq797 r) rfl
  let h19 := pos h (eq799 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq542 r) rfl
  let h23 := pos h (eq543 r) rfl
  let h24 := pos h (eq544 r) rfl
  let h25 := pos h (eq1166 r) rfl
  let h26 := pos h (eq1167 r) rfl
  let h27 := pos h (eq1168 r) rfl
  let h28 := pos h (eq1169 r) rfl
  let h29 := pos h (eq819 r) rfl
  let h30 := pos h (eq820 r) rfl
  let h31 := pos h (eq821 r) rfl
  let h32 := pos h (eq823 r) rfl
  let h33 := pos h (eq287 r) rfl
  let h34 := pos h (eq288 r) rfl
  let h35 := pos h (eq289 r) rfl
  let h36 := pos h (eq290 r) rfl
  let h37 := pos h (eq291 r) rfl
  let h38 := pos h (eq1179 r) rfl
  let h39 := pos h (eq1180 r) rfl
  let h40 := pos h (eq1181 r) rfl
  let h41 := pos h (eq1182 r) rfl
  let h42 := pos h (eq1183 r) rfl
  let h43 := pos h (eq873 r) rfl
  let h44 := pos h (eq363 r) rfl
  let h45 := pos h (eq630 r) rfl
  fourTest r.q 5 1 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_9_up r 5 h4 h5 h6 h7)
    (cut5_3_9_up r 1 h8 h9 h10 h11)
    (cut5_9_z_up r 9 3 h12 h13 h14 h15)
    (cut1_5_z_9p r 5 h16 h17 h18 h19)
    (cut1_3_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_9_5_up r 3 h25 h26 h27 h28)
    (cut3_5_z_9p r 1 h29 h30 h31 h32)
    (cut3_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut3_9_z_up r 1 3 h38 h39 h40 h41 h42)
    (cut9_5_z_up r 3 9 h43)
    (cut9_1_z_up r 3 5 h44)
    (cut9_3_z_up r 3 1 h45)

theorem seed15614 (r : Model) : Yes (asgn r) (seeds 15614) :=
  moveClause r 15614 (sparseMask 0x14101df023c023e0240024202440278027a027c027e04360438043a043c043e048e049004920494063406360638063a066406660668066a098a098c098e099009a009a209a409a609a809b809ba09bc09be09f90b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq319 r) rfl
  let h7 := pos h (eq320 r) rfl
  let h8 := pos h (eq584 r) rfl
  let h9 := pos h (eq585 r) rfl
  let h10 := pos h (eq586 r) rfl
  let h11 := pos h (eq587 r) rfl
  let h12 := pos h (eq1245 r) rfl
  let h13 := pos h (eq1246 r) rfl
  let h14 := pos h (eq1247 r) rfl
  let h15 := pos h (eq1248 r) rfl
  let h16 := pos h (eq795 r) rfl
  let h17 := pos h (eq796 r) rfl
  let h18 := pos h (eq797 r) rfl
  let h19 := pos h (eq798 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq542 r) rfl
  let h23 := pos h (eq543 r) rfl
  let h24 := pos h (eq544 r) rfl
  let h25 := pos h (eq1222 r) rfl
  let h26 := pos h (eq1223 r) rfl
  let h27 := pos h (eq1224 r) rfl
  let h28 := pos h (eq1225 r) rfl
  let h29 := pos h (eq819 r) rfl
  let h30 := pos h (eq820 r) rfl
  let h31 := pos h (eq821 r) rfl
  let h32 := pos h (eq822 r) rfl
  let h33 := pos h (eq287 r) rfl
  let h34 := pos h (eq288 r) rfl
  let h35 := pos h (eq289 r) rfl
  let h36 := pos h (eq290 r) rfl
  let h37 := pos h (eq291 r) rfl
  let h38 := pos h (eq1233 r) rfl
  let h39 := pos h (eq1234 r) rfl
  let h40 := pos h (eq1235 r) rfl
  let h41 := pos h (eq1236 r) rfl
  let h42 := pos h (eq1237 r) rfl
  fourTest r.q 5 1 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_10_up r 5 h4 h5 h6 h7)
    (cut5_3_10_up r 1 h8 h9 h10 h11)
    (cut5_10_z_up r 10 3 h12 h13 h14 h15)
    (cut1_5_z_10p r 5 h16 h17 h18 h19)
    (cut1_3_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_10_5_up r 3 h25 h26 h27 h28)
    (cut3_5_z_10p r 1 h29 h30 h31 h32)
    (cut3_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut3_10_z_up r 1 3 h38 h39 h40 h41 h42)
    (cut10_5_z_up r 3 10)
    (cut10_1_z_up r 3 5)
    (cut10_3_z_up r 3 1)

theorem seed15615 (r : Model) : Yes (asgn r) (seeds 15615) :=
  moveClause r 15615 (sparseMask 0x13101df025e0260026202640266027a027c027e02800292029402960298053e0540054205440546059205940596059805aa05ac05ae05b006360638063a063c067e068006820684069406960698069a07120714071607180752075407560758075a0768076a076c076e0a0d0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq318 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq714 r) rfl
  let h9 := pos h (eq715 r) rfl
  let h10 := pos h (eq716 r) rfl
  let h11 := pos h (eq717 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq796 r) rfl
  let h17 := pos h (eq797 r) rfl
  let h18 := pos h (eq798 r) rfl
  let h19 := pos h (eq799 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq673 r) rfl
  let h22 := pos h (eq674 r) rfl
  let h23 := pos h (eq675 r) rfl
  let h24 := pos h (eq676 r) rfl
  let h25 := pos h (eq906 r) rfl
  let h26 := pos h (eq907 r) rfl
  let h27 := pos h (eq908 r) rfl
  let h28 := pos h (eq909 r) rfl
  let h29 := pos h (eq832 r) rfl
  let h30 := pos h (eq833 r) rfl
  let h31 := pos h (eq834 r) rfl
  let h32 := pos h (eq835 r) rfl
  let h33 := pos h (eq304 r) rfl
  let h34 := pos h (eq305 r) rfl
  let h35 := pos h (eq306 r) rfl
  let h36 := pos h (eq307 r) rfl
  let h37 := pos h (eq308 r) rfl
  let h38 := pos h (eq938 r) rfl
  let h39 := pos h (eq939 r) rfl
  let h40 := pos h (eq940 r) rfl
  let h41 := pos h (eq941 r) rfl
  let h42 := pos h (eq942 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq330 r) rfl
  let h48 := pos h (eq331 r) rfl
  let h49 := pos h (eq332 r) rfl
  let h50 := pos h (eq333 r) rfl
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  fourTest r.q 5 1 4 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_6_up r 5 h4 h5 h6 h7)
    (cut5_4_6_up r 1 h8 h9 h10 h11)
    (cut5_6_z_up r 6 4 h12 h13 h14 h15)
    (cut1_5_z_6p r 5 h16 h17 h18 h19)
    (cut1_4_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_6_5_up r 4 h25 h26 h27 h28)
    (cut4_5_z_6p r 1 h29 h30 h31 h32)
    (cut4_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut4_6_z_up r 1 4 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 4 6 h43 h44 h45 h46)
    (cut6_1_z_up r 4 5 h47 h48 h49 h50)
    (cut6_4_z_up r 4 1 h51 h52 h53 h54)

theorem seed15616 (r : Model) : Yes (asgn r) (seeds 15616) :=
  moveClause r 15616 (sparseMask 0x13501df025e02600262026402660278027c027e028002aa02ac02ae053e0540054205440546059005940596059805c205c405c606340638063a063c067c06800682068406aa06ac06ae07d807da07dc07de0812081408160818081a08260828082a082c0a0d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq713 r) rfl
  let h9 := pos h (eq715 r) rfl
  let h10 := pos h (eq716 r) rfl
  let h11 := pos h (eq717 r) rfl
  let h12 := pos h (eq1044 r) rfl
  let h13 := pos h (eq1045 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq795 r) rfl
  let h17 := pos h (eq797 r) rfl
  let h18 := pos h (eq798 r) rfl
  let h19 := pos h (eq799 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq673 r) rfl
  let h22 := pos h (eq674 r) rfl
  let h23 := pos h (eq675 r) rfl
  let h24 := pos h (eq676 r) rfl
  let h25 := pos h (eq1005 r) rfl
  let h26 := pos h (eq1006 r) rfl
  let h27 := pos h (eq1007 r) rfl
  let h28 := pos h (eq1008 r) rfl
  let h29 := pos h (eq831 r) rfl
  let h30 := pos h (eq833 r) rfl
  let h31 := pos h (eq834 r) rfl
  let h32 := pos h (eq835 r) rfl
  let h33 := pos h (eq304 r) rfl
  let h34 := pos h (eq305 r) rfl
  let h35 := pos h (eq306 r) rfl
  let h36 := pos h (eq307 r) rfl
  let h37 := pos h (eq308 r) rfl
  let h38 := pos h (eq1034 r) rfl
  let h39 := pos h (eq1035 r) rfl
  let h40 := pos h (eq1036 r) rfl
  let h41 := pos h (eq1037 r) rfl
  let h42 := pos h (eq1038 r) rfl
  let h43 := pos h (eq854 r) rfl
  let h44 := pos h (eq855 r) rfl
  let h45 := pos h (eq856 r) rfl
  let h46 := pos h (eq342 r) rfl
  let h47 := pos h (eq343 r) rfl
  let h48 := pos h (eq344 r) rfl
  let h49 := pos h (eq738 r) rfl
  let h50 := pos h (eq739 r) rfl
  let h51 := pos h (eq740 r) rfl
  fourTest r.q 5 1 4 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_7_up r 5 h4 h5 h6 h7)
    (cut5_4_7_up r 1 h8 h9 h10 h11)
    (cut5_7_z_up r 7 4 h12 h13 h14 h15)
    (cut1_5_z_7p r 5 h16 h17 h18 h19)
    (cut1_4_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_7_5_up r 4 h25 h26 h27 h28)
    (cut4_5_z_7p r 1 h29 h30 h31 h32)
    (cut4_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut4_7_z_up r 1 4 h38 h39 h40 h41 h42)
    (cut7_5_z_up r 4 7 h43 h44 h45)
    (cut7_1_z_up r 4 5 h46 h47 h48)
    (cut7_4_z_up r 4 1 h49 h50 h51)

theorem seed15617 (r : Model) : Yes (asgn r) (seeds 15617) :=
  moveClause r 15617 (sparseMask 0x13d01df025e02600262026402660278027a027c028002d4053e0540054205440546059005920594059805ec063406360638063c067c067e0680068406d0091a091c091e09200942094409460948094a09500952095409560a0d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq319 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq713 r) rfl
  let h9 := pos h (eq714 r) rfl
  let h10 := pos h (eq715 r) rfl
  let h11 := pos h (eq717 r) rfl
  let h12 := pos h (eq1193 r) rfl
  let h13 := pos h (eq1194 r) rfl
  let h14 := pos h (eq1195 r) rfl
  let h15 := pos h (eq1196 r) rfl
  let h16 := pos h (eq795 r) rfl
  let h17 := pos h (eq796 r) rfl
  let h18 := pos h (eq797 r) rfl
  let h19 := pos h (eq799 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq673 r) rfl
  let h22 := pos h (eq674 r) rfl
  let h23 := pos h (eq675 r) rfl
  let h24 := pos h (eq676 r) rfl
  let h25 := pos h (eq1166 r) rfl
  let h26 := pos h (eq1167 r) rfl
  let h27 := pos h (eq1168 r) rfl
  let h28 := pos h (eq1169 r) rfl
  let h29 := pos h (eq831 r) rfl
  let h30 := pos h (eq832 r) rfl
  let h31 := pos h (eq833 r) rfl
  let h32 := pos h (eq835 r) rfl
  let h33 := pos h (eq304 r) rfl
  let h34 := pos h (eq305 r) rfl
  let h35 := pos h (eq306 r) rfl
  let h36 := pos h (eq307 r) rfl
  let h37 := pos h (eq308 r) rfl
  let h38 := pos h (eq1186 r) rfl
  let h39 := pos h (eq1187 r) rfl
  let h40 := pos h (eq1188 r) rfl
  let h41 := pos h (eq1189 r) rfl
  let h42 := pos h (eq1190 r) rfl
  let h43 := pos h (eq873 r) rfl
  let h44 := pos h (eq363 r) rfl
  let h45 := pos h (eq759 r) rfl
  fourTest r.q 5 1 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_9_up r 5 h4 h5 h6 h7)
    (cut5_4_9_up r 1 h8 h9 h10 h11)
    (cut5_9_z_up r 9 4 h12 h13 h14 h15)
    (cut1_5_z_9p r 5 h16 h17 h18 h19)
    (cut1_4_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_9_5_up r 4 h25 h26 h27 h28)
    (cut4_5_z_9p r 1 h29 h30 h31 h32)
    (cut4_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut4_9_z_up r 1 4 h38 h39 h40 h41 h42)
    (cut9_5_z_up r 4 9 h43)
    (cut9_1_z_up r 4 5 h44)
    (cut9_4_z_up r 4 1 h45)

theorem seed15618 (r : Model) : Yes (asgn r) (seeds 15618) :=
  moveClause r 15618 (sparseMask 0x14101df025e02600262026402660278027a027c027e053e05400542054405460590059205940596063406360638063a067c067e06800682098a098c098e099009ac09ae09b009b209b409b809ba09bc09be0a0d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq319 r) rfl
  let h7 := pos h (eq320 r) rfl
  let h8 := pos h (eq713 r) rfl
  let h9 := pos h (eq714 r) rfl
  let h10 := pos h (eq715 r) rfl
  let h11 := pos h (eq716 r) rfl
  let h12 := pos h (eq1245 r) rfl
  let h13 := pos h (eq1246 r) rfl
  let h14 := pos h (eq1247 r) rfl
  let h15 := pos h (eq1248 r) rfl
  let h16 := pos h (eq795 r) rfl
  let h17 := pos h (eq796 r) rfl
  let h18 := pos h (eq797 r) rfl
  let h19 := pos h (eq798 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq673 r) rfl
  let h22 := pos h (eq674 r) rfl
  let h23 := pos h (eq675 r) rfl
  let h24 := pos h (eq676 r) rfl
  let h25 := pos h (eq1222 r) rfl
  let h26 := pos h (eq1223 r) rfl
  let h27 := pos h (eq1224 r) rfl
  let h28 := pos h (eq1225 r) rfl
  let h29 := pos h (eq831 r) rfl
  let h30 := pos h (eq832 r) rfl
  let h31 := pos h (eq833 r) rfl
  let h32 := pos h (eq834 r) rfl
  let h33 := pos h (eq304 r) rfl
  let h34 := pos h (eq305 r) rfl
  let h35 := pos h (eq306 r) rfl
  let h36 := pos h (eq307 r) rfl
  let h37 := pos h (eq308 r) rfl
  let h38 := pos h (eq1239 r) rfl
  let h39 := pos h (eq1240 r) rfl
  let h40 := pos h (eq1241 r) rfl
  let h41 := pos h (eq1242 r) rfl
  let h42 := pos h (eq1243 r) rfl
  fourTest r.q 5 1 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_10_up r 5 h4 h5 h6 h7)
    (cut5_4_10_up r 1 h8 h9 h10 h11)
    (cut5_10_z_up r 10 4 h12 h13 h14 h15)
    (cut1_5_z_10p r 5 h16 h17 h18 h19)
    (cut1_4_5_up r 1 h20 h21 h22 h23 h24)
    (cut1_10_5_up r 4 h25 h26 h27 h28)
    (cut4_5_z_10p r 1 h29 h30 h31 h32)
    (cut4_1_z_5p r 1 h33 h34 h35 h36 h37)
    (cut4_10_z_up r 1 4 h38 h39 h40 h41 h42)
    (cut10_5_z_up r 4 10)
    (cut10_1_z_up r 4 5)
    (cut10_4_z_up r 4 1)

theorem seed15619 (r : Model) : Yes (asgn r) (seeds 15619) :=
  moveClause r 15619 (sparseMask 0x13501df0278027c027e0280029202940296029802aa02ac02ae06340638063a063c06960698069a06aa06ac06ae0712071407160718076a076c076e077c077e078007b507da07dc07de0828082a082c0838083a083c0a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq950 r) rfl
  let h9 := pos h (eq951 r) rfl
  let h10 := pos h (eq952 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq797 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq799 r) rfl
  let h18 := pos h (eq906 r) rfl
  let h19 := pos h (eq907 r) rfl
  let h20 := pos h (eq908 r) rfl
  let h21 := pos h (eq909 r) rfl
  let h22 := pos h (eq1006 r) rfl
  let h23 := pos h (eq1007 r) rfl
  let h24 := pos h (eq1008 r) rfl
  let h25 := pos h (eq844 r) rfl
  let h26 := pos h (eq845 r) rfl
  let h27 := pos h (eq846 r) rfl
  let h28 := pos h (eq330 r) rfl
  let h29 := pos h (eq331 r) rfl
  let h30 := pos h (eq332 r) rfl
  let h31 := pos h (eq333 r) rfl
  let h32 := pos h (eq1053 r) rfl
  let h33 := pos h (eq1054 r) rfl
  let h34 := pos h (eq1055 r) rfl
  let h35 := pos h (eq854 r) rfl
  let h36 := pos h (eq855 r) rfl
  let h37 := pos h (eq856 r) rfl
  let h38 := pos h (eq342 r) rfl
  let h39 := pos h (eq343 r) rfl
  let h40 := pos h (eq344 r) rfl
  let h41 := pos h (eq959 r) rfl
  let h42 := pos h (eq960 r) rfl
  let h43 := pos h (eq961 r) rfl
  fourTest r.q 5 1 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_7_up r 5 h4 h5 h6 h7)
    (cut5_6_7_up r 1 h8 h9 h10)
    (cut5_7_z_6p r 7 h11 h12 h13)
    (cut1_5_z_7p r 5 h14 h15 h16 h17)
    (cut1_6_5_up r 1 h18 h19 h20 h21)
    (cut1_7_5_6p r h22 h23 h24)
    (cut6_5_z_7p r 1 h25 h26 h27)
    (cut6_1_z_up r 1 5 h28 h29 h30 h31)
    (cut6_7_z_up r 1 6 h32 h33 h34)
    (cut7_5_z_up r 6 7 h35 h36 h37)
    (cut7_1_z_up r 6 5 h38 h39 h40)
    (cut7_6_z_up r 6 1 h41 h42 h43)

theorem seed15620 (r : Model) : Yes (asgn r) (seeds 15620) :=
  moveClause r 15620 (sparseMask 0x13901df0278027a027e0280029202940296029802c002c206340636063a063c06940698069a06be06c007120714071607180768076c076e078e07900869088a088c088e08d008d208d408de08e008e20a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq949 r) rfl
  let h9 := pos h (eq951 r) rfl
  let h10 := pos h (eq952 r) rfl
  let h11 := pos h (eq1129 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq799 r) rfl
  let h18 := pos h (eq906 r) rfl
  let h19 := pos h (eq907 r) rfl
  let h20 := pos h (eq908 r) rfl
  let h21 := pos h (eq909 r) rfl
  let h22 := pos h (eq1094 r) rfl
  let h23 := pos h (eq1095 r) rfl
  let h24 := pos h (eq1096 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq845 r) rfl
  let h27 := pos h (eq846 r) rfl
  let h28 := pos h (eq330 r) rfl
  let h29 := pos h (eq331 r) rfl
  let h30 := pos h (eq332 r) rfl
  let h31 := pos h (eq333 r) rfl
  let h32 := pos h (eq1136 r) rfl
  let h33 := pos h (eq1137 r) rfl
  let h34 := pos h (eq1138 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq353 r) rfl
  let h38 := pos h (eq354 r) rfl
  let h39 := pos h (eq968 r) rfl
  let h40 := pos h (eq969 r) rfl
  fourTest r.q 5 1 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_8_up r 5 h4 h5 h6 h7)
    (cut5_6_8_up r 1 h8 h9 h10)
    (cut5_8_z_6p r 8 h11 h12 h13)
    (cut1_5_z_8p r 5 h14 h15 h16 h17)
    (cut1_6_5_up r 1 h18 h19 h20 h21)
    (cut1_8_5_6p r h22 h23 h24)
    (cut6_5_z_8p r 1 h25 h26 h27)
    (cut6_1_z_up r 1 5 h28 h29 h30 h31)
    (cut6_8_z_up r 1 6 h32 h33 h34)
    (cut8_5_z_up r 6 8 h35 h36)
    (cut8_1_z_up r 6 5 h37 h38)
    (cut8_6_z_up r 6 1 h39 h40)

theorem seed15621 (r : Model) : Yes (asgn r) (seeds 15621) :=
  moveClause r 15621 (sparseMask 0x13d01df0278027a027c0280029202940296029802d4063406360638063c06940696069a06d007120714071607180768076a076e079e0901091c091e0920095209540956095c095e09600a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq319 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq949 r) rfl
  let h9 := pos h (eq950 r) rfl
  let h10 := pos h (eq952 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq797 r) rfl
  let h17 := pos h (eq799 r) rfl
  let h18 := pos h (eq906 r) rfl
  let h19 := pos h (eq907 r) rfl
  let h20 := pos h (eq908 r) rfl
  let h21 := pos h (eq909 r) rfl
  let h22 := pos h (eq1167 r) rfl
  let h23 := pos h (eq1168 r) rfl
  let h24 := pos h (eq1169 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq846 r) rfl
  let h28 := pos h (eq330 r) rfl
  let h29 := pos h (eq331 r) rfl
  let h30 := pos h (eq332 r) rfl
  let h31 := pos h (eq333 r) rfl
  let h32 := pos h (eq1199 r) rfl
  let h33 := pos h (eq1200 r) rfl
  let h34 := pos h (eq1201 r) rfl
  let h35 := pos h (eq873 r) rfl
  let h36 := pos h (eq363 r) rfl
  let h37 := pos h (eq976 r) rfl
  fourTest r.q 5 1 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_9_up r 5 h4 h5 h6 h7)
    (cut5_6_9_up r 1 h8 h9 h10)
    (cut5_9_z_6p r 9 h11 h12 h13)
    (cut1_5_z_9p r 5 h14 h15 h16 h17)
    (cut1_6_5_up r 1 h18 h19 h20 h21)
    (cut1_9_5_6p r h22 h23 h24)
    (cut6_5_z_9p r 1 h25 h26 h27)
    (cut6_1_z_up r 1 5 h28 h29 h30 h31)
    (cut6_9_z_up r 1 6 h32 h33 h34)
    (cut9_5_z_up r 6 9 h35)
    (cut9_1_z_up r 6 5 h36)
    (cut9_6_z_up r 6 1 h37)

theorem seed15622 (r : Model) : Yes (asgn r) (seeds 15622) :=
  moveClause r 15622 (sparseMask 0x14101df0278027a027c027e0292029402960298063406360638063a06940696069807120714071607180768076a076c0975098c098e099009ba09bc09be09c209c409c60a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq319 r) rfl
  let h7 := pos h (eq320 r) rfl
  let h8 := pos h (eq949 r) rfl
  let h9 := pos h (eq950 r) rfl
  let h10 := pos h (eq951 r) rfl
  let h11 := pos h (eq1246 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq797 r) rfl
  let h17 := pos h (eq798 r) rfl
  let h18 := pos h (eq906 r) rfl
  let h19 := pos h (eq907 r) rfl
  let h20 := pos h (eq908 r) rfl
  let h21 := pos h (eq909 r) rfl
  let h22 := pos h (eq1223 r) rfl
  let h23 := pos h (eq1224 r) rfl
  let h24 := pos h (eq1225 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq330 r) rfl
  let h29 := pos h (eq331 r) rfl
  let h30 := pos h (eq332 r) rfl
  let h31 := pos h (eq333 r) rfl
  let h32 := pos h (eq1250 r) rfl
  let h33 := pos h (eq1251 r) rfl
  let h34 := pos h (eq1252 r) rfl
  fourTest r.q 5 1 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_10_up r 5 h4 h5 h6 h7)
    (cut5_6_10_up r 1 h8 h9 h10)
    (cut5_10_z_6p r 10 h11 h12 h13)
    (cut1_5_z_10p r 5 h14 h15 h16 h17)
    (cut1_6_5_up r 1 h18 h19 h20 h21)
    (cut1_10_5_6p r h22 h23 h24)
    (cut6_5_z_10p r 1 h25 h26 h27)
    (cut6_1_z_up r 1 5 h28 h29 h30 h31)
    (cut6_10_z_up r 1 6 h32 h33 h34)
    (cut10_5_z_up r 6 10)
    (cut10_1_z_up r 6 5)
    (cut10_6_z_up r 6 1)

theorem seed15623 (r : Model) : Yes (asgn r) (seeds 15623) :=
  moveClause r 15623 (sparseMask 0x13101df027a027c027e028002940296029802aa02ac02ae06360638063a063c06960698069a06aa06ac06ae06ed071407160718076a076c076e077c077e078007d807da07dc07de0828082a082c0838083a083c0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq318 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq1045 r) rfl
  let h9 := pos h (eq1046 r) rfl
  let h10 := pos h (eq1047 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq796 r) rfl
  let h15 := pos h (eq797 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq799 r) rfl
  let h18 := pos h (eq1005 r) rfl
  let h19 := pos h (eq1006 r) rfl
  let h20 := pos h (eq1007 r) rfl
  let h21 := pos h (eq1008 r) rfl
  let h22 := pos h (eq907 r) rfl
  let h23 := pos h (eq908 r) rfl
  let h24 := pos h (eq909 r) rfl
  let h25 := pos h (eq854 r) rfl
  let h26 := pos h (eq855 r) rfl
  let h27 := pos h (eq856 r) rfl
  let h28 := pos h (eq342 r) rfl
  let h29 := pos h (eq343 r) rfl
  let h30 := pos h (eq344 r) rfl
  let h31 := pos h (eq959 r) rfl
  let h32 := pos h (eq960 r) rfl
  let h33 := pos h (eq961 r) rfl
  let h34 := pos h (eq844 r) rfl
  let h35 := pos h (eq845 r) rfl
  let h36 := pos h (eq846 r) rfl
  let h37 := pos h (eq331 r) rfl
  let h38 := pos h (eq332 r) rfl
  let h39 := pos h (eq333 r) rfl
  let h40 := pos h (eq1053 r) rfl
  let h41 := pos h (eq1054 r) rfl
  let h42 := pos h (eq1055 r) rfl
  fourTest r.q 5 1 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_1_6_up r 5 h4 h5 h6 h7)
    (cut5_7_6_up r 1 h8 h9 h10)
    (cut5_6_z_7p r 6 h11 h12 h13)
    (cut1_5_z_6p r 5 h14 h15 h16 h17)
    (cut1_7_5_up r 1 h18 h19 h20 h21)
    (cut1_6_5_7p r h22 h23 h24)
    (cut7_5_z_up r 1 6 h25 h26 h27)
    (cut7_1_z_up r 1 5 h28 h29 h30)
    (cut7_6_z_up r 1 7 h31 h32 h33)
    (cut6_5_7_up r 6 h34 h35 h36)
    (cut6_1_7_up r 5 h37 h38 h39)
    (cut6_7_z_up r 7 1 h40 h41 h42)

theorem seed15624 (r : Model) : Yes (asgn r) (seeds 15624) :=
  moveClause r 15624 (sparseMask 0x13901df0278027a027e028002aa02ac02ae02c002c206340636063a063c06ac06ae06be06c007d807da07dc07de0826082a082c0848084a086d0888088c088e08ce08d208d408ec08ee0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq1044 r) rfl
  let h9 := pos h (eq1046 r) rfl
  let h10 := pos h (eq1047 r) rfl
  let h11 := pos h (eq1128 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq799 r) rfl
  let h18 := pos h (eq1005 r) rfl
  let h19 := pos h (eq1006 r) rfl
  let h20 := pos h (eq1007 r) rfl
  let h21 := pos h (eq1008 r) rfl
  let h22 := pos h (eq1093 r) rfl
  let h23 := pos h (eq1095 r) rfl
  let h24 := pos h (eq1096 r) rfl
  let h25 := pos h (eq855 r) rfl
  let h26 := pos h (eq856 r) rfl
  let h27 := pos h (eq342 r) rfl
  let h28 := pos h (eq343 r) rfl
  let h29 := pos h (eq344 r) rfl
  let h30 := pos h (eq1143 r) rfl
  let h31 := pos h (eq1144 r) rfl
  let h32 := pos h (eq864 r) rfl
  let h33 := pos h (eq865 r) rfl
  let h34 := pos h (eq353 r) rfl
  let h35 := pos h (eq354 r) rfl
  let h36 := pos h (eq1061 r) rfl
  let h37 := pos h (eq1062 r) rfl
  fourTest r.q 5 1 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_8_up r 5 h4 h5 h6 h7)
    (cut5_7_8_up r 1 h8 h9 h10)
    (cut5_8_z_7p r 8 h11 h12 h13)
    (cut1_5_z_8p r 5 h14 h15 h16 h17)
    (cut1_7_5_up r 1 h18 h19 h20 h21)
    (cut1_8_5_7p r h22 h23 h24)
    (cut7_5_z_8p r 1 h25 h26)
    (cut7_1_z_up r 1 5 h27 h28 h29)
    (cut7_8_z_up r 1 7 h30 h31)
    (cut8_5_z_up r 7 8 h32 h33)
    (cut8_1_z_up r 7 5 h34 h35)
    (cut8_7_z_up r 7 1 h36 h37)

theorem seed15625 (r : Model) : Yes (asgn r) (seeds 15625) :=
  moveClause r 15625 (sparseMask 0x14101df0278027a027c027e02aa02ac02ae063406360638063a06aa06ac07d807da07dc07de08260828082a0979098a098e099009b809bc09be09ca09cc0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq319 r) rfl
  let h7 := pos h (eq320 r) rfl
  let h8 := pos h (eq1044 r) rfl
  let h9 := pos h (eq1045 r) rfl
  let h10 := pos h (eq1046 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq797 r) rfl
  let h17 := pos h (eq798 r) rfl
  let h18 := pos h (eq1005 r) rfl
  let h19 := pos h (eq1006 r) rfl
  let h20 := pos h (eq1007 r) rfl
  let h21 := pos h (eq1008 r) rfl
  let h22 := pos h (eq1222 r) rfl
  let h23 := pos h (eq1224 r) rfl
  let h24 := pos h (eq1225 r) rfl
  let h25 := pos h (eq854 r) rfl
  let h26 := pos h (eq855 r) rfl
  let h27 := pos h (eq342 r) rfl
  let h28 := pos h (eq343 r) rfl
  let h29 := pos h (eq344 r) rfl
  let h30 := pos h (eq1254 r) rfl
  let h31 := pos h (eq1255 r) rfl
  fourTest r.q 5 1 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_10_up r 5 h4 h5 h6 h7)
    (cut5_7_10_up r 1 h8 h9 h10)
    (cut5_10_z_7p r 10 h11 h12 h13)
    (cut1_5_z_10p r 5 h14 h15 h16 h17)
    (cut1_7_5_up r 1 h18 h19 h20 h21)
    (cut1_10_5_7p r h22 h23 h24)
    (cut7_5_z_10p r 1 h25 h26)
    (cut7_1_z_up r 1 5 h27 h28 h29)
    (cut7_10_z_up r 1 7 h30 h31)
    (cut10_5_z_up r 7 10)
    (cut10_1_z_up r 7 5)
    (cut10_7_z_up r 7 1)

theorem seed15626 (r : Model) : Yes (asgn r) (seeds 15626) :=
  moveClause r 15626 (sparseMask 0x13101df027a027c027e028002920296029802c002c206360638063a063c06940698069a06be06c006f30712071607180768076c076e078e07900888088a088c088e08d008d208d408de08e008e20a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq318 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1130 r) rfl
  let h10 := pos h (eq1131 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq796 r) rfl
  let h15 := pos h (eq797 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq799 r) rfl
  let h18 := pos h (eq1093 r) rfl
  let h19 := pos h (eq1094 r) rfl
  let h20 := pos h (eq1095 r) rfl
  let h21 := pos h (eq1096 r) rfl
  let h22 := pos h (eq906 r) rfl
  let h23 := pos h (eq908 r) rfl
  let h24 := pos h (eq909 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq865 r) rfl
  let h27 := pos h (eq353 r) rfl
  let h28 := pos h (eq354 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq969 r) rfl
  let h31 := pos h (eq843 r) rfl
  let h32 := pos h (eq845 r) rfl
  let h33 := pos h (eq846 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq332 r) rfl
  let h36 := pos h (eq333 r) rfl
  let h37 := pos h (eq1136 r) rfl
  let h38 := pos h (eq1137 r) rfl
  let h39 := pos h (eq1138 r) rfl
  fourTest r.q 5 1 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_1_6_up r 5 h4 h5 h6 h7)
    (cut5_8_6_up r 1 h8 h9 h10)
    (cut5_6_z_8p r 6 h11 h12 h13)
    (cut1_5_z_6p r 5 h14 h15 h16 h17)
    (cut1_8_5_up r 1 h18 h19 h20 h21)
    (cut1_6_5_8p r h22 h23 h24)
    (cut8_5_z_up r 1 6 h25 h26)
    (cut8_1_z_up r 1 5 h27 h28)
    (cut8_6_z_up r 1 8 h29 h30)
    (cut6_5_8_up r 6 h31 h32 h33)
    (cut6_1_8_up r 5 h34 h35 h36)
    (cut6_8_z_up r 8 1 h37 h38 h39)

theorem seed15627 (r : Model) : Yes (asgn r) (seeds 15627) :=
  moveClause r 15627 (sparseMask 0x13501df0278027c027e028002ac02ae02c002c206340638063a063c06ac06ae06be06c007bb07d807dc07de0826082a082c0848084a0888088a088c088e08ce08d208d408ec08ee0a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq1128 r) rfl
  let h9 := pos h (eq1130 r) rfl
  let h10 := pos h (eq1131 r) rfl
  let h11 := pos h (eq1044 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq797 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq799 r) rfl
  let h18 := pos h (eq1093 r) rfl
  let h19 := pos h (eq1094 r) rfl
  let h20 := pos h (eq1095 r) rfl
  let h21 := pos h (eq1096 r) rfl
  let h22 := pos h (eq1005 r) rfl
  let h23 := pos h (eq1007 r) rfl
  let h24 := pos h (eq1008 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq865 r) rfl
  let h27 := pos h (eq353 r) rfl
  let h28 := pos h (eq354 r) rfl
  let h29 := pos h (eq1061 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq855 r) rfl
  let h32 := pos h (eq856 r) rfl
  let h33 := pos h (eq343 r) rfl
  let h34 := pos h (eq344 r) rfl
  let h35 := pos h (eq1143 r) rfl
  let h36 := pos h (eq1144 r) rfl
  fourTest r.q 5 1 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_1_7_up r 5 h4 h5 h6 h7)
    (cut5_8_7_up r 1 h8 h9 h10)
    (cut5_7_z_8p r 7 h11 h12 h13)
    (cut1_5_z_7p r 5 h14 h15 h16 h17)
    (cut1_8_5_up r 1 h18 h19 h20 h21)
    (cut1_7_5_8p r h22 h23 h24)
    (cut8_5_z_up r 1 7 h25 h26)
    (cut8_1_z_up r 1 5 h27 h28)
    (cut8_7_z_up r 1 8 h29 h30)
    (cut7_5_8_up r 7 h31 h32)
    (cut7_1_8_up r 5 h33 h34)
    (cut7_8_z_up r 8 1 h35 h36)

theorem seed15628 (r : Model) : Yes (asgn r) (seeds 15628) :=
  moveClause r 15628 (sparseMask 0x14101df0278027a027c027e02c002c2063406360638063a06be0888088a088c088e08ce08d008d2097d098a098c099009b809ba09be09d00a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq319 r) rfl
  let h7 := pos h (eq320 r) rfl
  let h8 := pos h (eq1128 r) rfl
  let h9 := pos h (eq1129 r) rfl
  let h10 := pos h (eq1130 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1246 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq797 r) rfl
  let h17 := pos h (eq798 r) rfl
  let h18 := pos h (eq1093 r) rfl
  let h19 := pos h (eq1094 r) rfl
  let h20 := pos h (eq1095 r) rfl
  let h21 := pos h (eq1096 r) rfl
  let h22 := pos h (eq1222 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1225 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq353 r) rfl
  let h27 := pos h (eq354 r) rfl
  let h28 := pos h (eq1257 r) rfl
  fourTest r.q 5 1 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_1_10_up r 5 h4 h5 h6 h7)
    (cut5_8_10_up r 1 h8 h9 h10)
    (cut5_10_z_8p r 10 h11 h12 h13)
    (cut1_5_z_10p r 5 h14 h15 h16 h17)
    (cut1_8_5_up r 1 h18 h19 h20 h21)
    (cut1_10_5_8p r h22 h23 h24)
    (cut8_5_z_10p r 1 h25)
    (cut8_1_z_up r 1 5 h26 h27)
    (cut8_10_z_up r 1 8 h28)
    (cut10_5_z_up r 8 10)
    (cut10_1_z_up r 8 5)
    (cut10_8_z_up r 8 1)

theorem seed15629 (r : Model) : Yes (asgn r) (seeds 15629) :=
  moveClause r 15629 (sparseMask 0x13101df027a027c027e028002920294029802d406360638063a063c06940696069a06d006f90712071407180768076a076e079e091a091c091e0920095209540956095c095e09600a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq318 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq1194 r) rfl
  let h9 := pos h (eq1195 r) rfl
  let h10 := pos h (eq1196 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq796 r) rfl
  let h15 := pos h (eq797 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq799 r) rfl
  let h18 := pos h (eq1166 r) rfl
  let h19 := pos h (eq1167 r) rfl
  let h20 := pos h (eq1168 r) rfl
  let h21 := pos h (eq1169 r) rfl
  let h22 := pos h (eq906 r) rfl
  let h23 := pos h (eq907 r) rfl
  let h24 := pos h (eq909 r) rfl
  let h25 := pos h (eq873 r) rfl
  let h26 := pos h (eq363 r) rfl
  let h27 := pos h (eq976 r) rfl
  let h28 := pos h (eq843 r) rfl
  let h29 := pos h (eq844 r) rfl
  let h30 := pos h (eq846 r) rfl
  let h31 := pos h (eq330 r) rfl
  let h32 := pos h (eq331 r) rfl
  let h33 := pos h (eq333 r) rfl
  let h34 := pos h (eq1199 r) rfl
  let h35 := pos h (eq1200 r) rfl
  let h36 := pos h (eq1201 r) rfl
  fourTest r.q 5 1 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_1_6_up r 5 h4 h5 h6 h7)
    (cut5_9_6_up r 1 h8 h9 h10)
    (cut5_6_z_9p r 6 h11 h12 h13)
    (cut1_5_z_6p r 5 h14 h15 h16 h17)
    (cut1_9_5_up r 1 h18 h19 h20 h21)
    (cut1_6_5_9p r h22 h23 h24)
    (cut9_5_z_up r 1 6 h25)
    (cut9_1_z_up r 1 5 h26)
    (cut9_6_z_up r 1 9 h27)
    (cut6_5_9_up r 6 h28 h29 h30)
    (cut6_1_9_up r 5 h31 h32 h33)
    (cut6_9_z_up r 9 1 h34 h35 h36)

theorem seed15630 (r : Model) : Yes (asgn r) (seeds 15630) :=
  moveClause r 15630 (sparseMask 0x13101df027a027c027e028002920294029606360638063a063c06940696069806ff0712071407160768076a076c098a098c098e099009ba09bc09be09c209c409c60a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq318 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq1246 r) rfl
  let h9 := pos h (eq1247 r) rfl
  let h10 := pos h (eq1248 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq951 r) rfl
  let h14 := pos h (eq796 r) rfl
  let h15 := pos h (eq797 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq799 r) rfl
  let h18 := pos h (eq1222 r) rfl
  let h19 := pos h (eq1223 r) rfl
  let h20 := pos h (eq1224 r) rfl
  let h21 := pos h (eq1225 r) rfl
  let h22 := pos h (eq906 r) rfl
  let h23 := pos h (eq907 r) rfl
  let h24 := pos h (eq908 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq330 r) rfl
  let h29 := pos h (eq331 r) rfl
  let h30 := pos h (eq332 r) rfl
  let h31 := pos h (eq1250 r) rfl
  let h32 := pos h (eq1251 r) rfl
  let h33 := pos h (eq1252 r) rfl
  fourTest r.q 5 1 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_1_6_up r 5 h4 h5 h6 h7)
    (cut5_10_6_up r 1 h8 h9 h10)
    (cut5_6_z_10p r 6 h11 h12 h13)
    (cut1_5_z_6p r 5 h14 h15 h16 h17)
    (cut1_10_5_up r 1 h18 h19 h20 h21)
    (cut1_6_5_10p r h22 h23 h24)
    (cut10_5_z_up r 1 6)
    (cut10_1_z_up r 1 5)
    (cut10_6_z_up r 1 10)
    (cut6_5_10_up r 6 h25 h26 h27)
    (cut6_1_10_up r 5 h28 h29 h30)
    (cut6_10_z_up r 10 1 h31 h32 h33)

theorem seed15631 (r : Model) : Yes (asgn r) (seeds 15631) :=
  moveClause r 15631 (sparseMask 0x13501df0278027c027e028002aa02ac06340638063a063c06aa06ac07c707d807da07dc08260828082a098a098c098e099009b809bc09be09ca09cc0a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq319 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq1245 r) rfl
  let h9 := pos h (eq1247 r) rfl
  let h10 := pos h (eq1248 r) rfl
  let h11 := pos h (eq1044 r) rfl
  let h12 := pos h (eq1045 r) rfl
  let h13 := pos h (eq1046 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq797 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq799 r) rfl
  let h18 := pos h (eq1222 r) rfl
  let h19 := pos h (eq1223 r) rfl
  let h20 := pos h (eq1224 r) rfl
  let h21 := pos h (eq1225 r) rfl
  let h22 := pos h (eq1005 r) rfl
  let h23 := pos h (eq1006 r) rfl
  let h24 := pos h (eq1007 r) rfl
  let h25 := pos h (eq854 r) rfl
  let h26 := pos h (eq855 r) rfl
  let h27 := pos h (eq342 r) rfl
  let h28 := pos h (eq343 r) rfl
  let h29 := pos h (eq1254 r) rfl
  let h30 := pos h (eq1255 r) rfl
  fourTest r.q 5 1 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_1_7_up r 5 h4 h5 h6 h7)
    (cut5_10_7_up r 1 h8 h9 h10)
    (cut5_7_z_10p r 7 h11 h12 h13)
    (cut1_5_z_7p r 5 h14 h15 h16 h17)
    (cut1_10_5_up r 1 h18 h19 h20 h21)
    (cut1_7_5_10p r h22 h23 h24)
    (cut10_5_z_up r 1 7)
    (cut10_1_z_up r 1 5)
    (cut10_7_z_up r 1 10)
    (cut7_5_10_up r 7 h25 h26)
    (cut7_1_10_up r 5 h27 h28)
    (cut7_10_z_up r 10 1 h29 h30)

theorem seed15632 (r : Model) : Yes (asgn r) (seeds 15632) :=
  moveClause r 15632 (sparseMask 0x13901df0278027a027e028002c006340636063a063c06be08790888088a088c08ce08d008d2098a098c098e099009b809ba09be09d00a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq241 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq317 r) rfl
  let h5 := pos h (eq318 r) rfl
  let h6 := pos h (eq320 r) rfl
  let h7 := pos h (eq321 r) rfl
  let h8 := pos h (eq1245 r) rfl
  let h9 := pos h (eq1246 r) rfl
  let h10 := pos h (eq1248 r) rfl
  let h11 := pos h (eq1128 r) rfl
  let h12 := pos h (eq1129 r) rfl
  let h13 := pos h (eq1130 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq796 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq799 r) rfl
  let h18 := pos h (eq1222 r) rfl
  let h19 := pos h (eq1223 r) rfl
  let h20 := pos h (eq1224 r) rfl
  let h21 := pos h (eq1225 r) rfl
  let h22 := pos h (eq1093 r) rfl
  let h23 := pos h (eq1094 r) rfl
  let h24 := pos h (eq1095 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq353 r) rfl
  let h27 := pos h (eq1257 r) rfl
  fourTest r.q 5 1 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_1_8_up r 5 h4 h5 h6 h7)
    (cut5_10_8_up r 1 h8 h9 h10)
    (cut5_8_z_10p r 8 h11 h12 h13)
    (cut1_5_z_8p r 5 h14 h15 h16 h17)
    (cut1_10_5_up r 1 h18 h19 h20 h21)
    (cut1_8_5_10p r h22 h23 h24)
    (cut10_5_z_up r 1 8)
    (cut10_1_z_up r 1 5)
    (cut10_8_z_up r 1 10)
    (cut8_5_10_up r 8 h25)
    (cut8_1_10_up r 5 h26)
    (cut8_10_z_up r 10 1 h27)

theorem seed15633 (r : Model) : Yes (asgn r) (seeds 15633) :=
  moveClause r 15633 (sparseMask 0x920096009a009e00a201310138013c01400144016001640168016c02f302fc03020308030e03140388038a038c038e03a003a203a403a606120618061e0624064e065006520654069406960698069a06ea06f006f606fc07020728072a072c072e0768076a076c076e09d10bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq453 r) rfl
  let h5 := pos h (eq454 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq157 r) rfl
  let h9 := pos h (eq159 r) rfl
  let h10 := pos h (eq161 r) rfl
  let h11 := pos h (eq163 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq808 r) rfl
  let h17 := pos h (eq809 r) rfl
  let h18 := pos h (eq810 r) rfl
  let h19 := pos h (eq811 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq76 r) rfl
  let h22 := pos h (eq78 r) rfl
  let h23 := pos h (eq80 r) rfl
  let h24 := pos h (eq82 r) rfl
  let h25 := pos h (eq917 r) rfl
  let h26 := pos h (eq918 r) rfl
  let h27 := pos h (eq919 r) rfl
  let h28 := pos h (eq920 r) rfl
  let h29 := pos h (eq778 r) rfl
  let h30 := pos h (eq781 r) rfl
  let h31 := pos h (eq784 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq383 r) rfl
  let h34 := pos h (eq386 r) rfl
  let h35 := pos h (eq389 r) rfl
  let h36 := pos h (eq392 r) rfl
  let h37 := pos h (eq395 r) rfl
  let h38 := pos h (eq886 r) rfl
  let h39 := pos h (eq889 r) rfl
  let h40 := pos h (eq892 r) rfl
  let h41 := pos h (eq895 r) rfl
  let h42 := pos h (eq898 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq465 r) rfl
  let h48 := pos h (eq466 r) rfl
  let h49 := pos h (eq467 r) rfl
  let h50 := pos h (eq468 r) rfl
  let h51 := pos h (eq177 r) rfl
  let h52 := pos h (eq179 r) rfl
  let h53 := pos h (eq181 r) rfl
  let h54 := pos h (eq183 r) rfl
  fourTest r.q 5 2 0 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_6_up r 5 h4 h5 h6 h7)
    (cut5_0_6_up r 2 h8 h9 h10 h11)
    (cut5_6_z_up r 6 0 h12 h13 h14 h15)
    (cut2_5_z_6p r 5 h16 h17 h18 h19)
    (cut2_0_5_up r 2 h20 h21 h22 h23 h24)
    (cut2_6_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_6p r 2 h29 h30 h31 h32)
    (cut0_2_z_5p r 2 h33 h34 h35 h36 h37)
    (cut0_6_z_up r 2 0 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 0 6 h43 h44 h45 h46)
    (cut6_2_z_up r 0 5 h47 h48 h49 h50)
    (cut6_0_z_up r 0 2 h51 h52 h53 h54)

theorem seed15634 (r : Model) : Yes (asgn r) (seeds 15634) :=
  moveClause r 15634 (sparseMask 0x920096009a009e00a201340135013c014001440186018a018e02f302fc03020308030e03140386038a038c038e03b803ba03bc060c0618061e0624064c06500652065406aa06ac06ae07b407b807be07c407ca07ec07ee07f007f208260828082a082c09d10c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq454 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq155 r) rfl
  let h9 := pos h (eq159 r) rfl
  let h10 := pos h (eq161 r) rfl
  let h11 := pos h (eq163 r) rfl
  let h12 := pos h (eq1044 r) rfl
  let h13 := pos h (eq1045 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq807 r) rfl
  let h17 := pos h (eq809 r) rfl
  let h18 := pos h (eq810 r) rfl
  let h19 := pos h (eq811 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq76 r) rfl
  let h22 := pos h (eq78 r) rfl
  let h23 := pos h (eq80 r) rfl
  let h24 := pos h (eq82 r) rfl
  let h25 := pos h (eq1015 r) rfl
  let h26 := pos h (eq1016 r) rfl
  let h27 := pos h (eq1017 r) rfl
  let h28 := pos h (eq1018 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq781 r) rfl
  let h31 := pos h (eq784 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq383 r) rfl
  let h34 := pos h (eq386 r) rfl
  let h35 := pos h (eq389 r) rfl
  let h36 := pos h (eq392 r) rfl
  let h37 := pos h (eq395 r) rfl
  let h38 := pos h (eq987 r) rfl
  let h39 := pos h (eq989 r) rfl
  let h40 := pos h (eq992 r) rfl
  let h41 := pos h (eq995 r) rfl
  let h42 := pos h (eq998 r) rfl
  let h43 := pos h (eq854 r) rfl
  let h44 := pos h (eq855 r) rfl
  let h45 := pos h (eq856 r) rfl
  let h46 := pos h (eq477 r) rfl
  let h47 := pos h (eq478 r) rfl
  let h48 := pos h (eq479 r) rfl
  let h49 := pos h (eq196 r) rfl
  let h50 := pos h (eq198 r) rfl
  let h51 := pos h (eq200 r) rfl
  fourTest r.q 5 2 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_7_up r 5 h4 h5 h6 h7)
    (cut5_0_7_up r 2 h8 h9 h10 h11)
    (cut5_7_z_up r 7 0 h12 h13 h14 h15)
    (cut2_5_z_7p r 5 h16 h17 h18 h19)
    (cut2_0_5_up r 2 h20 h21 h22 h23 h24)
    (cut2_7_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_7p r 2 h29 h30 h31 h32)
    (cut0_2_z_5p r 2 h33 h34 h35 h36 h37)
    (cut0_7_z_up r 2 0 h38 h39 h40 h41 h42)
    (cut7_5_z_up r 0 7 h43 h44 h45)
    (cut7_2_z_up r 0 5 h46 h47 h48)
    (cut7_0_z_up r 0 2 h49 h50 h51)

theorem seed15635 (r : Model) : Yes (asgn r) (seeds 15635) :=
  moveClause r 15635 (sparseMask 0x920096009a009e00a20134013801390140014401a601aa02f302fc03020308030e031403860388038c038e03ce03d0060c0612061e0624064c064e0652065406be06c00868086c08700876087c089a089c089e08a008ce08d008d208d409d10c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq155 r) rfl
  let h9 := pos h (eq157 r) rfl
  let h10 := pos h (eq161 r) rfl
  let h11 := pos h (eq163 r) rfl
  let h12 := pos h (eq1128 r) rfl
  let h13 := pos h (eq1129 r) rfl
  let h14 := pos h (eq1130 r) rfl
  let h15 := pos h (eq1131 r) rfl
  let h16 := pos h (eq807 r) rfl
  let h17 := pos h (eq808 r) rfl
  let h18 := pos h (eq810 r) rfl
  let h19 := pos h (eq811 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq76 r) rfl
  let h22 := pos h (eq78 r) rfl
  let h23 := pos h (eq80 r) rfl
  let h24 := pos h (eq82 r) rfl
  let h25 := pos h (eq1102 r) rfl
  let h26 := pos h (eq1103 r) rfl
  let h27 := pos h (eq1104 r) rfl
  let h28 := pos h (eq1105 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq778 r) rfl
  let h31 := pos h (eq784 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq383 r) rfl
  let h34 := pos h (eq386 r) rfl
  let h35 := pos h (eq389 r) rfl
  let h36 := pos h (eq392 r) rfl
  let h37 := pos h (eq395 r) rfl
  let h38 := pos h (eq1077 r) rfl
  let h39 := pos h (eq1079 r) rfl
  let h40 := pos h (eq1081 r) rfl
  let h41 := pos h (eq1084 r) rfl
  let h42 := pos h (eq1087 r) rfl
  let h43 := pos h (eq864 r) rfl
  let h44 := pos h (eq865 r) rfl
  let h45 := pos h (eq488 r) rfl
  let h46 := pos h (eq489 r) rfl
  let h47 := pos h (eq212 r) rfl
  let h48 := pos h (eq214 r) rfl
  fourTest r.q 5 2 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_8_up r 5 h4 h5 h6 h7)
    (cut5_0_8_up r 2 h8 h9 h10 h11)
    (cut5_8_z_up r 8 0 h12 h13 h14 h15)
    (cut2_5_z_8p r 5 h16 h17 h18 h19)
    (cut2_0_5_up r 2 h20 h21 h22 h23 h24)
    (cut2_8_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_8p r 2 h29 h30 h31 h32)
    (cut0_2_z_5p r 2 h33 h34 h35 h36 h37)
    (cut0_8_z_up r 2 0 h38 h39 h40 h41 h42)
    (cut8_5_z_up r 0 8 h43 h44)
    (cut8_2_z_up r 0 5 h45 h46)
    (cut8_0_z_up r 0 2 h47 h48)

theorem seed15636 (r : Model) : Yes (asgn r) (seeds 15636) :=
  moveClause r 15636 (sparseMask 0x920096009a009e00a201340138013c013d014401c002f302fc03020308030e031403860388038a038e03e2060c061206180624064c064e0650065406d0090009040908090c09120928092a092c092e095009520954095609d10c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq454 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq155 r) rfl
  let h9 := pos h (eq157 r) rfl
  let h10 := pos h (eq159 r) rfl
  let h11 := pos h (eq163 r) rfl
  let h12 := pos h (eq1193 r) rfl
  let h13 := pos h (eq1194 r) rfl
  let h14 := pos h (eq1195 r) rfl
  let h15 := pos h (eq1196 r) rfl
  let h16 := pos h (eq807 r) rfl
  let h17 := pos h (eq808 r) rfl
  let h18 := pos h (eq809 r) rfl
  let h19 := pos h (eq811 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq76 r) rfl
  let h22 := pos h (eq78 r) rfl
  let h23 := pos h (eq80 r) rfl
  let h24 := pos h (eq82 r) rfl
  let h25 := pos h (eq1173 r) rfl
  let h26 := pos h (eq1174 r) rfl
  let h27 := pos h (eq1175 r) rfl
  let h28 := pos h (eq1176 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq778 r) rfl
  let h31 := pos h (eq781 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq383 r) rfl
  let h34 := pos h (eq386 r) rfl
  let h35 := pos h (eq389 r) rfl
  let h36 := pos h (eq392 r) rfl
  let h37 := pos h (eq395 r) rfl
  let h38 := pos h (eq1153 r) rfl
  let h39 := pos h (eq1155 r) rfl
  let h40 := pos h (eq1157 r) rfl
  let h41 := pos h (eq1159 r) rfl
  let h42 := pos h (eq1162 r) rfl
  let h43 := pos h (eq873 r) rfl
  let h44 := pos h (eq498 r) rfl
  let h45 := pos h (eq225 r) rfl
  fourTest r.q 5 2 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_9_up r 5 h4 h5 h6 h7)
    (cut5_0_9_up r 2 h8 h9 h10 h11)
    (cut5_9_z_up r 9 0 h12 h13 h14 h15)
    (cut2_5_z_9p r 5 h16 h17 h18 h19)
    (cut2_0_5_up r 2 h20 h21 h22 h23 h24)
    (cut2_9_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_9p r 2 h29 h30 h31 h32)
    (cut0_2_z_5p r 2 h33 h34 h35 h36 h37)
    (cut0_9_z_up r 2 0 h38 h39 h40 h41 h42)
    (cut9_5_z_up r 0 9 h43)
    (cut9_2_z_up r 0 5 h44)
    (cut9_0_z_up r 0 2 h45)

theorem seed15637 (r : Model) : Yes (asgn r) (seeds 15637) :=
  moveClause r 15637 (sparseMask 0x920096009a009e00a201340138013c0140014102f302fc03020308030e031403860388038a038c060c06120618061e064c064e0650065209740978097c0980098409960998099a099c09b809ba09bc09be09d10ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq454 r) rfl
  let h7 := pos h (eq455 r) rfl
  let h8 := pos h (eq155 r) rfl
  let h9 := pos h (eq157 r) rfl
  let h10 := pos h (eq159 r) rfl
  let h11 := pos h (eq161 r) rfl
  let h12 := pos h (eq1245 r) rfl
  let h13 := pos h (eq1246 r) rfl
  let h14 := pos h (eq1247 r) rfl
  let h15 := pos h (eq1248 r) rfl
  let h16 := pos h (eq807 r) rfl
  let h17 := pos h (eq808 r) rfl
  let h18 := pos h (eq809 r) rfl
  let h19 := pos h (eq810 r) rfl
  let h20 := pos h (eq74 r) rfl
  let h21 := pos h (eq76 r) rfl
  let h22 := pos h (eq78 r) rfl
  let h23 := pos h (eq80 r) rfl
  let h24 := pos h (eq82 r) rfl
  let h25 := pos h (eq1228 r) rfl
  let h26 := pos h (eq1229 r) rfl
  let h27 := pos h (eq1230 r) rfl
  let h28 := pos h (eq1231 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq778 r) rfl
  let h31 := pos h (eq781 r) rfl
  let h32 := pos h (eq784 r) rfl
  let h33 := pos h (eq383 r) rfl
  let h34 := pos h (eq386 r) rfl
  let h35 := pos h (eq389 r) rfl
  let h36 := pos h (eq392 r) rfl
  let h37 := pos h (eq395 r) rfl
  let h38 := pos h (eq1211 r) rfl
  let h39 := pos h (eq1213 r) rfl
  let h40 := pos h (eq1215 r) rfl
  let h41 := pos h (eq1217 r) rfl
  let h42 := pos h (eq1219 r) rfl
  fourTest r.q 5 2 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_10_up r 5 h4 h5 h6 h7)
    (cut5_0_10_up r 2 h8 h9 h10 h11)
    (cut5_10_z_up r 10 0 h12 h13 h14 h15)
    (cut2_5_z_10p r 5 h16 h17 h18 h19)
    (cut2_0_5_up r 2 h20 h21 h22 h23 h24)
    (cut2_10_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_10p r 2 h29 h30 h31 h32)
    (cut0_2_z_5p r 2 h33 h34 h35 h36 h37)
    (cut0_10_z_up r 2 0 h38 h39 h40 h41 h42)
    (cut10_5_z_up r 0 10)
    (cut10_2_z_up r 0 5)
    (cut10_0_z_up r 0 2)

theorem seed15638 (r : Model) : Yes (asgn r) (seeds 15638) :=
  moveClause r 15638 (sparseMask 0x131021a021c021e02200222027a027c027e0280029202940296029802f30328032a032c032e03300388038a038c038e03a003a203a403a606360638063a063c064e065006520654069406960698069a071007120714071607180728072a072c072e0768076a076c076e0a2b0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq453 r) rfl
  let h5 := pos h (eq454 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq318 r) rfl
  let h9 := pos h (eq319 r) rfl
  let h10 := pos h (eq320 r) rfl
  let h11 := pos h (eq321 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq808 r) rfl
  let h17 := pos h (eq809 r) rfl
  let h18 := pos h (eq810 r) rfl
  let h19 := pos h (eq811 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq271 r) rfl
  let h22 := pos h (eq272 r) rfl
  let h23 := pos h (eq273 r) rfl
  let h24 := pos h (eq274 r) rfl
  let h25 := pos h (eq917 r) rfl
  let h26 := pos h (eq918 r) rfl
  let h27 := pos h (eq919 r) rfl
  let h28 := pos h (eq920 r) rfl
  let h29 := pos h (eq796 r) rfl
  let h30 := pos h (eq797 r) rfl
  let h31 := pos h (eq798 r) rfl
  let h32 := pos h (eq799 r) rfl
  let h33 := pos h (eq405 r) rfl
  let h34 := pos h (eq406 r) rfl
  let h35 := pos h (eq407 r) rfl
  let h36 := pos h (eq408 r) rfl
  let h37 := pos h (eq409 r) rfl
  let h38 := pos h (eq905 r) rfl
  let h39 := pos h (eq906 r) rfl
  let h40 := pos h (eq907 r) rfl
  let h41 := pos h (eq908 r) rfl
  let h42 := pos h (eq909 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq465 r) rfl
  let h48 := pos h (eq466 r) rfl
  let h49 := pos h (eq467 r) rfl
  let h50 := pos h (eq468 r) rfl
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  fourTest r.q 5 2 1 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_6_up r 5 h4 h5 h6 h7)
    (cut5_1_6_up r 2 h8 h9 h10 h11)
    (cut5_6_z_up r 6 1 h12 h13 h14 h15)
    (cut2_5_z_6p r 5 h16 h17 h18 h19)
    (cut2_1_5_up r 2 h20 h21 h22 h23 h24)
    (cut2_6_5_up r 1 h25 h26 h27 h28)
    (cut1_5_z_6p r 2 h29 h30 h31 h32)
    (cut1_2_z_5p r 2 h33 h34 h35 h36 h37)
    (cut1_6_z_up r 2 1 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 1 6 h43 h44 h45 h46)
    (cut6_2_z_up r 1 5 h47 h48 h49 h50)
    (cut6_1_z_up r 1 2 h51 h52 h53 h54)

theorem seed15639 (r : Model) : Yes (asgn r) (seeds 15639) :=
  moveClause r 15639 (sparseMask 0x135021a021c021e022002220278027c027e028002aa02ac02ae02f30328032a032c032e03300386038a038c038e03b803ba03bc06340638063a063c064c06500652065406aa06ac06ae07d607d807da07dc07de07ec07ee07f007f208260828082a082c0a370a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq454 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq317 r) rfl
  let h9 := pos h (eq319 r) rfl
  let h10 := pos h (eq320 r) rfl
  let h11 := pos h (eq321 r) rfl
  let h12 := pos h (eq1044 r) rfl
  let h13 := pos h (eq1045 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq807 r) rfl
  let h17 := pos h (eq809 r) rfl
  let h18 := pos h (eq810 r) rfl
  let h19 := pos h (eq811 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq271 r) rfl
  let h22 := pos h (eq272 r) rfl
  let h23 := pos h (eq273 r) rfl
  let h24 := pos h (eq274 r) rfl
  let h25 := pos h (eq1015 r) rfl
  let h26 := pos h (eq1016 r) rfl
  let h27 := pos h (eq1017 r) rfl
  let h28 := pos h (eq1018 r) rfl
  let h29 := pos h (eq795 r) rfl
  let h30 := pos h (eq797 r) rfl
  let h31 := pos h (eq798 r) rfl
  let h32 := pos h (eq799 r) rfl
  let h33 := pos h (eq405 r) rfl
  let h34 := pos h (eq406 r) rfl
  let h35 := pos h (eq407 r) rfl
  let h36 := pos h (eq408 r) rfl
  let h37 := pos h (eq409 r) rfl
  let h38 := pos h (eq1004 r) rfl
  let h39 := pos h (eq1005 r) rfl
  let h40 := pos h (eq1006 r) rfl
  let h41 := pos h (eq1007 r) rfl
  let h42 := pos h (eq1008 r) rfl
  let h43 := pos h (eq854 r) rfl
  let h44 := pos h (eq855 r) rfl
  let h45 := pos h (eq856 r) rfl
  let h46 := pos h (eq477 r) rfl
  let h47 := pos h (eq478 r) rfl
  let h48 := pos h (eq479 r) rfl
  let h49 := pos h (eq342 r) rfl
  let h50 := pos h (eq343 r) rfl
  let h51 := pos h (eq344 r) rfl
  fourTest r.q 5 2 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_7_up r 5 h4 h5 h6 h7)
    (cut5_1_7_up r 2 h8 h9 h10 h11)
    (cut5_7_z_up r 7 1 h12 h13 h14 h15)
    (cut2_5_z_7p r 5 h16 h17 h18 h19)
    (cut2_1_5_up r 2 h20 h21 h22 h23 h24)
    (cut2_7_5_up r 1 h25 h26 h27 h28)
    (cut1_5_z_7p r 2 h29 h30 h31 h32)
    (cut1_2_z_5p r 2 h33 h34 h35 h36 h37)
    (cut1_7_z_up r 2 1 h38 h39 h40 h41 h42)
    (cut7_5_z_up r 1 7 h43 h44 h45)
    (cut7_2_z_up r 1 5 h46 h47 h48)
    (cut7_1_z_up r 1 2 h49 h50 h51)

theorem seed15640 (r : Model) : Yes (asgn r) (seeds 15640) :=
  moveClause r 15640 (sparseMask 0x13d021a021c021e022002220278027a027c028002d402f30328032a032c032e033003860388038a038e03e2063406360638063c064c064e0650065406d00918091a091c091e09200928092a092c092e09500952095409560a490a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq454 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq317 r) rfl
  let h9 := pos h (eq318 r) rfl
  let h10 := pos h (eq319 r) rfl
  let h11 := pos h (eq321 r) rfl
  let h12 := pos h (eq1193 r) rfl
  let h13 := pos h (eq1194 r) rfl
  let h14 := pos h (eq1195 r) rfl
  let h15 := pos h (eq1196 r) rfl
  let h16 := pos h (eq807 r) rfl
  let h17 := pos h (eq808 r) rfl
  let h18 := pos h (eq809 r) rfl
  let h19 := pos h (eq811 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq271 r) rfl
  let h22 := pos h (eq272 r) rfl
  let h23 := pos h (eq273 r) rfl
  let h24 := pos h (eq274 r) rfl
  let h25 := pos h (eq1173 r) rfl
  let h26 := pos h (eq1174 r) rfl
  let h27 := pos h (eq1175 r) rfl
  let h28 := pos h (eq1176 r) rfl
  let h29 := pos h (eq795 r) rfl
  let h30 := pos h (eq796 r) rfl
  let h31 := pos h (eq797 r) rfl
  let h32 := pos h (eq799 r) rfl
  let h33 := pos h (eq405 r) rfl
  let h34 := pos h (eq406 r) rfl
  let h35 := pos h (eq407 r) rfl
  let h36 := pos h (eq408 r) rfl
  let h37 := pos h (eq409 r) rfl
  let h38 := pos h (eq1165 r) rfl
  let h39 := pos h (eq1166 r) rfl
  let h40 := pos h (eq1167 r) rfl
  let h41 := pos h (eq1168 r) rfl
  let h42 := pos h (eq1169 r) rfl
  let h43 := pos h (eq873 r) rfl
  let h44 := pos h (eq498 r) rfl
  let h45 := pos h (eq363 r) rfl
  fourTest r.q 5 2 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_9_up r 5 h4 h5 h6 h7)
    (cut5_1_9_up r 2 h8 h9 h10 h11)
    (cut5_9_z_up r 9 1 h12 h13 h14 h15)
    (cut2_5_z_9p r 5 h16 h17 h18 h19)
    (cut2_1_5_up r 2 h20 h21 h22 h23 h24)
    (cut2_9_5_up r 1 h25 h26 h27 h28)
    (cut1_5_z_9p r 2 h29 h30 h31 h32)
    (cut1_2_z_5p r 2 h33 h34 h35 h36 h37)
    (cut1_9_z_up r 2 1 h38 h39 h40 h41 h42)
    (cut9_5_z_up r 1 9 h43)
    (cut9_2_z_up r 1 5 h44)
    (cut9_1_z_up r 1 2 h45)

theorem seed15641 (r : Model) : Yes (asgn r) (seeds 15641) :=
  moveClause r 15641 (sparseMask 0x141021a021c021e022002220278027a027c027e02f30328032a032c032e033003860388038a038c063406360638063a064c064e065006520988098a098c098e099009960998099a099c09b809ba09bc09be0a4d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq454 r) rfl
  let h7 := pos h (eq455 r) rfl
  let h8 := pos h (eq317 r) rfl
  let h9 := pos h (eq318 r) rfl
  let h10 := pos h (eq319 r) rfl
  let h11 := pos h (eq320 r) rfl
  let h12 := pos h (eq1245 r) rfl
  let h13 := pos h (eq1246 r) rfl
  let h14 := pos h (eq1247 r) rfl
  let h15 := pos h (eq1248 r) rfl
  let h16 := pos h (eq807 r) rfl
  let h17 := pos h (eq808 r) rfl
  let h18 := pos h (eq809 r) rfl
  let h19 := pos h (eq810 r) rfl
  let h20 := pos h (eq270 r) rfl
  let h21 := pos h (eq271 r) rfl
  let h22 := pos h (eq272 r) rfl
  let h23 := pos h (eq273 r) rfl
  let h24 := pos h (eq274 r) rfl
  let h25 := pos h (eq1228 r) rfl
  let h26 := pos h (eq1229 r) rfl
  let h27 := pos h (eq1230 r) rfl
  let h28 := pos h (eq1231 r) rfl
  let h29 := pos h (eq795 r) rfl
  let h30 := pos h (eq796 r) rfl
  let h31 := pos h (eq797 r) rfl
  let h32 := pos h (eq798 r) rfl
  let h33 := pos h (eq405 r) rfl
  let h34 := pos h (eq406 r) rfl
  let h35 := pos h (eq407 r) rfl
  let h36 := pos h (eq408 r) rfl
  let h37 := pos h (eq409 r) rfl
  let h38 := pos h (eq1221 r) rfl
  let h39 := pos h (eq1222 r) rfl
  let h40 := pos h (eq1223 r) rfl
  let h41 := pos h (eq1224 r) rfl
  let h42 := pos h (eq1225 r) rfl
  fourTest r.q 5 2 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_10_up r 5 h4 h5 h6 h7)
    (cut5_1_10_up r 2 h8 h9 h10 h11)
    (cut5_10_z_up r 10 1 h12 h13 h14 h15)
    (cut2_5_z_10p r 5 h16 h17 h18 h19)
    (cut2_1_5_up r 2 h20 h21 h22 h23 h24)
    (cut2_10_5_up r 1 h25 h26 h27 h28)
    (cut1_5_z_10p r 2 h29 h30 h31 h32)
    (cut1_2_z_5p r 2 h33 h34 h35 h36 h37)
    (cut1_10_z_up r 2 1 h38 h39 h40 h41 h42)
    (cut10_5_z_up r 1 10)
    (cut10_2_z_up r 1 5)
    (cut10_1_z_up r 1 2)

theorem seed15642 (r : Model) : Yes (asgn r) (seeds 15642) :=
  moveClause r 15642 (sparseMask 0x13102f3034a034c034e035003520388038a038c038e03a003a203a403a60452045404560458045a049004920494049604a804aa04ac04ae064e06500652065406660668066a066c069406960698069a0728072a072c072e073c073e0740074207440768076a076c076e0a6d0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq453 r) rfl
  let h5 := pos h (eq454 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq585 r) rfl
  let h9 := pos h (eq586 r) rfl
  let h10 := pos h (eq587 r) rfl
  let h11 := pos h (eq588 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq808 r) rfl
  let h17 := pos h (eq809 r) rfl
  let h18 := pos h (eq810 r) rfl
  let h19 := pos h (eq811 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq556 r) rfl
  let h23 := pos h (eq557 r) rfl
  let h24 := pos h (eq558 r) rfl
  let h25 := pos h (eq917 r) rfl
  let h26 := pos h (eq918 r) rfl
  let h27 := pos h (eq919 r) rfl
  let h28 := pos h (eq920 r) rfl
  let h29 := pos h (eq820 r) rfl
  let h30 := pos h (eq821 r) rfl
  let h31 := pos h (eq822 r) rfl
  let h32 := pos h (eq823 r) rfl
  let h33 := pos h (eq422 r) rfl
  let h34 := pos h (eq423 r) rfl
  let h35 := pos h (eq424 r) rfl
  let h36 := pos h (eq425 r) rfl
  let h37 := pos h (eq426 r) rfl
  let h38 := pos h (eq927 r) rfl
  let h39 := pos h (eq928 r) rfl
  let h40 := pos h (eq929 r) rfl
  let h41 := pos h (eq930 r) rfl
  let h42 := pos h (eq931 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq465 r) rfl
  let h48 := pos h (eq466 r) rfl
  let h49 := pos h (eq467 r) rfl
  let h50 := pos h (eq468 r) rfl
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  fourTest r.q 5 2 3 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_6_up r 5 h4 h5 h6 h7)
    (cut5_3_6_up r 2 h8 h9 h10 h11)
    (cut5_6_z_up r 6 3 h12 h13 h14 h15)
    (cut2_5_z_6p r 5 h16 h17 h18 h19)
    (cut2_3_5_up r 2 h20 h21 h22 h23 h24)
    (cut2_6_5_up r 3 h25 h26 h27 h28)
    (cut3_5_z_6p r 2 h29 h30 h31 h32)
    (cut3_2_z_5p r 2 h33 h34 h35 h36 h37)
    (cut3_6_z_up r 2 3 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 3 6 h43 h44 h45 h46)
    (cut6_2_z_up r 3 5 h47 h48 h49 h50)
    (cut6_3_z_up r 3 2 h51 h52 h53 h54)

theorem seed15643 (r : Model) : Yes (asgn r) (seeds 15643) :=
  moveClause r 15643 (sparseMask 0x13502f3034a034c034e035003520386038a038c038e03b803ba03bc0452045404560458045a048e04920494049604c004c204c4064c06500652065406640668066a066c06aa06ac06ae07ec07ee07f007f207fe080008020804080608260828082a082c0a6d0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq454 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq584 r) rfl
  let h9 := pos h (eq586 r) rfl
  let h10 := pos h (eq587 r) rfl
  let h11 := pos h (eq588 r) rfl
  let h12 := pos h (eq1044 r) rfl
  let h13 := pos h (eq1045 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq807 r) rfl
  let h17 := pos h (eq809 r) rfl
  let h18 := pos h (eq810 r) rfl
  let h19 := pos h (eq811 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq556 r) rfl
  let h23 := pos h (eq557 r) rfl
  let h24 := pos h (eq558 r) rfl
  let h25 := pos h (eq1015 r) rfl
  let h26 := pos h (eq1016 r) rfl
  let h27 := pos h (eq1017 r) rfl
  let h28 := pos h (eq1018 r) rfl
  let h29 := pos h (eq819 r) rfl
  let h30 := pos h (eq821 r) rfl
  let h31 := pos h (eq822 r) rfl
  let h32 := pos h (eq823 r) rfl
  let h33 := pos h (eq422 r) rfl
  let h34 := pos h (eq423 r) rfl
  let h35 := pos h (eq424 r) rfl
  let h36 := pos h (eq425 r) rfl
  let h37 := pos h (eq426 r) rfl
  let h38 := pos h (eq1024 r) rfl
  let h39 := pos h (eq1025 r) rfl
  let h40 := pos h (eq1026 r) rfl
  let h41 := pos h (eq1027 r) rfl
  let h42 := pos h (eq1028 r) rfl
  let h43 := pos h (eq854 r) rfl
  let h44 := pos h (eq855 r) rfl
  let h45 := pos h (eq856 r) rfl
  let h46 := pos h (eq477 r) rfl
  let h47 := pos h (eq478 r) rfl
  let h48 := pos h (eq479 r) rfl
  let h49 := pos h (eq609 r) rfl
  let h50 := pos h (eq610 r) rfl
  let h51 := pos h (eq611 r) rfl
  fourTest r.q 5 2 3 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_7_up r 5 h4 h5 h6 h7)
    (cut5_3_7_up r 2 h8 h9 h10 h11)
    (cut5_7_z_up r 7 3 h12 h13 h14 h15)
    (cut2_5_z_7p r 5 h16 h17 h18 h19)
    (cut2_3_5_up r 2 h20 h21 h22 h23 h24)
    (cut2_7_5_up r 3 h25 h26 h27 h28)
    (cut3_5_z_7p r 2 h29 h30 h31 h32)
    (cut3_2_z_5p r 2 h33 h34 h35 h36 h37)
    (cut3_7_z_up r 2 3 h38 h39 h40 h41 h42)
    (cut7_5_z_up r 3 7 h43 h44 h45)
    (cut7_2_z_up r 3 5 h46 h47 h48)
    (cut7_3_z_up r 3 2 h49 h50 h51)

theorem seed15644 (r : Model) : Yes (asgn r) (seeds 15644) :=
  moveClause r 15644 (sparseMask 0x13902f3034a034c034e0350035203860388038c038e03ce03d00452045404560458045a048e04900494049604d604d8064c064e0652065406640666066a066c06be06c0089a089c089e08a008aa08ac08ae08b008b208ce08d008d208d40a6d0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq584 r) rfl
  let h9 := pos h (eq585 r) rfl
  let h10 := pos h (eq587 r) rfl
  let h11 := pos h (eq588 r) rfl
  let h12 := pos h (eq1128 r) rfl
  let h13 := pos h (eq1129 r) rfl
  let h14 := pos h (eq1130 r) rfl
  let h15 := pos h (eq1131 r) rfl
  let h16 := pos h (eq807 r) rfl
  let h17 := pos h (eq808 r) rfl
  let h18 := pos h (eq810 r) rfl
  let h19 := pos h (eq811 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq556 r) rfl
  let h23 := pos h (eq557 r) rfl
  let h24 := pos h (eq558 r) rfl
  let h25 := pos h (eq1102 r) rfl
  let h26 := pos h (eq1103 r) rfl
  let h27 := pos h (eq1104 r) rfl
  let h28 := pos h (eq1105 r) rfl
  let h29 := pos h (eq819 r) rfl
  let h30 := pos h (eq820 r) rfl
  let h31 := pos h (eq822 r) rfl
  let h32 := pos h (eq823 r) rfl
  let h33 := pos h (eq422 r) rfl
  let h34 := pos h (eq423 r) rfl
  let h35 := pos h (eq424 r) rfl
  let h36 := pos h (eq425 r) rfl
  let h37 := pos h (eq426 r) rfl
  let h38 := pos h (eq1110 r) rfl
  let h39 := pos h (eq1111 r) rfl
  let h40 := pos h (eq1112 r) rfl
  let h41 := pos h (eq1113 r) rfl
  let h42 := pos h (eq1114 r) rfl
  let h43 := pos h (eq864 r) rfl
  let h44 := pos h (eq865 r) rfl
  let h45 := pos h (eq488 r) rfl
  let h46 := pos h (eq489 r) rfl
  let h47 := pos h (eq620 r) rfl
  let h48 := pos h (eq621 r) rfl
  fourTest r.q 5 2 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_8_up r 5 h4 h5 h6 h7)
    (cut5_3_8_up r 2 h8 h9 h10 h11)
    (cut5_8_z_up r 8 3 h12 h13 h14 h15)
    (cut2_5_z_8p r 5 h16 h17 h18 h19)
    (cut2_3_5_up r 2 h20 h21 h22 h23 h24)
    (cut2_8_5_up r 3 h25 h26 h27 h28)
    (cut3_5_z_8p r 2 h29 h30 h31 h32)
    (cut3_2_z_5p r 2 h33 h34 h35 h36 h37)
    (cut3_8_z_up r 2 3 h38 h39 h40 h41 h42)
    (cut8_5_z_up r 3 8 h43 h44)
    (cut8_2_z_up r 3 5 h45 h46)
    (cut8_3_z_up r 3 2 h47 h48)

theorem seed15645 (r : Model) : Yes (asgn r) (seeds 15645) :=
  moveClause r 15645 (sparseMask 0x13d02f3034a034c034e0350035203860388038a038e03e20452045404560458045a048e04900492049604ea064c064e06500654066406660668066c06d00928092a092c092e093409360938093a093c09500952095409560a6d0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq454 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq584 r) rfl
  let h9 := pos h (eq585 r) rfl
  let h10 := pos h (eq586 r) rfl
  let h11 := pos h (eq588 r) rfl
  let h12 := pos h (eq1193 r) rfl
  let h13 := pos h (eq1194 r) rfl
  let h14 := pos h (eq1195 r) rfl
  let h15 := pos h (eq1196 r) rfl
  let h16 := pos h (eq807 r) rfl
  let h17 := pos h (eq808 r) rfl
  let h18 := pos h (eq809 r) rfl
  let h19 := pos h (eq811 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq556 r) rfl
  let h23 := pos h (eq557 r) rfl
  let h24 := pos h (eq558 r) rfl
  let h25 := pos h (eq1173 r) rfl
  let h26 := pos h (eq1174 r) rfl
  let h27 := pos h (eq1175 r) rfl
  let h28 := pos h (eq1176 r) rfl
  let h29 := pos h (eq819 r) rfl
  let h30 := pos h (eq820 r) rfl
  let h31 := pos h (eq821 r) rfl
  let h32 := pos h (eq823 r) rfl
  let h33 := pos h (eq422 r) rfl
  let h34 := pos h (eq423 r) rfl
  let h35 := pos h (eq424 r) rfl
  let h36 := pos h (eq425 r) rfl
  let h37 := pos h (eq426 r) rfl
  let h38 := pos h (eq1179 r) rfl
  let h39 := pos h (eq1180 r) rfl
  let h40 := pos h (eq1181 r) rfl
  let h41 := pos h (eq1182 r) rfl
  let h42 := pos h (eq1183 r) rfl
  let h43 := pos h (eq873 r) rfl
  let h44 := pos h (eq498 r) rfl
  let h45 := pos h (eq630 r) rfl
  fourTest r.q 5 2 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_9_up r 5 h4 h5 h6 h7)
    (cut5_3_9_up r 2 h8 h9 h10 h11)
    (cut5_9_z_up r 9 3 h12 h13 h14 h15)
    (cut2_5_z_9p r 5 h16 h17 h18 h19)
    (cut2_3_5_up r 2 h20 h21 h22 h23 h24)
    (cut2_9_5_up r 3 h25 h26 h27 h28)
    (cut3_5_z_9p r 2 h29 h30 h31 h32)
    (cut3_2_z_5p r 2 h33 h34 h35 h36 h37)
    (cut3_9_z_up r 2 3 h38 h39 h40 h41 h42)
    (cut9_5_z_up r 3 9 h43)
    (cut9_2_z_up r 3 5 h44)
    (cut9_3_z_up r 3 2 h45)

theorem seed15646 (r : Model) : Yes (asgn r) (seeds 15646) :=
  moveClause r 15646 (sparseMask 0x14102f3034a034c034e0350035203860388038a038c0452045404560458045a048e049004920494064c064e06500652066406660668066a09960998099a099c09a009a209a409a609a809b809ba09bc09be0a6d0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq454 r) rfl
  let h7 := pos h (eq455 r) rfl
  let h8 := pos h (eq584 r) rfl
  let h9 := pos h (eq585 r) rfl
  let h10 := pos h (eq586 r) rfl
  let h11 := pos h (eq587 r) rfl
  let h12 := pos h (eq1245 r) rfl
  let h13 := pos h (eq1246 r) rfl
  let h14 := pos h (eq1247 r) rfl
  let h15 := pos h (eq1248 r) rfl
  let h16 := pos h (eq807 r) rfl
  let h17 := pos h (eq808 r) rfl
  let h18 := pos h (eq809 r) rfl
  let h19 := pos h (eq810 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq556 r) rfl
  let h23 := pos h (eq557 r) rfl
  let h24 := pos h (eq558 r) rfl
  let h25 := pos h (eq1228 r) rfl
  let h26 := pos h (eq1229 r) rfl
  let h27 := pos h (eq1230 r) rfl
  let h28 := pos h (eq1231 r) rfl
  let h29 := pos h (eq819 r) rfl
  let h30 := pos h (eq820 r) rfl
  let h31 := pos h (eq821 r) rfl
  let h32 := pos h (eq822 r) rfl
  let h33 := pos h (eq422 r) rfl
  let h34 := pos h (eq423 r) rfl
  let h35 := pos h (eq424 r) rfl
  let h36 := pos h (eq425 r) rfl
  let h37 := pos h (eq426 r) rfl
  let h38 := pos h (eq1233 r) rfl
  let h39 := pos h (eq1234 r) rfl
  let h40 := pos h (eq1235 r) rfl
  let h41 := pos h (eq1236 r) rfl
  let h42 := pos h (eq1237 r) rfl
  fourTest r.q 5 2 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_10_up r 5 h4 h5 h6 h7)
    (cut5_3_10_up r 2 h8 h9 h10 h11)
    (cut5_10_z_up r 10 3 h12 h13 h14 h15)
    (cut2_5_z_10p r 5 h16 h17 h18 h19)
    (cut2_3_5_up r 2 h20 h21 h22 h23 h24)
    (cut2_10_5_up r 3 h25 h26 h27 h28)
    (cut3_5_z_10p r 2 h29 h30 h31 h32)
    (cut3_2_z_5p r 2 h33 h34 h35 h36 h37)
    (cut3_10_z_up r 2 3 h38 h39 h40 h41 h42)
    (cut10_5_z_up r 3 10)
    (cut10_2_z_up r 3 5)
    (cut10_3_z_up r 3 2)

theorem seed15647 (r : Model) : Yes (asgn r) (seeds 15647) :=
  moveClause r 15647 (sparseMask 0x13902f303860388038c038e03a003a203a403a603ce03d0064c064e0652065406940698069a06be06c00728072a072c072e0768076c076e078e07900869089c089e08a008d008d208d408de08e008e20a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq949 r) rfl
  let h9 := pos h (eq951 r) rfl
  let h10 := pos h (eq952 r) rfl
  let h11 := pos h (eq1129 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq811 r) rfl
  let h18 := pos h (eq917 r) rfl
  let h19 := pos h (eq918 r) rfl
  let h20 := pos h (eq919 r) rfl
  let h21 := pos h (eq920 r) rfl
  let h22 := pos h (eq1103 r) rfl
  let h23 := pos h (eq1104 r) rfl
  let h24 := pos h (eq1105 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq845 r) rfl
  let h27 := pos h (eq846 r) rfl
  let h28 := pos h (eq465 r) rfl
  let h29 := pos h (eq466 r) rfl
  let h30 := pos h (eq467 r) rfl
  let h31 := pos h (eq468 r) rfl
  let h32 := pos h (eq1136 r) rfl
  let h33 := pos h (eq1137 r) rfl
  let h34 := pos h (eq1138 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq488 r) rfl
  let h38 := pos h (eq489 r) rfl
  let h39 := pos h (eq968 r) rfl
  let h40 := pos h (eq969 r) rfl
  fourTest r.q 5 2 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_8_up r 5 h4 h5 h6 h7)
    (cut5_6_8_up r 2 h8 h9 h10)
    (cut5_8_z_6p r 8 h11 h12 h13)
    (cut2_5_z_8p r 5 h14 h15 h16 h17)
    (cut2_6_5_up r 2 h18 h19 h20 h21)
    (cut2_8_5_6p r h22 h23 h24)
    (cut6_5_z_8p r 2 h25 h26 h27)
    (cut6_2_z_up r 2 5 h28 h29 h30 h31)
    (cut6_8_z_up r 2 6 h32 h33 h34)
    (cut8_5_z_up r 6 8 h35 h36)
    (cut8_2_z_up r 6 5 h37 h38)
    (cut8_6_z_up r 6 2 h39 h40)

theorem seed15648 (r : Model) : Yes (asgn r) (seeds 15648) :=
  moveClause r 15648 (sparseMask 0x13d02f303860388038a038e03a003a203a403a603e2064c064e0650065406940696069a06d00728072a072c072e0768076a076e079e0901092a092c092e095209540956095c095e09600a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq454 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq949 r) rfl
  let h9 := pos h (eq950 r) rfl
  let h10 := pos h (eq952 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq811 r) rfl
  let h18 := pos h (eq917 r) rfl
  let h19 := pos h (eq918 r) rfl
  let h20 := pos h (eq919 r) rfl
  let h21 := pos h (eq920 r) rfl
  let h22 := pos h (eq1174 r) rfl
  let h23 := pos h (eq1175 r) rfl
  let h24 := pos h (eq1176 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq846 r) rfl
  let h28 := pos h (eq465 r) rfl
  let h29 := pos h (eq466 r) rfl
  let h30 := pos h (eq467 r) rfl
  let h31 := pos h (eq468 r) rfl
  let h32 := pos h (eq1199 r) rfl
  let h33 := pos h (eq1200 r) rfl
  let h34 := pos h (eq1201 r) rfl
  let h35 := pos h (eq873 r) rfl
  let h36 := pos h (eq498 r) rfl
  let h37 := pos h (eq976 r) rfl
  fourTest r.q 5 2 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_9_up r 5 h4 h5 h6 h7)
    (cut5_6_9_up r 2 h8 h9 h10)
    (cut5_9_z_6p r 9 h11 h12 h13)
    (cut2_5_z_9p r 5 h14 h15 h16 h17)
    (cut2_6_5_up r 2 h18 h19 h20 h21)
    (cut2_9_5_6p r h22 h23 h24)
    (cut6_5_z_9p r 2 h25 h26 h27)
    (cut6_2_z_up r 2 5 h28 h29 h30 h31)
    (cut6_9_z_up r 2 6 h32 h33 h34)
    (cut9_5_z_up r 6 9 h35)
    (cut9_2_z_up r 6 5 h36)
    (cut9_6_z_up r 6 2 h37)

theorem seed15649 (r : Model) : Yes (asgn r) (seeds 15649) :=
  moveClause r 15649 (sparseMask 0x14102f303860388038a038c03a003a203a403a6064c064e065006520694069606980728072a072c072e0768076a076c09750998099a099c09ba09bc09be09c209c409c60a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq454 r) rfl
  let h7 := pos h (eq455 r) rfl
  let h8 := pos h (eq949 r) rfl
  let h9 := pos h (eq950 r) rfl
  let h10 := pos h (eq951 r) rfl
  let h11 := pos h (eq1246 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq810 r) rfl
  let h18 := pos h (eq917 r) rfl
  let h19 := pos h (eq918 r) rfl
  let h20 := pos h (eq919 r) rfl
  let h21 := pos h (eq920 r) rfl
  let h22 := pos h (eq1229 r) rfl
  let h23 := pos h (eq1230 r) rfl
  let h24 := pos h (eq1231 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq465 r) rfl
  let h29 := pos h (eq466 r) rfl
  let h30 := pos h (eq467 r) rfl
  let h31 := pos h (eq468 r) rfl
  let h32 := pos h (eq1250 r) rfl
  let h33 := pos h (eq1251 r) rfl
  let h34 := pos h (eq1252 r) rfl
  fourTest r.q 5 2 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_10_up r 5 h4 h5 h6 h7)
    (cut5_6_10_up r 2 h8 h9 h10)
    (cut5_10_z_6p r 10 h11 h12 h13)
    (cut2_5_z_10p r 5 h14 h15 h16 h17)
    (cut2_6_5_up r 2 h18 h19 h20 h21)
    (cut2_10_5_6p r h22 h23 h24)
    (cut6_5_z_10p r 2 h25 h26 h27)
    (cut6_2_z_up r 2 5 h28 h29 h30 h31)
    (cut6_10_z_up r 2 6 h32 h33 h34)
    (cut10_5_z_up r 6 10)
    (cut10_2_z_up r 6 5)
    (cut10_6_z_up r 6 2)

theorem seed15650 (r : Model) : Yes (asgn r) (seeds 15650) :=
  moveClause r 15650 (sparseMask 0x13102f30388038a038c038e03a203a403a603b803ba03bc064e06500652065406960698069a06aa06ac06ae06ed072a072c072e076a076c076e077c077e078007ec07ee07f007f20828082a082c0838083a083c0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq453 r) rfl
  let h5 := pos h (eq454 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq1045 r) rfl
  let h9 := pos h (eq1046 r) rfl
  let h10 := pos h (eq1047 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq811 r) rfl
  let h18 := pos h (eq1015 r) rfl
  let h19 := pos h (eq1016 r) rfl
  let h20 := pos h (eq1017 r) rfl
  let h21 := pos h (eq1018 r) rfl
  let h22 := pos h (eq918 r) rfl
  let h23 := pos h (eq919 r) rfl
  let h24 := pos h (eq920 r) rfl
  let h25 := pos h (eq854 r) rfl
  let h26 := pos h (eq855 r) rfl
  let h27 := pos h (eq856 r) rfl
  let h28 := pos h (eq477 r) rfl
  let h29 := pos h (eq478 r) rfl
  let h30 := pos h (eq479 r) rfl
  let h31 := pos h (eq959 r) rfl
  let h32 := pos h (eq960 r) rfl
  let h33 := pos h (eq961 r) rfl
  let h34 := pos h (eq844 r) rfl
  let h35 := pos h (eq845 r) rfl
  let h36 := pos h (eq846 r) rfl
  let h37 := pos h (eq466 r) rfl
  let h38 := pos h (eq467 r) rfl
  let h39 := pos h (eq468 r) rfl
  let h40 := pos h (eq1053 r) rfl
  let h41 := pos h (eq1054 r) rfl
  let h42 := pos h (eq1055 r) rfl
  fourTest r.q 5 2 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_2_6_up r 5 h4 h5 h6 h7)
    (cut5_7_6_up r 2 h8 h9 h10)
    (cut5_6_z_7p r 6 h11 h12 h13)
    (cut2_5_z_6p r 5 h14 h15 h16 h17)
    (cut2_7_5_up r 2 h18 h19 h20 h21)
    (cut2_6_5_7p r h22 h23 h24)
    (cut7_5_z_up r 2 6 h25 h26 h27)
    (cut7_2_z_up r 2 5 h28 h29 h30)
    (cut7_6_z_up r 2 7 h31 h32 h33)
    (cut6_5_7_up r 6 h34 h35 h36)
    (cut6_2_7_up r 5 h37 h38 h39)
    (cut6_7_z_up r 7 2 h40 h41 h42)

theorem seed15651 (r : Model) : Yes (asgn r) (seeds 15651) :=
  moveClause r 15651 (sparseMask 0x14102f303860388038a038c03b803ba03bc064c064e0650065206aa06ac07ec07ee07f007f208260828082a09790996099a099c09b809bc09be09ca09cc0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq454 r) rfl
  let h7 := pos h (eq455 r) rfl
  let h8 := pos h (eq1044 r) rfl
  let h9 := pos h (eq1045 r) rfl
  let h10 := pos h (eq1046 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq810 r) rfl
  let h18 := pos h (eq1015 r) rfl
  let h19 := pos h (eq1016 r) rfl
  let h20 := pos h (eq1017 r) rfl
  let h21 := pos h (eq1018 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1230 r) rfl
  let h24 := pos h (eq1231 r) rfl
  let h25 := pos h (eq854 r) rfl
  let h26 := pos h (eq855 r) rfl
  let h27 := pos h (eq477 r) rfl
  let h28 := pos h (eq478 r) rfl
  let h29 := pos h (eq479 r) rfl
  let h30 := pos h (eq1254 r) rfl
  let h31 := pos h (eq1255 r) rfl
  fourTest r.q 5 2 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_10_up r 5 h4 h5 h6 h7)
    (cut5_7_10_up r 2 h8 h9 h10)
    (cut5_10_z_7p r 10 h11 h12 h13)
    (cut2_5_z_10p r 5 h14 h15 h16 h17)
    (cut2_7_5_up r 2 h18 h19 h20 h21)
    (cut2_10_5_7p r h22 h23 h24)
    (cut7_5_z_10p r 2 h25 h26)
    (cut7_2_z_up r 2 5 h27 h28 h29)
    (cut7_10_z_up r 2 7 h30 h31)
    (cut10_5_z_up r 7 10)
    (cut10_2_z_up r 7 5)
    (cut10_7_z_up r 7 2)

theorem seed15652 (r : Model) : Yes (asgn r) (seeds 15652) :=
  moveClause r 15652 (sparseMask 0x13102f30388038a038c038e03a003a403a603ce03d0064e06500652065406940698069a06be06c006f30728072c072e0768076c076e078e0790089a089c089e08a008d008d208d408de08e008e20aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq453 r) rfl
  let h5 := pos h (eq454 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1130 r) rfl
  let h10 := pos h (eq1131 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq811 r) rfl
  let h18 := pos h (eq1102 r) rfl
  let h19 := pos h (eq1103 r) rfl
  let h20 := pos h (eq1104 r) rfl
  let h21 := pos h (eq1105 r) rfl
  let h22 := pos h (eq917 r) rfl
  let h23 := pos h (eq919 r) rfl
  let h24 := pos h (eq920 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq865 r) rfl
  let h27 := pos h (eq488 r) rfl
  let h28 := pos h (eq489 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq969 r) rfl
  let h31 := pos h (eq843 r) rfl
  let h32 := pos h (eq845 r) rfl
  let h33 := pos h (eq846 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq467 r) rfl
  let h36 := pos h (eq468 r) rfl
  let h37 := pos h (eq1136 r) rfl
  let h38 := pos h (eq1137 r) rfl
  let h39 := pos h (eq1138 r) rfl
  fourTest r.q 5 2 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_2_6_up r 5 h4 h5 h6 h7)
    (cut5_8_6_up r 2 h8 h9 h10)
    (cut5_6_z_8p r 6 h11 h12 h13)
    (cut2_5_z_6p r 5 h14 h15 h16 h17)
    (cut2_8_5_up r 2 h18 h19 h20 h21)
    (cut2_6_5_8p r h22 h23 h24)
    (cut8_5_z_up r 2 6 h25 h26)
    (cut8_2_z_up r 2 5 h27 h28)
    (cut8_6_z_up r 2 8 h29 h30)
    (cut6_5_8_up r 6 h31 h32 h33)
    (cut6_2_8_up r 5 h34 h35 h36)
    (cut6_8_z_up r 8 2 h37 h38 h39)

theorem seed15653 (r : Model) : Yes (asgn r) (seeds 15653) :=
  moveClause r 15653 (sparseMask 0x13d02f303860388038a038e03ce03d003e2064c064e0650065406c006d0089a089c089e08a008ce08d008d408f609090928092a092e095009520956096e0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq454 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq1128 r) rfl
  let h9 := pos h (eq1129 r) rfl
  let h10 := pos h (eq1131 r) rfl
  let h11 := pos h (eq1193 r) rfl
  let h12 := pos h (eq1194 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq811 r) rfl
  let h18 := pos h (eq1102 r) rfl
  let h19 := pos h (eq1103 r) rfl
  let h20 := pos h (eq1104 r) rfl
  let h21 := pos h (eq1105 r) rfl
  let h22 := pos h (eq1173 r) rfl
  let h23 := pos h (eq1174 r) rfl
  let h24 := pos h (eq1176 r) rfl
  let h25 := pos h (eq865 r) rfl
  let h26 := pos h (eq488 r) rfl
  let h27 := pos h (eq489 r) rfl
  let h28 := pos h (eq1208 r) rfl
  let h29 := pos h (eq873 r) rfl
  let h30 := pos h (eq498 r) rfl
  let h31 := pos h (eq1148 r) rfl
  fourTest r.q 5 2 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_9_up r 5 h4 h5 h6 h7)
    (cut5_8_9_up r 2 h8 h9 h10)
    (cut5_9_z_8p r 9 h11 h12 h13)
    (cut2_5_z_9p r 5 h14 h15 h16 h17)
    (cut2_8_5_up r 2 h18 h19 h20 h21)
    (cut2_9_5_8p r h22 h23 h24)
    (cut8_5_z_9p r 2 h25)
    (cut8_2_z_up r 2 5 h26 h27)
    (cut8_9_z_up r 2 8 h28)
    (cut9_5_z_up r 8 9 h29)
    (cut9_2_z_up r 8 5 h30)
    (cut9_8_z_up r 8 2 h31)

theorem seed15654 (r : Model) : Yes (asgn r) (seeds 15654) :=
  moveClause r 15654 (sparseMask 0x14102f303860388038a038c03ce03d0064c064e0650065206be089a089c089e08a008ce08d008d2097d09960998099c09b809ba09be09d00aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq454 r) rfl
  let h7 := pos h (eq455 r) rfl
  let h8 := pos h (eq1128 r) rfl
  let h9 := pos h (eq1129 r) rfl
  let h10 := pos h (eq1130 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1246 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq810 r) rfl
  let h18 := pos h (eq1102 r) rfl
  let h19 := pos h (eq1103 r) rfl
  let h20 := pos h (eq1104 r) rfl
  let h21 := pos h (eq1105 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1231 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq488 r) rfl
  let h27 := pos h (eq489 r) rfl
  let h28 := pos h (eq1257 r) rfl
  fourTest r.q 5 2 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_10_up r 5 h4 h5 h6 h7)
    (cut5_8_10_up r 2 h8 h9 h10)
    (cut5_10_z_8p r 10 h11 h12 h13)
    (cut2_5_z_10p r 5 h14 h15 h16 h17)
    (cut2_8_5_up r 2 h18 h19 h20 h21)
    (cut2_10_5_8p r h22 h23 h24)
    (cut8_5_z_10p r 2 h25)
    (cut8_2_z_up r 2 5 h26 h27)
    (cut8_10_z_up r 2 8 h28)
    (cut10_5_z_up r 8 10)
    (cut10_2_z_up r 8 5)
    (cut10_8_z_up r 8 2)

theorem seed15655 (r : Model) : Yes (asgn r) (seeds 15655) :=
  moveClause r 15655 (sparseMask 0x13102f30388038a038c038e03a003a203a603e2064e06500652065406940696069a06d006f90728072a072e0768076a076e079e0928092a092c092e095209540956095c095e09600aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq453 r) rfl
  let h5 := pos h (eq454 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq1194 r) rfl
  let h9 := pos h (eq1195 r) rfl
  let h10 := pos h (eq1196 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq811 r) rfl
  let h18 := pos h (eq1173 r) rfl
  let h19 := pos h (eq1174 r) rfl
  let h20 := pos h (eq1175 r) rfl
  let h21 := pos h (eq1176 r) rfl
  let h22 := pos h (eq917 r) rfl
  let h23 := pos h (eq918 r) rfl
  let h24 := pos h (eq920 r) rfl
  let h25 := pos h (eq873 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq976 r) rfl
  let h28 := pos h (eq843 r) rfl
  let h29 := pos h (eq844 r) rfl
  let h30 := pos h (eq846 r) rfl
  let h31 := pos h (eq465 r) rfl
  let h32 := pos h (eq466 r) rfl
  let h33 := pos h (eq468 r) rfl
  let h34 := pos h (eq1199 r) rfl
  let h35 := pos h (eq1200 r) rfl
  let h36 := pos h (eq1201 r) rfl
  fourTest r.q 5 2 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_2_6_up r 5 h4 h5 h6 h7)
    (cut5_9_6_up r 2 h8 h9 h10)
    (cut5_6_z_9p r 6 h11 h12 h13)
    (cut2_5_z_6p r 5 h14 h15 h16 h17)
    (cut2_9_5_up r 2 h18 h19 h20 h21)
    (cut2_6_5_9p r h22 h23 h24)
    (cut9_5_z_up r 2 6 h25)
    (cut9_2_z_up r 2 5 h26)
    (cut9_6_z_up r 2 9 h27)
    (cut6_5_9_up r 6 h28 h29 h30)
    (cut6_2_9_up r 5 h31 h32 h33)
    (cut6_9_z_up r 9 2 h34 h35 h36)

theorem seed15656 (r : Model) : Yes (asgn r) (seeds 15656) :=
  moveClause r 15656 (sparseMask 0x13502f30386038a038c038e03b803bc03e2064c06500652065406aa06ae06d007c107ec07ee07f208260828082c08560928092a092c092e095009540956096609680aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq454 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq1193 r) rfl
  let h9 := pos h (eq1195 r) rfl
  let h10 := pos h (eq1196 r) rfl
  let h11 := pos h (eq1044 r) rfl
  let h12 := pos h (eq1045 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq811 r) rfl
  let h18 := pos h (eq1173 r) rfl
  let h19 := pos h (eq1174 r) rfl
  let h20 := pos h (eq1175 r) rfl
  let h21 := pos h (eq1176 r) rfl
  let h22 := pos h (eq1015 r) rfl
  let h23 := pos h (eq1016 r) rfl
  let h24 := pos h (eq1018 r) rfl
  let h25 := pos h (eq873 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq856 r) rfl
  let h30 := pos h (eq477 r) rfl
  let h31 := pos h (eq479 r) rfl
  let h32 := pos h (eq1204 r) rfl
  let h33 := pos h (eq1205 r) rfl
  fourTest r.q 5 2 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_2_7_up r 5 h4 h5 h6 h7)
    (cut5_9_7_up r 2 h8 h9 h10)
    (cut5_7_z_9p r 7 h11 h12 h13)
    (cut2_5_z_7p r 5 h14 h15 h16 h17)
    (cut2_9_5_up r 2 h18 h19 h20 h21)
    (cut2_7_5_9p r h22 h23 h24)
    (cut9_5_z_up r 2 7 h25)
    (cut9_2_z_up r 2 5 h26)
    (cut9_7_z_up r 2 9 h27)
    (cut7_5_9_up r 7 h28 h29)
    (cut7_2_9_up r 5 h30 h31)
    (cut7_9_z_up r 9 2 h32 h33)

theorem seed15657 (r : Model) : Yes (asgn r) (seeds 15657) :=
  moveClause r 15657 (sparseMask 0x13902f303860388038c038e03d003e2064c064e0652065406c006d00873089a089c08a008ce08d008d408f60928092a092c092e095009520956096e0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq1193 r) rfl
  let h9 := pos h (eq1194 r) rfl
  let h10 := pos h (eq1196 r) rfl
  let h11 := pos h (eq1128 r) rfl
  let h12 := pos h (eq1129 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq811 r) rfl
  let h18 := pos h (eq1173 r) rfl
  let h19 := pos h (eq1174 r) rfl
  let h20 := pos h (eq1175 r) rfl
  let h21 := pos h (eq1176 r) rfl
  let h22 := pos h (eq1102 r) rfl
  let h23 := pos h (eq1103 r) rfl
  let h24 := pos h (eq1105 r) rfl
  let h25 := pos h (eq873 r) rfl
  let h26 := pos h (eq498 r) rfl
  let h27 := pos h (eq1148 r) rfl
  let h28 := pos h (eq865 r) rfl
  let h29 := pos h (eq489 r) rfl
  let h30 := pos h (eq1208 r) rfl
  fourTest r.q 5 2 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_2_8_up r 5 h4 h5 h6 h7)
    (cut5_9_8_up r 2 h8 h9 h10)
    (cut5_8_z_9p r 8 h11 h12 h13)
    (cut2_5_z_8p r 5 h14 h15 h16 h17)
    (cut2_9_5_up r 2 h18 h19 h20 h21)
    (cut2_8_5_9p r h22 h23 h24)
    (cut9_5_z_up r 2 8 h25)
    (cut9_2_z_up r 2 5 h26)
    (cut9_8_z_up r 2 9 h27)
    (cut8_5_9_up r 8 h28)
    (cut8_2_9_up r 5 h29)
    (cut8_9_z_up r 9 2 h30)

theorem seed15658 (r : Model) : Yes (asgn r) (seeds 15658) :=
  moveClause r 15658 (sparseMask 0x14102f303860388038a038c03e2064c064e065006520928092a092c092e095009520954098109960998099a09b809ba09bc0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq454 r) rfl
  let h7 := pos h (eq455 r) rfl
  let h8 := pos h (eq1193 r) rfl
  let h9 := pos h (eq1194 r) rfl
  let h10 := pos h (eq1195 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1246 r) rfl
  let h13 := pos h (eq1247 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq810 r) rfl
  let h18 := pos h (eq1173 r) rfl
  let h19 := pos h (eq1174 r) rfl
  let h20 := pos h (eq1175 r) rfl
  let h21 := pos h (eq1176 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq498 r) rfl
  fourTest r.q 5 2 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_2_10_up r 5 h4 h5 h6 h7)
    (cut5_9_10_up r 2 h8 h9 h10)
    (cut5_10_z_9p r 10 h11 h12 h13)
    (cut2_5_z_10p r 5 h14 h15 h16 h17)
    (cut2_9_5_up r 2 h18 h19 h20 h21)
    (cut2_10_5_9p r h22 h23 h24)
    (cut9_5_z_10p r 2)
    (cut9_2_z_up r 2 5 h25)
    (cut9_10_z_up r 2 9)
    (cut10_5_z_up r 9 10)
    (cut10_2_z_up r 9 5)
    (cut10_9_z_up r 9 2)

theorem seed15659 (r : Model) : Yes (asgn r) (seeds 15659) :=
  moveClause r 15659 (sparseMask 0x13102f30388038a038c038e03a003a203a4064e06500652065406940696069806ff0728072a072c0768076a076c09960998099a099c09ba09bc09be09c209c409c60ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq453 r) rfl
  let h5 := pos h (eq454 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq1246 r) rfl
  let h9 := pos h (eq1247 r) rfl
  let h10 := pos h (eq1248 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq951 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq811 r) rfl
  let h18 := pos h (eq1228 r) rfl
  let h19 := pos h (eq1229 r) rfl
  let h20 := pos h (eq1230 r) rfl
  let h21 := pos h (eq1231 r) rfl
  let h22 := pos h (eq917 r) rfl
  let h23 := pos h (eq918 r) rfl
  let h24 := pos h (eq919 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq465 r) rfl
  let h29 := pos h (eq466 r) rfl
  let h30 := pos h (eq467 r) rfl
  let h31 := pos h (eq1250 r) rfl
  let h32 := pos h (eq1251 r) rfl
  let h33 := pos h (eq1252 r) rfl
  fourTest r.q 5 2 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_2_6_up r 5 h4 h5 h6 h7)
    (cut5_10_6_up r 2 h8 h9 h10)
    (cut5_6_z_10p r 6 h11 h12 h13)
    (cut2_5_z_6p r 5 h14 h15 h16 h17)
    (cut2_10_5_up r 2 h18 h19 h20 h21)
    (cut2_6_5_10p r h22 h23 h24)
    (cut10_5_z_up r 2 6)
    (cut10_2_z_up r 2 5)
    (cut10_6_z_up r 2 10)
    (cut6_5_10_up r 6 h25 h26 h27)
    (cut6_2_10_up r 5 h28 h29 h30)
    (cut6_10_z_up r 10 2 h31 h32 h33)

theorem seed15660 (r : Model) : Yes (asgn r) (seeds 15660) :=
  moveClause r 15660 (sparseMask 0x13902f303860388038c038e03ce064c064e0652065406be0879089a089c089e08ce08d008d209960998099a099c09b809ba09be09d00ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq455 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq1245 r) rfl
  let h9 := pos h (eq1246 r) rfl
  let h10 := pos h (eq1248 r) rfl
  let h11 := pos h (eq1128 r) rfl
  let h12 := pos h (eq1129 r) rfl
  let h13 := pos h (eq1130 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq811 r) rfl
  let h18 := pos h (eq1228 r) rfl
  let h19 := pos h (eq1229 r) rfl
  let h20 := pos h (eq1230 r) rfl
  let h21 := pos h (eq1231 r) rfl
  let h22 := pos h (eq1102 r) rfl
  let h23 := pos h (eq1103 r) rfl
  let h24 := pos h (eq1104 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq488 r) rfl
  let h27 := pos h (eq1257 r) rfl
  fourTest r.q 5 2 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_2_8_up r 5 h4 h5 h6 h7)
    (cut5_10_8_up r 2 h8 h9 h10)
    (cut5_8_z_10p r 8 h11 h12 h13)
    (cut2_5_z_8p r 5 h14 h15 h16 h17)
    (cut2_10_5_up r 2 h18 h19 h20 h21)
    (cut2_8_5_10p r h22 h23 h24)
    (cut10_5_z_up r 2 8)
    (cut10_2_z_up r 2 5)
    (cut10_8_z_up r 2 10)
    (cut8_5_10_up r 8 h25)
    (cut8_2_10_up r 5 h26)
    (cut8_10_z_up r 10 2 h27)

theorem seed15661 (r : Model) : Yes (asgn r) (seeds 15661) :=
  moveClause r 15661 (sparseMask 0x13d02f303860388038a038e064c064e06500654090f0928092a092c09500952095409960998099a099c09b809ba09bc0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq379 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq452 r) rfl
  let h5 := pos h (eq453 r) rfl
  let h6 := pos h (eq454 r) rfl
  let h7 := pos h (eq456 r) rfl
  let h8 := pos h (eq1245 r) rfl
  let h9 := pos h (eq1246 r) rfl
  let h10 := pos h (eq1247 r) rfl
  let h11 := pos h (eq1193 r) rfl
  let h12 := pos h (eq1194 r) rfl
  let h13 := pos h (eq1195 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq809 r) rfl
  let h17 := pos h (eq811 r) rfl
  let h18 := pos h (eq1228 r) rfl
  let h19 := pos h (eq1229 r) rfl
  let h20 := pos h (eq1230 r) rfl
  let h21 := pos h (eq1231 r) rfl
  let h22 := pos h (eq1173 r) rfl
  let h23 := pos h (eq1174 r) rfl
  let h24 := pos h (eq1175 r) rfl
  fourTest r.q 5 2 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_2_9_up r 5 h4 h5 h6 h7)
    (cut5_10_9_up r 2 h8 h9 h10)
    (cut5_9_z_10p r 9 h11 h12 h13)
    (cut2_5_z_9p r 5 h14 h15 h16 h17)
    (cut2_10_5_up r 2 h18 h19 h20 h21)
    (cut2_9_5_10p r h22 h23 h24)
    (cut10_5_z_up r 2 9)
    (cut10_2_z_up r 2 5)
    (cut10_9_z_up r 2 10)
    (cut9_5_10_up r 9)
    (cut9_2_10_up r 5)
    (cut9_10_z_up r 10 2)

theorem seed15662 (r : Model) : Yes (asgn r) (seeds 15662) :=
  moveClause r 15662 (sparseMask 0xcc00d000d400d800dc01310138013c01400144016001640168016c0401040a04100416041c0422049004920494049604a804aa04ac04ae06120618061e062406660668066a066c069406960698069a06ea06f006f606fc0702073e0740074207440768076a076c076e09e90bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq585 r) rfl
  let h5 := pos h (eq586 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq157 r) rfl
  let h9 := pos h (eq159 r) rfl
  let h10 := pos h (eq161 r) rfl
  let h11 := pos h (eq163 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq820 r) rfl
  let h17 := pos h (eq821 r) rfl
  let h18 := pos h (eq822 r) rfl
  let h19 := pos h (eq823 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq105 r) rfl
  let h22 := pos h (eq107 r) rfl
  let h23 := pos h (eq109 r) rfl
  let h24 := pos h (eq111 r) rfl
  let h25 := pos h (eq928 r) rfl
  let h26 := pos h (eq929 r) rfl
  let h27 := pos h (eq930 r) rfl
  let h28 := pos h (eq931 r) rfl
  let h29 := pos h (eq778 r) rfl
  let h30 := pos h (eq781 r) rfl
  let h31 := pos h (eq784 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq518 r) rfl
  let h34 := pos h (eq521 r) rfl
  let h35 := pos h (eq524 r) rfl
  let h36 := pos h (eq527 r) rfl
  let h37 := pos h (eq530 r) rfl
  let h38 := pos h (eq886 r) rfl
  let h39 := pos h (eq889 r) rfl
  let h40 := pos h (eq892 r) rfl
  let h41 := pos h (eq895 r) rfl
  let h42 := pos h (eq898 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq597 r) rfl
  let h48 := pos h (eq598 r) rfl
  let h49 := pos h (eq599 r) rfl
  let h50 := pos h (eq600 r) rfl
  let h51 := pos h (eq177 r) rfl
  let h52 := pos h (eq179 r) rfl
  let h53 := pos h (eq181 r) rfl
  let h54 := pos h (eq183 r) rfl
  fourTest r.q 5 3 0 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_6_up r 5 h4 h5 h6 h7)
    (cut5_0_6_up r 3 h8 h9 h10 h11)
    (cut5_6_z_up r 6 0 h12 h13 h14 h15)
    (cut3_5_z_6p r 5 h16 h17 h18 h19)
    (cut3_0_5_up r 3 h20 h21 h22 h23 h24)
    (cut3_6_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_6p r 3 h29 h30 h31 h32)
    (cut0_3_z_5p r 3 h33 h34 h35 h36 h37)
    (cut0_6_z_up r 3 0 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 0 6 h43 h44 h45 h46)
    (cut6_3_z_up r 0 5 h47 h48 h49 h50)
    (cut6_0_z_up r 0 3 h51 h52 h53 h54)

theorem seed15663 (r : Model) : Yes (asgn r) (seeds 15663) :=
  moveClause r 15663 (sparseMask 0xcc00d000d400d800dc01340135013c014001440186018a018e0401040a04100416041c0422048e04920494049604c004c204c4060c0618061e062406640668066a066c06aa06ac06ae07b407b807be07c407ca080008020804080608260828082a082c09e90c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq586 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq155 r) rfl
  let h9 := pos h (eq159 r) rfl
  let h10 := pos h (eq161 r) rfl
  let h11 := pos h (eq163 r) rfl
  let h12 := pos h (eq1044 r) rfl
  let h13 := pos h (eq1045 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq819 r) rfl
  let h17 := pos h (eq821 r) rfl
  let h18 := pos h (eq822 r) rfl
  let h19 := pos h (eq823 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq105 r) rfl
  let h22 := pos h (eq107 r) rfl
  let h23 := pos h (eq109 r) rfl
  let h24 := pos h (eq111 r) rfl
  let h25 := pos h (eq1025 r) rfl
  let h26 := pos h (eq1026 r) rfl
  let h27 := pos h (eq1027 r) rfl
  let h28 := pos h (eq1028 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq781 r) rfl
  let h31 := pos h (eq784 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq518 r) rfl
  let h34 := pos h (eq521 r) rfl
  let h35 := pos h (eq524 r) rfl
  let h36 := pos h (eq527 r) rfl
  let h37 := pos h (eq530 r) rfl
  let h38 := pos h (eq987 r) rfl
  let h39 := pos h (eq989 r) rfl
  let h40 := pos h (eq992 r) rfl
  let h41 := pos h (eq995 r) rfl
  let h42 := pos h (eq998 r) rfl
  let h43 := pos h (eq854 r) rfl
  let h44 := pos h (eq855 r) rfl
  let h45 := pos h (eq856 r) rfl
  let h46 := pos h (eq609 r) rfl
  let h47 := pos h (eq610 r) rfl
  let h48 := pos h (eq611 r) rfl
  let h49 := pos h (eq196 r) rfl
  let h50 := pos h (eq198 r) rfl
  let h51 := pos h (eq200 r) rfl
  fourTest r.q 5 3 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_7_up r 5 h4 h5 h6 h7)
    (cut5_0_7_up r 3 h8 h9 h10 h11)
    (cut5_7_z_up r 7 0 h12 h13 h14 h15)
    (cut3_5_z_7p r 5 h16 h17 h18 h19)
    (cut3_0_5_up r 3 h20 h21 h22 h23 h24)
    (cut3_7_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_7p r 3 h29 h30 h31 h32)
    (cut0_3_z_5p r 3 h33 h34 h35 h36 h37)
    (cut0_7_z_up r 3 0 h38 h39 h40 h41 h42)
    (cut7_5_z_up r 0 7 h43 h44 h45)
    (cut7_3_z_up r 0 5 h46 h47 h48)
    (cut7_0_z_up r 0 3 h49 h50 h51)

theorem seed15664 (r : Model) : Yes (asgn r) (seeds 15664) :=
  moveClause r 15664 (sparseMask 0xcc00d000d400d800dc0134013801390140014401a601aa0401040a04100416041c0422048e04900494049604d604d8060c0612061e062406640666066a066c06be06c00868086c08700876087c08ac08ae08b008b208ce08d008d208d409e90c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq155 r) rfl
  let h9 := pos h (eq157 r) rfl
  let h10 := pos h (eq161 r) rfl
  let h11 := pos h (eq163 r) rfl
  let h12 := pos h (eq1128 r) rfl
  let h13 := pos h (eq1129 r) rfl
  let h14 := pos h (eq1130 r) rfl
  let h15 := pos h (eq1131 r) rfl
  let h16 := pos h (eq819 r) rfl
  let h17 := pos h (eq820 r) rfl
  let h18 := pos h (eq822 r) rfl
  let h19 := pos h (eq823 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq105 r) rfl
  let h22 := pos h (eq107 r) rfl
  let h23 := pos h (eq109 r) rfl
  let h24 := pos h (eq111 r) rfl
  let h25 := pos h (eq1111 r) rfl
  let h26 := pos h (eq1112 r) rfl
  let h27 := pos h (eq1113 r) rfl
  let h28 := pos h (eq1114 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq778 r) rfl
  let h31 := pos h (eq784 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq518 r) rfl
  let h34 := pos h (eq521 r) rfl
  let h35 := pos h (eq524 r) rfl
  let h36 := pos h (eq527 r) rfl
  let h37 := pos h (eq530 r) rfl
  let h38 := pos h (eq1077 r) rfl
  let h39 := pos h (eq1079 r) rfl
  let h40 := pos h (eq1081 r) rfl
  let h41 := pos h (eq1084 r) rfl
  let h42 := pos h (eq1087 r) rfl
  let h43 := pos h (eq864 r) rfl
  let h44 := pos h (eq865 r) rfl
  let h45 := pos h (eq620 r) rfl
  let h46 := pos h (eq621 r) rfl
  let h47 := pos h (eq212 r) rfl
  let h48 := pos h (eq214 r) rfl
  fourTest r.q 5 3 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_8_up r 5 h4 h5 h6 h7)
    (cut5_0_8_up r 3 h8 h9 h10 h11)
    (cut5_8_z_up r 8 0 h12 h13 h14 h15)
    (cut3_5_z_8p r 5 h16 h17 h18 h19)
    (cut3_0_5_up r 3 h20 h21 h22 h23 h24)
    (cut3_8_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_8p r 3 h29 h30 h31 h32)
    (cut0_3_z_5p r 3 h33 h34 h35 h36 h37)
    (cut0_8_z_up r 3 0 h38 h39 h40 h41 h42)
    (cut8_5_z_up r 0 8 h43 h44)
    (cut8_3_z_up r 0 5 h45 h46)
    (cut8_0_z_up r 0 3 h47 h48)

theorem seed15665 (r : Model) : Yes (asgn r) (seeds 15665) :=
  moveClause r 15665 (sparseMask 0xcc00d000d400d800dc01340138013c013d014401c00401040a04100416041c0422048e04900492049604ea060c061206180624066406660668066c06d0090009040908090c091209360938093a093c095009520954095609e90c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq586 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq155 r) rfl
  let h9 := pos h (eq157 r) rfl
  let h10 := pos h (eq159 r) rfl
  let h11 := pos h (eq163 r) rfl
  let h12 := pos h (eq1193 r) rfl
  let h13 := pos h (eq1194 r) rfl
  let h14 := pos h (eq1195 r) rfl
  let h15 := pos h (eq1196 r) rfl
  let h16 := pos h (eq819 r) rfl
  let h17 := pos h (eq820 r) rfl
  let h18 := pos h (eq821 r) rfl
  let h19 := pos h (eq823 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq105 r) rfl
  let h22 := pos h (eq107 r) rfl
  let h23 := pos h (eq109 r) rfl
  let h24 := pos h (eq111 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq778 r) rfl
  let h31 := pos h (eq781 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq518 r) rfl
  let h34 := pos h (eq521 r) rfl
  let h35 := pos h (eq524 r) rfl
  let h36 := pos h (eq527 r) rfl
  let h37 := pos h (eq530 r) rfl
  let h38 := pos h (eq1153 r) rfl
  let h39 := pos h (eq1155 r) rfl
  let h40 := pos h (eq1157 r) rfl
  let h41 := pos h (eq1159 r) rfl
  let h42 := pos h (eq1162 r) rfl
  let h43 := pos h (eq873 r) rfl
  let h44 := pos h (eq630 r) rfl
  let h45 := pos h (eq225 r) rfl
  fourTest r.q 5 3 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_9_up r 5 h4 h5 h6 h7)
    (cut5_0_9_up r 3 h8 h9 h10 h11)
    (cut5_9_z_up r 9 0 h12 h13 h14 h15)
    (cut3_5_z_9p r 5 h16 h17 h18 h19)
    (cut3_0_5_up r 3 h20 h21 h22 h23 h24)
    (cut3_9_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_9p r 3 h29 h30 h31 h32)
    (cut0_3_z_5p r 3 h33 h34 h35 h36 h37)
    (cut0_9_z_up r 3 0 h38 h39 h40 h41 h42)
    (cut9_5_z_up r 0 9 h43)
    (cut9_3_z_up r 0 5 h44)
    (cut9_0_z_up r 0 3 h45)

theorem seed15666 (r : Model) : Yes (asgn r) (seeds 15666) :=
  moveClause r 15666 (sparseMask 0xcc00d000d400d800dc01340138013c014001410401040a04100416041c0422048e049004920494060c06120618061e066406660668066a09740978097c0980098409a209a409a609a809b809ba09bc09be09e90ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq586 r) rfl
  let h7 := pos h (eq587 r) rfl
  let h8 := pos h (eq155 r) rfl
  let h9 := pos h (eq157 r) rfl
  let h10 := pos h (eq159 r) rfl
  let h11 := pos h (eq161 r) rfl
  let h12 := pos h (eq1245 r) rfl
  let h13 := pos h (eq1246 r) rfl
  let h14 := pos h (eq1247 r) rfl
  let h15 := pos h (eq1248 r) rfl
  let h16 := pos h (eq819 r) rfl
  let h17 := pos h (eq820 r) rfl
  let h18 := pos h (eq821 r) rfl
  let h19 := pos h (eq822 r) rfl
  let h20 := pos h (eq103 r) rfl
  let h21 := pos h (eq105 r) rfl
  let h22 := pos h (eq107 r) rfl
  let h23 := pos h (eq109 r) rfl
  let h24 := pos h (eq111 r) rfl
  let h25 := pos h (eq1234 r) rfl
  let h26 := pos h (eq1235 r) rfl
  let h27 := pos h (eq1236 r) rfl
  let h28 := pos h (eq1237 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq778 r) rfl
  let h31 := pos h (eq781 r) rfl
  let h32 := pos h (eq784 r) rfl
  let h33 := pos h (eq518 r) rfl
  let h34 := pos h (eq521 r) rfl
  let h35 := pos h (eq524 r) rfl
  let h36 := pos h (eq527 r) rfl
  let h37 := pos h (eq530 r) rfl
  let h38 := pos h (eq1211 r) rfl
  let h39 := pos h (eq1213 r) rfl
  let h40 := pos h (eq1215 r) rfl
  let h41 := pos h (eq1217 r) rfl
  let h42 := pos h (eq1219 r) rfl
  fourTest r.q 5 3 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_10_up r 5 h4 h5 h6 h7)
    (cut5_0_10_up r 3 h8 h9 h10 h11)
    (cut5_10_z_up r 10 0 h12 h13 h14 h15)
    (cut3_5_z_10p r 5 h16 h17 h18 h19)
    (cut3_0_5_up r 3 h20 h21 h22 h23 h24)
    (cut3_10_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_10p r 3 h29 h30 h31 h32)
    (cut0_3_z_5p r 3 h33 h34 h35 h36 h37)
    (cut0_10_z_up r 3 0 h38 h39 h40 h41 h42)
    (cut10_5_z_up r 0 10)
    (cut10_3_z_up r 0 5)
    (cut10_0_z_up r 0 3)

theorem seed15667 (r : Model) : Yes (asgn r) (seeds 15667) :=
  moveClause r 15667 (sparseMask 0x131023c023e024002420244027a027c027e02800292029402960298040104360438043a043c043e049004920494049604a804aa04ac04ae06360638063a063c06660668066a066c069406960698069a07100712071407160718073e0740074207440768076a076c076e0a2b0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq585 r) rfl
  let h5 := pos h (eq586 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq318 r) rfl
  let h9 := pos h (eq319 r) rfl
  let h10 := pos h (eq320 r) rfl
  let h11 := pos h (eq321 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq820 r) rfl
  let h17 := pos h (eq821 r) rfl
  let h18 := pos h (eq822 r) rfl
  let h19 := pos h (eq823 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq289 r) rfl
  let h23 := pos h (eq290 r) rfl
  let h24 := pos h (eq291 r) rfl
  let h25 := pos h (eq928 r) rfl
  let h26 := pos h (eq929 r) rfl
  let h27 := pos h (eq930 r) rfl
  let h28 := pos h (eq931 r) rfl
  let h29 := pos h (eq796 r) rfl
  let h30 := pos h (eq797 r) rfl
  let h31 := pos h (eq798 r) rfl
  let h32 := pos h (eq799 r) rfl
  let h33 := pos h (eq540 r) rfl
  let h34 := pos h (eq541 r) rfl
  let h35 := pos h (eq542 r) rfl
  let h36 := pos h (eq543 r) rfl
  let h37 := pos h (eq544 r) rfl
  let h38 := pos h (eq905 r) rfl
  let h39 := pos h (eq906 r) rfl
  let h40 := pos h (eq907 r) rfl
  let h41 := pos h (eq908 r) rfl
  let h42 := pos h (eq909 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq597 r) rfl
  let h48 := pos h (eq598 r) rfl
  let h49 := pos h (eq599 r) rfl
  let h50 := pos h (eq600 r) rfl
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  fourTest r.q 5 3 1 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_6_up r 5 h4 h5 h6 h7)
    (cut5_1_6_up r 3 h8 h9 h10 h11)
    (cut5_6_z_up r 6 1 h12 h13 h14 h15)
    (cut3_5_z_6p r 5 h16 h17 h18 h19)
    (cut3_1_5_up r 3 h20 h21 h22 h23 h24)
    (cut3_6_5_up r 1 h25 h26 h27 h28)
    (cut1_5_z_6p r 3 h29 h30 h31 h32)
    (cut1_3_z_5p r 3 h33 h34 h35 h36 h37)
    (cut1_6_z_up r 3 1 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 1 6 h43 h44 h45 h46)
    (cut6_3_z_up r 1 5 h47 h48 h49 h50)
    (cut6_1_z_up r 1 3 h51 h52 h53 h54)

theorem seed15668 (r : Model) : Yes (asgn r) (seeds 15668) :=
  moveClause r 15668 (sparseMask 0x135023c023e0240024202440278027c027e028002aa02ac02ae040104360438043a043c043e048e04920494049604c004c204c406340638063a063c06640668066a066c06aa06ac06ae07d607d807da07dc07de080008020804080608260828082a082c0a370ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq586 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq317 r) rfl
  let h9 := pos h (eq319 r) rfl
  let h10 := pos h (eq320 r) rfl
  let h11 := pos h (eq321 r) rfl
  let h12 := pos h (eq1044 r) rfl
  let h13 := pos h (eq1045 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq819 r) rfl
  let h17 := pos h (eq821 r) rfl
  let h18 := pos h (eq822 r) rfl
  let h19 := pos h (eq823 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq289 r) rfl
  let h23 := pos h (eq290 r) rfl
  let h24 := pos h (eq291 r) rfl
  let h25 := pos h (eq1025 r) rfl
  let h26 := pos h (eq1026 r) rfl
  let h27 := pos h (eq1027 r) rfl
  let h28 := pos h (eq1028 r) rfl
  let h29 := pos h (eq795 r) rfl
  let h30 := pos h (eq797 r) rfl
  let h31 := pos h (eq798 r) rfl
  let h32 := pos h (eq799 r) rfl
  let h33 := pos h (eq540 r) rfl
  let h34 := pos h (eq541 r) rfl
  let h35 := pos h (eq542 r) rfl
  let h36 := pos h (eq543 r) rfl
  let h37 := pos h (eq544 r) rfl
  let h38 := pos h (eq1004 r) rfl
  let h39 := pos h (eq1005 r) rfl
  let h40 := pos h (eq1006 r) rfl
  let h41 := pos h (eq1007 r) rfl
  let h42 := pos h (eq1008 r) rfl
  let h43 := pos h (eq854 r) rfl
  let h44 := pos h (eq855 r) rfl
  let h45 := pos h (eq856 r) rfl
  let h46 := pos h (eq609 r) rfl
  let h47 := pos h (eq610 r) rfl
  let h48 := pos h (eq611 r) rfl
  let h49 := pos h (eq342 r) rfl
  let h50 := pos h (eq343 r) rfl
  let h51 := pos h (eq344 r) rfl
  fourTest r.q 5 3 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_7_up r 5 h4 h5 h6 h7)
    (cut5_1_7_up r 3 h8 h9 h10 h11)
    (cut5_7_z_up r 7 1 h12 h13 h14 h15)
    (cut3_5_z_7p r 5 h16 h17 h18 h19)
    (cut3_1_5_up r 3 h20 h21 h22 h23 h24)
    (cut3_7_5_up r 1 h25 h26 h27 h28)
    (cut1_5_z_7p r 3 h29 h30 h31 h32)
    (cut1_3_z_5p r 3 h33 h34 h35 h36 h37)
    (cut1_7_z_up r 3 1 h38 h39 h40 h41 h42)
    (cut7_5_z_up r 1 7 h43 h44 h45)
    (cut7_3_z_up r 1 5 h46 h47 h48)
    (cut7_1_z_up r 1 3 h49 h50 h51)

theorem seed15669 (r : Model) : Yes (asgn r) (seeds 15669) :=
  moveClause r 15669 (sparseMask 0x139023c023e0240024202440278027a027e028002c002c2040104360438043a043c043e048e04900494049604d604d806340636063a063c06640666066a066c06be06c008860888088a088c088e08ac08ae08b008b208ce08d008d208d40a410ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq317 r) rfl
  let h9 := pos h (eq318 r) rfl
  let h10 := pos h (eq320 r) rfl
  let h11 := pos h (eq321 r) rfl
  let h12 := pos h (eq1128 r) rfl
  let h13 := pos h (eq1129 r) rfl
  let h14 := pos h (eq1130 r) rfl
  let h15 := pos h (eq1131 r) rfl
  let h16 := pos h (eq819 r) rfl
  let h17 := pos h (eq820 r) rfl
  let h18 := pos h (eq822 r) rfl
  let h19 := pos h (eq823 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq289 r) rfl
  let h23 := pos h (eq290 r) rfl
  let h24 := pos h (eq291 r) rfl
  let h25 := pos h (eq1111 r) rfl
  let h26 := pos h (eq1112 r) rfl
  let h27 := pos h (eq1113 r) rfl
  let h28 := pos h (eq1114 r) rfl
  let h29 := pos h (eq795 r) rfl
  let h30 := pos h (eq796 r) rfl
  let h31 := pos h (eq798 r) rfl
  let h32 := pos h (eq799 r) rfl
  let h33 := pos h (eq540 r) rfl
  let h34 := pos h (eq541 r) rfl
  let h35 := pos h (eq542 r) rfl
  let h36 := pos h (eq543 r) rfl
  let h37 := pos h (eq544 r) rfl
  let h38 := pos h (eq1092 r) rfl
  let h39 := pos h (eq1093 r) rfl
  let h40 := pos h (eq1094 r) rfl
  let h41 := pos h (eq1095 r) rfl
  let h42 := pos h (eq1096 r) rfl
  let h43 := pos h (eq864 r) rfl
  let h44 := pos h (eq865 r) rfl
  let h45 := pos h (eq620 r) rfl
  let h46 := pos h (eq621 r) rfl
  let h47 := pos h (eq353 r) rfl
  let h48 := pos h (eq354 r) rfl
  fourTest r.q 5 3 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_8_up r 5 h4 h5 h6 h7)
    (cut5_1_8_up r 3 h8 h9 h10 h11)
    (cut5_8_z_up r 8 1 h12 h13 h14 h15)
    (cut3_5_z_8p r 5 h16 h17 h18 h19)
    (cut3_1_5_up r 3 h20 h21 h22 h23 h24)
    (cut3_8_5_up r 1 h25 h26 h27 h28)
    (cut1_5_z_8p r 3 h29 h30 h31 h32)
    (cut1_3_z_5p r 3 h33 h34 h35 h36 h37)
    (cut1_8_z_up r 3 1 h38 h39 h40 h41 h42)
    (cut8_5_z_up r 1 8 h43 h44)
    (cut8_3_z_up r 1 5 h45 h46)
    (cut8_1_z_up r 1 3 h47 h48)

theorem seed15670 (r : Model) : Yes (asgn r) (seeds 15670) :=
  moveClause r 15670 (sparseMask 0x13d023c023e0240024202440278027a027c028002d4040104360438043a043c043e048e04900492049604ea063406360638063c066406660668066c06d00918091a091c091e092009360938093a093c09500952095409560a490ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq586 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq317 r) rfl
  let h9 := pos h (eq318 r) rfl
  let h10 := pos h (eq319 r) rfl
  let h11 := pos h (eq321 r) rfl
  let h12 := pos h (eq1193 r) rfl
  let h13 := pos h (eq1194 r) rfl
  let h14 := pos h (eq1195 r) rfl
  let h15 := pos h (eq1196 r) rfl
  let h16 := pos h (eq819 r) rfl
  let h17 := pos h (eq820 r) rfl
  let h18 := pos h (eq821 r) rfl
  let h19 := pos h (eq823 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq289 r) rfl
  let h23 := pos h (eq290 r) rfl
  let h24 := pos h (eq291 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq795 r) rfl
  let h30 := pos h (eq796 r) rfl
  let h31 := pos h (eq797 r) rfl
  let h32 := pos h (eq799 r) rfl
  let h33 := pos h (eq540 r) rfl
  let h34 := pos h (eq541 r) rfl
  let h35 := pos h (eq542 r) rfl
  let h36 := pos h (eq543 r) rfl
  let h37 := pos h (eq544 r) rfl
  let h38 := pos h (eq1165 r) rfl
  let h39 := pos h (eq1166 r) rfl
  let h40 := pos h (eq1167 r) rfl
  let h41 := pos h (eq1168 r) rfl
  let h42 := pos h (eq1169 r) rfl
  let h43 := pos h (eq873 r) rfl
  let h44 := pos h (eq630 r) rfl
  let h45 := pos h (eq363 r) rfl
  fourTest r.q 5 3 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_9_up r 5 h4 h5 h6 h7)
    (cut5_1_9_up r 3 h8 h9 h10 h11)
    (cut5_9_z_up r 9 1 h12 h13 h14 h15)
    (cut3_5_z_9p r 5 h16 h17 h18 h19)
    (cut3_1_5_up r 3 h20 h21 h22 h23 h24)
    (cut3_9_5_up r 1 h25 h26 h27 h28)
    (cut1_5_z_9p r 3 h29 h30 h31 h32)
    (cut1_3_z_5p r 3 h33 h34 h35 h36 h37)
    (cut1_9_z_up r 3 1 h38 h39 h40 h41 h42)
    (cut9_5_z_up r 1 9 h43)
    (cut9_3_z_up r 1 5 h44)
    (cut9_1_z_up r 1 3 h45)

theorem seed15671 (r : Model) : Yes (asgn r) (seeds 15671) :=
  moveClause r 15671 (sparseMask 0x141023c023e0240024202440278027a027c027e040104360438043a043c043e048e049004920494063406360638063a066406660668066a0988098a098c098e099009a209a409a609a809b809ba09bc09be0a4d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq586 r) rfl
  let h7 := pos h (eq587 r) rfl
  let h8 := pos h (eq317 r) rfl
  let h9 := pos h (eq318 r) rfl
  let h10 := pos h (eq319 r) rfl
  let h11 := pos h (eq320 r) rfl
  let h12 := pos h (eq1245 r) rfl
  let h13 := pos h (eq1246 r) rfl
  let h14 := pos h (eq1247 r) rfl
  let h15 := pos h (eq1248 r) rfl
  let h16 := pos h (eq819 r) rfl
  let h17 := pos h (eq820 r) rfl
  let h18 := pos h (eq821 r) rfl
  let h19 := pos h (eq822 r) rfl
  let h20 := pos h (eq287 r) rfl
  let h21 := pos h (eq288 r) rfl
  let h22 := pos h (eq289 r) rfl
  let h23 := pos h (eq290 r) rfl
  let h24 := pos h (eq291 r) rfl
  let h25 := pos h (eq1234 r) rfl
  let h26 := pos h (eq1235 r) rfl
  let h27 := pos h (eq1236 r) rfl
  let h28 := pos h (eq1237 r) rfl
  let h29 := pos h (eq795 r) rfl
  let h30 := pos h (eq796 r) rfl
  let h31 := pos h (eq797 r) rfl
  let h32 := pos h (eq798 r) rfl
  let h33 := pos h (eq540 r) rfl
  let h34 := pos h (eq541 r) rfl
  let h35 := pos h (eq542 r) rfl
  let h36 := pos h (eq543 r) rfl
  let h37 := pos h (eq544 r) rfl
  let h38 := pos h (eq1221 r) rfl
  let h39 := pos h (eq1222 r) rfl
  let h40 := pos h (eq1223 r) rfl
  let h41 := pos h (eq1224 r) rfl
  let h42 := pos h (eq1225 r) rfl
  fourTest r.q 5 3 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_10_up r 5 h4 h5 h6 h7)
    (cut5_1_10_up r 3 h8 h9 h10 h11)
    (cut5_10_z_up r 10 1 h12 h13 h14 h15)
    (cut3_5_z_10p r 5 h16 h17 h18 h19)
    (cut3_1_5_up r 3 h20 h21 h22 h23 h24)
    (cut3_10_5_up r 1 h25 h26 h27 h28)
    (cut1_5_z_10p r 3 h29 h30 h31 h32)
    (cut1_3_z_5p r 3 h33 h34 h35 h36 h37)
    (cut1_10_z_up r 3 1 h38 h39 h40 h41 h42)
    (cut10_5_z_up r 1 10)
    (cut10_3_z_up r 1 5)
    (cut10_1_z_up r 1 3)

theorem seed15672 (r : Model) : Yes (asgn r) (seeds 15672) :=
  moveClause r 15672 (sparseMask 0x131034a034c034e035003520388038a038c038e03a003a203a403a604010452045404560458045a049004920494049604a804aa04ac04ae064e06500652065406660668066a066c069406960698069a07260728072a072c072e073e0740074207440768076a076c076e0a970ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq585 r) rfl
  let h5 := pos h (eq586 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq453 r) rfl
  let h9 := pos h (eq454 r) rfl
  let h10 := pos h (eq455 r) rfl
  let h11 := pos h (eq456 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq820 r) rfl
  let h17 := pos h (eq821 r) rfl
  let h18 := pos h (eq822 r) rfl
  let h19 := pos h (eq823 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq424 r) rfl
  let h23 := pos h (eq425 r) rfl
  let h24 := pos h (eq426 r) rfl
  let h25 := pos h (eq928 r) rfl
  let h26 := pos h (eq929 r) rfl
  let h27 := pos h (eq930 r) rfl
  let h28 := pos h (eq931 r) rfl
  let h29 := pos h (eq808 r) rfl
  let h30 := pos h (eq809 r) rfl
  let h31 := pos h (eq810 r) rfl
  let h32 := pos h (eq811 r) rfl
  let h33 := pos h (eq554 r) rfl
  let h34 := pos h (eq555 r) rfl
  let h35 := pos h (eq556 r) rfl
  let h36 := pos h (eq557 r) rfl
  let h37 := pos h (eq558 r) rfl
  let h38 := pos h (eq916 r) rfl
  let h39 := pos h (eq917 r) rfl
  let h40 := pos h (eq918 r) rfl
  let h41 := pos h (eq919 r) rfl
  let h42 := pos h (eq920 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq597 r) rfl
  let h48 := pos h (eq598 r) rfl
  let h49 := pos h (eq599 r) rfl
  let h50 := pos h (eq600 r) rfl
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  fourTest r.q 5 3 2 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_6_up r 5 h4 h5 h6 h7)
    (cut5_2_6_up r 3 h8 h9 h10 h11)
    (cut5_6_z_up r 6 2 h12 h13 h14 h15)
    (cut3_5_z_6p r 5 h16 h17 h18 h19)
    (cut3_2_5_up r 3 h20 h21 h22 h23 h24)
    (cut3_6_5_up r 2 h25 h26 h27 h28)
    (cut2_5_z_6p r 3 h29 h30 h31 h32)
    (cut2_3_z_5p r 3 h33 h34 h35 h36 h37)
    (cut2_6_z_up r 3 2 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 2 6 h43 h44 h45 h46)
    (cut6_3_z_up r 2 5 h47 h48 h49 h50)
    (cut6_2_z_up r 2 3 h51 h52 h53 h54)

theorem seed15673 (r : Model) : Yes (asgn r) (seeds 15673) :=
  moveClause r 15673 (sparseMask 0x139034a034c034e0350035203860388038c038e03ce03d004010452045404560458045a048e04900494049604d604d8064c064e0652065406640666066a066c06be06c00898089a089c089e08a008ac08ae08b008b208ce08d008d208d40aa90ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq452 r) rfl
  let h9 := pos h (eq453 r) rfl
  let h10 := pos h (eq455 r) rfl
  let h11 := pos h (eq456 r) rfl
  let h12 := pos h (eq1128 r) rfl
  let h13 := pos h (eq1129 r) rfl
  let h14 := pos h (eq1130 r) rfl
  let h15 := pos h (eq1131 r) rfl
  let h16 := pos h (eq819 r) rfl
  let h17 := pos h (eq820 r) rfl
  let h18 := pos h (eq822 r) rfl
  let h19 := pos h (eq823 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq424 r) rfl
  let h23 := pos h (eq425 r) rfl
  let h24 := pos h (eq426 r) rfl
  let h25 := pos h (eq1111 r) rfl
  let h26 := pos h (eq1112 r) rfl
  let h27 := pos h (eq1113 r) rfl
  let h28 := pos h (eq1114 r) rfl
  let h29 := pos h (eq807 r) rfl
  let h30 := pos h (eq808 r) rfl
  let h31 := pos h (eq810 r) rfl
  let h32 := pos h (eq811 r) rfl
  let h33 := pos h (eq554 r) rfl
  let h34 := pos h (eq555 r) rfl
  let h35 := pos h (eq556 r) rfl
  let h36 := pos h (eq557 r) rfl
  let h37 := pos h (eq558 r) rfl
  let h38 := pos h (eq1101 r) rfl
  let h39 := pos h (eq1102 r) rfl
  let h40 := pos h (eq1103 r) rfl
  let h41 := pos h (eq1104 r) rfl
  let h42 := pos h (eq1105 r) rfl
  let h43 := pos h (eq864 r) rfl
  let h44 := pos h (eq865 r) rfl
  let h45 := pos h (eq620 r) rfl
  let h46 := pos h (eq621 r) rfl
  let h47 := pos h (eq488 r) rfl
  let h48 := pos h (eq489 r) rfl
  fourTest r.q 5 3 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_8_up r 5 h4 h5 h6 h7)
    (cut5_2_8_up r 3 h8 h9 h10 h11)
    (cut5_8_z_up r 8 2 h12 h13 h14 h15)
    (cut3_5_z_8p r 5 h16 h17 h18 h19)
    (cut3_2_5_up r 3 h20 h21 h22 h23 h24)
    (cut3_8_5_up r 2 h25 h26 h27 h28)
    (cut2_5_z_8p r 3 h29 h30 h31 h32)
    (cut2_3_z_5p r 3 h33 h34 h35 h36 h37)
    (cut2_8_z_up r 3 2 h38 h39 h40 h41 h42)
    (cut8_5_z_up r 2 8 h43 h44)
    (cut8_3_z_up r 2 5 h45 h46)
    (cut8_2_z_up r 2 3 h47 h48)

theorem seed15674 (r : Model) : Yes (asgn r) (seeds 15674) :=
  moveClause r 15674 (sparseMask 0x13d034a034c034e0350035203860388038a038e03e204010452045404560458045a048e04900492049604ea064c064e06500654066406660668066c06d009260928092a092c092e09360938093a093c09500952095409560aaf0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq586 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq452 r) rfl
  let h9 := pos h (eq453 r) rfl
  let h10 := pos h (eq454 r) rfl
  let h11 := pos h (eq456 r) rfl
  let h12 := pos h (eq1193 r) rfl
  let h13 := pos h (eq1194 r) rfl
  let h14 := pos h (eq1195 r) rfl
  let h15 := pos h (eq1196 r) rfl
  let h16 := pos h (eq819 r) rfl
  let h17 := pos h (eq820 r) rfl
  let h18 := pos h (eq821 r) rfl
  let h19 := pos h (eq823 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq424 r) rfl
  let h23 := pos h (eq425 r) rfl
  let h24 := pos h (eq426 r) rfl
  let h25 := pos h (eq1180 r) rfl
  let h26 := pos h (eq1181 r) rfl
  let h27 := pos h (eq1182 r) rfl
  let h28 := pos h (eq1183 r) rfl
  let h29 := pos h (eq807 r) rfl
  let h30 := pos h (eq808 r) rfl
  let h31 := pos h (eq809 r) rfl
  let h32 := pos h (eq811 r) rfl
  let h33 := pos h (eq554 r) rfl
  let h34 := pos h (eq555 r) rfl
  let h35 := pos h (eq556 r) rfl
  let h36 := pos h (eq557 r) rfl
  let h37 := pos h (eq558 r) rfl
  let h38 := pos h (eq1172 r) rfl
  let h39 := pos h (eq1173 r) rfl
  let h40 := pos h (eq1174 r) rfl
  let h41 := pos h (eq1175 r) rfl
  let h42 := pos h (eq1176 r) rfl
  let h43 := pos h (eq873 r) rfl
  let h44 := pos h (eq630 r) rfl
  let h45 := pos h (eq498 r) rfl
  fourTest r.q 5 3 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_9_up r 5 h4 h5 h6 h7)
    (cut5_2_9_up r 3 h8 h9 h10 h11)
    (cut5_9_z_up r 9 2 h12 h13 h14 h15)
    (cut3_5_z_9p r 5 h16 h17 h18 h19)
    (cut3_2_5_up r 3 h20 h21 h22 h23 h24)
    (cut3_9_5_up r 2 h25 h26 h27 h28)
    (cut2_5_z_9p r 3 h29 h30 h31 h32)
    (cut2_3_z_5p r 3 h33 h34 h35 h36 h37)
    (cut2_9_z_up r 3 2 h38 h39 h40 h41 h42)
    (cut9_5_z_up r 2 9 h43)
    (cut9_3_z_up r 2 5 h44)
    (cut9_2_z_up r 2 3 h45)

theorem seed15675 (r : Model) : Yes (asgn r) (seeds 15675) :=
  moveClause r 15675 (sparseMask 0x141034a034c034e0350035203860388038a038c04010452045404560458045a048e049004920494064c064e06500652066406660668066a099409960998099a099c09a209a409a609a809b809ba09bc09be0ab30ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq586 r) rfl
  let h7 := pos h (eq587 r) rfl
  let h8 := pos h (eq452 r) rfl
  let h9 := pos h (eq453 r) rfl
  let h10 := pos h (eq454 r) rfl
  let h11 := pos h (eq455 r) rfl
  let h12 := pos h (eq1245 r) rfl
  let h13 := pos h (eq1246 r) rfl
  let h14 := pos h (eq1247 r) rfl
  let h15 := pos h (eq1248 r) rfl
  let h16 := pos h (eq819 r) rfl
  let h17 := pos h (eq820 r) rfl
  let h18 := pos h (eq821 r) rfl
  let h19 := pos h (eq822 r) rfl
  let h20 := pos h (eq422 r) rfl
  let h21 := pos h (eq423 r) rfl
  let h22 := pos h (eq424 r) rfl
  let h23 := pos h (eq425 r) rfl
  let h24 := pos h (eq426 r) rfl
  let h25 := pos h (eq1234 r) rfl
  let h26 := pos h (eq1235 r) rfl
  let h27 := pos h (eq1236 r) rfl
  let h28 := pos h (eq1237 r) rfl
  let h29 := pos h (eq807 r) rfl
  let h30 := pos h (eq808 r) rfl
  let h31 := pos h (eq809 r) rfl
  let h32 := pos h (eq810 r) rfl
  let h33 := pos h (eq554 r) rfl
  let h34 := pos h (eq555 r) rfl
  let h35 := pos h (eq556 r) rfl
  let h36 := pos h (eq557 r) rfl
  let h37 := pos h (eq558 r) rfl
  let h38 := pos h (eq1227 r) rfl
  let h39 := pos h (eq1228 r) rfl
  let h40 := pos h (eq1229 r) rfl
  let h41 := pos h (eq1230 r) rfl
  let h42 := pos h (eq1231 r) rfl
  fourTest r.q 5 3 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_10_up r 5 h4 h5 h6 h7)
    (cut5_2_10_up r 3 h8 h9 h10 h11)
    (cut5_10_z_up r 10 2 h12 h13 h14 h15)
    (cut3_5_z_10p r 5 h16 h17 h18 h19)
    (cut3_2_5_up r 3 h20 h21 h22 h23 h24)
    (cut3_10_5_up r 2 h25 h26 h27 h28)
    (cut2_5_z_10p r 3 h29 h30 h31 h32)
    (cut2_3_z_5p r 3 h33 h34 h35 h36 h37)
    (cut2_10_z_up r 3 2 h38 h39 h40 h41 h42)
    (cut10_5_z_up r 2 10)
    (cut10_3_z_up r 2 5)
    (cut10_2_z_up r 2 3)

theorem seed15676 (r : Model) : Yes (asgn r) (seeds 15676) :=
  moveClause r 15676 (sparseMask 0x1310401049004920494049604aa04ac04ae04c004c204c406660668066a066c06960698069a06aa06ac06ae06ed074007420744076a076c076e077c077e078008000802080408060828082a082c0838083a083c0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq585 r) rfl
  let h5 := pos h (eq586 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq1045 r) rfl
  let h9 := pos h (eq1046 r) rfl
  let h10 := pos h (eq1047 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1025 r) rfl
  let h19 := pos h (eq1026 r) rfl
  let h20 := pos h (eq1027 r) rfl
  let h21 := pos h (eq1028 r) rfl
  let h22 := pos h (eq929 r) rfl
  let h23 := pos h (eq930 r) rfl
  let h24 := pos h (eq931 r) rfl
  let h25 := pos h (eq854 r) rfl
  let h26 := pos h (eq855 r) rfl
  let h27 := pos h (eq856 r) rfl
  let h28 := pos h (eq609 r) rfl
  let h29 := pos h (eq610 r) rfl
  let h30 := pos h (eq611 r) rfl
  let h31 := pos h (eq959 r) rfl
  let h32 := pos h (eq960 r) rfl
  let h33 := pos h (eq961 r) rfl
  let h34 := pos h (eq844 r) rfl
  let h35 := pos h (eq845 r) rfl
  let h36 := pos h (eq846 r) rfl
  let h37 := pos h (eq598 r) rfl
  let h38 := pos h (eq599 r) rfl
  let h39 := pos h (eq600 r) rfl
  let h40 := pos h (eq1053 r) rfl
  let h41 := pos h (eq1054 r) rfl
  let h42 := pos h (eq1055 r) rfl
  fourTest r.q 5 3 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_3_6_up r 5 h4 h5 h6 h7)
    (cut5_7_6_up r 3 h8 h9 h10)
    (cut5_6_z_7p r 6 h11 h12 h13)
    (cut3_5_z_6p r 5 h14 h15 h16 h17)
    (cut3_7_5_up r 3 h18 h19 h20 h21)
    (cut3_6_5_7p r h22 h23 h24)
    (cut7_5_z_up r 3 6 h25 h26 h27)
    (cut7_3_z_up r 3 5 h28 h29 h30)
    (cut7_6_z_up r 3 7 h31 h32 h33)
    (cut6_5_7_up r 6 h34 h35 h36)
    (cut6_3_7_up r 5 h37 h38 h39)
    (cut6_7_z_up r 7 3 h40 h41 h42)

theorem seed15677 (r : Model) : Yes (asgn r) (seeds 15677) :=
  moveClause r 15677 (sparseMask 0x1390401048e04900494049604c004c204c404d604d806640666066a066c06ac06ae06be06c008000802080408060826082a082c0848084a086d08ac08b008b208ce08d208d408ec08ee0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq1044 r) rfl
  let h9 := pos h (eq1046 r) rfl
  let h10 := pos h (eq1047 r) rfl
  let h11 := pos h (eq1128 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1025 r) rfl
  let h19 := pos h (eq1026 r) rfl
  let h20 := pos h (eq1027 r) rfl
  let h21 := pos h (eq1028 r) rfl
  let h22 := pos h (eq1111 r) rfl
  let h23 := pos h (eq1113 r) rfl
  let h24 := pos h (eq1114 r) rfl
  let h25 := pos h (eq855 r) rfl
  let h26 := pos h (eq856 r) rfl
  let h27 := pos h (eq609 r) rfl
  let h28 := pos h (eq610 r) rfl
  let h29 := pos h (eq611 r) rfl
  let h30 := pos h (eq1143 r) rfl
  let h31 := pos h (eq1144 r) rfl
  let h32 := pos h (eq864 r) rfl
  let h33 := pos h (eq865 r) rfl
  let h34 := pos h (eq620 r) rfl
  let h35 := pos h (eq621 r) rfl
  let h36 := pos h (eq1061 r) rfl
  let h37 := pos h (eq1062 r) rfl
  fourTest r.q 5 3 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_8_up r 5 h4 h5 h6 h7)
    (cut5_7_8_up r 3 h8 h9 h10)
    (cut5_8_z_7p r 8 h11 h12 h13)
    (cut3_5_z_8p r 5 h14 h15 h16 h17)
    (cut3_7_5_up r 3 h18 h19 h20 h21)
    (cut3_8_5_7p r h22 h23 h24)
    (cut7_5_z_8p r 3 h25 h26)
    (cut7_3_z_up r 3 5 h27 h28 h29)
    (cut7_8_z_up r 3 7 h30 h31)
    (cut8_5_z_up r 7 8 h32 h33)
    (cut8_3_z_up r 7 5 h34 h35)
    (cut8_7_z_up r 7 3 h36 h37)

theorem seed15678 (r : Model) : Yes (asgn r) (seeds 15678) :=
  moveClause r 15678 (sparseMask 0x13d0401048e04900492049604c004c204c404ea066406660668066c06aa06ae06d0080008020804080608260828082c085609050936093a093c095009540956096609680b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq586 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq1044 r) rfl
  let h9 := pos h (eq1045 r) rfl
  let h10 := pos h (eq1047 r) rfl
  let h11 := pos h (eq1193 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1025 r) rfl
  let h19 := pos h (eq1026 r) rfl
  let h20 := pos h (eq1027 r) rfl
  let h21 := pos h (eq1028 r) rfl
  let h22 := pos h (eq1180 r) rfl
  let h23 := pos h (eq1182 r) rfl
  let h24 := pos h (eq1183 r) rfl
  let h25 := pos h (eq854 r) rfl
  let h26 := pos h (eq856 r) rfl
  let h27 := pos h (eq609 r) rfl
  let h28 := pos h (eq610 r) rfl
  let h29 := pos h (eq611 r) rfl
  let h30 := pos h (eq1204 r) rfl
  let h31 := pos h (eq1205 r) rfl
  let h32 := pos h (eq873 r) rfl
  let h33 := pos h (eq630 r) rfl
  let h34 := pos h (eq1068 r) rfl
  fourTest r.q 5 3 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_9_up r 5 h4 h5 h6 h7)
    (cut5_7_9_up r 3 h8 h9 h10)
    (cut5_9_z_7p r 9 h11 h12 h13)
    (cut3_5_z_9p r 5 h14 h15 h16 h17)
    (cut3_7_5_up r 3 h18 h19 h20 h21)
    (cut3_9_5_7p r h22 h23 h24)
    (cut7_5_z_9p r 3 h25 h26)
    (cut7_3_z_up r 3 5 h27 h28 h29)
    (cut7_9_z_up r 3 7 h30 h31)
    (cut9_5_z_up r 7 9 h32)
    (cut9_3_z_up r 7 5 h33)
    (cut9_7_z_up r 7 3 h34)

theorem seed15679 (r : Model) : Yes (asgn r) (seeds 15679) :=
  moveClause r 15679 (sparseMask 0x1410401048e04900492049404c004c204c4066406660668066a06aa06ac080008020804080608260828082a097909a209a609a809b809bc09be09ca09cc0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq586 r) rfl
  let h7 := pos h (eq587 r) rfl
  let h8 := pos h (eq1044 r) rfl
  let h9 := pos h (eq1045 r) rfl
  let h10 := pos h (eq1046 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq822 r) rfl
  let h18 := pos h (eq1025 r) rfl
  let h19 := pos h (eq1026 r) rfl
  let h20 := pos h (eq1027 r) rfl
  let h21 := pos h (eq1028 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1236 r) rfl
  let h24 := pos h (eq1237 r) rfl
  let h25 := pos h (eq854 r) rfl
  let h26 := pos h (eq855 r) rfl
  let h27 := pos h (eq609 r) rfl
  let h28 := pos h (eq610 r) rfl
  let h29 := pos h (eq611 r) rfl
  let h30 := pos h (eq1254 r) rfl
  let h31 := pos h (eq1255 r) rfl
  fourTest r.q 5 3 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_10_up r 5 h4 h5 h6 h7)
    (cut5_7_10_up r 3 h8 h9 h10)
    (cut5_10_z_7p r 10 h11 h12 h13)
    (cut3_5_z_10p r 5 h14 h15 h16 h17)
    (cut3_7_5_up r 3 h18 h19 h20 h21)
    (cut3_10_5_7p r h22 h23 h24)
    (cut7_5_z_10p r 3 h25 h26)
    (cut7_3_z_up r 3 5 h27 h28 h29)
    (cut7_10_z_up r 3 7 h30 h31)
    (cut10_5_z_up r 7 10)
    (cut10_3_z_up r 7 5)
    (cut10_7_z_up r 7 3)

end ElevenFiveSAT
