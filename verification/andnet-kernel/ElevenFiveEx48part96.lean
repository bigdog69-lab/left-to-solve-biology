import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed15360 (r : Model) : Yes (asgn r) (seeds 15360) :=
  moveClause r 15360 (sparseMask 0x107025c025e02620264026602aa02ac053c053e05420544054605c205c407c707d607d807da07dc08120814081608180988098a098c098e099009ac09ae09b209b409ca09cc0a4d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1240 r) rfl
  let h11 := pos h (eq1242 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1035 r) rfl
  let h15 := pos h (eq1036 r) rfl
  let h16 := pos h (eq1037 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq672 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1222 r) rfl
  let h24 := pos h (eq1223 r) rfl
  let h25 := pos h (eq1224 r) rfl
  let h26 := pos h (eq1225 r) rfl
  let h27 := pos h (eq1004 r) rfl
  let h28 := pos h (eq1005 r) rfl
  let h29 := pos h (eq1006 r) rfl
  let h30 := pos h (eq1007 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 4 1 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_1_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_7_up r 1 h9 h10 h11 h12)
    (cut4_7_z_10p r 7 h13 h14 h15 h16)
    (cut1_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut1_10_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_7_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 1 7)
    (cut10_1_z_up r 1 4)
    (cut10_7_z_up r 1 10)
    (cut7_4_10_up r 7 h31 h32)
    (cut7_1_10_up r 4 h33 h34)
    (cut7_10_z_up r 10 1 h35 h36)

theorem seed15361 (r : Model) : Yes (asgn r) (seeds 15361) :=
  moveClause r 15361 (sparseMask 0x10b025c025e02600264026602c0053c053e05400544054605d8087908860888088a088c08bc08be08c008c20988098a098c098e099009ac09ae09b009b409d00a4d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1240 r) rfl
  let h11 := pos h (eq1241 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq1119 r) rfl
  let h14 := pos h (eq1120 r) rfl
  let h15 := pos h (eq1121 r) rfl
  let h16 := pos h (eq1122 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq672 r) rfl
  let h19 := pos h (eq673 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1222 r) rfl
  let h24 := pos h (eq1223 r) rfl
  let h25 := pos h (eq1224 r) rfl
  let h26 := pos h (eq1225 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1094 r) rfl
  let h30 := pos h (eq1095 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq353 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 4 1 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_1_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_8_up r 1 h9 h10 h11 h12)
    (cut4_8_z_10p r 8 h13 h14 h15 h16)
    (cut1_4_z_8p r 4 h17 h18 h19 h20 h21)
    (cut1_10_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_8_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 1 8)
    (cut10_1_z_up r 1 4)
    (cut10_8_z_up r 1 10)
    (cut8_4_10_up r 8 h31)
    (cut8_1_10_up r 4 h32)
    (cut8_10_z_up r 10 1 h33)

theorem seed15362 (r : Model) : Yes (asgn r) (seeds 15362) :=
  moveClause r 15362 (sparseMask 0x8e00920096009a009e00a200ff0106010a010e0112011601340138013c0140014402f602fc03020308030e0314036c036e03700372037403860388038a038c038e05120518051e0524052a055a055c055e0560056205900592059405960598060c06120618061e0624064c064e065006520654067c067e06800682068409d10b330b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq439 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq132 r) rfl
  let h10 := pos h (eq134 r) rfl
  let h11 := pos h (eq136 r) rfl
  let h12 := pos h (eq138 r) rfl
  let h13 := pos h (eq140 r) rfl
  let h14 := pos h (eq831 r) rfl
  let h15 := pos h (eq832 r) rfl
  let h16 := pos h (eq833 r) rfl
  let h17 := pos h (eq834 r) rfl
  let h18 := pos h (eq835 r) rfl
  let h19 := pos h (eq686 r) rfl
  let h20 := pos h (eq687 r) rfl
  let h21 := pos h (eq688 r) rfl
  let h22 := pos h (eq689 r) rfl
  let h23 := pos h (eq690 r) rfl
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
  let h35 := pos h (eq650 r) rfl
  let h36 := pos h (eq653 r) rfl
  let h37 := pos h (eq656 r) rfl
  let h38 := pos h (eq659 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq713 r) rfl
  let h52 := pos h (eq714 r) rfl
  let h53 := pos h (eq715 r) rfl
  let h54 := pos h (eq716 r) rfl
  let h55 := pos h (eq717 r) rfl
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
  fourTest r.q 4 2 0 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_5_up r 2 h9 h10 h11 h12 h13)
    (cut4_5_z_up r 5 0 h14 h15 h16 h17 h18)
    (cut2_4_z_5p r 4 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_5_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_5p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut0_5_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut5_4_z_up r 0 5 h51 h52 h53 h54 h55)
    (cut5_2_z_up r 0 4 h56 h57 h58 h59 h60)
    (cut5_0_z_up r 0 2 h61 h62 h63 h64 h65)

theorem seed15363 (r : Model) : Yes (asgn r) (seeds 15363) :=
  moveClause r 15363 (sparseMask 0x8e00920096009a009e00a201020103010a010e01120116016001640168016c02f602fc03020308030e0314036a036e03700372037403a003a203a403a6050c0518051e0524052a0558055c055e0560056205aa05ac05ae05b006ea06f006f606fc070207260728072a072c072e0752075407560758075a09d10b330bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq130 r) rfl
  let h10 := pos h (eq134 r) rfl
  let h11 := pos h (eq136 r) rfl
  let h12 := pos h (eq138 r) rfl
  let h13 := pos h (eq140 r) rfl
  let h14 := pos h (eq938 r) rfl
  let h15 := pos h (eq939 r) rfl
  let h16 := pos h (eq940 r) rfl
  let h17 := pos h (eq941 r) rfl
  let h18 := pos h (eq942 r) rfl
  let h19 := pos h (eq685 r) rfl
  let h20 := pos h (eq687 r) rfl
  let h21 := pos h (eq688 r) rfl
  let h22 := pos h (eq689 r) rfl
  let h23 := pos h (eq690 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq653 r) rfl
  let h37 := pos h (eq656 r) rfl
  let h38 := pos h (eq659 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  let h55 := pos h (eq465 r) rfl
  let h56 := pos h (eq466 r) rfl
  let h57 := pos h (eq467 r) rfl
  let h58 := pos h (eq468 r) rfl
  let h59 := pos h (eq177 r) rfl
  let h60 := pos h (eq179 r) rfl
  let h61 := pos h (eq181 r) rfl
  let h62 := pos h (eq183 r) rfl
  fourTest r.q 4 2 0 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_6_up r 2 h9 h10 h11 h12 h13)
    (cut4_6_z_up r 6 0 h14 h15 h16 h17 h18)
    (cut2_4_z_6p r 4 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_6_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_6p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut0_6_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut6_4_z_up r 0 6 h51 h52 h53 h54)
    (cut6_2_z_up r 0 4 h55 h56 h57 h58)
    (cut6_0_z_up r 0 2 h59 h60 h61 h62)

theorem seed15364 (r : Model) : Yes (asgn r) (seeds 15364) :=
  moveClause r 15364 (sparseMask 0x8e00920096009a009e00a2010201060107010e011201160186018a018e02f602fc03020308030e0314036a036c03700372037403b803ba03bc050c0512051e0524052a0558055a055e0560056205c205c405c607b407b807be07c407ca07ea07ec07ee07f007f20812081408160818081a09d10b330c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq130 r) rfl
  let h10 := pos h (eq132 r) rfl
  let h11 := pos h (eq136 r) rfl
  let h12 := pos h (eq138 r) rfl
  let h13 := pos h (eq140 r) rfl
  let h14 := pos h (eq1034 r) rfl
  let h15 := pos h (eq1035 r) rfl
  let h16 := pos h (eq1036 r) rfl
  let h17 := pos h (eq1037 r) rfl
  let h18 := pos h (eq1038 r) rfl
  let h19 := pos h (eq685 r) rfl
  let h20 := pos h (eq686 r) rfl
  let h21 := pos h (eq688 r) rfl
  let h22 := pos h (eq689 r) rfl
  let h23 := pos h (eq690 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq650 r) rfl
  let h37 := pos h (eq656 r) rfl
  let h38 := pos h (eq659 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq738 r) rfl
  let h52 := pos h (eq739 r) rfl
  let h53 := pos h (eq740 r) rfl
  let h54 := pos h (eq477 r) rfl
  let h55 := pos h (eq478 r) rfl
  let h56 := pos h (eq479 r) rfl
  let h57 := pos h (eq196 r) rfl
  let h58 := pos h (eq198 r) rfl
  let h59 := pos h (eq200 r) rfl
  fourTest r.q 4 2 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_7_up r 2 h9 h10 h11 h12 h13)
    (cut4_7_z_up r 7 0 h14 h15 h16 h17 h18)
    (cut2_4_z_7p r 4 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_7_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_7p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut0_7_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut7_4_z_up r 0 7 h51 h52 h53)
    (cut7_2_z_up r 0 4 h54 h55 h56)
    (cut7_0_z_up r 0 2 h57 h58 h59)

theorem seed15365 (r : Model) : Yes (asgn r) (seeds 15365) :=
  moveClause r 15365 (sparseMask 0x8e00920096009a009e00a201020106010a010b0112011601a601aa02f602fc03020308030e0314036a036c036e0372037403ce03d0050c051205180524052a0558055a055c0560056205d805da0868086c08700876087c0898089a089c089e08a008bc08be08c008c208c409d10b330c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq130 r) rfl
  let h10 := pos h (eq132 r) rfl
  let h11 := pos h (eq134 r) rfl
  let h12 := pos h (eq138 r) rfl
  let h13 := pos h (eq140 r) rfl
  let h14 := pos h (eq1119 r) rfl
  let h15 := pos h (eq1120 r) rfl
  let h16 := pos h (eq1121 r) rfl
  let h17 := pos h (eq1122 r) rfl
  let h18 := pos h (eq1123 r) rfl
  let h19 := pos h (eq685 r) rfl
  let h20 := pos h (eq686 r) rfl
  let h21 := pos h (eq687 r) rfl
  let h22 := pos h (eq689 r) rfl
  let h23 := pos h (eq690 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq650 r) rfl
  let h37 := pos h (eq653 r) rfl
  let h38 := pos h (eq659 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq749 r) rfl
  let h52 := pos h (eq750 r) rfl
  let h53 := pos h (eq488 r) rfl
  let h54 := pos h (eq489 r) rfl
  let h55 := pos h (eq212 r) rfl
  let h56 := pos h (eq214 r) rfl
  fourTest r.q 4 2 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_8_up r 2 h9 h10 h11 h12 h13)
    (cut4_8_z_up r 8 0 h14 h15 h16 h17 h18)
    (cut2_4_z_8p r 4 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_8_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_8p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut0_8_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut8_4_z_up r 0 8 h51 h52)
    (cut8_2_z_up r 0 4 h53 h54)
    (cut8_0_z_up r 0 2 h55 h56)

theorem seed15366 (r : Model) : Yes (asgn r) (seeds 15366) :=
  moveClause r 15366 (sparseMask 0x8e00920096009a009e00a201020106010a010e010f011601c002f602fc03020308030e0314036a036c036e0370037403e2050c05120518051e052a0558055a055c055e056205ec090009040908090c091209260928092a092c092e0942094409460948094a09d10b330c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq441 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq130 r) rfl
  let h10 := pos h (eq132 r) rfl
  let h11 := pos h (eq134 r) rfl
  let h12 := pos h (eq136 r) rfl
  let h13 := pos h (eq140 r) rfl
  let h14 := pos h (eq1186 r) rfl
  let h15 := pos h (eq1187 r) rfl
  let h16 := pos h (eq1188 r) rfl
  let h17 := pos h (eq1189 r) rfl
  let h18 := pos h (eq1190 r) rfl
  let h19 := pos h (eq685 r) rfl
  let h20 := pos h (eq686 r) rfl
  let h21 := pos h (eq687 r) rfl
  let h22 := pos h (eq688 r) rfl
  let h23 := pos h (eq690 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq650 r) rfl
  let h37 := pos h (eq653 r) rfl
  let h38 := pos h (eq656 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq759 r) rfl
  let h52 := pos h (eq498 r) rfl
  let h53 := pos h (eq225 r) rfl
  fourTest r.q 4 2 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_9_up r 2 h9 h10 h11 h12 h13)
    (cut4_9_z_up r 9 0 h14 h15 h16 h17 h18)
    (cut2_4_z_9p r 4 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_9_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_9p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut0_9_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut9_4_z_up r 0 9 h51)
    (cut9_2_z_up r 0 4 h52)
    (cut9_0_z_up r 0 2 h53)

theorem seed15367 (r : Model) : Yes (asgn r) (seeds 15367) :=
  moveClause r 15367 (sparseMask 0x8e00920096009a009e00a201020106010a010e0112011302f602fc03020308030e0314036a036c036e03700372050c05120518051e05240558055a055c055e056009740978097c09800984099409960998099a099c09ac09ae09b009b209b409d10b330ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq441 r) rfl
  let h8 := pos h (eq442 r) rfl
  let h9 := pos h (eq130 r) rfl
  let h10 := pos h (eq132 r) rfl
  let h11 := pos h (eq134 r) rfl
  let h12 := pos h (eq136 r) rfl
  let h13 := pos h (eq138 r) rfl
  let h14 := pos h (eq1239 r) rfl
  let h15 := pos h (eq1240 r) rfl
  let h16 := pos h (eq1241 r) rfl
  let h17 := pos h (eq1242 r) rfl
  let h18 := pos h (eq1243 r) rfl
  let h19 := pos h (eq685 r) rfl
  let h20 := pos h (eq686 r) rfl
  let h21 := pos h (eq687 r) rfl
  let h22 := pos h (eq688 r) rfl
  let h23 := pos h (eq689 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq650 r) rfl
  let h37 := pos h (eq653 r) rfl
  let h38 := pos h (eq656 r) rfl
  let h39 := pos h (eq659 r) rfl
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
  fourTest r.q 4 2 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_10_up r 2 h9 h10 h11 h12 h13)
    (cut4_10_z_up r 10 0 h14 h15 h16 h17 h18)
    (cut2_4_z_10p r 4 h19 h20 h21 h22 h23)
    (cut2_0_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_10_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_10p r 2 h35 h36 h37 h38 h39)
    (cut0_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut0_10_z_up r 2 0 h46 h47 h48 h49 h50)
    (cut10_4_z_up r 0 10)
    (cut10_2_z_up r 0 4)
    (cut10_0_z_up r 0 2)

theorem seed15368 (r : Model) : Yes (asgn r) (seeds 15368) :=
  moveClause r 15368 (sparseMask 0xff0218021a021c021e02200222025e02600262026402660278027a027c027e028003260328032a032c032e0330036c036e03700372037403860388038a038c038e053e0540054205440546055a055c055e0560056205900592059405960598063406360638063a063c064c064e065006520654067c067e0680068206840a1d0a5f0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq439 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq304 r) rfl
  let h10 := pos h (eq305 r) rfl
  let h11 := pos h (eq306 r) rfl
  let h12 := pos h (eq307 r) rfl
  let h13 := pos h (eq308 r) rfl
  let h14 := pos h (eq831 r) rfl
  let h15 := pos h (eq832 r) rfl
  let h16 := pos h (eq833 r) rfl
  let h17 := pos h (eq834 r) rfl
  let h18 := pos h (eq835 r) rfl
  let h19 := pos h (eq686 r) rfl
  let h20 := pos h (eq687 r) rfl
  let h21 := pos h (eq688 r) rfl
  let h22 := pos h (eq689 r) rfl
  let h23 := pos h (eq690 r) rfl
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
  let h35 := pos h (eq672 r) rfl
  let h36 := pos h (eq673 r) rfl
  let h37 := pos h (eq674 r) rfl
  let h38 := pos h (eq675 r) rfl
  let h39 := pos h (eq676 r) rfl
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
  let h51 := pos h (eq713 r) rfl
  let h52 := pos h (eq714 r) rfl
  let h53 := pos h (eq715 r) rfl
  let h54 := pos h (eq716 r) rfl
  let h55 := pos h (eq717 r) rfl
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
  fourTest r.q 4 2 1 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_5_up r 2 h9 h10 h11 h12 h13)
    (cut4_5_z_up r 5 1 h14 h15 h16 h17 h18)
    (cut2_4_z_5p r 4 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_5_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_5p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut1_5_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut5_4_z_up r 1 5 h51 h52 h53 h54 h55)
    (cut5_2_z_up r 1 4 h56 h57 h58 h59 h60)
    (cut5_1_z_up r 1 2 h61 h62 h63 h64 h65)

theorem seed15369 (r : Model) : Yes (asgn r) (seeds 15369) :=
  moveClause r 15369 (sparseMask 0x1030218021a021c021e02200222025c0260026202640266029202940296029803260328032a032c032e0330036a036e03700372037403a003a203a403a6053c05400542054405460558055c055e0560056205aa05ac05ae05b00710071207140716071807260728072a072c072e0752075407560758075a0a2b0a5f0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq303 r) rfl
  let h10 := pos h (eq305 r) rfl
  let h11 := pos h (eq306 r) rfl
  let h12 := pos h (eq307 r) rfl
  let h13 := pos h (eq308 r) rfl
  let h14 := pos h (eq938 r) rfl
  let h15 := pos h (eq939 r) rfl
  let h16 := pos h (eq940 r) rfl
  let h17 := pos h (eq941 r) rfl
  let h18 := pos h (eq942 r) rfl
  let h19 := pos h (eq685 r) rfl
  let h20 := pos h (eq687 r) rfl
  let h21 := pos h (eq688 r) rfl
  let h22 := pos h (eq689 r) rfl
  let h23 := pos h (eq690 r) rfl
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
  let h35 := pos h (eq671 r) rfl
  let h36 := pos h (eq673 r) rfl
  let h37 := pos h (eq674 r) rfl
  let h38 := pos h (eq675 r) rfl
  let h39 := pos h (eq676 r) rfl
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
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  let h55 := pos h (eq465 r) rfl
  let h56 := pos h (eq466 r) rfl
  let h57 := pos h (eq467 r) rfl
  let h58 := pos h (eq468 r) rfl
  let h59 := pos h (eq330 r) rfl
  let h60 := pos h (eq331 r) rfl
  let h61 := pos h (eq332 r) rfl
  let h62 := pos h (eq333 r) rfl
  fourTest r.q 4 2 1 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_6_up r 2 h9 h10 h11 h12 h13)
    (cut4_6_z_up r 6 1 h14 h15 h16 h17 h18)
    (cut2_4_z_6p r 4 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_6_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_6p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut1_6_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut6_4_z_up r 1 6 h51 h52 h53 h54)
    (cut6_2_z_up r 1 4 h55 h56 h57 h58)
    (cut6_1_z_up r 1 2 h59 h60 h61 h62)

theorem seed15370 (r : Model) : Yes (asgn r) (seeds 15370) :=
  moveClause r 15370 (sparseMask 0x1070218021a021c021e02200222025c025e02620264026602aa02ac02ae03260328032a032c032e0330036a036c03700372037403b803ba03bc053c053e0542054405460558055a055e0560056205c205c405c607d607d807da07dc07de07ea07ec07ee07f007f20812081408160818081a0a370a5f0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq303 r) rfl
  let h10 := pos h (eq304 r) rfl
  let h11 := pos h (eq306 r) rfl
  let h12 := pos h (eq307 r) rfl
  let h13 := pos h (eq308 r) rfl
  let h14 := pos h (eq1034 r) rfl
  let h15 := pos h (eq1035 r) rfl
  let h16 := pos h (eq1036 r) rfl
  let h17 := pos h (eq1037 r) rfl
  let h18 := pos h (eq1038 r) rfl
  let h19 := pos h (eq685 r) rfl
  let h20 := pos h (eq686 r) rfl
  let h21 := pos h (eq688 r) rfl
  let h22 := pos h (eq689 r) rfl
  let h23 := pos h (eq690 r) rfl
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
  let h35 := pos h (eq671 r) rfl
  let h36 := pos h (eq672 r) rfl
  let h37 := pos h (eq674 r) rfl
  let h38 := pos h (eq675 r) rfl
  let h39 := pos h (eq676 r) rfl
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
  let h51 := pos h (eq738 r) rfl
  let h52 := pos h (eq739 r) rfl
  let h53 := pos h (eq740 r) rfl
  let h54 := pos h (eq477 r) rfl
  let h55 := pos h (eq478 r) rfl
  let h56 := pos h (eq479 r) rfl
  let h57 := pos h (eq342 r) rfl
  let h58 := pos h (eq343 r) rfl
  let h59 := pos h (eq344 r) rfl
  fourTest r.q 4 2 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_7_up r 2 h9 h10 h11 h12 h13)
    (cut4_7_z_up r 7 1 h14 h15 h16 h17 h18)
    (cut2_4_z_7p r 4 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_7_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_7p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut1_7_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut7_4_z_up r 1 7 h51 h52 h53)
    (cut7_2_z_up r 1 4 h54 h55 h56)
    (cut7_1_z_up r 1 2 h57 h58 h59)

theorem seed15371 (r : Model) : Yes (asgn r) (seeds 15371) :=
  moveClause r 15371 (sparseMask 0x10f0218021a021c021e02200222025c025e02600262026602d403260328032a032c032e0330036a036c036e0370037403e2053c053e0540054205460558055a055c055e056205ec0918091a091c091e092009260928092a092c092e0942094409460948094a0a490a5f0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq441 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq303 r) rfl
  let h10 := pos h (eq304 r) rfl
  let h11 := pos h (eq305 r) rfl
  let h12 := pos h (eq306 r) rfl
  let h13 := pos h (eq308 r) rfl
  let h14 := pos h (eq1186 r) rfl
  let h15 := pos h (eq1187 r) rfl
  let h16 := pos h (eq1188 r) rfl
  let h17 := pos h (eq1189 r) rfl
  let h18 := pos h (eq1190 r) rfl
  let h19 := pos h (eq685 r) rfl
  let h20 := pos h (eq686 r) rfl
  let h21 := pos h (eq687 r) rfl
  let h22 := pos h (eq688 r) rfl
  let h23 := pos h (eq690 r) rfl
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
  let h35 := pos h (eq671 r) rfl
  let h36 := pos h (eq672 r) rfl
  let h37 := pos h (eq673 r) rfl
  let h38 := pos h (eq674 r) rfl
  let h39 := pos h (eq676 r) rfl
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
  let h51 := pos h (eq759 r) rfl
  let h52 := pos h (eq498 r) rfl
  let h53 := pos h (eq363 r) rfl
  fourTest r.q 4 2 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_9_up r 2 h9 h10 h11 h12 h13)
    (cut4_9_z_up r 9 1 h14 h15 h16 h17 h18)
    (cut2_4_z_9p r 4 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_9_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_9p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut1_9_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut9_4_z_up r 1 9 h51)
    (cut9_2_z_up r 1 4 h52)
    (cut9_1_z_up r 1 2 h53)

theorem seed15372 (r : Model) : Yes (asgn r) (seeds 15372) :=
  moveClause r 15372 (sparseMask 0x1130218021a021c021e02200222025c025e02600262026403260328032a032c032e0330036a036c036e03700372053c053e0540054205440558055a055c055e05600988098a098c098e0990099409960998099a099c09ac09ae09b009b209b40a4d0a5f0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq441 r) rfl
  let h8 := pos h (eq442 r) rfl
  let h9 := pos h (eq303 r) rfl
  let h10 := pos h (eq304 r) rfl
  let h11 := pos h (eq305 r) rfl
  let h12 := pos h (eq306 r) rfl
  let h13 := pos h (eq307 r) rfl
  let h14 := pos h (eq1239 r) rfl
  let h15 := pos h (eq1240 r) rfl
  let h16 := pos h (eq1241 r) rfl
  let h17 := pos h (eq1242 r) rfl
  let h18 := pos h (eq1243 r) rfl
  let h19 := pos h (eq685 r) rfl
  let h20 := pos h (eq686 r) rfl
  let h21 := pos h (eq687 r) rfl
  let h22 := pos h (eq688 r) rfl
  let h23 := pos h (eq689 r) rfl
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
  let h35 := pos h (eq671 r) rfl
  let h36 := pos h (eq672 r) rfl
  let h37 := pos h (eq673 r) rfl
  let h38 := pos h (eq674 r) rfl
  let h39 := pos h (eq675 r) rfl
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
  fourTest r.q 4 2 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_10_up r 2 h9 h10 h11 h12 h13)
    (cut4_10_z_up r 10 1 h14 h15 h16 h17 h18)
    (cut2_4_z_10p r 4 h19 h20 h21 h22 h23)
    (cut2_1_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_10_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_10p r 2 h35 h36 h37 h38 h39)
    (cut1_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut1_10_z_up r 2 1 h46 h47 h48 h49 h50)
    (cut10_4_z_up r 1 10)
    (cut10_2_z_up r 1 4)
    (cut10_1_z_up r 1 2)

theorem seed15373 (r : Model) : Yes (asgn r) (seeds 15373) :=
  moveClause r 15373 (sparseMask 0xff0348034a034c034e03500352036c036e03700372037403860388038a038c038e04500452045404560458045a047404760478047a047c048e0490049204940496055a055c055e0560056205760578057a057c057e05900592059405960598064c064e065006520654066406660668066a066c067c067e0680068206840a6d0aed0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq439 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq571 r) rfl
  let h10 := pos h (eq572 r) rfl
  let h11 := pos h (eq573 r) rfl
  let h12 := pos h (eq574 r) rfl
  let h13 := pos h (eq575 r) rfl
  let h14 := pos h (eq831 r) rfl
  let h15 := pos h (eq832 r) rfl
  let h16 := pos h (eq833 r) rfl
  let h17 := pos h (eq834 r) rfl
  let h18 := pos h (eq835 r) rfl
  let h19 := pos h (eq686 r) rfl
  let h20 := pos h (eq687 r) rfl
  let h21 := pos h (eq688 r) rfl
  let h22 := pos h (eq689 r) rfl
  let h23 := pos h (eq690 r) rfl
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
  let h35 := pos h (eq700 r) rfl
  let h36 := pos h (eq701 r) rfl
  let h37 := pos h (eq702 r) rfl
  let h38 := pos h (eq703 r) rfl
  let h39 := pos h (eq704 r) rfl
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
  let h51 := pos h (eq713 r) rfl
  let h52 := pos h (eq714 r) rfl
  let h53 := pos h (eq715 r) rfl
  let h54 := pos h (eq716 r) rfl
  let h55 := pos h (eq717 r) rfl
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
  fourTest r.q 4 2 3 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_5_up r 2 h9 h10 h11 h12 h13)
    (cut4_5_z_up r 5 3 h14 h15 h16 h17 h18)
    (cut2_4_z_5p r 4 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_5_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_5p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut3_5_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut5_4_z_up r 3 5 h51 h52 h53 h54 h55)
    (cut5_2_z_up r 3 4 h56 h57 h58 h59 h60)
    (cut5_3_z_up r 3 2 h61 h62 h63 h64 h65)

theorem seed15374 (r : Model) : Yes (asgn r) (seeds 15374) :=
  moveClause r 15374 (sparseMask 0x1030348034a034c034e03500352036a036e03700372037403a003a203a403a604500452045404560458045a047204760478047a047c04a804aa04ac04ae0558055c055e0560056205740578057a057c057e05aa05ac05ae05b007260728072a072c072e073c073e0740074207440752075407560758075a0a6d0af90b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq570 r) rfl
  let h10 := pos h (eq572 r) rfl
  let h11 := pos h (eq573 r) rfl
  let h12 := pos h (eq574 r) rfl
  let h13 := pos h (eq575 r) rfl
  let h14 := pos h (eq938 r) rfl
  let h15 := pos h (eq939 r) rfl
  let h16 := pos h (eq940 r) rfl
  let h17 := pos h (eq941 r) rfl
  let h18 := pos h (eq942 r) rfl
  let h19 := pos h (eq685 r) rfl
  let h20 := pos h (eq687 r) rfl
  let h21 := pos h (eq688 r) rfl
  let h22 := pos h (eq689 r) rfl
  let h23 := pos h (eq690 r) rfl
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
  let h35 := pos h (eq699 r) rfl
  let h36 := pos h (eq701 r) rfl
  let h37 := pos h (eq702 r) rfl
  let h38 := pos h (eq703 r) rfl
  let h39 := pos h (eq704 r) rfl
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
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  let h55 := pos h (eq465 r) rfl
  let h56 := pos h (eq466 r) rfl
  let h57 := pos h (eq467 r) rfl
  let h58 := pos h (eq468 r) rfl
  let h59 := pos h (eq597 r) rfl
  let h60 := pos h (eq598 r) rfl
  let h61 := pos h (eq599 r) rfl
  let h62 := pos h (eq600 r) rfl
  fourTest r.q 4 2 3 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_6_up r 2 h9 h10 h11 h12 h13)
    (cut4_6_z_up r 6 3 h14 h15 h16 h17 h18)
    (cut2_4_z_6p r 4 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_6_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_6p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut3_6_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut6_4_z_up r 3 6 h51 h52 h53 h54)
    (cut6_2_z_up r 3 4 h55 h56 h57 h58)
    (cut6_3_z_up r 3 2 h59 h60 h61 h62)

theorem seed15375 (r : Model) : Yes (asgn r) (seeds 15375) :=
  moveClause r 15375 (sparseMask 0x1070348034a034c034e03500352036a036c03700372037403b803ba03bc04500452045404560458045a047204740478047a047c04c004c204c40558055a055e0560056205740576057a057c057e05c205c405c607ea07ec07ee07f007f207fe08000802080408060812081408160818081a0a6d0b030b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq570 r) rfl
  let h10 := pos h (eq571 r) rfl
  let h11 := pos h (eq573 r) rfl
  let h12 := pos h (eq574 r) rfl
  let h13 := pos h (eq575 r) rfl
  let h14 := pos h (eq1034 r) rfl
  let h15 := pos h (eq1035 r) rfl
  let h16 := pos h (eq1036 r) rfl
  let h17 := pos h (eq1037 r) rfl
  let h18 := pos h (eq1038 r) rfl
  let h19 := pos h (eq685 r) rfl
  let h20 := pos h (eq686 r) rfl
  let h21 := pos h (eq688 r) rfl
  let h22 := pos h (eq689 r) rfl
  let h23 := pos h (eq690 r) rfl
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
  let h35 := pos h (eq699 r) rfl
  let h36 := pos h (eq700 r) rfl
  let h37 := pos h (eq702 r) rfl
  let h38 := pos h (eq703 r) rfl
  let h39 := pos h (eq704 r) rfl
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
  let h51 := pos h (eq738 r) rfl
  let h52 := pos h (eq739 r) rfl
  let h53 := pos h (eq740 r) rfl
  let h54 := pos h (eq477 r) rfl
  let h55 := pos h (eq478 r) rfl
  let h56 := pos h (eq479 r) rfl
  let h57 := pos h (eq609 r) rfl
  let h58 := pos h (eq610 r) rfl
  let h59 := pos h (eq611 r) rfl
  fourTest r.q 4 2 3 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_7_up r 2 h9 h10 h11 h12 h13)
    (cut4_7_z_up r 7 3 h14 h15 h16 h17 h18)
    (cut2_4_z_7p r 4 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_7_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_7p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut3_7_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut7_4_z_up r 3 7 h51 h52 h53)
    (cut7_2_z_up r 3 4 h54 h55 h56)
    (cut7_3_z_up r 3 2 h57 h58 h59)

theorem seed15376 (r : Model) : Yes (asgn r) (seeds 15376) :=
  moveClause r 15376 (sparseMask 0x10b0348034a034c034e03500352036a036c036e0372037403ce03d004500452045404560458045a047204740476047a047c04d604d80558055a055c05600562057405760578057c057e05d805da0898089a089c089e08a008aa08ac08ae08b008b208bc08be08c008c208c40a6d0b0b0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq570 r) rfl
  let h10 := pos h (eq571 r) rfl
  let h11 := pos h (eq572 r) rfl
  let h12 := pos h (eq574 r) rfl
  let h13 := pos h (eq575 r) rfl
  let h14 := pos h (eq1119 r) rfl
  let h15 := pos h (eq1120 r) rfl
  let h16 := pos h (eq1121 r) rfl
  let h17 := pos h (eq1122 r) rfl
  let h18 := pos h (eq1123 r) rfl
  let h19 := pos h (eq685 r) rfl
  let h20 := pos h (eq686 r) rfl
  let h21 := pos h (eq687 r) rfl
  let h22 := pos h (eq689 r) rfl
  let h23 := pos h (eq690 r) rfl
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
  let h35 := pos h (eq699 r) rfl
  let h36 := pos h (eq700 r) rfl
  let h37 := pos h (eq701 r) rfl
  let h38 := pos h (eq703 r) rfl
  let h39 := pos h (eq704 r) rfl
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
  let h51 := pos h (eq749 r) rfl
  let h52 := pos h (eq750 r) rfl
  let h53 := pos h (eq488 r) rfl
  let h54 := pos h (eq489 r) rfl
  let h55 := pos h (eq620 r) rfl
  let h56 := pos h (eq621 r) rfl
  fourTest r.q 4 2 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_8_up r 2 h9 h10 h11 h12 h13)
    (cut4_8_z_up r 8 3 h14 h15 h16 h17 h18)
    (cut2_4_z_8p r 4 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_8_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_8p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut3_8_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut8_4_z_up r 3 8 h51 h52)
    (cut8_2_z_up r 3 4 h53 h54)
    (cut8_3_z_up r 3 2 h55 h56)

theorem seed15377 (r : Model) : Yes (asgn r) (seeds 15377) :=
  moveClause r 15377 (sparseMask 0x10f0348034a034c034e03500352036a036c036e0370037403e204500452045404560458045a0472047404760478047c04ea0558055a055c055e0562057405760578057a057e05ec09260928092a092c092e093409360938093a093c0942094409460948094a0a6d0b110b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq441 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq570 r) rfl
  let h10 := pos h (eq571 r) rfl
  let h11 := pos h (eq572 r) rfl
  let h12 := pos h (eq573 r) rfl
  let h13 := pos h (eq575 r) rfl
  let h14 := pos h (eq1186 r) rfl
  let h15 := pos h (eq1187 r) rfl
  let h16 := pos h (eq1188 r) rfl
  let h17 := pos h (eq1189 r) rfl
  let h18 := pos h (eq1190 r) rfl
  let h19 := pos h (eq685 r) rfl
  let h20 := pos h (eq686 r) rfl
  let h21 := pos h (eq687 r) rfl
  let h22 := pos h (eq688 r) rfl
  let h23 := pos h (eq690 r) rfl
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
  let h35 := pos h (eq699 r) rfl
  let h36 := pos h (eq700 r) rfl
  let h37 := pos h (eq701 r) rfl
  let h38 := pos h (eq702 r) rfl
  let h39 := pos h (eq704 r) rfl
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
  let h51 := pos h (eq759 r) rfl
  let h52 := pos h (eq498 r) rfl
  let h53 := pos h (eq630 r) rfl
  fourTest r.q 4 2 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_9_up r 2 h9 h10 h11 h12 h13)
    (cut4_9_z_up r 9 3 h14 h15 h16 h17 h18)
    (cut2_4_z_9p r 4 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_9_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_9p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut3_9_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut9_4_z_up r 3 9 h51)
    (cut9_2_z_up r 3 4 h52)
    (cut9_3_z_up r 3 2 h53)

theorem seed15378 (r : Model) : Yes (asgn r) (seeds 15378) :=
  moveClause r 15378 (sparseMask 0x1130348034a034c034e03500352036a036c036e0370037204500452045404560458045a0472047404760478047a0558055a055c055e0560057405760578057a057c099409960998099a099c09a009a209a409a609a809ac09ae09b009b209b40a6d0b150b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq441 r) rfl
  let h8 := pos h (eq442 r) rfl
  let h9 := pos h (eq570 r) rfl
  let h10 := pos h (eq571 r) rfl
  let h11 := pos h (eq572 r) rfl
  let h12 := pos h (eq573 r) rfl
  let h13 := pos h (eq574 r) rfl
  let h14 := pos h (eq1239 r) rfl
  let h15 := pos h (eq1240 r) rfl
  let h16 := pos h (eq1241 r) rfl
  let h17 := pos h (eq1242 r) rfl
  let h18 := pos h (eq1243 r) rfl
  let h19 := pos h (eq685 r) rfl
  let h20 := pos h (eq686 r) rfl
  let h21 := pos h (eq687 r) rfl
  let h22 := pos h (eq688 r) rfl
  let h23 := pos h (eq689 r) rfl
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
  let h35 := pos h (eq699 r) rfl
  let h36 := pos h (eq700 r) rfl
  let h37 := pos h (eq701 r) rfl
  let h38 := pos h (eq702 r) rfl
  let h39 := pos h (eq703 r) rfl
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
  fourTest r.q 4 2 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_10_up r 2 h9 h10 h11 h12 h13)
    (cut4_10_z_up r 10 3 h14 h15 h16 h17 h18)
    (cut2_4_z_10p r 4 h19 h20 h21 h22 h23)
    (cut2_3_z_up r 4 2 h24 h25 h26 h27 h28 h29)
    (cut2_10_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_10p r 2 h35 h36 h37 h38 h39)
    (cut3_2_z_up r 2 4 h40 h41 h42 h43 h44 h45)
    (cut3_10_z_up r 2 3 h46 h47 h48 h49 h50)
    (cut10_4_z_up r 3 10)
    (cut10_2_z_up r 3 4)
    (cut10_3_z_up r 3 2)

theorem seed15379 (r : Model) : Yes (asgn r) (seeds 15379) :=
  moveClause r 15379 (sparseMask 0xff036c036e0370037203740388038a038c038e03a003a203a403a6055a055c055e05600562059205940596059805aa05ac05ae05b00609064e065006520654067e068006820684069406960698069a07260728072a072c072e075407560758075a0768076a076c076e0a970b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq439 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq939 r) rfl
  let h10 := pos h (eq940 r) rfl
  let h11 := pos h (eq941 r) rfl
  let h12 := pos h (eq942 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq686 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq808 r) rfl
  let h28 := pos h (eq809 r) rfl
  let h29 := pos h (eq810 r) rfl
  let h30 := pos h (eq811 r) rfl
  let h31 := pos h (eq726 r) rfl
  let h32 := pos h (eq727 r) rfl
  let h33 := pos h (eq728 r) rfl
  let h34 := pos h (eq729 r) rfl
  let h35 := pos h (eq465 r) rfl
  let h36 := pos h (eq466 r) rfl
  let h37 := pos h (eq467 r) rfl
  let h38 := pos h (eq468 r) rfl
  let h39 := pos h (eq843 r) rfl
  let h40 := pos h (eq844 r) rfl
  let h41 := pos h (eq845 r) rfl
  let h42 := pos h (eq846 r) rfl
  let h43 := pos h (eq714 r) rfl
  let h44 := pos h (eq715 r) rfl
  let h45 := pos h (eq716 r) rfl
  let h46 := pos h (eq717 r) rfl
  let h47 := pos h (eq453 r) rfl
  let h48 := pos h (eq454 r) rfl
  let h49 := pos h (eq455 r) rfl
  let h50 := pos h (eq456 r) rfl
  let h51 := pos h (eq949 r) rfl
  let h52 := pos h (eq950 r) rfl
  let h53 := pos h (eq951 r) rfl
  let h54 := pos h (eq952 r) rfl
  fourTest r.q 4 2 6 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_6_5_up r 2 h9 h10 h11 h12)
    (cut4_5_z_6p r 5 h13 h14 h15 h16)
    (cut2_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_5_z_6p r 4 h27 h28 h29 h30)
    (cut6_4_z_up r 2 5 h31 h32 h33 h34)
    (cut6_2_z_up r 2 4 h35 h36 h37 h38)
    (cut6_5_z_up r 2 6 h39 h40 h41 h42)
    (cut5_4_6_up r 5 h43 h44 h45 h46)
    (cut5_2_6_up r 4 h47 h48 h49 h50)
    (cut5_6_z_up r 6 2 h51 h52 h53 h54)

theorem seed15380 (r : Model) : Yes (asgn r) (seeds 15380) :=
  moveClause r 15380 (sparseMask 0x107036a036c03700372037403a003a203a403a603b803ba03bc0558055a055e0560056205ac05ae05b005c205c405c607260728072a072c072e075207560758075a077c077e078007b507ea07ee07f007f2081208160818081a0838083a083c0a970b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq938 r) rfl
  let h10 := pos h (eq940 r) rfl
  let h11 := pos h (eq941 r) rfl
  let h12 := pos h (eq942 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1036 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq1014 r) rfl
  let h28 := pos h (eq1016 r) rfl
  let h29 := pos h (eq1017 r) rfl
  let h30 := pos h (eq1018 r) rfl
  let h31 := pos h (eq727 r) rfl
  let h32 := pos h (eq728 r) rfl
  let h33 := pos h (eq729 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq738 r) rfl
  let h42 := pos h (eq739 r) rfl
  let h43 := pos h (eq740 r) rfl
  let h44 := pos h (eq477 r) rfl
  let h45 := pos h (eq478 r) rfl
  let h46 := pos h (eq479 r) rfl
  let h47 := pos h (eq959 r) rfl
  let h48 := pos h (eq960 r) rfl
  let h49 := pos h (eq961 r) rfl
  fourTest r.q 4 2 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_6_7_up r 2 h9 h10 h11 h12)
    (cut4_7_z_6p r 7 h13 h14 h15 h16)
    (cut2_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_7_z_6p r 4 h27 h28 h29 h30)
    (cut6_4_z_7p r 2 h31 h32 h33)
    (cut6_2_z_up r 2 4 h34 h35 h36 h37)
    (cut6_7_z_up r 2 6 h38 h39 h40)
    (cut7_4_z_up r 6 7 h41 h42 h43)
    (cut7_2_z_up r 6 4 h44 h45 h46)
    (cut7_6_z_up r 6 2 h47 h48 h49)

theorem seed15381 (r : Model) : Yes (asgn r) (seeds 15381) :=
  moveClause r 15381 (sparseMask 0x10f036a036c036e0370037403a003a203a403a603e20558055a055c055e056205aa05ac05b005ec07260728072a072c072e075207540756075a079e09010926092a092c092e094209460948094a095c095e09600a970b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq441 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq938 r) rfl
  let h10 := pos h (eq939 r) rfl
  let h11 := pos h (eq940 r) rfl
  let h12 := pos h (eq942 r) rfl
  let h13 := pos h (eq1186 r) rfl
  let h14 := pos h (eq1188 r) rfl
  let h15 := pos h (eq1189 r) rfl
  let h16 := pos h (eq1190 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq687 r) rfl
  let h20 := pos h (eq688 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq1172 r) rfl
  let h28 := pos h (eq1174 r) rfl
  let h29 := pos h (eq1175 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq726 r) rfl
  let h32 := pos h (eq727 r) rfl
  let h33 := pos h (eq729 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq759 r) rfl
  let h42 := pos h (eq498 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 4 2 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_6_9_up r 2 h9 h10 h11 h12)
    (cut4_9_z_6p r 9 h13 h14 h15 h16)
    (cut2_4_z_9p r 4 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_9_z_6p r 4 h27 h28 h29 h30)
    (cut6_4_z_9p r 2 h31 h32 h33)
    (cut6_2_z_up r 2 4 h34 h35 h36 h37)
    (cut6_9_z_up r 2 6 h38 h39 h40)
    (cut9_4_z_up r 6 9 h41)
    (cut9_2_z_up r 6 4 h42)
    (cut9_6_z_up r 6 2 h43)

theorem seed15382 (r : Model) : Yes (asgn r) (seeds 15382) :=
  moveClause r 15382 (sparseMask 0x113036a036c036e0370037203a003a203a403a60558055a055c055e056005aa05ac05ae07260728072a072c072e0752075407560758097509940998099a099c09ac09b009b209b409c209c409c60a970b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq441 r) rfl
  let h8 := pos h (eq442 r) rfl
  let h9 := pos h (eq938 r) rfl
  let h10 := pos h (eq939 r) rfl
  let h11 := pos h (eq940 r) rfl
  let h12 := pos h (eq941 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1241 r) rfl
  let h15 := pos h (eq1242 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq687 r) rfl
  let h20 := pos h (eq688 r) rfl
  let h21 := pos h (eq689 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1229 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq726 r) rfl
  let h32 := pos h (eq727 r) rfl
  let h33 := pos h (eq728 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 4 2 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_6_10_up r 2 h9 h10 h11 h12)
    (cut4_10_z_6p r 10 h13 h14 h15 h16)
    (cut2_4_z_10p r 4 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_10_z_6p r 4 h27 h28 h29 h30)
    (cut6_4_z_10p r 2 h31 h32 h33)
    (cut6_2_z_up r 2 4 h34 h35 h36 h37)
    (cut6_10_z_up r 2 6 h38 h39 h40)
    (cut10_4_z_up r 6 10)
    (cut10_2_z_up r 6 4)
    (cut10_6_z_up r 6 2)

theorem seed15383 (r : Model) : Yes (asgn r) (seeds 15383) :=
  moveClause r 15383 (sparseMask 0xff036c036e0370037203740386038a038c038e03b803ba03bc055a055c055e05600562059005940596059805c205c405c6060f064c065006520654067c06800682068406aa06ac06ae07ea07ec07ee07f007f2081408160818081a08260828082a082c0aa10b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq439 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1037 r) rfl
  let h12 := pos h (eq1038 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq686 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1015 r) rfl
  let h24 := pos h (eq1016 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq807 r) rfl
  let h28 := pos h (eq809 r) rfl
  let h29 := pos h (eq810 r) rfl
  let h30 := pos h (eq811 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq740 r) rfl
  let h34 := pos h (eq477 r) rfl
  let h35 := pos h (eq478 r) rfl
  let h36 := pos h (eq479 r) rfl
  let h37 := pos h (eq854 r) rfl
  let h38 := pos h (eq855 r) rfl
  let h39 := pos h (eq856 r) rfl
  let h40 := pos h (eq713 r) rfl
  let h41 := pos h (eq715 r) rfl
  let h42 := pos h (eq716 r) rfl
  let h43 := pos h (eq717 r) rfl
  let h44 := pos h (eq452 r) rfl
  let h45 := pos h (eq454 r) rfl
  let h46 := pos h (eq455 r) rfl
  let h47 := pos h (eq456 r) rfl
  let h48 := pos h (eq1044 r) rfl
  let h49 := pos h (eq1045 r) rfl
  let h50 := pos h (eq1046 r) rfl
  let h51 := pos h (eq1047 r) rfl
  fourTest r.q 4 2 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_5_up r 2 h9 h10 h11 h12)
    (cut4_5_z_7p r 5 h13 h14 h15 h16)
    (cut2_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut2_7_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_5_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_up r 2 5 h31 h32 h33)
    (cut7_2_z_up r 2 4 h34 h35 h36)
    (cut7_5_z_up r 2 7 h37 h38 h39)
    (cut5_4_7_up r 5 h40 h41 h42 h43)
    (cut5_2_7_up r 4 h44 h45 h46 h47)
    (cut5_7_z_up r 7 2 h48 h49 h50 h51)

theorem seed15384 (r : Model) : Yes (asgn r) (seeds 15384) :=
  moveClause r 15384 (sparseMask 0x103036a036e03700372037403a203a403a603b803ba03bc0558055c055e0560056205ac05ae05b005c205c405c606ed0726072a072c072e075207560758075a077c077e078007ea07ec07ee07f007f2081208160818081a0838083a083c0aa10b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1034 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1037 r) rfl
  let h12 := pos h (eq1038 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1015 r) rfl
  let h24 := pos h (eq1016 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq916 r) rfl
  let h28 := pos h (eq918 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq920 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq740 r) rfl
  let h34 := pos h (eq477 r) rfl
  let h35 := pos h (eq478 r) rfl
  let h36 := pos h (eq479 r) rfl
  let h37 := pos h (eq959 r) rfl
  let h38 := pos h (eq960 r) rfl
  let h39 := pos h (eq961 r) rfl
  let h40 := pos h (eq727 r) rfl
  let h41 := pos h (eq728 r) rfl
  let h42 := pos h (eq729 r) rfl
  let h43 := pos h (eq466 r) rfl
  let h44 := pos h (eq467 r) rfl
  let h45 := pos h (eq468 r) rfl
  let h46 := pos h (eq1053 r) rfl
  let h47 := pos h (eq1054 r) rfl
  let h48 := pos h (eq1055 r) rfl
  fourTest r.q 4 2 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_6_up r 2 h9 h10 h11 h12)
    (cut4_6_z_7p r 6 h13 h14 h15 h16)
    (cut2_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut2_7_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_6_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_up r 2 6 h31 h32 h33)
    (cut7_2_z_up r 2 4 h34 h35 h36)
    (cut7_6_z_up r 2 7 h37 h38 h39)
    (cut6_4_7_up r 6 h40 h41 h42)
    (cut6_2_7_up r 4 h43 h44 h45)
    (cut6_7_z_up r 7 2 h46 h47 h48)

theorem seed15385 (r : Model) : Yes (asgn r) (seeds 15385) :=
  moveClause r 15385 (sparseMask 0x113036a036c036e0370037203b803ba03bc0558055a055c055e056005c205c407ea07ec07ee07f007f20812081408160818097909940996099a099c09ac09ae09b209b409ca09cc0aa10b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq441 r) rfl
  let h8 := pos h (eq442 r) rfl
  let h9 := pos h (eq1034 r) rfl
  let h10 := pos h (eq1035 r) rfl
  let h11 := pos h (eq1036 r) rfl
  let h12 := pos h (eq1037 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1242 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq687 r) rfl
  let h20 := pos h (eq688 r) rfl
  let h21 := pos h (eq689 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1015 r) rfl
  let h24 := pos h (eq1016 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1228 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 4 2 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_10_up r 2 h9 h10 h11 h12)
    (cut4_10_z_7p r 10 h13 h14 h15 h16)
    (cut2_4_z_10p r 4 h17 h18 h19 h20 h21)
    (cut2_7_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_10_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_10p r 2 h31 h32)
    (cut7_2_z_up r 2 4 h33 h34 h35)
    (cut7_10_z_up r 2 7 h36 h37)
    (cut10_4_z_up r 7 10)
    (cut10_2_z_up r 7 4)
    (cut10_7_z_up r 7 2)

theorem seed15386 (r : Model) : Yes (asgn r) (seeds 15386) :=
  moveClause r 15386 (sparseMask 0xff036c036e03700372037403860388038c038e03ce03d0055a055c055e05600562059005920596059805d805da0615064c064e06520654067c067e0682068406be06c00898089a089c089e08a008be08c008c208c408ce08d008d208d40aa90b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq439 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1120 r) rfl
  let h10 := pos h (eq1121 r) rfl
  let h11 := pos h (eq1122 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq686 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq807 r) rfl
  let h28 := pos h (eq808 r) rfl
  let h29 := pos h (eq810 r) rfl
  let h30 := pos h (eq811 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq750 r) rfl
  let h33 := pos h (eq488 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq713 r) rfl
  let h38 := pos h (eq714 r) rfl
  let h39 := pos h (eq716 r) rfl
  let h40 := pos h (eq717 r) rfl
  let h41 := pos h (eq452 r) rfl
  let h42 := pos h (eq453 r) rfl
  let h43 := pos h (eq455 r) rfl
  let h44 := pos h (eq456 r) rfl
  let h45 := pos h (eq1128 r) rfl
  let h46 := pos h (eq1129 r) rfl
  let h47 := pos h (eq1130 r) rfl
  let h48 := pos h (eq1131 r) rfl
  fourTest r.q 4 2 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_5_up r 2 h9 h10 h11 h12)
    (cut4_5_z_8p r 5 h13 h14 h15 h16)
    (cut2_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_5_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_up r 2 5 h31 h32)
    (cut8_2_z_up r 2 4 h33 h34)
    (cut8_5_z_up r 2 8 h35 h36)
    (cut5_4_8_up r 5 h37 h38 h39 h40)
    (cut5_2_8_up r 4 h41 h42 h43 h44)
    (cut5_8_z_up r 8 2 h45 h46 h47 h48)

theorem seed15387 (r : Model) : Yes (asgn r) (seeds 15387) :=
  moveClause r 15387 (sparseMask 0x103036a036e03700372037403a003a403a603ce03d00558055c055e0560056205aa05ae05b005d805da06f307260728072c072e075207540758075a078e07900898089a089c089e08a008bc08c008c208c408de08e008e20aa90b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1121 r) rfl
  let h11 := pos h (eq1122 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq916 r) rfl
  let h28 := pos h (eq917 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq920 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq750 r) rfl
  let h33 := pos h (eq488 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq726 r) rfl
  let h38 := pos h (eq728 r) rfl
  let h39 := pos h (eq729 r) rfl
  let h40 := pos h (eq465 r) rfl
  let h41 := pos h (eq467 r) rfl
  let h42 := pos h (eq468 r) rfl
  let h43 := pos h (eq1136 r) rfl
  let h44 := pos h (eq1137 r) rfl
  let h45 := pos h (eq1138 r) rfl
  fourTest r.q 4 2 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_6_up r 2 h9 h10 h11 h12)
    (cut4_6_z_8p r 6 h13 h14 h15 h16)
    (cut2_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_6_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_up r 2 6 h31 h32)
    (cut8_2_z_up r 2 4 h33 h34)
    (cut8_6_z_up r 2 8 h35 h36)
    (cut6_4_8_up r 6 h37 h38 h39)
    (cut6_2_8_up r 4 h40 h41 h42)
    (cut6_8_z_up r 8 2 h43 h44 h45)

theorem seed15388 (r : Model) : Yes (asgn r) (seeds 15388) :=
  moveClause r 15388 (sparseMask 0x107036a036c03700372037403ba03bc03ce03d00558055a055e0560056205c405c605d805da07bb07ea07ec07f007f2081208140818081a0848084a0898089a089c089e08a008bc08be08c208c408ec08ee0aa90b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1120 r) rfl
  let h11 := pos h (eq1122 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1035 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq1014 r) rfl
  let h28 := pos h (eq1015 r) rfl
  let h29 := pos h (eq1017 r) rfl
  let h30 := pos h (eq1018 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq750 r) rfl
  let h33 := pos h (eq488 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq739 r) rfl
  let h38 := pos h (eq740 r) rfl
  let h39 := pos h (eq478 r) rfl
  let h40 := pos h (eq479 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 4 2 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_7_up r 2 h9 h10 h11 h12)
    (cut4_7_z_8p r 7 h13 h14 h15 h16)
    (cut2_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_7_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_up r 2 7 h31 h32)
    (cut8_2_z_up r 2 4 h33 h34)
    (cut8_7_z_up r 2 8 h35 h36)
    (cut7_4_8_up r 7 h37 h38)
    (cut7_2_8_up r 4 h39 h40)
    (cut7_8_z_up r 8 2 h41 h42)

theorem seed15389 (r : Model) : Yes (asgn r) (seeds 15389) :=
  moveClause r 15389 (sparseMask 0x10f036a036c036e0370037403ce03d003e20558055a055c055e056205da05ec0898089a089c089e08a008bc08be08c008c408f6090909260928092a092e094209440946094a096e0aa90b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq441 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1120 r) rfl
  let h11 := pos h (eq1121 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq1186 r) rfl
  let h14 := pos h (eq1187 r) rfl
  let h15 := pos h (eq1188 r) rfl
  let h16 := pos h (eq1190 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq687 r) rfl
  let h20 := pos h (eq688 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq1172 r) rfl
  let h28 := pos h (eq1173 r) rfl
  let h29 := pos h (eq1174 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq750 r) rfl
  let h32 := pos h (eq488 r) rfl
  let h33 := pos h (eq489 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq759 r) rfl
  let h36 := pos h (eq498 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 4 2 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_9_up r 2 h9 h10 h11 h12)
    (cut4_9_z_8p r 9 h13 h14 h15 h16)
    (cut2_4_z_9p r 4 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_9_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_9p r 2 h31)
    (cut8_2_z_up r 2 4 h32 h33)
    (cut8_9_z_up r 2 8 h34)
    (cut9_4_z_up r 8 9 h35)
    (cut9_2_z_up r 8 4 h36)
    (cut9_8_z_up r 8 2 h37)

theorem seed15390 (r : Model) : Yes (asgn r) (seeds 15390) :=
  moveClause r 15390 (sparseMask 0x113036a036c036e0370037203ce03d00558055a055c055e056005d80898089a089c089e08a008bc08be08c008c2097d099409960998099c09ac09ae09b009b409d00aa90b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq441 r) rfl
  let h8 := pos h (eq442 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1120 r) rfl
  let h11 := pos h (eq1121 r) rfl
  let h12 := pos h (eq1122 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq687 r) rfl
  let h20 := pos h (eq688 r) rfl
  let h21 := pos h (eq689 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1228 r) rfl
  let h29 := pos h (eq1229 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq488 r) rfl
  let h33 := pos h (eq489 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 4 2 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_10_up r 2 h9 h10 h11 h12)
    (cut4_10_z_8p r 10 h13 h14 h15 h16)
    (cut2_4_z_10p r 4 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_10_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_10p r 2 h31)
    (cut8_2_z_up r 2 4 h32 h33)
    (cut8_10_z_up r 2 8 h34)
    (cut10_4_z_up r 8 10)
    (cut10_2_z_up r 8 4)
    (cut10_8_z_up r 8 2)

theorem seed15391 (r : Model) : Yes (asgn r) (seeds 15391) :=
  moveClause r 15391 (sparseMask 0xff036c036e03700372037403860388038a038e03e2055a055c055e05600562059005920594059805ec061b064c064e06500654067c067e0680068406d009260928092a092c092e094409460948094a09500952095409560aaf0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq439 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1187 r) rfl
  let h10 := pos h (eq1188 r) rfl
  let h11 := pos h (eq1189 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq833 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq686 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq807 r) rfl
  let h28 := pos h (eq808 r) rfl
  let h29 := pos h (eq809 r) rfl
  let h30 := pos h (eq811 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq713 r) rfl
  let h35 := pos h (eq714 r) rfl
  let h36 := pos h (eq715 r) rfl
  let h37 := pos h (eq717 r) rfl
  let h38 := pos h (eq452 r) rfl
  let h39 := pos h (eq453 r) rfl
  let h40 := pos h (eq454 r) rfl
  let h41 := pos h (eq456 r) rfl
  let h42 := pos h (eq1193 r) rfl
  let h43 := pos h (eq1194 r) rfl
  let h44 := pos h (eq1195 r) rfl
  let h45 := pos h (eq1196 r) rfl
  fourTest r.q 4 2 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_5_up r 2 h9 h10 h11 h12)
    (cut4_5_z_9p r 5 h13 h14 h15 h16)
    (cut2_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut2_9_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_5_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 2 5 h31)
    (cut9_2_z_up r 2 4 h32)
    (cut9_5_z_up r 2 9 h33)
    (cut5_4_9_up r 5 h34 h35 h36 h37)
    (cut5_2_9_up r 4 h38 h39 h40 h41)
    (cut5_9_z_up r 9 2 h42 h43 h44 h45)

theorem seed15392 (r : Model) : Yes (asgn r) (seeds 15392) :=
  moveClause r 15392 (sparseMask 0x103036a036e03700372037403a003a203a603e20558055c055e0560056205aa05ac05b005ec06f907260728072a072e075207540756075a079e09260928092a092c092e094209460948094a095c095e09600aaf0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1188 r) rfl
  let h11 := pos h (eq1189 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq916 r) rfl
  let h28 := pos h (eq917 r) rfl
  let h29 := pos h (eq918 r) rfl
  let h30 := pos h (eq920 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq729 r) rfl
  let h37 := pos h (eq465 r) rfl
  let h38 := pos h (eq466 r) rfl
  let h39 := pos h (eq468 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 4 2 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_6_up r 2 h9 h10 h11 h12)
    (cut4_6_z_9p r 6 h13 h14 h15 h16)
    (cut2_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut2_9_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_6_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 2 6 h31)
    (cut9_2_z_up r 2 4 h32)
    (cut9_6_z_up r 2 9 h33)
    (cut6_4_9_up r 6 h34 h35 h36)
    (cut6_2_9_up r 4 h37 h38 h39)
    (cut6_9_z_up r 9 2 h40 h41 h42)

theorem seed15393 (r : Model) : Yes (asgn r) (seeds 15393) :=
  moveClause r 15393 (sparseMask 0x107036a036c03700372037403b803bc03e20558055a055e0560056205c205c605ec07c107ea07ec07ee07f2081208140816081a085609260928092a092c092e094209440948094a096609680aaf0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1187 r) rfl
  let h11 := pos h (eq1189 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1035 r) rfl
  let h15 := pos h (eq1036 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq1014 r) rfl
  let h28 := pos h (eq1015 r) rfl
  let h29 := pos h (eq1016 r) rfl
  let h30 := pos h (eq1018 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq738 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq477 r) rfl
  let h37 := pos h (eq479 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 4 2 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_7_up r 2 h9 h10 h11 h12)
    (cut4_7_z_9p r 7 h13 h14 h15 h16)
    (cut2_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut2_9_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_7_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 2 7 h31)
    (cut9_2_z_up r 2 4 h32)
    (cut9_7_z_up r 2 9 h33)
    (cut7_4_9_up r 7 h34 h35)
    (cut7_2_9_up r 4 h36 h37)
    (cut7_9_z_up r 9 2 h38 h39)

theorem seed15394 (r : Model) : Yes (asgn r) (seeds 15394) :=
  moveClause r 15394 (sparseMask 0x10b036a036c036e0372037403d003e20558055a055c0560056205da05ec08730898089a089c08a008bc08be08c008c408f609260928092a092c092e094209440946094a096e0aaf0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1187 r) rfl
  let h11 := pos h (eq1188 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq1119 r) rfl
  let h14 := pos h (eq1120 r) rfl
  let h15 := pos h (eq1121 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq687 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1103 r) rfl
  let h30 := pos h (eq1105 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq750 r) rfl
  let h35 := pos h (eq489 r) rfl
  let h36 := pos h (eq1208 r) rfl
  fourTest r.q 4 2 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_8_up r 2 h9 h10 h11 h12)
    (cut4_8_z_9p r 8 h13 h14 h15 h16)
    (cut2_4_z_8p r 4 h17 h18 h19 h20 h21)
    (cut2_9_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_8_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 2 8 h31)
    (cut9_2_z_up r 2 4 h32)
    (cut9_8_z_up r 2 9 h33)
    (cut8_4_9_up r 8 h34)
    (cut8_2_9_up r 4 h35)
    (cut8_9_z_up r 9 2 h36)

theorem seed15395 (r : Model) : Yes (asgn r) (seeds 15395) :=
  moveClause r 15395 (sparseMask 0x113036a036c036e0370037203e20558055a055c055e056009260928092a092c092e09420944094609480981099409960998099a09ac09ae09b009b20aaf0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq441 r) rfl
  let h8 := pos h (eq442 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1187 r) rfl
  let h11 := pos h (eq1188 r) rfl
  let h12 := pos h (eq1189 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq1242 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq687 r) rfl
  let h20 := pos h (eq688 r) rfl
  let h21 := pos h (eq689 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1228 r) rfl
  let h29 := pos h (eq1229 r) rfl
  let h30 := pos h (eq1230 r) rfl
  let h31 := pos h (eq498 r) rfl
  fourTest r.q 4 2 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_2_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_10_up r 2 h9 h10 h11 h12)
    (cut4_10_z_9p r 10 h13 h14 h15 h16)
    (cut2_4_z_10p r 4 h17 h18 h19 h20 h21)
    (cut2_9_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_10_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_10p r 2)
    (cut9_2_z_up r 2 4 h31)
    (cut9_10_z_up r 2 9)
    (cut10_4_z_up r 9 10)
    (cut10_2_z_up r 9 4)
    (cut10_9_z_up r 9 2)

theorem seed15396 (r : Model) : Yes (asgn r) (seeds 15396) :=
  moveClause r 15396 (sparseMask 0xff036c036e03700372037403860388038a038c055a055c055e0560056205900592059405960621064c064e06500652067c067e06800682099409960998099a099c09ae09b009b209b409b809ba09bc09be0ab30b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq439 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1240 r) rfl
  let h10 := pos h (eq1241 r) rfl
  let h11 := pos h (eq1242 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq833 r) rfl
  let h16 := pos h (eq834 r) rfl
  let h17 := pos h (eq686 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  let h26 := pos h (eq1231 r) rfl
  let h27 := pos h (eq807 r) rfl
  let h28 := pos h (eq808 r) rfl
  let h29 := pos h (eq809 r) rfl
  let h30 := pos h (eq810 r) rfl
  let h31 := pos h (eq713 r) rfl
  let h32 := pos h (eq714 r) rfl
  let h33 := pos h (eq715 r) rfl
  let h34 := pos h (eq716 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq1245 r) rfl
  let h40 := pos h (eq1246 r) rfl
  let h41 := pos h (eq1247 r) rfl
  let h42 := pos h (eq1248 r) rfl
  fourTest r.q 4 2 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_5_up r 2 h9 h10 h11 h12)
    (cut4_5_z_10p r 5 h13 h14 h15 h16)
    (cut2_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut2_10_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_5_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 2 5)
    (cut10_2_z_up r 2 4)
    (cut10_5_z_up r 2 10)
    (cut5_4_10_up r 5 h31 h32 h33 h34)
    (cut5_2_10_up r 4 h35 h36 h37 h38)
    (cut5_10_z_up r 10 2 h39 h40 h41 h42)

theorem seed15397 (r : Model) : Yes (asgn r) (seeds 15397) :=
  moveClause r 15397 (sparseMask 0x103036a036e03700372037403a003a203a40558055c055e0560056205aa05ac05ae06ff07260728072a072c0752075407560758099409960998099a099c09ac09b009b209b409c209c409c60ab30b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq440 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1241 r) rfl
  let h11 := pos h (eq1242 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq941 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq687 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  let h26 := pos h (eq1231 r) rfl
  let h27 := pos h (eq916 r) rfl
  let h28 := pos h (eq917 r) rfl
  let h29 := pos h (eq918 r) rfl
  let h30 := pos h (eq919 r) rfl
  let h31 := pos h (eq726 r) rfl
  let h32 := pos h (eq727 r) rfl
  let h33 := pos h (eq728 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 4 2 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_6_up r 2 h9 h10 h11 h12)
    (cut4_6_z_10p r 6 h13 h14 h15 h16)
    (cut2_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut2_10_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_6_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 2 6)
    (cut10_2_z_up r 2 4)
    (cut10_6_z_up r 2 10)
    (cut6_4_10_up r 6 h31 h32 h33)
    (cut6_2_10_up r 4 h34 h35 h36)
    (cut6_10_z_up r 10 2 h37 h38 h39)

theorem seed15398 (r : Model) : Yes (asgn r) (seeds 15398) :=
  moveClause r 15398 (sparseMask 0x107036a036c03700372037403b803ba0558055a055e0560056205c205c407c707ea07ec07ee07f00812081408160818099409960998099a099c09ac09ae09b209b409ca09cc0ab30b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq441 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1240 r) rfl
  let h11 := pos h (eq1242 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1035 r) rfl
  let h15 := pos h (eq1036 r) rfl
  let h16 := pos h (eq1037 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq688 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  let h26 := pos h (eq1231 r) rfl
  let h27 := pos h (eq1014 r) rfl
  let h28 := pos h (eq1015 r) rfl
  let h29 := pos h (eq1016 r) rfl
  let h30 := pos h (eq1017 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 4 2 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_7_up r 2 h9 h10 h11 h12)
    (cut4_7_z_10p r 7 h13 h14 h15 h16)
    (cut2_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut2_10_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_7_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 2 7)
    (cut10_2_z_up r 2 4)
    (cut10_7_z_up r 2 10)
    (cut7_4_10_up r 7 h31 h32)
    (cut7_2_10_up r 4 h33 h34)
    (cut7_10_z_up r 10 2 h35 h36)

theorem seed15399 (r : Model) : Yes (asgn r) (seeds 15399) :=
  moveClause r 15399 (sparseMask 0x10b036a036c036e0372037403ce0558055a055c0560056205d808790898089a089c089e08bc08be08c008c2099409960998099a099c09ac09ae09b009b409d00ab30b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq442 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1240 r) rfl
  let h11 := pos h (eq1241 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq1119 r) rfl
  let h14 := pos h (eq1120 r) rfl
  let h15 := pos h (eq1121 r) rfl
  let h16 := pos h (eq1122 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq687 r) rfl
  let h20 := pos h (eq689 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  let h26 := pos h (eq1231 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1103 r) rfl
  let h30 := pos h (eq1104 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq488 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 4 2 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_8_up r 2 h9 h10 h11 h12)
    (cut4_8_z_10p r 8 h13 h14 h15 h16)
    (cut2_4_z_8p r 4 h17 h18 h19 h20 h21)
    (cut2_10_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_8_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 2 8)
    (cut10_2_z_up r 2 4)
    (cut10_8_z_up r 2 10)
    (cut8_4_10_up r 8 h31)
    (cut8_2_10_up r 4 h32)
    (cut8_10_z_up r 10 2 h33)

theorem seed15400 (r : Model) : Yes (asgn r) (seeds 15400) :=
  moveClause r 15400 (sparseMask 0x10f036a036c036e037003740558055a055c055e0562090f09260928092a092c0942094409460948099409960998099a099c09ac09ae09b009b20ab30b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1435 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq438 r) rfl
  let h5 := pos h (eq439 r) rfl
  let h6 := pos h (eq440 r) rfl
  let h7 := pos h (eq441 r) rfl
  let h8 := pos h (eq443 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1240 r) rfl
  let h11 := pos h (eq1241 r) rfl
  let h12 := pos h (eq1242 r) rfl
  let h13 := pos h (eq1186 r) rfl
  let h14 := pos h (eq1187 r) rfl
  let h15 := pos h (eq1188 r) rfl
  let h16 := pos h (eq1189 r) rfl
  let h17 := pos h (eq685 r) rfl
  let h18 := pos h (eq686 r) rfl
  let h19 := pos h (eq687 r) rfl
  let h20 := pos h (eq688 r) rfl
  let h21 := pos h (eq690 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  let h26 := pos h (eq1231 r) rfl
  let h27 := pos h (eq1172 r) rfl
  let h28 := pos h (eq1173 r) rfl
  let h29 := pos h (eq1174 r) rfl
  let h30 := pos h (eq1175 r) rfl
  fourTest r.q 4 2 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_2_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_9_up r 2 h9 h10 h11 h12)
    (cut4_9_z_10p r 9 h13 h14 h15 h16)
    (cut2_4_z_9p r 4 h17 h18 h19 h20 h21)
    (cut2_10_z_up r 4 2 h22 h23 h24 h25 h26)
    (cut2_9_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 2 9)
    (cut10_2_z_up r 2 4)
    (cut10_9_z_up r 2 10)
    (cut9_4_10_up r 9)
    (cut9_2_10_up r 4)
    (cut9_10_z_up r 10 2)

theorem seed15401 (r : Model) : Yes (asgn r) (seeds 15401) :=
  moveClause r 15401 (sparseMask 0xc800cc00d000d400d800dc00ff0106010a010e0112011601340138013c014001440404040a04100416041c0422047404760478047a047c048e049004920494049605120518051e0524052a05760578057a057c057e05900592059405960598060c06120618061e0624066406660668066a066c067c067e06800682068409e90b410b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq571 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq132 r) rfl
  let h10 := pos h (eq134 r) rfl
  let h11 := pos h (eq136 r) rfl
  let h12 := pos h (eq138 r) rfl
  let h13 := pos h (eq140 r) rfl
  let h14 := pos h (eq831 r) rfl
  let h15 := pos h (eq832 r) rfl
  let h16 := pos h (eq833 r) rfl
  let h17 := pos h (eq834 r) rfl
  let h18 := pos h (eq835 r) rfl
  let h19 := pos h (eq700 r) rfl
  let h20 := pos h (eq701 r) rfl
  let h21 := pos h (eq702 r) rfl
  let h22 := pos h (eq703 r) rfl
  let h23 := pos h (eq704 r) rfl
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
  let h35 := pos h (eq650 r) rfl
  let h36 := pos h (eq653 r) rfl
  let h37 := pos h (eq656 r) rfl
  let h38 := pos h (eq659 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq713 r) rfl
  let h52 := pos h (eq714 r) rfl
  let h53 := pos h (eq715 r) rfl
  let h54 := pos h (eq716 r) rfl
  let h55 := pos h (eq717 r) rfl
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
  fourTest r.q 4 3 0 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_5_up r 3 h9 h10 h11 h12 h13)
    (cut4_5_z_up r 5 0 h14 h15 h16 h17 h18)
    (cut3_4_z_5p r 4 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_5_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_5p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut0_5_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut5_4_z_up r 0 5 h51 h52 h53 h54 h55)
    (cut5_3_z_up r 0 4 h56 h57 h58 h59 h60)
    (cut5_0_z_up r 0 3 h61 h62 h63 h64 h65)

theorem seed15402 (r : Model) : Yes (asgn r) (seeds 15402) :=
  moveClause r 15402 (sparseMask 0xc800cc00d000d400d800dc01020103010a010e01120116016001640168016c0404040a04100416041c0422047204760478047a047c04a804aa04ac04ae050c0518051e0524052a05740578057a057c057e05aa05ac05ae05b006ea06f006f606fc0702073c073e0740074207440752075407560758075a09e90b410bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq130 r) rfl
  let h10 := pos h (eq134 r) rfl
  let h11 := pos h (eq136 r) rfl
  let h12 := pos h (eq138 r) rfl
  let h13 := pos h (eq140 r) rfl
  let h14 := pos h (eq938 r) rfl
  let h15 := pos h (eq939 r) rfl
  let h16 := pos h (eq940 r) rfl
  let h17 := pos h (eq941 r) rfl
  let h18 := pos h (eq942 r) rfl
  let h19 := pos h (eq699 r) rfl
  let h20 := pos h (eq701 r) rfl
  let h21 := pos h (eq702 r) rfl
  let h22 := pos h (eq703 r) rfl
  let h23 := pos h (eq704 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq653 r) rfl
  let h37 := pos h (eq656 r) rfl
  let h38 := pos h (eq659 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  let h55 := pos h (eq597 r) rfl
  let h56 := pos h (eq598 r) rfl
  let h57 := pos h (eq599 r) rfl
  let h58 := pos h (eq600 r) rfl
  let h59 := pos h (eq177 r) rfl
  let h60 := pos h (eq179 r) rfl
  let h61 := pos h (eq181 r) rfl
  let h62 := pos h (eq183 r) rfl
  fourTest r.q 4 3 0 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_6_up r 3 h9 h10 h11 h12 h13)
    (cut4_6_z_up r 6 0 h14 h15 h16 h17 h18)
    (cut3_4_z_6p r 4 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_6_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_6p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut0_6_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut6_4_z_up r 0 6 h51 h52 h53 h54)
    (cut6_3_z_up r 0 4 h55 h56 h57 h58)
    (cut6_0_z_up r 0 3 h59 h60 h61 h62)

theorem seed15403 (r : Model) : Yes (asgn r) (seeds 15403) :=
  moveClause r 15403 (sparseMask 0xc800cc00d000d400d800dc010201060107010e011201160186018a018e0404040a04100416041c0422047204740478047a047c04c004c204c4050c0512051e0524052a05740576057a057c057e05c205c405c607b407b807be07c407ca07fe08000802080408060812081408160818081a09e90b410c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq130 r) rfl
  let h10 := pos h (eq132 r) rfl
  let h11 := pos h (eq136 r) rfl
  let h12 := pos h (eq138 r) rfl
  let h13 := pos h (eq140 r) rfl
  let h14 := pos h (eq1034 r) rfl
  let h15 := pos h (eq1035 r) rfl
  let h16 := pos h (eq1036 r) rfl
  let h17 := pos h (eq1037 r) rfl
  let h18 := pos h (eq1038 r) rfl
  let h19 := pos h (eq699 r) rfl
  let h20 := pos h (eq700 r) rfl
  let h21 := pos h (eq702 r) rfl
  let h22 := pos h (eq703 r) rfl
  let h23 := pos h (eq704 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq650 r) rfl
  let h37 := pos h (eq656 r) rfl
  let h38 := pos h (eq659 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq738 r) rfl
  let h52 := pos h (eq739 r) rfl
  let h53 := pos h (eq740 r) rfl
  let h54 := pos h (eq609 r) rfl
  let h55 := pos h (eq610 r) rfl
  let h56 := pos h (eq611 r) rfl
  let h57 := pos h (eq196 r) rfl
  let h58 := pos h (eq198 r) rfl
  let h59 := pos h (eq200 r) rfl
  fourTest r.q 4 3 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_7_up r 3 h9 h10 h11 h12 h13)
    (cut4_7_z_up r 7 0 h14 h15 h16 h17 h18)
    (cut3_4_z_7p r 4 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_7_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_7p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut0_7_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut7_4_z_up r 0 7 h51 h52 h53)
    (cut7_3_z_up r 0 4 h54 h55 h56)
    (cut7_0_z_up r 0 3 h57 h58 h59)

theorem seed15404 (r : Model) : Yes (asgn r) (seeds 15404) :=
  moveClause r 15404 (sparseMask 0xc800cc00d000d400d800dc01020106010a010b0112011601a601aa0404040a04100416041c0422047204740476047a047c04d604d8050c051205180524052a057405760578057c057e05d805da0868086c08700876087c08aa08ac08ae08b008b208bc08be08c008c208c409e90b410c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq130 r) rfl
  let h10 := pos h (eq132 r) rfl
  let h11 := pos h (eq134 r) rfl
  let h12 := pos h (eq138 r) rfl
  let h13 := pos h (eq140 r) rfl
  let h14 := pos h (eq1119 r) rfl
  let h15 := pos h (eq1120 r) rfl
  let h16 := pos h (eq1121 r) rfl
  let h17 := pos h (eq1122 r) rfl
  let h18 := pos h (eq1123 r) rfl
  let h19 := pos h (eq699 r) rfl
  let h20 := pos h (eq700 r) rfl
  let h21 := pos h (eq701 r) rfl
  let h22 := pos h (eq703 r) rfl
  let h23 := pos h (eq704 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq650 r) rfl
  let h37 := pos h (eq653 r) rfl
  let h38 := pos h (eq659 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq749 r) rfl
  let h52 := pos h (eq750 r) rfl
  let h53 := pos h (eq620 r) rfl
  let h54 := pos h (eq621 r) rfl
  let h55 := pos h (eq212 r) rfl
  let h56 := pos h (eq214 r) rfl
  fourTest r.q 4 3 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_8_up r 3 h9 h10 h11 h12 h13)
    (cut4_8_z_up r 8 0 h14 h15 h16 h17 h18)
    (cut3_4_z_8p r 4 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_8_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_8p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut0_8_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut8_4_z_up r 0 8 h51 h52)
    (cut8_3_z_up r 0 4 h53 h54)
    (cut8_0_z_up r 0 3 h55 h56)

theorem seed15405 (r : Model) : Yes (asgn r) (seeds 15405) :=
  moveClause r 15405 (sparseMask 0xc800cc00d000d400d800dc01020106010a010e010f011601c00404040a04100416041c04220472047404760478047c04ea050c05120518051e052a057405760578057a057e05ec090009040908090c0912093409360938093a093c0942094409460948094a09e90b410c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq573 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq130 r) rfl
  let h10 := pos h (eq132 r) rfl
  let h11 := pos h (eq134 r) rfl
  let h12 := pos h (eq136 r) rfl
  let h13 := pos h (eq140 r) rfl
  let h14 := pos h (eq1186 r) rfl
  let h15 := pos h (eq1187 r) rfl
  let h16 := pos h (eq1188 r) rfl
  let h17 := pos h (eq1189 r) rfl
  let h18 := pos h (eq1190 r) rfl
  let h19 := pos h (eq699 r) rfl
  let h20 := pos h (eq700 r) rfl
  let h21 := pos h (eq701 r) rfl
  let h22 := pos h (eq702 r) rfl
  let h23 := pos h (eq704 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq650 r) rfl
  let h37 := pos h (eq653 r) rfl
  let h38 := pos h (eq656 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq759 r) rfl
  let h52 := pos h (eq630 r) rfl
  let h53 := pos h (eq225 r) rfl
  fourTest r.q 4 3 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_9_up r 3 h9 h10 h11 h12 h13)
    (cut4_9_z_up r 9 0 h14 h15 h16 h17 h18)
    (cut3_4_z_9p r 4 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_9_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_9p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut0_9_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut9_4_z_up r 0 9 h51)
    (cut9_3_z_up r 0 4 h52)
    (cut9_0_z_up r 0 3 h53)

theorem seed15406 (r : Model) : Yes (asgn r) (seeds 15406) :=
  moveClause r 15406 (sparseMask 0xc800cc00d000d400d800dc01020106010a010e011201130404040a04100416041c04220472047404760478047a050c05120518051e0524057405760578057a057c09740978097c0980098409a009a209a409a609a809ac09ae09b009b209b409e90b410ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq573 r) rfl
  let h8 := pos h (eq574 r) rfl
  let h9 := pos h (eq130 r) rfl
  let h10 := pos h (eq132 r) rfl
  let h11 := pos h (eq134 r) rfl
  let h12 := pos h (eq136 r) rfl
  let h13 := pos h (eq138 r) rfl
  let h14 := pos h (eq1239 r) rfl
  let h15 := pos h (eq1240 r) rfl
  let h16 := pos h (eq1241 r) rfl
  let h17 := pos h (eq1242 r) rfl
  let h18 := pos h (eq1243 r) rfl
  let h19 := pos h (eq699 r) rfl
  let h20 := pos h (eq700 r) rfl
  let h21 := pos h (eq701 r) rfl
  let h22 := pos h (eq702 r) rfl
  let h23 := pos h (eq703 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq650 r) rfl
  let h37 := pos h (eq653 r) rfl
  let h38 := pos h (eq656 r) rfl
  let h39 := pos h (eq659 r) rfl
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
  fourTest r.q 4 3 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_10_up r 3 h9 h10 h11 h12 h13)
    (cut4_10_z_up r 10 0 h14 h15 h16 h17 h18)
    (cut3_4_z_10p r 4 h19 h20 h21 h22 h23)
    (cut3_0_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_10_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_10p r 3 h35 h36 h37 h38 h39)
    (cut0_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut0_10_z_up r 3 0 h46 h47 h48 h49 h50)
    (cut10_4_z_up r 0 10)
    (cut10_3_z_up r 0 4)
    (cut10_0_z_up r 0 3)

theorem seed15407 (r : Model) : Yes (asgn r) (seeds 15407) :=
  moveClause r 15407 (sparseMask 0xff023a023c023e024002420244025e02600262026402660278027a027c027e0280043404360438043a043c043e047404760478047a047c048e0490049204940496053e054005420544054605760578057a057c057e05900592059405960598063406360638063a063c066406660668066a066c067c067e0680068206840a1d0ac30b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq571 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq304 r) rfl
  let h10 := pos h (eq305 r) rfl
  let h11 := pos h (eq306 r) rfl
  let h12 := pos h (eq307 r) rfl
  let h13 := pos h (eq308 r) rfl
  let h14 := pos h (eq831 r) rfl
  let h15 := pos h (eq832 r) rfl
  let h16 := pos h (eq833 r) rfl
  let h17 := pos h (eq834 r) rfl
  let h18 := pos h (eq835 r) rfl
  let h19 := pos h (eq700 r) rfl
  let h20 := pos h (eq701 r) rfl
  let h21 := pos h (eq702 r) rfl
  let h22 := pos h (eq703 r) rfl
  let h23 := pos h (eq704 r) rfl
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
  let h35 := pos h (eq672 r) rfl
  let h36 := pos h (eq673 r) rfl
  let h37 := pos h (eq674 r) rfl
  let h38 := pos h (eq675 r) rfl
  let h39 := pos h (eq676 r) rfl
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
  let h51 := pos h (eq713 r) rfl
  let h52 := pos h (eq714 r) rfl
  let h53 := pos h (eq715 r) rfl
  let h54 := pos h (eq716 r) rfl
  let h55 := pos h (eq717 r) rfl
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
  fourTest r.q 4 3 1 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_5_up r 3 h9 h10 h11 h12 h13)
    (cut4_5_z_up r 5 1 h14 h15 h16 h17 h18)
    (cut3_4_z_5p r 4 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_5_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_5p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut1_5_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut5_4_z_up r 1 5 h51 h52 h53 h54 h55)
    (cut5_3_z_up r 1 4 h56 h57 h58 h59 h60)
    (cut5_1_z_up r 1 3 h61 h62 h63 h64 h65)

theorem seed15408 (r : Model) : Yes (asgn r) (seeds 15408) :=
  moveClause r 15408 (sparseMask 0x103023a023c023e024002420244025c02600262026402660292029402960298043404360438043a043c043e047204760478047a047c04a804aa04ac04ae053c054005420544054605740578057a057c057e05aa05ac05ae05b007100712071407160718073c073e0740074207440752075407560758075a0a2b0ac30b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq303 r) rfl
  let h10 := pos h (eq305 r) rfl
  let h11 := pos h (eq306 r) rfl
  let h12 := pos h (eq307 r) rfl
  let h13 := pos h (eq308 r) rfl
  let h14 := pos h (eq938 r) rfl
  let h15 := pos h (eq939 r) rfl
  let h16 := pos h (eq940 r) rfl
  let h17 := pos h (eq941 r) rfl
  let h18 := pos h (eq942 r) rfl
  let h19 := pos h (eq699 r) rfl
  let h20 := pos h (eq701 r) rfl
  let h21 := pos h (eq702 r) rfl
  let h22 := pos h (eq703 r) rfl
  let h23 := pos h (eq704 r) rfl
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
  let h35 := pos h (eq671 r) rfl
  let h36 := pos h (eq673 r) rfl
  let h37 := pos h (eq674 r) rfl
  let h38 := pos h (eq675 r) rfl
  let h39 := pos h (eq676 r) rfl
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
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  let h55 := pos h (eq597 r) rfl
  let h56 := pos h (eq598 r) rfl
  let h57 := pos h (eq599 r) rfl
  let h58 := pos h (eq600 r) rfl
  let h59 := pos h (eq330 r) rfl
  let h60 := pos h (eq331 r) rfl
  let h61 := pos h (eq332 r) rfl
  let h62 := pos h (eq333 r) rfl
  fourTest r.q 4 3 1 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_6_up r 3 h9 h10 h11 h12 h13)
    (cut4_6_z_up r 6 1 h14 h15 h16 h17 h18)
    (cut3_4_z_6p r 4 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_6_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_6p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut1_6_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut6_4_z_up r 1 6 h51 h52 h53 h54)
    (cut6_3_z_up r 1 4 h55 h56 h57 h58)
    (cut6_1_z_up r 1 3 h59 h60 h61 h62)

theorem seed15409 (r : Model) : Yes (asgn r) (seeds 15409) :=
  moveClause r 15409 (sparseMask 0x107023a023c023e024002420244025c025e02620264026602aa02ac02ae043404360438043a043c043e047204740478047a047c04c004c204c4053c053e05420544054605740576057a057c057e05c205c405c607d607d807da07dc07de07fe08000802080408060812081408160818081a0a370ac30b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq303 r) rfl
  let h10 := pos h (eq304 r) rfl
  let h11 := pos h (eq306 r) rfl
  let h12 := pos h (eq307 r) rfl
  let h13 := pos h (eq308 r) rfl
  let h14 := pos h (eq1034 r) rfl
  let h15 := pos h (eq1035 r) rfl
  let h16 := pos h (eq1036 r) rfl
  let h17 := pos h (eq1037 r) rfl
  let h18 := pos h (eq1038 r) rfl
  let h19 := pos h (eq699 r) rfl
  let h20 := pos h (eq700 r) rfl
  let h21 := pos h (eq702 r) rfl
  let h22 := pos h (eq703 r) rfl
  let h23 := pos h (eq704 r) rfl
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
  let h35 := pos h (eq671 r) rfl
  let h36 := pos h (eq672 r) rfl
  let h37 := pos h (eq674 r) rfl
  let h38 := pos h (eq675 r) rfl
  let h39 := pos h (eq676 r) rfl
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
  let h51 := pos h (eq738 r) rfl
  let h52 := pos h (eq739 r) rfl
  let h53 := pos h (eq740 r) rfl
  let h54 := pos h (eq609 r) rfl
  let h55 := pos h (eq610 r) rfl
  let h56 := pos h (eq611 r) rfl
  let h57 := pos h (eq342 r) rfl
  let h58 := pos h (eq343 r) rfl
  let h59 := pos h (eq344 r) rfl
  fourTest r.q 4 3 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_7_up r 3 h9 h10 h11 h12 h13)
    (cut4_7_z_up r 7 1 h14 h15 h16 h17 h18)
    (cut3_4_z_7p r 4 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_7_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_7p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut1_7_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut7_4_z_up r 1 7 h51 h52 h53)
    (cut7_3_z_up r 1 4 h54 h55 h56)
    (cut7_1_z_up r 1 3 h57 h58 h59)

theorem seed15410 (r : Model) : Yes (asgn r) (seeds 15410) :=
  moveClause r 15410 (sparseMask 0x10b023a023c023e024002420244025c025e02600264026602c002c2043404360438043a043c043e047204740476047a047c04d604d8053c053e054005440546057405760578057c057e05d805da08860888088a088c088e08aa08ac08ae08b008b208bc08be08c008c208c40a410ac30b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq303 r) rfl
  let h10 := pos h (eq304 r) rfl
  let h11 := pos h (eq305 r) rfl
  let h12 := pos h (eq307 r) rfl
  let h13 := pos h (eq308 r) rfl
  let h14 := pos h (eq1119 r) rfl
  let h15 := pos h (eq1120 r) rfl
  let h16 := pos h (eq1121 r) rfl
  let h17 := pos h (eq1122 r) rfl
  let h18 := pos h (eq1123 r) rfl
  let h19 := pos h (eq699 r) rfl
  let h20 := pos h (eq700 r) rfl
  let h21 := pos h (eq701 r) rfl
  let h22 := pos h (eq703 r) rfl
  let h23 := pos h (eq704 r) rfl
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
  let h35 := pos h (eq671 r) rfl
  let h36 := pos h (eq672 r) rfl
  let h37 := pos h (eq673 r) rfl
  let h38 := pos h (eq675 r) rfl
  let h39 := pos h (eq676 r) rfl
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
  let h51 := pos h (eq749 r) rfl
  let h52 := pos h (eq750 r) rfl
  let h53 := pos h (eq620 r) rfl
  let h54 := pos h (eq621 r) rfl
  let h55 := pos h (eq353 r) rfl
  let h56 := pos h (eq354 r) rfl
  fourTest r.q 4 3 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_8_up r 3 h9 h10 h11 h12 h13)
    (cut4_8_z_up r 8 1 h14 h15 h16 h17 h18)
    (cut3_4_z_8p r 4 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_8_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_8p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut1_8_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut8_4_z_up r 1 8 h51 h52)
    (cut8_3_z_up r 1 4 h53 h54)
    (cut8_1_z_up r 1 3 h55 h56)

theorem seed15411 (r : Model) : Yes (asgn r) (seeds 15411) :=
  moveClause r 15411 (sparseMask 0x10f023a023c023e024002420244025c025e02600262026602d4043404360438043a043c043e0472047404760478047c04ea053c053e054005420546057405760578057a057e05ec0918091a091c091e0920093409360938093a093c0942094409460948094a0a490ac30b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq573 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq303 r) rfl
  let h10 := pos h (eq304 r) rfl
  let h11 := pos h (eq305 r) rfl
  let h12 := pos h (eq306 r) rfl
  let h13 := pos h (eq308 r) rfl
  let h14 := pos h (eq1186 r) rfl
  let h15 := pos h (eq1187 r) rfl
  let h16 := pos h (eq1188 r) rfl
  let h17 := pos h (eq1189 r) rfl
  let h18 := pos h (eq1190 r) rfl
  let h19 := pos h (eq699 r) rfl
  let h20 := pos h (eq700 r) rfl
  let h21 := pos h (eq701 r) rfl
  let h22 := pos h (eq702 r) rfl
  let h23 := pos h (eq704 r) rfl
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
  let h35 := pos h (eq671 r) rfl
  let h36 := pos h (eq672 r) rfl
  let h37 := pos h (eq673 r) rfl
  let h38 := pos h (eq674 r) rfl
  let h39 := pos h (eq676 r) rfl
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
  let h51 := pos h (eq759 r) rfl
  let h52 := pos h (eq630 r) rfl
  let h53 := pos h (eq363 r) rfl
  fourTest r.q 4 3 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_9_up r 3 h9 h10 h11 h12 h13)
    (cut4_9_z_up r 9 1 h14 h15 h16 h17 h18)
    (cut3_4_z_9p r 4 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_9_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_9p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut1_9_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut9_4_z_up r 1 9 h51)
    (cut9_3_z_up r 1 4 h52)
    (cut9_1_z_up r 1 3 h53)

theorem seed15412 (r : Model) : Yes (asgn r) (seeds 15412) :=
  moveClause r 15412 (sparseMask 0x113023a023c023e024002420244025c025e026002620264043404360438043a043c043e0472047404760478047a053c053e054005420544057405760578057a057c0988098a098c098e099009a009a209a409a609a809ac09ae09b009b209b40a4d0ac30b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq573 r) rfl
  let h8 := pos h (eq574 r) rfl
  let h9 := pos h (eq303 r) rfl
  let h10 := pos h (eq304 r) rfl
  let h11 := pos h (eq305 r) rfl
  let h12 := pos h (eq306 r) rfl
  let h13 := pos h (eq307 r) rfl
  let h14 := pos h (eq1239 r) rfl
  let h15 := pos h (eq1240 r) rfl
  let h16 := pos h (eq1241 r) rfl
  let h17 := pos h (eq1242 r) rfl
  let h18 := pos h (eq1243 r) rfl
  let h19 := pos h (eq699 r) rfl
  let h20 := pos h (eq700 r) rfl
  let h21 := pos h (eq701 r) rfl
  let h22 := pos h (eq702 r) rfl
  let h23 := pos h (eq703 r) rfl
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
  let h35 := pos h (eq671 r) rfl
  let h36 := pos h (eq672 r) rfl
  let h37 := pos h (eq673 r) rfl
  let h38 := pos h (eq674 r) rfl
  let h39 := pos h (eq675 r) rfl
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
  fourTest r.q 4 3 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_10_up r 3 h9 h10 h11 h12 h13)
    (cut4_10_z_up r 10 1 h14 h15 h16 h17 h18)
    (cut3_4_z_10p r 4 h19 h20 h21 h22 h23)
    (cut3_1_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_10_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_10p r 3 h35 h36 h37 h38 h39)
    (cut1_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut1_10_z_up r 3 1 h46 h47 h48 h49 h50)
    (cut10_4_z_up r 1 10)
    (cut10_3_z_up r 1 4)
    (cut10_1_z_up r 1 3)

theorem seed15413 (r : Model) : Yes (asgn r) (seeds 15413) :=
  moveClause r 15413 (sparseMask 0xff0348034a034c034e03500352036c036e03700372037403860388038a038c038e04500452045404560458045a047404760478047a047c048e0490049204940496055a055c055e0560056205760578057a057c057e05900592059405960598064c064e065006520654066406660668066a066c067c067e0680068206840a8b0ad10b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq571 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq439 r) rfl
  let h10 := pos h (eq440 r) rfl
  let h11 := pos h (eq441 r) rfl
  let h12 := pos h (eq442 r) rfl
  let h13 := pos h (eq443 r) rfl
  let h14 := pos h (eq831 r) rfl
  let h15 := pos h (eq832 r) rfl
  let h16 := pos h (eq833 r) rfl
  let h17 := pos h (eq834 r) rfl
  let h18 := pos h (eq835 r) rfl
  let h19 := pos h (eq700 r) rfl
  let h20 := pos h (eq701 r) rfl
  let h21 := pos h (eq702 r) rfl
  let h22 := pos h (eq703 r) rfl
  let h23 := pos h (eq704 r) rfl
  let h24 := pos h (eq421 r) rfl
  let h25 := pos h (eq422 r) rfl
  let h26 := pos h (eq423 r) rfl
  let h27 := pos h (eq424 r) rfl
  let h28 := pos h (eq425 r) rfl
  let h29 := pos h (eq426 r) rfl
  let h30 := pos h (eq819 r) rfl
  let h31 := pos h (eq820 r) rfl
  let h32 := pos h (eq821 r) rfl
  let h33 := pos h (eq822 r) rfl
  let h34 := pos h (eq823 r) rfl
  let h35 := pos h (eq686 r) rfl
  let h36 := pos h (eq687 r) rfl
  let h37 := pos h (eq688 r) rfl
  let h38 := pos h (eq689 r) rfl
  let h39 := pos h (eq690 r) rfl
  let h40 := pos h (eq553 r) rfl
  let h41 := pos h (eq554 r) rfl
  let h42 := pos h (eq555 r) rfl
  let h43 := pos h (eq556 r) rfl
  let h44 := pos h (eq557 r) rfl
  let h45 := pos h (eq558 r) rfl
  let h46 := pos h (eq807 r) rfl
  let h47 := pos h (eq808 r) rfl
  let h48 := pos h (eq809 r) rfl
  let h49 := pos h (eq810 r) rfl
  let h50 := pos h (eq811 r) rfl
  let h51 := pos h (eq713 r) rfl
  let h52 := pos h (eq714 r) rfl
  let h53 := pos h (eq715 r) rfl
  let h54 := pos h (eq716 r) rfl
  let h55 := pos h (eq717 r) rfl
  let h56 := pos h (eq584 r) rfl
  let h57 := pos h (eq585 r) rfl
  let h58 := pos h (eq586 r) rfl
  let h59 := pos h (eq587 r) rfl
  let h60 := pos h (eq588 r) rfl
  let h61 := pos h (eq452 r) rfl
  let h62 := pos h (eq453 r) rfl
  let h63 := pos h (eq454 r) rfl
  let h64 := pos h (eq455 r) rfl
  let h65 := pos h (eq456 r) rfl
  fourTest r.q 4 3 2 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_5_up r 3 h9 h10 h11 h12 h13)
    (cut4_5_z_up r 5 2 h14 h15 h16 h17 h18)
    (cut3_4_z_5p r 4 h19 h20 h21 h22 h23)
    (cut3_2_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_5_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_5p r 3 h35 h36 h37 h38 h39)
    (cut2_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut2_5_z_up r 3 2 h46 h47 h48 h49 h50)
    (cut5_4_z_up r 2 5 h51 h52 h53 h54 h55)
    (cut5_3_z_up r 2 4 h56 h57 h58 h59 h60)
    (cut5_2_z_up r 2 3 h61 h62 h63 h64 h65)

theorem seed15414 (r : Model) : Yes (asgn r) (seeds 15414) :=
  moveClause r 15414 (sparseMask 0x1030348034a034c034e03500352036a036e03700372037403a003a203a403a604500452045404560458045a047204760478047a047c04a804aa04ac04ae0558055c055e0560056205740578057a057c057e05aa05ac05ae05b007260728072a072c072e073c073e0740074207440752075407560758075a0a970ad10b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq438 r) rfl
  let h10 := pos h (eq440 r) rfl
  let h11 := pos h (eq441 r) rfl
  let h12 := pos h (eq442 r) rfl
  let h13 := pos h (eq443 r) rfl
  let h14 := pos h (eq938 r) rfl
  let h15 := pos h (eq939 r) rfl
  let h16 := pos h (eq940 r) rfl
  let h17 := pos h (eq941 r) rfl
  let h18 := pos h (eq942 r) rfl
  let h19 := pos h (eq699 r) rfl
  let h20 := pos h (eq701 r) rfl
  let h21 := pos h (eq702 r) rfl
  let h22 := pos h (eq703 r) rfl
  let h23 := pos h (eq704 r) rfl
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
  let h35 := pos h (eq685 r) rfl
  let h36 := pos h (eq687 r) rfl
  let h37 := pos h (eq688 r) rfl
  let h38 := pos h (eq689 r) rfl
  let h39 := pos h (eq690 r) rfl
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
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  let h55 := pos h (eq597 r) rfl
  let h56 := pos h (eq598 r) rfl
  let h57 := pos h (eq599 r) rfl
  let h58 := pos h (eq600 r) rfl
  let h59 := pos h (eq465 r) rfl
  let h60 := pos h (eq466 r) rfl
  let h61 := pos h (eq467 r) rfl
  let h62 := pos h (eq468 r) rfl
  fourTest r.q 4 3 2 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_6_up r 3 h9 h10 h11 h12 h13)
    (cut4_6_z_up r 6 2 h14 h15 h16 h17 h18)
    (cut3_4_z_6p r 4 h19 h20 h21 h22 h23)
    (cut3_2_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_6_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_6p r 3 h35 h36 h37 h38 h39)
    (cut2_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut2_6_z_up r 3 2 h46 h47 h48 h49 h50)
    (cut6_4_z_up r 2 6 h51 h52 h53 h54)
    (cut6_3_z_up r 2 4 h55 h56 h57 h58)
    (cut6_2_z_up r 2 3 h59 h60 h61 h62)

theorem seed15415 (r : Model) : Yes (asgn r) (seeds 15415) :=
  moveClause r 15415 (sparseMask 0x10b0348034a034c034e03500352036a036c036e0372037403ce03d004500452045404560458045a047204740476047a047c04d604d80558055a055c05600562057405760578057c057e05d805da0898089a089c089e08a008aa08ac08ae08b008b208bc08be08c008c208c40aa90ad10b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq438 r) rfl
  let h10 := pos h (eq439 r) rfl
  let h11 := pos h (eq440 r) rfl
  let h12 := pos h (eq442 r) rfl
  let h13 := pos h (eq443 r) rfl
  let h14 := pos h (eq1119 r) rfl
  let h15 := pos h (eq1120 r) rfl
  let h16 := pos h (eq1121 r) rfl
  let h17 := pos h (eq1122 r) rfl
  let h18 := pos h (eq1123 r) rfl
  let h19 := pos h (eq699 r) rfl
  let h20 := pos h (eq700 r) rfl
  let h21 := pos h (eq701 r) rfl
  let h22 := pos h (eq703 r) rfl
  let h23 := pos h (eq704 r) rfl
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
  let h35 := pos h (eq685 r) rfl
  let h36 := pos h (eq686 r) rfl
  let h37 := pos h (eq687 r) rfl
  let h38 := pos h (eq689 r) rfl
  let h39 := pos h (eq690 r) rfl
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
  let h51 := pos h (eq749 r) rfl
  let h52 := pos h (eq750 r) rfl
  let h53 := pos h (eq620 r) rfl
  let h54 := pos h (eq621 r) rfl
  let h55 := pos h (eq488 r) rfl
  let h56 := pos h (eq489 r) rfl
  fourTest r.q 4 3 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_8_up r 3 h9 h10 h11 h12 h13)
    (cut4_8_z_up r 8 2 h14 h15 h16 h17 h18)
    (cut3_4_z_8p r 4 h19 h20 h21 h22 h23)
    (cut3_2_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_8_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_8p r 3 h35 h36 h37 h38 h39)
    (cut2_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut2_8_z_up r 3 2 h46 h47 h48 h49 h50)
    (cut8_4_z_up r 2 8 h51 h52)
    (cut8_3_z_up r 2 4 h53 h54)
    (cut8_2_z_up r 2 3 h55 h56)

theorem seed15416 (r : Model) : Yes (asgn r) (seeds 15416) :=
  moveClause r 15416 (sparseMask 0x10f0348034a034c034e03500352036a036c036e0370037403e204500452045404560458045a0472047404760478047c04ea0558055a055c055e0562057405760578057a057e05ec09260928092a092c092e093409360938093a093c0942094409460948094a0aaf0ad10b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq573 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq438 r) rfl
  let h10 := pos h (eq439 r) rfl
  let h11 := pos h (eq440 r) rfl
  let h12 := pos h (eq441 r) rfl
  let h13 := pos h (eq443 r) rfl
  let h14 := pos h (eq1186 r) rfl
  let h15 := pos h (eq1187 r) rfl
  let h16 := pos h (eq1188 r) rfl
  let h17 := pos h (eq1189 r) rfl
  let h18 := pos h (eq1190 r) rfl
  let h19 := pos h (eq699 r) rfl
  let h20 := pos h (eq700 r) rfl
  let h21 := pos h (eq701 r) rfl
  let h22 := pos h (eq702 r) rfl
  let h23 := pos h (eq704 r) rfl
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
  let h35 := pos h (eq685 r) rfl
  let h36 := pos h (eq686 r) rfl
  let h37 := pos h (eq687 r) rfl
  let h38 := pos h (eq688 r) rfl
  let h39 := pos h (eq690 r) rfl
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
  let h51 := pos h (eq759 r) rfl
  let h52 := pos h (eq630 r) rfl
  let h53 := pos h (eq498 r) rfl
  fourTest r.q 4 3 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_9_up r 3 h9 h10 h11 h12 h13)
    (cut4_9_z_up r 9 2 h14 h15 h16 h17 h18)
    (cut3_4_z_9p r 4 h19 h20 h21 h22 h23)
    (cut3_2_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_9_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_9p r 3 h35 h36 h37 h38 h39)
    (cut2_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut2_9_z_up r 3 2 h46 h47 h48 h49 h50)
    (cut9_4_z_up r 2 9 h51)
    (cut9_3_z_up r 2 4 h52)
    (cut9_2_z_up r 2 3 h53)

theorem seed15417 (r : Model) : Yes (asgn r) (seeds 15417) :=
  moveClause r 15417 (sparseMask 0x1130348034a034c034e03500352036a036c036e0370037204500452045404560458045a0472047404760478047a0558055a055c055e0560057405760578057a057c099409960998099a099c09a009a209a409a609a809ac09ae09b009b209b40ab30ad10b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq573 r) rfl
  let h8 := pos h (eq574 r) rfl
  let h9 := pos h (eq438 r) rfl
  let h10 := pos h (eq439 r) rfl
  let h11 := pos h (eq440 r) rfl
  let h12 := pos h (eq441 r) rfl
  let h13 := pos h (eq442 r) rfl
  let h14 := pos h (eq1239 r) rfl
  let h15 := pos h (eq1240 r) rfl
  let h16 := pos h (eq1241 r) rfl
  let h17 := pos h (eq1242 r) rfl
  let h18 := pos h (eq1243 r) rfl
  let h19 := pos h (eq699 r) rfl
  let h20 := pos h (eq700 r) rfl
  let h21 := pos h (eq701 r) rfl
  let h22 := pos h (eq702 r) rfl
  let h23 := pos h (eq703 r) rfl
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
  let h35 := pos h (eq685 r) rfl
  let h36 := pos h (eq686 r) rfl
  let h37 := pos h (eq687 r) rfl
  let h38 := pos h (eq688 r) rfl
  let h39 := pos h (eq689 r) rfl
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
  fourTest r.q 4 3 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_10_up r 3 h9 h10 h11 h12 h13)
    (cut4_10_z_up r 10 2 h14 h15 h16 h17 h18)
    (cut3_4_z_10p r 4 h19 h20 h21 h22 h23)
    (cut3_2_z_up r 4 3 h24 h25 h26 h27 h28 h29)
    (cut3_10_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_10p r 3 h35 h36 h37 h38 h39)
    (cut2_3_z_up r 3 4 h40 h41 h42 h43 h44 h45)
    (cut2_10_z_up r 3 2 h46 h47 h48 h49 h50)
    (cut10_4_z_up r 2 10)
    (cut10_3_z_up r 2 4)
    (cut10_2_z_up r 2 3)

theorem seed15418 (r : Model) : Yes (asgn r) (seeds 15418) :=
  moveClause r 15418 (sparseMask 0x103047204760478047a047c048e049004920494049604a804aa04ac04ae05740578057a057c057e059205940596059805aa05ac05ae05b0066406660668066a066c067e068006820684069406960698069a06e7073e074007420744075407560758075a0768076a076c076e0aed0b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq832 r) rfl
  let h10 := pos h (eq833 r) rfl
  let h11 := pos h (eq834 r) rfl
  let h12 := pos h (eq835 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq701 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq819 r) rfl
  let h23 := pos h (eq820 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq930 r) rfl
  let h30 := pos h (eq931 r) rfl
  let h31 := pos h (eq714 r) rfl
  let h32 := pos h (eq715 r) rfl
  let h33 := pos h (eq716 r) rfl
  let h34 := pos h (eq717 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq588 r) rfl
  let h40 := pos h (eq949 r) rfl
  let h41 := pos h (eq950 r) rfl
  let h42 := pos h (eq951 r) rfl
  let h43 := pos h (eq952 r) rfl
  let h44 := pos h (eq726 r) rfl
  let h45 := pos h (eq727 r) rfl
  let h46 := pos h (eq728 r) rfl
  let h47 := pos h (eq729 r) rfl
  let h48 := pos h (eq597 r) rfl
  let h49 := pos h (eq598 r) rfl
  let h50 := pos h (eq599 r) rfl
  let h51 := pos h (eq600 r) rfl
  let h52 := pos h (eq843 r) rfl
  let h53 := pos h (eq844 r) rfl
  let h54 := pos h (eq845 r) rfl
  let h55 := pos h (eq846 r) rfl
  fourTest r.q 4 3 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_5_6_up r 3 h9 h10 h11 h12)
    (cut4_6_z_5p r 6 h13 h14 h15 h16)
    (cut3_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut3_5_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_6_z_5p r 4 h27 h28 h29 h30)
    (cut5_4_z_6p r 3 h31 h32 h33 h34)
    (cut5_3_z_up r 3 4 h35 h36 h37 h38 h39)
    (cut5_6_z_up r 3 5 h40 h41 h42 h43)
    (cut6_4_z_up r 5 6 h44 h45 h46 h47)
    (cut6_3_z_up r 5 4 h48 h49 h50 h51)
    (cut6_5_z_up r 5 3 h52 h53 h54 h55)

theorem seed15419 (r : Model) : Yes (asgn r) (seeds 15419) :=
  moveClause r 15419 (sparseMask 0xff047404760478047a047c049004920494049604a804aa04ac04ae05760578057a057c057e059205940596059805aa05ac05ae05b0060906660668066a066c067e068006820684069406960698069a073c073e074007420744075407560758075a0768076a076c076e0af90b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq571 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq939 r) rfl
  let h10 := pos h (eq940 r) rfl
  let h11 := pos h (eq941 r) rfl
  let h12 := pos h (eq942 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq700 r) rfl
  let h18 := pos h (eq701 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq927 r) rfl
  let h23 := pos h (eq928 r) rfl
  let h24 := pos h (eq929 r) rfl
  let h25 := pos h (eq930 r) rfl
  let h26 := pos h (eq931 r) rfl
  let h27 := pos h (eq820 r) rfl
  let h28 := pos h (eq821 r) rfl
  let h29 := pos h (eq822 r) rfl
  let h30 := pos h (eq823 r) rfl
  let h31 := pos h (eq726 r) rfl
  let h32 := pos h (eq727 r) rfl
  let h33 := pos h (eq728 r) rfl
  let h34 := pos h (eq729 r) rfl
  let h35 := pos h (eq597 r) rfl
  let h36 := pos h (eq598 r) rfl
  let h37 := pos h (eq599 r) rfl
  let h38 := pos h (eq600 r) rfl
  let h39 := pos h (eq843 r) rfl
  let h40 := pos h (eq844 r) rfl
  let h41 := pos h (eq845 r) rfl
  let h42 := pos h (eq846 r) rfl
  let h43 := pos h (eq714 r) rfl
  let h44 := pos h (eq715 r) rfl
  let h45 := pos h (eq716 r) rfl
  let h46 := pos h (eq717 r) rfl
  let h47 := pos h (eq585 r) rfl
  let h48 := pos h (eq586 r) rfl
  let h49 := pos h (eq587 r) rfl
  let h50 := pos h (eq588 r) rfl
  let h51 := pos h (eq949 r) rfl
  let h52 := pos h (eq950 r) rfl
  let h53 := pos h (eq951 r) rfl
  let h54 := pos h (eq952 r) rfl
  fourTest r.q 4 3 6 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_6_5_up r 3 h9 h10 h11 h12)
    (cut4_5_z_6p r 5 h13 h14 h15 h16)
    (cut3_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut3_6_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_5_z_6p r 4 h27 h28 h29 h30)
    (cut6_4_z_up r 3 5 h31 h32 h33 h34)
    (cut6_3_z_up r 3 4 h35 h36 h37 h38)
    (cut6_5_z_up r 3 6 h39 h40 h41 h42)
    (cut5_4_6_up r 5 h43 h44 h45 h46)
    (cut5_3_6_up r 4 h47 h48 h49 h50)
    (cut5_6_z_up r 6 3 h51 h52 h53 h54)

theorem seed15420 (r : Model) : Yes (asgn r) (seeds 15420) :=
  moveClause r 15420 (sparseMask 0xff047404760478047a047c048e04920494049604c004c204c405760578057a057c057e059005940596059805c205c405c6060f06640668066a066c067c06800682068406aa06ac06ae07fe0800080208040806081408160818081a08260828082a082c0b030b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq571 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1037 r) rfl
  let h12 := pos h (eq1038 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq700 r) rfl
  let h18 := pos h (eq701 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1025 r) rfl
  let h24 := pos h (eq1026 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq819 r) rfl
  let h28 := pos h (eq821 r) rfl
  let h29 := pos h (eq822 r) rfl
  let h30 := pos h (eq823 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq740 r) rfl
  let h34 := pos h (eq609 r) rfl
  let h35 := pos h (eq610 r) rfl
  let h36 := pos h (eq611 r) rfl
  let h37 := pos h (eq854 r) rfl
  let h38 := pos h (eq855 r) rfl
  let h39 := pos h (eq856 r) rfl
  let h40 := pos h (eq713 r) rfl
  let h41 := pos h (eq715 r) rfl
  let h42 := pos h (eq716 r) rfl
  let h43 := pos h (eq717 r) rfl
  let h44 := pos h (eq584 r) rfl
  let h45 := pos h (eq586 r) rfl
  let h46 := pos h (eq587 r) rfl
  let h47 := pos h (eq588 r) rfl
  let h48 := pos h (eq1044 r) rfl
  let h49 := pos h (eq1045 r) rfl
  let h50 := pos h (eq1046 r) rfl
  let h51 := pos h (eq1047 r) rfl
  fourTest r.q 4 3 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_5_up r 3 h9 h10 h11 h12)
    (cut4_5_z_7p r 5 h13 h14 h15 h16)
    (cut3_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut3_7_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_5_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_up r 3 5 h31 h32 h33)
    (cut7_3_z_up r 3 4 h34 h35 h36)
    (cut7_5_z_up r 3 7 h37 h38 h39)
    (cut5_4_7_up r 5 h40 h41 h42 h43)
    (cut5_3_7_up r 4 h44 h45 h46 h47)
    (cut5_7_z_up r 7 3 h48 h49 h50 h51)

theorem seed15421 (r : Model) : Yes (asgn r) (seeds 15421) :=
  moveClause r 15421 (sparseMask 0x103047204760478047a047c04aa04ac04ae04c004c204c405740578057a057c057e05ac05ae05b005c205c405c606ed073c074007420744075207560758075a077c077e078007fe0800080208040806081208160818081a0838083a083c0b030b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1034 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1037 r) rfl
  let h12 := pos h (eq1038 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq701 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1025 r) rfl
  let h24 := pos h (eq1026 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq927 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq930 r) rfl
  let h30 := pos h (eq931 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq740 r) rfl
  let h34 := pos h (eq609 r) rfl
  let h35 := pos h (eq610 r) rfl
  let h36 := pos h (eq611 r) rfl
  let h37 := pos h (eq959 r) rfl
  let h38 := pos h (eq960 r) rfl
  let h39 := pos h (eq961 r) rfl
  let h40 := pos h (eq727 r) rfl
  let h41 := pos h (eq728 r) rfl
  let h42 := pos h (eq729 r) rfl
  let h43 := pos h (eq598 r) rfl
  let h44 := pos h (eq599 r) rfl
  let h45 := pos h (eq600 r) rfl
  let h46 := pos h (eq1053 r) rfl
  let h47 := pos h (eq1054 r) rfl
  let h48 := pos h (eq1055 r) rfl
  fourTest r.q 4 3 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_6_up r 3 h9 h10 h11 h12)
    (cut4_6_z_7p r 6 h13 h14 h15 h16)
    (cut3_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut3_7_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_6_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_up r 3 6 h31 h32 h33)
    (cut7_3_z_up r 3 4 h34 h35 h36)
    (cut7_6_z_up r 3 7 h37 h38 h39)
    (cut6_4_7_up r 6 h40 h41 h42)
    (cut6_3_7_up r 4 h43 h44 h45)
    (cut6_7_z_up r 7 3 h46 h47 h48)

theorem seed15422 (r : Model) : Yes (asgn r) (seeds 15422) :=
  moveClause r 15422 (sparseMask 0x10b047204740476047a047c04c004c204c404d604d8057405760578057c057e05c405c605d805da07fe0800080208040806081208140818081a0848084a086d08aa08ac08b008b208bc08be08c208c408ec08ee0b030b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1034 r) rfl
  let h10 := pos h (eq1035 r) rfl
  let h11 := pos h (eq1037 r) rfl
  let h12 := pos h (eq1038 r) rfl
  let h13 := pos h (eq1119 r) rfl
  let h14 := pos h (eq1120 r) rfl
  let h15 := pos h (eq1122 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq701 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1025 r) rfl
  let h24 := pos h (eq1026 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1113 r) rfl
  let h30 := pos h (eq1114 r) rfl
  let h31 := pos h (eq739 r) rfl
  let h32 := pos h (eq740 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq749 r) rfl
  let h39 := pos h (eq750 r) rfl
  let h40 := pos h (eq620 r) rfl
  let h41 := pos h (eq621 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 4 3 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_8_up r 3 h9 h10 h11 h12)
    (cut4_8_z_7p r 8 h13 h14 h15 h16)
    (cut3_4_z_8p r 4 h17 h18 h19 h20 h21)
    (cut3_7_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_8_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_8p r 3 h31 h32)
    (cut7_3_z_up r 3 4 h33 h34 h35)
    (cut7_8_z_up r 3 7 h36 h37)
    (cut8_4_z_up r 7 8 h38 h39)
    (cut8_3_z_up r 7 4 h40 h41)
    (cut8_7_z_up r 7 3 h42 h43)

theorem seed15423 (r : Model) : Yes (asgn r) (seeds 15423) :=
  moveClause r 15423 (sparseMask 0x10f0472047404760478047c04c004c204c404ea057405760578057a057e05c205c605ec07fe0800080208040806081208140816081a0856090509340936093a093c094209440948094a096609680b030b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq573 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1034 r) rfl
  let h10 := pos h (eq1035 r) rfl
  let h11 := pos h (eq1036 r) rfl
  let h12 := pos h (eq1038 r) rfl
  let h13 := pos h (eq1186 r) rfl
  let h14 := pos h (eq1187 r) rfl
  let h15 := pos h (eq1189 r) rfl
  let h16 := pos h (eq1190 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq701 r) rfl
  let h20 := pos h (eq702 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1025 r) rfl
  let h24 := pos h (eq1026 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq1179 r) rfl
  let h28 := pos h (eq1180 r) rfl
  let h29 := pos h (eq1182 r) rfl
  let h30 := pos h (eq1183 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq740 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq759 r) rfl
  let h39 := pos h (eq630 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 4 3 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_9_up r 3 h9 h10 h11 h12)
    (cut4_9_z_7p r 9 h13 h14 h15 h16)
    (cut3_4_z_9p r 4 h17 h18 h19 h20 h21)
    (cut3_7_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_9_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_9p r 3 h31 h32)
    (cut7_3_z_up r 3 4 h33 h34 h35)
    (cut7_9_z_up r 3 7 h36 h37)
    (cut9_4_z_up r 7 9 h38)
    (cut9_3_z_up r 7 4 h39)
    (cut9_7_z_up r 7 3 h40)

theorem seed15424 (r : Model) : Yes (asgn r) (seeds 15424) :=
  moveClause r 15424 (sparseMask 0x1130472047404760478047a04c004c204c4057405760578057a057c05c205c407fe08000802080408060812081408160818097909a009a209a609a809ac09ae09b209b409ca09cc0b030b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq573 r) rfl
  let h8 := pos h (eq574 r) rfl
  let h9 := pos h (eq1034 r) rfl
  let h10 := pos h (eq1035 r) rfl
  let h11 := pos h (eq1036 r) rfl
  let h12 := pos h (eq1037 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1242 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq701 r) rfl
  let h20 := pos h (eq702 r) rfl
  let h21 := pos h (eq703 r) rfl
  let h22 := pos h (eq1024 r) rfl
  let h23 := pos h (eq1025 r) rfl
  let h24 := pos h (eq1026 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1234 r) rfl
  let h29 := pos h (eq1236 r) rfl
  let h30 := pos h (eq1237 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 4 3 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_10_up r 3 h9 h10 h11 h12)
    (cut4_10_z_7p r 10 h13 h14 h15 h16)
    (cut3_4_z_10p r 4 h17 h18 h19 h20 h21)
    (cut3_7_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_10_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_10p r 3 h31 h32)
    (cut7_3_z_up r 3 4 h33 h34 h35)
    (cut7_10_z_up r 3 7 h36 h37)
    (cut10_4_z_up r 7 10)
    (cut10_3_z_up r 7 4)
    (cut10_7_z_up r 7 3)

theorem seed15425 (r : Model) : Yes (asgn r) (seeds 15425) :=
  moveClause r 15425 (sparseMask 0xff047404760478047a047c048e04900494049604d604d805760578057a057c057e059005920596059805d805da061506640666066a066c067c067e0682068406be06c008aa08ac08ae08b008b208be08c008c208c408ce08d008d208d40b0b0b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq571 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1120 r) rfl
  let h10 := pos h (eq1121 r) rfl
  let h11 := pos h (eq1122 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq700 r) rfl
  let h18 := pos h (eq701 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq819 r) rfl
  let h28 := pos h (eq820 r) rfl
  let h29 := pos h (eq822 r) rfl
  let h30 := pos h (eq823 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq750 r) rfl
  let h33 := pos h (eq620 r) rfl
  let h34 := pos h (eq621 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq713 r) rfl
  let h38 := pos h (eq714 r) rfl
  let h39 := pos h (eq716 r) rfl
  let h40 := pos h (eq717 r) rfl
  let h41 := pos h (eq584 r) rfl
  let h42 := pos h (eq585 r) rfl
  let h43 := pos h (eq587 r) rfl
  let h44 := pos h (eq588 r) rfl
  let h45 := pos h (eq1128 r) rfl
  let h46 := pos h (eq1129 r) rfl
  let h47 := pos h (eq1130 r) rfl
  let h48 := pos h (eq1131 r) rfl
  fourTest r.q 4 3 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_5_up r 3 h9 h10 h11 h12)
    (cut4_5_z_8p r 5 h13 h14 h15 h16)
    (cut3_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_5_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_up r 3 5 h31 h32)
    (cut8_3_z_up r 3 4 h33 h34)
    (cut8_5_z_up r 3 8 h35 h36)
    (cut5_4_8_up r 5 h37 h38 h39 h40)
    (cut5_3_8_up r 4 h41 h42 h43 h44)
    (cut5_8_z_up r 8 3 h45 h46 h47 h48)

theorem seed15426 (r : Model) : Yes (asgn r) (seeds 15426) :=
  moveClause r 15426 (sparseMask 0x103047204760478047a047c04a804ac04ae04d604d805740578057a057c057e05aa05ae05b005d805da06f3073c073e07420744075207540758075a078e079008aa08ac08ae08b008b208bc08c008c208c408de08e008e20b0b0b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1121 r) rfl
  let h11 := pos h (eq1122 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq701 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq927 r) rfl
  let h28 := pos h (eq928 r) rfl
  let h29 := pos h (eq930 r) rfl
  let h30 := pos h (eq931 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq750 r) rfl
  let h33 := pos h (eq620 r) rfl
  let h34 := pos h (eq621 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq726 r) rfl
  let h38 := pos h (eq728 r) rfl
  let h39 := pos h (eq729 r) rfl
  let h40 := pos h (eq597 r) rfl
  let h41 := pos h (eq599 r) rfl
  let h42 := pos h (eq600 r) rfl
  let h43 := pos h (eq1136 r) rfl
  let h44 := pos h (eq1137 r) rfl
  let h45 := pos h (eq1138 r) rfl
  fourTest r.q 4 3 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_6_up r 3 h9 h10 h11 h12)
    (cut4_6_z_8p r 6 h13 h14 h15 h16)
    (cut3_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_6_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_up r 3 6 h31 h32)
    (cut8_3_z_up r 3 4 h33 h34)
    (cut8_6_z_up r 3 8 h35 h36)
    (cut6_4_8_up r 6 h37 h38 h39)
    (cut6_3_8_up r 4 h40 h41 h42)
    (cut6_8_z_up r 8 3 h43 h44 h45)

theorem seed15427 (r : Model) : Yes (asgn r) (seeds 15427) :=
  moveClause r 15427 (sparseMask 0x107047204740478047a047c04c204c404d604d805740576057a057c057e05c405c605d805da07bb07fe080008040806081208140818081a0848084a08aa08ac08ae08b008b208bc08be08c208c408ec08ee0b0b0b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1120 r) rfl
  let h11 := pos h (eq1122 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1035 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq1024 r) rfl
  let h28 := pos h (eq1025 r) rfl
  let h29 := pos h (eq1027 r) rfl
  let h30 := pos h (eq1028 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq750 r) rfl
  let h33 := pos h (eq620 r) rfl
  let h34 := pos h (eq621 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq739 r) rfl
  let h38 := pos h (eq740 r) rfl
  let h39 := pos h (eq610 r) rfl
  let h40 := pos h (eq611 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 4 3 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_7_up r 3 h9 h10 h11 h12)
    (cut4_7_z_8p r 7 h13 h14 h15 h16)
    (cut3_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_7_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_up r 3 7 h31 h32)
    (cut8_3_z_up r 3 4 h33 h34)
    (cut8_7_z_up r 3 8 h35 h36)
    (cut7_4_8_up r 7 h37 h38)
    (cut7_3_8_up r 4 h39 h40)
    (cut7_8_z_up r 8 3 h41 h42)

theorem seed15428 (r : Model) : Yes (asgn r) (seeds 15428) :=
  moveClause r 15428 (sparseMask 0x10f0472047404760478047c04d604d804ea057405760578057a057e05da05ec08aa08ac08ae08b008b208bc08be08c008c408f60909093409360938093c094209440946094a096e0b0b0b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq573 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1120 r) rfl
  let h11 := pos h (eq1121 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq1186 r) rfl
  let h14 := pos h (eq1187 r) rfl
  let h15 := pos h (eq1188 r) rfl
  let h16 := pos h (eq1190 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq701 r) rfl
  let h20 := pos h (eq702 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq1179 r) rfl
  let h28 := pos h (eq1180 r) rfl
  let h29 := pos h (eq1181 r) rfl
  let h30 := pos h (eq1183 r) rfl
  let h31 := pos h (eq750 r) rfl
  let h32 := pos h (eq620 r) rfl
  let h33 := pos h (eq621 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq759 r) rfl
  let h36 := pos h (eq630 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 4 3 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_9_up r 3 h9 h10 h11 h12)
    (cut4_9_z_8p r 9 h13 h14 h15 h16)
    (cut3_4_z_9p r 4 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_9_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_9p r 3 h31)
    (cut8_3_z_up r 3 4 h32 h33)
    (cut8_9_z_up r 3 8 h34)
    (cut9_4_z_up r 8 9 h35)
    (cut9_3_z_up r 8 4 h36)
    (cut9_8_z_up r 8 3 h37)

theorem seed15429 (r : Model) : Yes (asgn r) (seeds 15429) :=
  moveClause r 15429 (sparseMask 0x1130472047404760478047a04d604d8057405760578057a057c05d808aa08ac08ae08b008b208bc08be08c008c2097d09a009a209a409a809ac09ae09b009b409d00b0b0b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq573 r) rfl
  let h8 := pos h (eq574 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1120 r) rfl
  let h11 := pos h (eq1121 r) rfl
  let h12 := pos h (eq1122 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq701 r) rfl
  let h20 := pos h (eq702 r) rfl
  let h21 := pos h (eq703 r) rfl
  let h22 := pos h (eq1110 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq1233 r) rfl
  let h28 := pos h (eq1234 r) rfl
  let h29 := pos h (eq1235 r) rfl
  let h30 := pos h (eq1237 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq620 r) rfl
  let h33 := pos h (eq621 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 4 3 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_10_up r 3 h9 h10 h11 h12)
    (cut4_10_z_8p r 10 h13 h14 h15 h16)
    (cut3_4_z_10p r 4 h17 h18 h19 h20 h21)
    (cut3_8_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_10_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_10p r 3 h31)
    (cut8_3_z_up r 3 4 h32 h33)
    (cut8_10_z_up r 3 8 h34)
    (cut10_4_z_up r 8 10)
    (cut10_3_z_up r 8 4)
    (cut10_8_z_up r 8 3)

theorem seed15430 (r : Model) : Yes (asgn r) (seeds 15430) :=
  moveClause r 15430 (sparseMask 0xff047404760478047a047c048e04900492049604ea05760578057a057c057e059005920594059805ec061b066406660668066c067c067e0680068406d0093409360938093a093c094409460948094a09500952095409560b110b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq571 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1187 r) rfl
  let h10 := pos h (eq1188 r) rfl
  let h11 := pos h (eq1189 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq833 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq700 r) rfl
  let h18 := pos h (eq701 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq819 r) rfl
  let h28 := pos h (eq820 r) rfl
  let h29 := pos h (eq821 r) rfl
  let h30 := pos h (eq823 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq713 r) rfl
  let h35 := pos h (eq714 r) rfl
  let h36 := pos h (eq715 r) rfl
  let h37 := pos h (eq717 r) rfl
  let h38 := pos h (eq584 r) rfl
  let h39 := pos h (eq585 r) rfl
  let h40 := pos h (eq586 r) rfl
  let h41 := pos h (eq588 r) rfl
  let h42 := pos h (eq1193 r) rfl
  let h43 := pos h (eq1194 r) rfl
  let h44 := pos h (eq1195 r) rfl
  let h45 := pos h (eq1196 r) rfl
  fourTest r.q 4 3 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_5_up r 3 h9 h10 h11 h12)
    (cut4_5_z_9p r 5 h13 h14 h15 h16)
    (cut3_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_5_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 3 5 h31)
    (cut9_3_z_up r 3 4 h32)
    (cut9_5_z_up r 3 9 h33)
    (cut5_4_9_up r 5 h34 h35 h36 h37)
    (cut5_3_9_up r 4 h38 h39 h40 h41)
    (cut5_9_z_up r 9 3 h42 h43 h44 h45)

theorem seed15431 (r : Model) : Yes (asgn r) (seeds 15431) :=
  moveClause r 15431 (sparseMask 0x103047204760478047a047c04a804aa04ae04ea05740578057a057c057e05aa05ac05b005ec06f9073c073e07400744075207540756075a079e093409360938093a093c094209460948094a095c095e09600b110b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1188 r) rfl
  let h11 := pos h (eq1189 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq701 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq927 r) rfl
  let h28 := pos h (eq928 r) rfl
  let h29 := pos h (eq929 r) rfl
  let h30 := pos h (eq931 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq729 r) rfl
  let h37 := pos h (eq597 r) rfl
  let h38 := pos h (eq598 r) rfl
  let h39 := pos h (eq600 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 4 3 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_6_up r 3 h9 h10 h11 h12)
    (cut4_6_z_9p r 6 h13 h14 h15 h16)
    (cut3_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_6_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 3 6 h31)
    (cut9_3_z_up r 3 4 h32)
    (cut9_6_z_up r 3 9 h33)
    (cut6_4_9_up r 6 h34 h35 h36)
    (cut6_3_9_up r 4 h37 h38 h39)
    (cut6_9_z_up r 9 3 h40 h41 h42)

theorem seed15432 (r : Model) : Yes (asgn r) (seeds 15432) :=
  moveClause r 15432 (sparseMask 0x107047204740478047a047c04c004c404ea05740576057a057c057e05c205c605ec07c107fe080008020806081208140816081a0856093409360938093a093c094209440948094a096609680b110b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1187 r) rfl
  let h11 := pos h (eq1189 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1035 r) rfl
  let h15 := pos h (eq1036 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq1024 r) rfl
  let h28 := pos h (eq1025 r) rfl
  let h29 := pos h (eq1026 r) rfl
  let h30 := pos h (eq1028 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq738 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq609 r) rfl
  let h37 := pos h (eq611 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 4 3 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_7_up r 3 h9 h10 h11 h12)
    (cut4_7_z_9p r 7 h13 h14 h15 h16)
    (cut3_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_7_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 3 7 h31)
    (cut9_3_z_up r 3 4 h32)
    (cut9_7_z_up r 3 9 h33)
    (cut7_4_9_up r 7 h34 h35)
    (cut7_3_9_up r 4 h36 h37)
    (cut7_9_z_up r 9 3 h38 h39)

theorem seed15433 (r : Model) : Yes (asgn r) (seeds 15433) :=
  moveClause r 15433 (sparseMask 0x10b047204740476047a047c04d804ea057405760578057c057e05da05ec087308aa08ac08ae08b208bc08be08c008c408f6093409360938093a093c094209440946094a096e0b110b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1187 r) rfl
  let h11 := pos h (eq1188 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq1119 r) rfl
  let h14 := pos h (eq1120 r) rfl
  let h15 := pos h (eq1121 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq701 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1179 r) rfl
  let h23 := pos h (eq1180 r) rfl
  let h24 := pos h (eq1181 r) rfl
  let h25 := pos h (eq1182 r) rfl
  let h26 := pos h (eq1183 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1112 r) rfl
  let h30 := pos h (eq1114 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq750 r) rfl
  let h35 := pos h (eq621 r) rfl
  let h36 := pos h (eq1208 r) rfl
  fourTest r.q 4 3 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_8_up r 3 h9 h10 h11 h12)
    (cut4_8_z_9p r 8 h13 h14 h15 h16)
    (cut3_4_z_8p r 4 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_8_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 3 8 h31)
    (cut9_3_z_up r 3 4 h32)
    (cut9_8_z_up r 3 9 h33)
    (cut8_4_9_up r 8 h34)
    (cut8_3_9_up r 4 h35)
    (cut8_9_z_up r 9 3 h36)

theorem seed15434 (r : Model) : Yes (asgn r) (seeds 15434) :=
  moveClause r 15434 (sparseMask 0x1130472047404760478047a04ea057405760578057a057c093409360938093a093c0942094409460948098109a009a209a409a609ac09ae09b009b20b110b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq573 r) rfl
  let h8 := pos h (eq574 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1187 r) rfl
  let h11 := pos h (eq1188 r) rfl
  let h12 := pos h (eq1189 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq1242 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq701 r) rfl
  let h20 := pos h (eq702 r) rfl
  let h21 := pos h (eq703 r) rfl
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
  fourTest r.q 4 3 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_3_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_10_up r 3 h9 h10 h11 h12)
    (cut4_10_z_9p r 10 h13 h14 h15 h16)
    (cut3_4_z_10p r 4 h17 h18 h19 h20 h21)
    (cut3_9_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_10_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_10p r 3)
    (cut9_3_z_up r 3 4 h31)
    (cut9_10_z_up r 3 9)
    (cut10_4_z_up r 9 10)
    (cut10_3_z_up r 9 4)
    (cut10_9_z_up r 9 3)

theorem seed15435 (r : Model) : Yes (asgn r) (seeds 15435) :=
  moveClause r 15435 (sparseMask 0xff047404760478047a047c048e04900492049405760578057a057c057e05900592059405960621066406660668066a067c067e0680068209a009a209a409a609a809ae09b009b209b409b809ba09bc09be0b150b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq571 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1240 r) rfl
  let h10 := pos h (eq1241 r) rfl
  let h11 := pos h (eq1242 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq833 r) rfl
  let h16 := pos h (eq834 r) rfl
  let h17 := pos h (eq700 r) rfl
  let h18 := pos h (eq701 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  let h26 := pos h (eq1237 r) rfl
  let h27 := pos h (eq819 r) rfl
  let h28 := pos h (eq820 r) rfl
  let h29 := pos h (eq821 r) rfl
  let h30 := pos h (eq822 r) rfl
  let h31 := pos h (eq713 r) rfl
  let h32 := pos h (eq714 r) rfl
  let h33 := pos h (eq715 r) rfl
  let h34 := pos h (eq716 r) rfl
  let h35 := pos h (eq584 r) rfl
  let h36 := pos h (eq585 r) rfl
  let h37 := pos h (eq586 r) rfl
  let h38 := pos h (eq587 r) rfl
  let h39 := pos h (eq1245 r) rfl
  let h40 := pos h (eq1246 r) rfl
  let h41 := pos h (eq1247 r) rfl
  let h42 := pos h (eq1248 r) rfl
  fourTest r.q 4 3 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_5_up r 3 h9 h10 h11 h12)
    (cut4_5_z_10p r 5 h13 h14 h15 h16)
    (cut3_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut3_10_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_5_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 3 5)
    (cut10_3_z_up r 3 4)
    (cut10_5_z_up r 3 10)
    (cut5_4_10_up r 5 h31 h32 h33 h34)
    (cut5_3_10_up r 4 h35 h36 h37 h38)
    (cut5_10_z_up r 10 3 h39 h40 h41 h42)

theorem seed15436 (r : Model) : Yes (asgn r) (seeds 15436) :=
  moveClause r 15436 (sparseMask 0x103047204760478047a047c04a804aa04ac05740578057a057c057e05aa05ac05ae06ff073c073e07400742075207540756075809a009a209a409a609a809ac09b009b209b409c209c409c60b150b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq572 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1241 r) rfl
  let h11 := pos h (eq1242 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq941 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq701 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  let h26 := pos h (eq1237 r) rfl
  let h27 := pos h (eq927 r) rfl
  let h28 := pos h (eq928 r) rfl
  let h29 := pos h (eq929 r) rfl
  let h30 := pos h (eq930 r) rfl
  let h31 := pos h (eq726 r) rfl
  let h32 := pos h (eq727 r) rfl
  let h33 := pos h (eq728 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 4 3 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_6_up r 3 h9 h10 h11 h12)
    (cut4_6_z_10p r 6 h13 h14 h15 h16)
    (cut3_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut3_10_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_6_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 3 6)
    (cut10_3_z_up r 3 4)
    (cut10_6_z_up r 3 10)
    (cut6_4_10_up r 6 h31 h32 h33)
    (cut6_3_10_up r 4 h34 h35 h36)
    (cut6_10_z_up r 10 3 h37 h38 h39)

theorem seed15437 (r : Model) : Yes (asgn r) (seeds 15437) :=
  moveClause r 15437 (sparseMask 0x107047204740478047a047c04c004c205740576057a057c057e05c205c407c707fe080008020804081208140816081809a009a209a409a609a809ac09ae09b209b409ca09cc0b150b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq573 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1240 r) rfl
  let h11 := pos h (eq1242 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1035 r) rfl
  let h15 := pos h (eq1036 r) rfl
  let h16 := pos h (eq1037 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq702 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  let h26 := pos h (eq1237 r) rfl
  let h27 := pos h (eq1024 r) rfl
  let h28 := pos h (eq1025 r) rfl
  let h29 := pos h (eq1026 r) rfl
  let h30 := pos h (eq1027 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 4 3 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_7_up r 3 h9 h10 h11 h12)
    (cut4_7_z_10p r 7 h13 h14 h15 h16)
    (cut3_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut3_10_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_7_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 3 7)
    (cut10_3_z_up r 3 4)
    (cut10_7_z_up r 3 10)
    (cut7_4_10_up r 7 h31 h32)
    (cut7_3_10_up r 4 h33 h34)
    (cut7_10_z_up r 10 3 h35 h36)

theorem seed15438 (r : Model) : Yes (asgn r) (seeds 15438) :=
  moveClause r 15438 (sparseMask 0x10b047204740476047a047c04d6057405760578057c057e05d8087908aa08ac08ae08b008bc08be08c008c209a009a209a409a609a809ac09ae09b009b409d00b150b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq574 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1240 r) rfl
  let h11 := pos h (eq1241 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq1119 r) rfl
  let h14 := pos h (eq1120 r) rfl
  let h15 := pos h (eq1121 r) rfl
  let h16 := pos h (eq1122 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq701 r) rfl
  let h20 := pos h (eq703 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  let h26 := pos h (eq1237 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1112 r) rfl
  let h30 := pos h (eq1113 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq620 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 4 3 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_8_up r 3 h9 h10 h11 h12)
    (cut4_8_z_10p r 8 h13 h14 h15 h16)
    (cut3_4_z_8p r 4 h17 h18 h19 h20 h21)
    (cut3_10_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_8_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 3 8)
    (cut10_3_z_up r 3 4)
    (cut10_8_z_up r 3 10)
    (cut8_4_10_up r 8 h31)
    (cut8_3_10_up r 4 h32)
    (cut8_10_z_up r 10 3 h33)

theorem seed15439 (r : Model) : Yes (asgn r) (seeds 15439) :=
  moveClause r 15439 (sparseMask 0x10f0472047404760478047c057405760578057a057e090f093409360938093a094209440946094809a009a209a409a609a809ac09ae09b009b20b150b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1442 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq570 r) rfl
  let h5 := pos h (eq571 r) rfl
  let h6 := pos h (eq572 r) rfl
  let h7 := pos h (eq573 r) rfl
  let h8 := pos h (eq575 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1240 r) rfl
  let h11 := pos h (eq1241 r) rfl
  let h12 := pos h (eq1242 r) rfl
  let h13 := pos h (eq1186 r) rfl
  let h14 := pos h (eq1187 r) rfl
  let h15 := pos h (eq1188 r) rfl
  let h16 := pos h (eq1189 r) rfl
  let h17 := pos h (eq699 r) rfl
  let h18 := pos h (eq700 r) rfl
  let h19 := pos h (eq701 r) rfl
  let h20 := pos h (eq702 r) rfl
  let h21 := pos h (eq704 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  let h26 := pos h (eq1237 r) rfl
  let h27 := pos h (eq1179 r) rfl
  let h28 := pos h (eq1180 r) rfl
  let h29 := pos h (eq1181 r) rfl
  let h30 := pos h (eq1182 r) rfl
  fourTest r.q 4 3 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_3_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_9_up r 3 h9 h10 h11 h12)
    (cut4_9_z_10p r 9 h13 h14 h15 h16)
    (cut3_4_z_9p r 4 h17 h18 h19 h20 h21)
    (cut3_10_z_up r 4 3 h22 h23 h24 h25 h26)
    (cut3_9_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 3 9)
    (cut10_3_z_up r 3 4)
    (cut10_9_z_up r 3 10)
    (cut9_4_10_up r 9)
    (cut9_3_10_up r 4)
    (cut9_10_z_up r 10 3)

theorem seed15440 (r : Model) : Yes (asgn r) (seeds 15440) :=
  moveClause r 15440 (sparseMask 0x330103010a010e0112011601340138013c01400144016001640168016c0518051e0524052a059205940596059805aa05ac05ae05b0060c06120618061e0624067e068006820684069406960698069a06f006f606fc07020752075407560758075a0768076a076c076e0b4d0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq832 r) rfl
  let h5 := pos h (eq833 r) rfl
  let h6 := pos h (eq834 r) rfl
  let h7 := pos h (eq835 r) rfl
  let h8 := pos h (eq134 r) rfl
  let h9 := pos h (eq136 r) rfl
  let h10 := pos h (eq138 r) rfl
  let h11 := pos h (eq140 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq714 r) rfl
  let h18 := pos h (eq715 r) rfl
  let h19 := pos h (eq716 r) rfl
  let h20 := pos h (eq717 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq949 r) rfl
  let h27 := pos h (eq950 r) rfl
  let h28 := pos h (eq951 r) rfl
  let h29 := pos h (eq952 r) rfl
  let h30 := pos h (eq653 r) rfl
  let h31 := pos h (eq656 r) rfl
  let h32 := pos h (eq659 r) rfl
  let h33 := pos h (eq662 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq889 r) rfl
  let h40 := pos h (eq892 r) rfl
  let h41 := pos h (eq895 r) rfl
  let h42 := pos h (eq898 r) rfl
  let h43 := pos h (eq726 r) rfl
  let h44 := pos h (eq727 r) rfl
  let h45 := pos h (eq728 r) rfl
  let h46 := pos h (eq729 r) rfl
  let h47 := pos h (eq843 r) rfl
  let h48 := pos h (eq844 r) rfl
  let h49 := pos h (eq845 r) rfl
  let h50 := pos h (eq846 r) rfl
  let h51 := pos h (eq177 r) rfl
  let h52 := pos h (eq179 r) rfl
  let h53 := pos h (eq181 r) rfl
  let h54 := pos h (eq183 r) rfl
  fourTest r.q 4 5 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_5_6_up r 4 h4 h5 h6 h7)
    (cut4_0_6_5p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut5_4_z_6p r 4 h17 h18 h19 h20)
    (cut5_0_z_up r 4 5 h21 h22 h23 h24 h25)
    (cut5_6_z_up r 4 0 h26 h27 h28 h29)
    (cut0_4_5_6p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 4 h34 h35 h36 h37 h38)
    (cut0_6_5_up r 0 h39 h40 h41 h42)
    (cut6_4_z_up r 0 6 h43 h44 h45 h46)
    (cut6_5_z_up r 0 4 h47 h48 h49 h50)
    (cut6_0_z_up r 0 5 h51 h52 h53 h54)

theorem seed15441 (r : Model) : Yes (asgn r) (seeds 15441) :=
  moveClause r 15441 (sparseMask 0x3301060107010e0112011601340138013c014001440186018a018e0512051e0524052a059005940596059805c205c405c6060c06120618061e0624067c06800682068406aa06ac06ae07b807be07c407ca0812081408160818081a08260828082a082c0b4d0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq831 r) rfl
  let h5 := pos h (eq833 r) rfl
  let h6 := pos h (eq834 r) rfl
  let h7 := pos h (eq835 r) rfl
  let h8 := pos h (eq132 r) rfl
  let h9 := pos h (eq136 r) rfl
  let h10 := pos h (eq138 r) rfl
  let h11 := pos h (eq140 r) rfl
  let h12 := pos h (eq1034 r) rfl
  let h13 := pos h (eq1035 r) rfl
  let h14 := pos h (eq1036 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq713 r) rfl
  let h18 := pos h (eq715 r) rfl
  let h19 := pos h (eq716 r) rfl
  let h20 := pos h (eq717 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq1044 r) rfl
  let h27 := pos h (eq1045 r) rfl
  let h28 := pos h (eq1046 r) rfl
  let h29 := pos h (eq1047 r) rfl
  let h30 := pos h (eq650 r) rfl
  let h31 := pos h (eq656 r) rfl
  let h32 := pos h (eq659 r) rfl
  let h33 := pos h (eq662 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq989 r) rfl
  let h40 := pos h (eq992 r) rfl
  let h41 := pos h (eq995 r) rfl
  let h42 := pos h (eq998 r) rfl
  let h43 := pos h (eq738 r) rfl
  let h44 := pos h (eq739 r) rfl
  let h45 := pos h (eq740 r) rfl
  let h46 := pos h (eq854 r) rfl
  let h47 := pos h (eq855 r) rfl
  let h48 := pos h (eq856 r) rfl
  let h49 := pos h (eq196 r) rfl
  let h50 := pos h (eq198 r) rfl
  let h51 := pos h (eq200 r) rfl
  fourTest r.q 4 5 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_5_7_up r 4 h4 h5 h6 h7)
    (cut4_0_7_5p r h8 h9 h10 h11)
    (cut4_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut5_4_z_7p r 4 h17 h18 h19 h20)
    (cut5_0_z_up r 4 5 h21 h22 h23 h24 h25)
    (cut5_7_z_up r 4 0 h26 h27 h28 h29)
    (cut0_4_5_7p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 4 h34 h35 h36 h37 h38)
    (cut0_7_5_up r 0 h39 h40 h41 h42)
    (cut7_4_z_up r 0 7 h43 h44 h45)
    (cut7_5_z_up r 0 4 h46 h47 h48)
    (cut7_0_z_up r 0 5 h49 h50 h51)

theorem seed15442 (r : Model) : Yes (asgn r) (seeds 15442) :=
  moveClause r 15442 (sparseMask 0x10f01df025e0260026202660278027a027c027e028002d4053e054005420546059005920594059805ec063406360638063a063c067c067e0680068406d0091a091c091e09200942094409460948094a09500952095409560a490b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq831 r) rfl
  let h5 := pos h (eq832 r) rfl
  let h6 := pos h (eq833 r) rfl
  let h7 := pos h (eq835 r) rfl
  let h8 := pos h (eq304 r) rfl
  let h9 := pos h (eq305 r) rfl
  let h10 := pos h (eq306 r) rfl
  let h11 := pos h (eq308 r) rfl
  let h12 := pos h (eq1186 r) rfl
  let h13 := pos h (eq1187 r) rfl
  let h14 := pos h (eq1188 r) rfl
  let h15 := pos h (eq1189 r) rfl
  let h16 := pos h (eq1190 r) rfl
  let h17 := pos h (eq713 r) rfl
  let h18 := pos h (eq714 r) rfl
  let h19 := pos h (eq715 r) rfl
  let h20 := pos h (eq717 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq321 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1195 r) rfl
  let h29 := pos h (eq1196 r) rfl
  let h30 := pos h (eq672 r) rfl
  let h31 := pos h (eq673 r) rfl
  let h32 := pos h (eq674 r) rfl
  let h33 := pos h (eq676 r) rfl
  let h34 := pos h (eq795 r) rfl
  let h35 := pos h (eq796 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq1166 r) rfl
  let h40 := pos h (eq1167 r) rfl
  let h41 := pos h (eq1168 r) rfl
  let h42 := pos h (eq1169 r) rfl
  let h43 := pos h (eq759 r) rfl
  let h44 := pos h (eq873 r) rfl
  let h45 := pos h (eq363 r) rfl
  fourTest r.q 4 5 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_5_9_up r 4 h4 h5 h6 h7)
    (cut4_1_9_5p r h8 h9 h10 h11)
    (cut4_9_z_up r 9 1 h12 h13 h14 h15 h16)
    (cut5_4_z_9p r 4 h17 h18 h19 h20)
    (cut5_1_z_up r 4 5 h21 h22 h23 h24 h25)
    (cut5_9_z_up r 4 1 h26 h27 h28 h29)
    (cut1_4_5_9p r h30 h31 h32 h33)
    (cut1_5_z_up r 5 4 h34 h35 h36 h37 h38)
    (cut1_9_5_up r 1 h39 h40 h41 h42)
    (cut9_4_z_up r 1 9 h43)
    (cut9_5_z_up r 1 4 h44)
    (cut9_1_z_up r 1 5 h45)

theorem seed15443 (r : Model) : Yes (asgn r) (seeds 15443) :=
  moveClause r 15443 (sparseMask 0x11301df025e0260026202640278027a027c027e0280053e0540054205440590059205940596063406360638063a063c067c067e06800682098a098c098e099009ac09ae09b009b209b409b809ba09bc09be0a4d0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq831 r) rfl
  let h5 := pos h (eq832 r) rfl
  let h6 := pos h (eq833 r) rfl
  let h7 := pos h (eq834 r) rfl
  let h8 := pos h (eq304 r) rfl
  let h9 := pos h (eq305 r) rfl
  let h10 := pos h (eq306 r) rfl
  let h11 := pos h (eq307 r) rfl
  let h12 := pos h (eq1239 r) rfl
  let h13 := pos h (eq1240 r) rfl
  let h14 := pos h (eq1241 r) rfl
  let h15 := pos h (eq1242 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq713 r) rfl
  let h18 := pos h (eq714 r) rfl
  let h19 := pos h (eq715 r) rfl
  let h20 := pos h (eq716 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq321 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1247 r) rfl
  let h29 := pos h (eq1248 r) rfl
  let h30 := pos h (eq672 r) rfl
  let h31 := pos h (eq673 r) rfl
  let h32 := pos h (eq674 r) rfl
  let h33 := pos h (eq675 r) rfl
  let h34 := pos h (eq795 r) rfl
  let h35 := pos h (eq796 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq1222 r) rfl
  let h40 := pos h (eq1223 r) rfl
  let h41 := pos h (eq1224 r) rfl
  let h42 := pos h (eq1225 r) rfl
  fourTest r.q 4 5 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_5_10_up r 4 h4 h5 h6 h7)
    (cut4_1_10_5p r h8 h9 h10 h11)
    (cut4_10_z_up r 10 1 h12 h13 h14 h15 h16)
    (cut5_4_z_10p r 4 h17 h18 h19 h20)
    (cut5_1_z_up r 4 5 h21 h22 h23 h24 h25)
    (cut5_10_z_up r 4 1 h26 h27 h28 h29)
    (cut1_4_5_10p r h30 h31 h32 h33)
    (cut1_5_z_up r 5 4 h34 h35 h36 h37 h38)
    (cut1_10_5_up r 1 h39 h40 h41 h42)
    (cut10_4_z_up r 1 10)
    (cut10_5_z_up r 1 4)
    (cut10_1_z_up r 1 5)

theorem seed15444 (r : Model) : Yes (asgn r) (seeds 15444) :=
  moveClause r 15444 (sparseMask 0x103059205940596059805aa05ae05b005d805da067e06800682068406940698069a06be06c006f3075207540758075a0768076c076e078e0790086508c008c208c408ce08d008d208d408de08e008e20b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq832 r) rfl
  let h5 := pos h (eq833 r) rfl
  let h6 := pos h (eq834 r) rfl
  let h7 := pos h (eq835 r) rfl
  let h8 := pos h (eq1121 r) rfl
  let h9 := pos h (eq1122 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq941 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq714 r) rfl
  let h16 := pos h (eq715 r) rfl
  let h17 := pos h (eq716 r) rfl
  let h18 := pos h (eq717 r) rfl
  let h19 := pos h (eq1128 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq949 r) rfl
  let h24 := pos h (eq951 r) rfl
  let h25 := pos h (eq952 r) rfl
  let h26 := pos h (eq749 r) rfl
  let h27 := pos h (eq750 r) rfl
  let h28 := pos h (eq864 r) rfl
  let h29 := pos h (eq865 r) rfl
  let h30 := pos h (eq968 r) rfl
  let h31 := pos h (eq969 r) rfl
  let h32 := pos h (eq726 r) rfl
  let h33 := pos h (eq728 r) rfl
  let h34 := pos h (eq729 r) rfl
  let h35 := pos h (eq843 r) rfl
  let h36 := pos h (eq845 r) rfl
  let h37 := pos h (eq846 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  fourTest r.q 4 5 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_5_6_up r 4 h4 h5 h6 h7)
    (cut4_8_6_5p r h8 h9 h10)
    (cut4_6_z_8p r 6 h11 h12 h13 h14)
    (cut5_4_z_6p r 4 h15 h16 h17 h18)
    (cut5_8_z_up r 4 5 h19 h20 h21 h22)
    (cut5_6_z_8p r 4 h23 h24 h25)
    (cut8_4_z_up r 5 6 h26 h27)
    (cut8_5_z_up r 5 4 h28 h29)
    (cut8_6_z_up r 5 8 h30 h31)
    (cut6_4_8_up r 6 h32 h33 h34)
    (cut6_5_8_up r 4 h35 h36 h37)
    (cut6_8_z_up r 8 5 h38 h39 h40)

theorem seed15445 (r : Model) : Yes (asgn r) (seeds 15445) :=
  moveClause r 15445 (sparseMask 0x10f059005920594059805da05ec067c067e0680068406be06c006d0086508be08c008c408ce08d008d208d408f60909094209440946094a095009520956096e0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq831 r) rfl
  let h5 := pos h (eq832 r) rfl
  let h6 := pos h (eq833 r) rfl
  let h7 := pos h (eq835 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq1186 r) rfl
  let h12 := pos h (eq1187 r) rfl
  let h13 := pos h (eq1188 r) rfl
  let h14 := pos h (eq1190 r) rfl
  let h15 := pos h (eq713 r) rfl
  let h16 := pos h (eq714 r) rfl
  let h17 := pos h (eq715 r) rfl
  let h18 := pos h (eq717 r) rfl
  let h19 := pos h (eq1128 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq1193 r) rfl
  let h24 := pos h (eq1194 r) rfl
  let h25 := pos h (eq1196 r) rfl
  let h26 := pos h (eq750 r) rfl
  let h27 := pos h (eq864 r) rfl
  let h28 := pos h (eq865 r) rfl
  let h29 := pos h (eq1208 r) rfl
  let h30 := pos h (eq759 r) rfl
  let h31 := pos h (eq873 r) rfl
  let h32 := pos h (eq1148 r) rfl
  fourTest r.q 4 5 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_5_9_up r 4 h4 h5 h6 h7)
    (cut4_8_9_5p r h8 h9 h10)
    (cut4_9_z_8p r 9 h11 h12 h13 h14)
    (cut5_4_z_9p r 4 h15 h16 h17 h18)
    (cut5_8_z_up r 4 5 h19 h20 h21 h22)
    (cut5_9_z_8p r 4 h23 h24 h25)
    (cut8_4_z_9p r 5 h26)
    (cut8_5_z_up r 5 4 h27 h28)
    (cut8_9_z_up r 5 8 h29)
    (cut9_4_z_up r 8 9 h30)
    (cut9_5_z_up r 8 4 h31)
    (cut9_8_z_up r 8 5 h32)

theorem seed15446 (r : Model) : Yes (asgn r) (seeds 15446) :=
  moveClause r 15446 (sparseMask 0x103059205940596059805aa05ac05ae067e06800682068406940696069806ff07520754075607580768076a076c097109b009b209b409b809ba09bc09be09c209c409c60b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1448 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq832 r) rfl
  let h5 := pos h (eq833 r) rfl
  let h6 := pos h (eq834 r) rfl
  let h7 := pos h (eq835 r) rfl
  let h8 := pos h (eq1241 r) rfl
  let h9 := pos h (eq1242 r) rfl
  let h10 := pos h (eq1243 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq940 r) rfl
  let h14 := pos h (eq941 r) rfl
  let h15 := pos h (eq714 r) rfl
  let h16 := pos h (eq715 r) rfl
  let h17 := pos h (eq716 r) rfl
  let h18 := pos h (eq717 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1248 r) rfl
  let h23 := pos h (eq949 r) rfl
  let h24 := pos h (eq950 r) rfl
  let h25 := pos h (eq951 r) rfl
  let h26 := pos h (eq726 r) rfl
  let h27 := pos h (eq727 r) rfl
  let h28 := pos h (eq728 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq1250 r) rfl
  let h33 := pos h (eq1251 r) rfl
  let h34 := pos h (eq1252 r) rfl
  fourTest r.q 4 5 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_5_6_up r 4 h4 h5 h6 h7)
    (cut4_10_6_5p r h8 h9 h10)
    (cut4_6_z_10p r 6 h11 h12 h13 h14)
    (cut5_4_z_6p r 4 h15 h16 h17 h18)
    (cut5_10_z_up r 4 5 h19 h20 h21 h22)
    (cut5_6_z_10p r 4 h23 h24 h25)
    (cut10_4_z_up r 5 6)
    (cut10_5_z_up r 5 4)
    (cut10_6_z_up r 5 10)
    (cut6_4_10_up r 6 h26 h27 h28)
    (cut6_5_10_up r 4 h29 h30 h31)
    (cut6_10_z_up r 10 5 h32 h33 h34)

theorem seed15447 (r : Model) : Yes (asgn r) (seeds 15447) :=
  moveClause r 15447 (sparseMask 0x3d00ff010a010e011201160138013c01400144016001640168016c0518051e0524052a0590059205940596059805aa05ac05ae05b006120618061e0624067c067e068006820684069406960698069a06ea06f006f606fc0702075407560758075a0768076a076c076e0b590b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq939 r) rfl
  let h5 := pos h (eq940 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq134 r) rfl
  let h9 := pos h (eq136 r) rfl
  let h10 := pos h (eq138 r) rfl
  let h11 := pos h (eq140 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq726 r) rfl
  let h18 := pos h (eq727 r) rfl
  let h19 := pos h (eq728 r) rfl
  let h20 := pos h (eq729 r) rfl
  let h21 := pos h (eq177 r) rfl
  let h22 := pos h (eq179 r) rfl
  let h23 := pos h (eq181 r) rfl
  let h24 := pos h (eq183 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq846 r) rfl
  let h29 := pos h (eq653 r) rfl
  let h30 := pos h (eq656 r) rfl
  let h31 := pos h (eq659 r) rfl
  let h32 := pos h (eq662 r) rfl
  let h33 := pos h (eq886 r) rfl
  let h34 := pos h (eq889 r) rfl
  let h35 := pos h (eq892 r) rfl
  let h36 := pos h (eq895 r) rfl
  let h37 := pos h (eq898 r) rfl
  let h38 := pos h (eq778 r) rfl
  let h39 := pos h (eq781 r) rfl
  let h40 := pos h (eq784 r) rfl
  let h41 := pos h (eq787 r) rfl
  let h42 := pos h (eq713 r) rfl
  let h43 := pos h (eq714 r) rfl
  let h44 := pos h (eq715 r) rfl
  let h45 := pos h (eq716 r) rfl
  let h46 := pos h (eq717 r) rfl
  let h47 := pos h (eq949 r) rfl
  let h48 := pos h (eq950 r) rfl
  let h49 := pos h (eq951 r) rfl
  let h50 := pos h (eq952 r) rfl
  let h51 := pos h (eq157 r) rfl
  let h52 := pos h (eq159 r) rfl
  let h53 := pos h (eq161 r) rfl
  let h54 := pos h (eq163 r) rfl
  fourTest r.q 4 6 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_6_5_up r 4 h4 h5 h6 h7)
    (cut4_0_5_6p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 0 h12 h13 h14 h15 h16)
    (cut6_4_z_up r 4 5 h17 h18 h19 h20)
    (cut6_0_z_up r 4 6 h21 h22 h23 h24)
    (cut6_5_z_up r 4 0 h25 h26 h27 h28)
    (cut0_4_6_5p r h29 h30 h31 h32)
    (cut0_6_z_up r 6 4 h33 h34 h35 h36 h37)
    (cut0_5_6_up r 0 h38 h39 h40 h41)
    (cut5_4_z_up r 0 5 h42 h43 h44 h45 h46)
    (cut5_6_z_up r 0 4 h47 h48 h49 h50)
    (cut5_0_z_6p r 0 h51 h52 h53 h54)

theorem seed15448 (r : Model) : Yes (asgn r) (seeds 15448) :=
  moveClause r 15448 (sparseMask 0x3d01020107010e01120116016001640168016c0186018a018e050c051e0524052a05ac05ae05b005c205c405c606ea06f006f606fc0702075207560758075a077c077e078007b407be07c407ca0812081408160818081a0838083a083c0b590c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq940 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq130 r) rfl
  let h9 := pos h (eq136 r) rfl
  let h10 := pos h (eq138 r) rfl
  let h11 := pos h (eq140 r) rfl
  let h12 := pos h (eq1034 r) rfl
  let h13 := pos h (eq1035 r) rfl
  let h14 := pos h (eq1036 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq727 r) rfl
  let h18 := pos h (eq728 r) rfl
  let h19 := pos h (eq729 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq179 r) rfl
  let h22 := pos h (eq181 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq647 r) rfl
  let h28 := pos h (eq656 r) rfl
  let h29 := pos h (eq659 r) rfl
  let h30 := pos h (eq662 r) rfl
  let h31 := pos h (eq886 r) rfl
  let h32 := pos h (eq889 r) rfl
  let h33 := pos h (eq892 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq987 r) rfl
  let h37 := pos h (eq992 r) rfl
  let h38 := pos h (eq995 r) rfl
  let h39 := pos h (eq998 r) rfl
  let h40 := pos h (eq738 r) rfl
  let h41 := pos h (eq739 r) rfl
  let h42 := pos h (eq740 r) rfl
  let h43 := pos h (eq959 r) rfl
  let h44 := pos h (eq960 r) rfl
  let h45 := pos h (eq961 r) rfl
  let h46 := pos h (eq196 r) rfl
  let h47 := pos h (eq198 r) rfl
  let h48 := pos h (eq200 r) rfl
  fourTest r.q 4 6 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_6_7_up r 4 h4 h5 h6 h7)
    (cut4_0_7_6p r h8 h9 h10 h11)
    (cut4_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut6_4_z_7p r 4 h17 h18 h19)
    (cut6_0_z_up r 4 6 h20 h21 h22 h23)
    (cut6_7_z_up r 4 0 h24 h25 h26)
    (cut0_4_6_7p r h27 h28 h29 h30)
    (cut0_6_z_up r 6 4 h31 h32 h33 h34 h35)
    (cut0_7_6_up r 0 h36 h37 h38 h39)
    (cut7_4_z_up r 0 7 h40 h41 h42)
    (cut7_6_z_up r 0 4 h43 h44 h45)
    (cut7_0_z_up r 0 6 h46 h47 h48)

theorem seed15449 (r : Model) : Yes (asgn r) (seeds 15449) :=
  moveClause r 15449 (sparseMask 0x3d0102010a010b01120116016001640168016c01a601aa050c05180524052a05aa05ae05b005d805da06ea06f006f606fc0702075207540758075a078e0790086808700876087c08bc08be08c008c208c408de08e008e20b590c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq939 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq130 r) rfl
  let h9 := pos h (eq134 r) rfl
  let h10 := pos h (eq138 r) rfl
  let h11 := pos h (eq140 r) rfl
  let h12 := pos h (eq1119 r) rfl
  let h13 := pos h (eq1120 r) rfl
  let h14 := pos h (eq1121 r) rfl
  let h15 := pos h (eq1122 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq726 r) rfl
  let h18 := pos h (eq728 r) rfl
  let h19 := pos h (eq729 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq179 r) rfl
  let h22 := pos h (eq181 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq647 r) rfl
  let h28 := pos h (eq653 r) rfl
  let h29 := pos h (eq659 r) rfl
  let h30 := pos h (eq662 r) rfl
  let h31 := pos h (eq886 r) rfl
  let h32 := pos h (eq889 r) rfl
  let h33 := pos h (eq892 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq1077 r) rfl
  let h37 := pos h (eq1081 r) rfl
  let h38 := pos h (eq1084 r) rfl
  let h39 := pos h (eq1087 r) rfl
  let h40 := pos h (eq749 r) rfl
  let h41 := pos h (eq750 r) rfl
  let h42 := pos h (eq968 r) rfl
  let h43 := pos h (eq969 r) rfl
  let h44 := pos h (eq212 r) rfl
  let h45 := pos h (eq214 r) rfl
  fourTest r.q 4 6 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_6_8_up r 4 h4 h5 h6 h7)
    (cut4_0_8_6p r h8 h9 h10 h11)
    (cut4_8_z_up r 8 0 h12 h13 h14 h15 h16)
    (cut6_4_z_8p r 4 h17 h18 h19)
    (cut6_0_z_up r 4 6 h20 h21 h22 h23)
    (cut6_8_z_up r 4 0 h24 h25 h26)
    (cut0_4_6_8p r h27 h28 h29 h30)
    (cut0_6_z_up r 6 4 h31 h32 h33 h34 h35)
    (cut0_8_6_up r 0 h36 h37 h38 h39)
    (cut8_4_z_up r 0 8 h40 h41)
    (cut8_6_z_up r 0 4 h42 h43)
    (cut8_0_z_up r 0 6 h44 h45)

theorem seed15450 (r : Model) : Yes (asgn r) (seeds 15450) :=
  moveClause r 15450 (sparseMask 0xff01e50260026202640266027a027c027e0280029202940296029805400542054405460590059205940596059805aa05ac05ae05b006360638063a063c067c067e068006820684069406960698069a07100712071407160718075407560758075a0768076a076c076e0a1d0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq939 r) rfl
  let h5 := pos h (eq940 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq305 r) rfl
  let h9 := pos h (eq306 r) rfl
  let h10 := pos h (eq307 r) rfl
  let h11 := pos h (eq308 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq726 r) rfl
  let h18 := pos h (eq727 r) rfl
  let h19 := pos h (eq728 r) rfl
  let h20 := pos h (eq729 r) rfl
  let h21 := pos h (eq330 r) rfl
  let h22 := pos h (eq331 r) rfl
  let h23 := pos h (eq332 r) rfl
  let h24 := pos h (eq333 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq846 r) rfl
  let h29 := pos h (eq673 r) rfl
  let h30 := pos h (eq674 r) rfl
  let h31 := pos h (eq675 r) rfl
  let h32 := pos h (eq676 r) rfl
  let h33 := pos h (eq905 r) rfl
  let h34 := pos h (eq906 r) rfl
  let h35 := pos h (eq907 r) rfl
  let h36 := pos h (eq908 r) rfl
  let h37 := pos h (eq909 r) rfl
  let h38 := pos h (eq796 r) rfl
  let h39 := pos h (eq797 r) rfl
  let h40 := pos h (eq798 r) rfl
  let h41 := pos h (eq799 r) rfl
  let h42 := pos h (eq713 r) rfl
  let h43 := pos h (eq714 r) rfl
  let h44 := pos h (eq715 r) rfl
  let h45 := pos h (eq716 r) rfl
  let h46 := pos h (eq717 r) rfl
  let h47 := pos h (eq949 r) rfl
  let h48 := pos h (eq950 r) rfl
  let h49 := pos h (eq951 r) rfl
  let h50 := pos h (eq952 r) rfl
  let h51 := pos h (eq318 r) rfl
  let h52 := pos h (eq319 r) rfl
  let h53 := pos h (eq320 r) rfl
  let h54 := pos h (eq321 r) rfl
  fourTest r.q 4 6 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_6_5_up r 4 h4 h5 h6 h7)
    (cut4_1_5_6p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 1 h12 h13 h14 h15 h16)
    (cut6_4_z_up r 4 5 h17 h18 h19 h20)
    (cut6_1_z_up r 4 6 h21 h22 h23 h24)
    (cut6_5_z_up r 4 1 h25 h26 h27 h28)
    (cut1_4_6_5p r h29 h30 h31 h32)
    (cut1_6_z_up r 6 4 h33 h34 h35 h36 h37)
    (cut1_5_6_up r 1 h38 h39 h40 h41)
    (cut5_4_z_up r 1 5 h42 h43 h44 h45 h46)
    (cut5_6_z_up r 1 4 h47 h48 h49 h50)
    (cut5_1_z_6p r 1 h51 h52 h53 h54)

theorem seed15451 (r : Model) : Yes (asgn r) (seeds 15451) :=
  moveClause r 15451 (sparseMask 0x10701e5025c026202640266029202940296029802aa02ac02ae053c05420544054605ac05ae05b005c205c405c607100712071407160718075207560758075a077c077e078007d607da07dc07de0812081408160818081a0838083a083c0a370b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq940 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq303 r) rfl
  let h9 := pos h (eq306 r) rfl
  let h10 := pos h (eq307 r) rfl
  let h11 := pos h (eq308 r) rfl
  let h12 := pos h (eq1034 r) rfl
  let h13 := pos h (eq1035 r) rfl
  let h14 := pos h (eq1036 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq727 r) rfl
  let h18 := pos h (eq728 r) rfl
  let h19 := pos h (eq729 r) rfl
  let h20 := pos h (eq330 r) rfl
  let h21 := pos h (eq331 r) rfl
  let h22 := pos h (eq332 r) rfl
  let h23 := pos h (eq333 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq671 r) rfl
  let h28 := pos h (eq674 r) rfl
  let h29 := pos h (eq675 r) rfl
  let h30 := pos h (eq676 r) rfl
  let h31 := pos h (eq905 r) rfl
  let h32 := pos h (eq906 r) rfl
  let h33 := pos h (eq907 r) rfl
  let h34 := pos h (eq908 r) rfl
  let h35 := pos h (eq909 r) rfl
  let h36 := pos h (eq1004 r) rfl
  let h37 := pos h (eq1006 r) rfl
  let h38 := pos h (eq1007 r) rfl
  let h39 := pos h (eq1008 r) rfl
  let h40 := pos h (eq738 r) rfl
  let h41 := pos h (eq739 r) rfl
  let h42 := pos h (eq740 r) rfl
  let h43 := pos h (eq959 r) rfl
  let h44 := pos h (eq960 r) rfl
  let h45 := pos h (eq961 r) rfl
  let h46 := pos h (eq342 r) rfl
  let h47 := pos h (eq343 r) rfl
  let h48 := pos h (eq344 r) rfl
  fourTest r.q 4 6 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_6_7_up r 4 h4 h5 h6 h7)
    (cut4_1_7_6p r h8 h9 h10 h11)
    (cut4_7_z_up r 7 1 h12 h13 h14 h15 h16)
    (cut6_4_z_7p r 4 h17 h18 h19)
    (cut6_1_z_up r 4 6 h20 h21 h22 h23)
    (cut6_7_z_up r 4 1 h24 h25 h26)
    (cut1_4_6_7p r h27 h28 h29 h30)
    (cut1_6_z_up r 6 4 h31 h32 h33 h34 h35)
    (cut1_7_6_up r 1 h36 h37 h38 h39)
    (cut7_4_z_up r 1 7 h40 h41 h42)
    (cut7_6_z_up r 1 4 h43 h44 h45)
    (cut7_1_z_up r 1 6 h46 h47 h48)

theorem seed15452 (r : Model) : Yes (asgn r) (seeds 15452) :=
  moveClause r 15452 (sparseMask 0x11301e5025c0260026202640292029402960298053c05400542054405aa05ac05ae0710071207140716071807520754075607580988098c098e099009ac09ae09b009b209b409c209c409c60a4d0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq939 r) rfl
  let h6 := pos h (eq940 r) rfl
  let h7 := pos h (eq941 r) rfl
  let h8 := pos h (eq303 r) rfl
  let h9 := pos h (eq305 r) rfl
  let h10 := pos h (eq306 r) rfl
  let h11 := pos h (eq307 r) rfl
  let h12 := pos h (eq1239 r) rfl
  let h13 := pos h (eq1240 r) rfl
  let h14 := pos h (eq1241 r) rfl
  let h15 := pos h (eq1242 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq726 r) rfl
  let h18 := pos h (eq727 r) rfl
  let h19 := pos h (eq728 r) rfl
  let h20 := pos h (eq330 r) rfl
  let h21 := pos h (eq331 r) rfl
  let h22 := pos h (eq332 r) rfl
  let h23 := pos h (eq333 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1251 r) rfl
  let h26 := pos h (eq1252 r) rfl
  let h27 := pos h (eq671 r) rfl
  let h28 := pos h (eq673 r) rfl
  let h29 := pos h (eq674 r) rfl
  let h30 := pos h (eq675 r) rfl
  let h31 := pos h (eq905 r) rfl
  let h32 := pos h (eq906 r) rfl
  let h33 := pos h (eq907 r) rfl
  let h34 := pos h (eq908 r) rfl
  let h35 := pos h (eq909 r) rfl
  let h36 := pos h (eq1221 r) rfl
  let h37 := pos h (eq1223 r) rfl
  let h38 := pos h (eq1224 r) rfl
  let h39 := pos h (eq1225 r) rfl
  fourTest r.q 4 6 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_6_10_up r 4 h4 h5 h6 h7)
    (cut4_1_10_6p r h8 h9 h10 h11)
    (cut4_10_z_up r 10 1 h12 h13 h14 h15 h16)
    (cut6_4_z_10p r 4 h17 h18 h19)
    (cut6_1_z_up r 4 6 h20 h21 h22 h23)
    (cut6_10_z_up r 4 1 h24 h25 h26)
    (cut1_4_6_10p r h27 h28 h29 h30)
    (cut1_6_z_up r 6 4 h31 h32 h33 h34 h35)
    (cut1_10_6_up r 1 h36 h37 h38 h39)
    (cut10_4_z_up r 1 10)
    (cut10_6_z_up r 1 4)
    (cut10_1_z_up r 1 6)

theorem seed15453 (r : Model) : Yes (asgn r) (seeds 15453) :=
  moveClause r 15453 (sparseMask 0xff02f9036e0370037203740388038a038c038e03a003a203a403a6055c055e056005620590059205940596059805aa05ac05ae05b0064e065006520654067c067e068006820684069406960698069a07260728072a072c072e075407560758075a0768076a076c076e0a8b0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq939 r) rfl
  let h5 := pos h (eq940 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq440 r) rfl
  let h9 := pos h (eq441 r) rfl
  let h10 := pos h (eq442 r) rfl
  let h11 := pos h (eq443 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq726 r) rfl
  let h18 := pos h (eq727 r) rfl
  let h19 := pos h (eq728 r) rfl
  let h20 := pos h (eq729 r) rfl
  let h21 := pos h (eq465 r) rfl
  let h22 := pos h (eq466 r) rfl
  let h23 := pos h (eq467 r) rfl
  let h24 := pos h (eq468 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq846 r) rfl
  let h29 := pos h (eq687 r) rfl
  let h30 := pos h (eq688 r) rfl
  let h31 := pos h (eq689 r) rfl
  let h32 := pos h (eq690 r) rfl
  let h33 := pos h (eq916 r) rfl
  let h34 := pos h (eq917 r) rfl
  let h35 := pos h (eq918 r) rfl
  let h36 := pos h (eq919 r) rfl
  let h37 := pos h (eq920 r) rfl
  let h38 := pos h (eq808 r) rfl
  let h39 := pos h (eq809 r) rfl
  let h40 := pos h (eq810 r) rfl
  let h41 := pos h (eq811 r) rfl
  let h42 := pos h (eq713 r) rfl
  let h43 := pos h (eq714 r) rfl
  let h44 := pos h (eq715 r) rfl
  let h45 := pos h (eq716 r) rfl
  let h46 := pos h (eq717 r) rfl
  let h47 := pos h (eq949 r) rfl
  let h48 := pos h (eq950 r) rfl
  let h49 := pos h (eq951 r) rfl
  let h50 := pos h (eq952 r) rfl
  let h51 := pos h (eq453 r) rfl
  let h52 := pos h (eq454 r) rfl
  let h53 := pos h (eq455 r) rfl
  let h54 := pos h (eq456 r) rfl
  fourTest r.q 4 6 2 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_6_5_up r 4 h4 h5 h6 h7)
    (cut4_2_5_6p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 2 h12 h13 h14 h15 h16)
    (cut6_4_z_up r 4 5 h17 h18 h19 h20)
    (cut6_2_z_up r 4 6 h21 h22 h23 h24)
    (cut6_5_z_up r 4 2 h25 h26 h27 h28)
    (cut2_4_6_5p r h29 h30 h31 h32)
    (cut2_6_z_up r 6 4 h33 h34 h35 h36 h37)
    (cut2_5_6_up r 2 h38 h39 h40 h41)
    (cut5_4_z_up r 2 5 h42 h43 h44 h45 h46)
    (cut5_6_z_up r 2 4 h47 h48 h49 h50)
    (cut5_2_z_6p r 2 h51 h52 h53 h54)

theorem seed15454 (r : Model) : Yes (asgn r) (seeds 15454) :=
  moveClause r 15454 (sparseMask 0x11302f9036a036e0370037203a003a203a403a60558055c055e056005aa05ac05ae07260728072a072c072e075207540756075809940998099a099c09ac09ae09b009b209b409c209c409c60ab30b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq939 r) rfl
  let h6 := pos h (eq940 r) rfl
  let h7 := pos h (eq941 r) rfl
  let h8 := pos h (eq438 r) rfl
  let h9 := pos h (eq440 r) rfl
  let h10 := pos h (eq441 r) rfl
  let h11 := pos h (eq442 r) rfl
  let h12 := pos h (eq1239 r) rfl
  let h13 := pos h (eq1240 r) rfl
  let h14 := pos h (eq1241 r) rfl
  let h15 := pos h (eq1242 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq726 r) rfl
  let h18 := pos h (eq727 r) rfl
  let h19 := pos h (eq728 r) rfl
  let h20 := pos h (eq465 r) rfl
  let h21 := pos h (eq466 r) rfl
  let h22 := pos h (eq467 r) rfl
  let h23 := pos h (eq468 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1251 r) rfl
  let h26 := pos h (eq1252 r) rfl
  let h27 := pos h (eq685 r) rfl
  let h28 := pos h (eq687 r) rfl
  let h29 := pos h (eq688 r) rfl
  let h30 := pos h (eq689 r) rfl
  let h31 := pos h (eq916 r) rfl
  let h32 := pos h (eq917 r) rfl
  let h33 := pos h (eq918 r) rfl
  let h34 := pos h (eq919 r) rfl
  let h35 := pos h (eq920 r) rfl
  let h36 := pos h (eq1227 r) rfl
  let h37 := pos h (eq1229 r) rfl
  let h38 := pos h (eq1230 r) rfl
  let h39 := pos h (eq1231 r) rfl
  fourTest r.q 4 6 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_6_10_up r 4 h4 h5 h6 h7)
    (cut4_2_10_6p r h8 h9 h10 h11)
    (cut4_10_z_up r 10 2 h12 h13 h14 h15 h16)
    (cut6_4_z_10p r 4 h17 h18 h19)
    (cut6_2_z_up r 4 6 h20 h21 h22 h23)
    (cut6_10_z_up r 4 2 h24 h25 h26)
    (cut2_4_6_10p r h27 h28 h29 h30)
    (cut2_6_z_up r 6 4 h31 h32 h33 h34 h35)
    (cut2_10_6_up r 2 h36 h37 h38 h39)
    (cut10_4_z_up r 2 10)
    (cut10_6_z_up r 2 4)
    (cut10_2_z_up r 2 6)

theorem seed15455 (r : Model) : Yes (asgn r) (seeds 15455) :=
  moveClause r 15455 (sparseMask 0xff040704760478047a047c049004920494049604a804aa04ac04ae0578057a057c057e0590059205940596059805aa05ac05ae05b006660668066a066c067c067e068006820684069406960698069a073c073e074007420744075407560758075a0768076a076c076e0aed0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq939 r) rfl
  let h5 := pos h (eq940 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq572 r) rfl
  let h9 := pos h (eq573 r) rfl
  let h10 := pos h (eq574 r) rfl
  let h11 := pos h (eq575 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq726 r) rfl
  let h18 := pos h (eq727 r) rfl
  let h19 := pos h (eq728 r) rfl
  let h20 := pos h (eq729 r) rfl
  let h21 := pos h (eq597 r) rfl
  let h22 := pos h (eq598 r) rfl
  let h23 := pos h (eq599 r) rfl
  let h24 := pos h (eq600 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq846 r) rfl
  let h29 := pos h (eq701 r) rfl
  let h30 := pos h (eq702 r) rfl
  let h31 := pos h (eq703 r) rfl
  let h32 := pos h (eq704 r) rfl
  let h33 := pos h (eq927 r) rfl
  let h34 := pos h (eq928 r) rfl
  let h35 := pos h (eq929 r) rfl
  let h36 := pos h (eq930 r) rfl
  let h37 := pos h (eq931 r) rfl
  let h38 := pos h (eq820 r) rfl
  let h39 := pos h (eq821 r) rfl
  let h40 := pos h (eq822 r) rfl
  let h41 := pos h (eq823 r) rfl
  let h42 := pos h (eq713 r) rfl
  let h43 := pos h (eq714 r) rfl
  let h44 := pos h (eq715 r) rfl
  let h45 := pos h (eq716 r) rfl
  let h46 := pos h (eq717 r) rfl
  let h47 := pos h (eq949 r) rfl
  let h48 := pos h (eq950 r) rfl
  let h49 := pos h (eq951 r) rfl
  let h50 := pos h (eq952 r) rfl
  let h51 := pos h (eq585 r) rfl
  let h52 := pos h (eq586 r) rfl
  let h53 := pos h (eq587 r) rfl
  let h54 := pos h (eq588 r) rfl
  fourTest r.q 4 6 3 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_6_5_up r 4 h4 h5 h6 h7)
    (cut4_3_5_6p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 3 h12 h13 h14 h15 h16)
    (cut6_4_z_up r 4 5 h17 h18 h19 h20)
    (cut6_3_z_up r 4 6 h21 h22 h23 h24)
    (cut6_5_z_up r 4 3 h25 h26 h27 h28)
    (cut3_4_6_5p r h29 h30 h31 h32)
    (cut3_6_z_up r 6 4 h33 h34 h35 h36 h37)
    (cut3_5_6_up r 3 h38 h39 h40 h41)
    (cut5_4_z_up r 3 5 h42 h43 h44 h45 h46)
    (cut5_6_z_up r 3 4 h47 h48 h49 h50)
    (cut5_3_z_6p r 3 h51 h52 h53 h54)

theorem seed15456 (r : Model) : Yes (asgn r) (seeds 15456) :=
  moveClause r 15456 (sparseMask 0x107040704720478047a047c04a804aa04ac04ae04c004c204c40574057a057c057e05ac05ae05b005c205c405c6073c073e074007420744075207560758075a077c077e078007fe0802080408060812081408160818081a0838083a083c0b030b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq940 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq570 r) rfl
  let h9 := pos h (eq573 r) rfl
  let h10 := pos h (eq574 r) rfl
  let h11 := pos h (eq575 r) rfl
  let h12 := pos h (eq1034 r) rfl
  let h13 := pos h (eq1035 r) rfl
  let h14 := pos h (eq1036 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq727 r) rfl
  let h18 := pos h (eq728 r) rfl
  let h19 := pos h (eq729 r) rfl
  let h20 := pos h (eq597 r) rfl
  let h21 := pos h (eq598 r) rfl
  let h22 := pos h (eq599 r) rfl
  let h23 := pos h (eq600 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq699 r) rfl
  let h28 := pos h (eq702 r) rfl
  let h29 := pos h (eq703 r) rfl
  let h30 := pos h (eq704 r) rfl
  let h31 := pos h (eq927 r) rfl
  let h32 := pos h (eq928 r) rfl
  let h33 := pos h (eq929 r) rfl
  let h34 := pos h (eq930 r) rfl
  let h35 := pos h (eq931 r) rfl
  let h36 := pos h (eq1024 r) rfl
  let h37 := pos h (eq1026 r) rfl
  let h38 := pos h (eq1027 r) rfl
  let h39 := pos h (eq1028 r) rfl
  let h40 := pos h (eq738 r) rfl
  let h41 := pos h (eq739 r) rfl
  let h42 := pos h (eq740 r) rfl
  let h43 := pos h (eq959 r) rfl
  let h44 := pos h (eq960 r) rfl
  let h45 := pos h (eq961 r) rfl
  let h46 := pos h (eq609 r) rfl
  let h47 := pos h (eq610 r) rfl
  let h48 := pos h (eq611 r) rfl
  fourTest r.q 4 6 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_6_7_up r 4 h4 h5 h6 h7)
    (cut4_3_7_6p r h8 h9 h10 h11)
    (cut4_7_z_up r 7 3 h12 h13 h14 h15 h16)
    (cut6_4_z_7p r 4 h17 h18 h19)
    (cut6_3_z_up r 4 6 h20 h21 h22 h23)
    (cut6_7_z_up r 4 3 h24 h25 h26)
    (cut3_4_6_7p r h27 h28 h29 h30)
    (cut3_6_z_up r 6 4 h31 h32 h33 h34 h35)
    (cut3_7_6_up r 3 h36 h37 h38 h39)
    (cut7_4_z_up r 3 7 h40 h41 h42)
    (cut7_6_z_up r 3 4 h43 h44 h45)
    (cut7_3_z_up r 3 6 h46 h47 h48)

theorem seed15457 (r : Model) : Yes (asgn r) (seeds 15457) :=
  moveClause r 15457 (sparseMask 0xff059005940596059805aa05ac05ae05b005c205c405c6060f067c06800682068406960698069a06aa06ac06ae075407560758075a076a076c076e077c077e078007b508160818081a0828082a082c0838083a083c0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq939 r) rfl
  let h5 := pos h (eq940 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq1036 r) rfl
  let h9 := pos h (eq1037 r) rfl
  let h10 := pos h (eq1038 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq833 r) rfl
  let h13 := pos h (eq834 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq726 r) rfl
  let h16 := pos h (eq727 r) rfl
  let h17 := pos h (eq728 r) rfl
  let h18 := pos h (eq729 r) rfl
  let h19 := pos h (eq1053 r) rfl
  let h20 := pos h (eq1054 r) rfl
  let h21 := pos h (eq1055 r) rfl
  let h22 := pos h (eq844 r) rfl
  let h23 := pos h (eq845 r) rfl
  let h24 := pos h (eq846 r) rfl
  let h25 := pos h (eq738 r) rfl
  let h26 := pos h (eq739 r) rfl
  let h27 := pos h (eq740 r) rfl
  let h28 := pos h (eq959 r) rfl
  let h29 := pos h (eq960 r) rfl
  let h30 := pos h (eq961 r) rfl
  let h31 := pos h (eq854 r) rfl
  let h32 := pos h (eq855 r) rfl
  let h33 := pos h (eq856 r) rfl
  let h34 := pos h (eq713 r) rfl
  let h35 := pos h (eq715 r) rfl
  let h36 := pos h (eq716 r) rfl
  let h37 := pos h (eq717 r) rfl
  let h38 := pos h (eq950 r) rfl
  let h39 := pos h (eq951 r) rfl
  let h40 := pos h (eq952 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  fourTest r.q 4 6 7 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_6_5_up r 4 h4 h5 h6 h7)
    (cut4_7_5_6p r h8 h9 h10)
    (cut4_5_z_7p r 5 h11 h12 h13 h14)
    (cut6_4_z_up r 4 5 h15 h16 h17 h18)
    (cut6_7_z_up r 4 6 h19 h20 h21)
    (cut6_5_z_7p r 4 h22 h23 h24)
    (cut7_4_z_up r 6 5 h25 h26 h27)
    (cut7_6_z_up r 6 4 h28 h29 h30)
    (cut7_5_z_up r 6 7 h31 h32 h33)
    (cut5_4_7_up r 5 h34 h35 h36 h37)
    (cut5_6_7_up r 4 h38 h39 h40)
    (cut5_7_z_6p r 7 h41 h42 h43)

theorem seed15458 (r : Model) : Yes (asgn r) (seeds 15458) :=
  moveClause r 15458 (sparseMask 0x10b05aa05ae05b005c405c605d805da075207540758075a077c077e0780078e079007b508120818081a0838083a083c0848084a086d08bc08be08c208c408e008e208ec08ee0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq939 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1037 r) rfl
  let h10 := pos h (eq1038 r) rfl
  let h11 := pos h (eq1119 r) rfl
  let h12 := pos h (eq1120 r) rfl
  let h13 := pos h (eq1122 r) rfl
  let h14 := pos h (eq1123 r) rfl
  let h15 := pos h (eq726 r) rfl
  let h16 := pos h (eq728 r) rfl
  let h17 := pos h (eq729 r) rfl
  let h18 := pos h (eq1053 r) rfl
  let h19 := pos h (eq1054 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1137 r) rfl
  let h22 := pos h (eq1138 r) rfl
  let h23 := pos h (eq739 r) rfl
  let h24 := pos h (eq740 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1143 r) rfl
  let h29 := pos h (eq1144 r) rfl
  let h30 := pos h (eq749 r) rfl
  let h31 := pos h (eq750 r) rfl
  let h32 := pos h (eq968 r) rfl
  let h33 := pos h (eq969 r) rfl
  let h34 := pos h (eq1061 r) rfl
  let h35 := pos h (eq1062 r) rfl
  fourTest r.q 4 6 7 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_6_8_up r 4 h4 h5 h6 h7)
    (cut4_7_8_6p r h8 h9 h10)
    (cut4_8_z_7p r 8 h11 h12 h13 h14)
    (cut6_4_z_8p r 4 h15 h16 h17)
    (cut6_7_z_up r 4 6 h18 h19 h20)
    (cut6_8_z_7p r 4 h21 h22)
    (cut7_4_z_8p r 6 h23 h24)
    (cut7_6_z_up r 6 4 h25 h26 h27)
    (cut7_8_z_up r 6 7 h28 h29)
    (cut8_4_z_up r 7 8 h30 h31)
    (cut8_6_z_up r 7 4 h32 h33)
    (cut8_7_z_up r 7 6 h34 h35)

theorem seed15459 (r : Model) : Yes (asgn r) (seeds 15459) :=
  moveClause r 15459 (sparseMask 0xff059005920596059805aa05ac05ae05b005d805da0615067c067e0682068406940698069a06be06c0075407560758075a0768076c076e078e0790086908c008c208c408d008d208d408de08e008e20b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq939 r) rfl
  let h5 := pos h (eq940 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq1121 r) rfl
  let h9 := pos h (eq1122 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq832 r) rfl
  let h13 := pos h (eq834 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq726 r) rfl
  let h16 := pos h (eq727 r) rfl
  let h17 := pos h (eq728 r) rfl
  let h18 := pos h (eq729 r) rfl
  let h19 := pos h (eq1136 r) rfl
  let h20 := pos h (eq1137 r) rfl
  let h21 := pos h (eq1138 r) rfl
  let h22 := pos h (eq843 r) rfl
  let h23 := pos h (eq845 r) rfl
  let h24 := pos h (eq846 r) rfl
  let h25 := pos h (eq749 r) rfl
  let h26 := pos h (eq750 r) rfl
  let h27 := pos h (eq968 r) rfl
  let h28 := pos h (eq969 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq865 r) rfl
  let h31 := pos h (eq713 r) rfl
  let h32 := pos h (eq714 r) rfl
  let h33 := pos h (eq716 r) rfl
  let h34 := pos h (eq717 r) rfl
  let h35 := pos h (eq949 r) rfl
  let h36 := pos h (eq951 r) rfl
  let h37 := pos h (eq952 r) rfl
  let h38 := pos h (eq1129 r) rfl
  let h39 := pos h (eq1130 r) rfl
  let h40 := pos h (eq1131 r) rfl
  fourTest r.q 4 6 8 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_6_5_up r 4 h4 h5 h6 h7)
    (cut4_8_5_6p r h8 h9 h10)
    (cut4_5_z_8p r 5 h11 h12 h13 h14)
    (cut6_4_z_up r 4 5 h15 h16 h17 h18)
    (cut6_8_z_up r 4 6 h19 h20 h21)
    (cut6_5_z_8p r 4 h22 h23 h24)
    (cut8_4_z_up r 6 5 h25 h26)
    (cut8_6_z_up r 6 4 h27 h28)
    (cut8_5_z_up r 6 8 h29 h30)
    (cut5_4_8_up r 5 h31 h32 h33 h34)
    (cut5_6_8_up r 4 h35 h36 h37)
    (cut5_8_z_6p r 8 h38 h39 h40)

theorem seed15460 (r : Model) : Yes (asgn r) (seeds 15460) :=
  moveClause r 15460 (sparseMask 0x10705ac05ae05b005c405c605d805da075207560758075a077e0780078e079007bb081208140818081a083a083c0848084a086908bc08c208c408de08e008e208ec08ee0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq940 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq1119 r) rfl
  let h9 := pos h (eq1122 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq1034 r) rfl
  let h12 := pos h (eq1035 r) rfl
  let h13 := pos h (eq1037 r) rfl
  let h14 := pos h (eq1038 r) rfl
  let h15 := pos h (eq727 r) rfl
  let h16 := pos h (eq728 r) rfl
  let h17 := pos h (eq729 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1054 r) rfl
  let h22 := pos h (eq1055 r) rfl
  let h23 := pos h (eq749 r) rfl
  let h24 := pos h (eq750 r) rfl
  let h25 := pos h (eq968 r) rfl
  let h26 := pos h (eq969 r) rfl
  let h27 := pos h (eq1061 r) rfl
  let h28 := pos h (eq1062 r) rfl
  let h29 := pos h (eq739 r) rfl
  let h30 := pos h (eq740 r) rfl
  let h31 := pos h (eq960 r) rfl
  let h32 := pos h (eq961 r) rfl
  let h33 := pos h (eq1143 r) rfl
  let h34 := pos h (eq1144 r) rfl
  fourTest r.q 4 6 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_6_7_up r 4 h4 h5 h6 h7)
    (cut4_8_7_6p r h8 h9 h10)
    (cut4_7_z_8p r 7 h11 h12 h13 h14)
    (cut6_4_z_7p r 4 h15 h16 h17)
    (cut6_8_z_up r 4 6 h18 h19 h20)
    (cut6_7_z_8p r 4 h21 h22)
    (cut8_4_z_up r 6 7 h23 h24)
    (cut8_6_z_up r 6 4 h25 h26)
    (cut8_7_z_up r 6 8 h27 h28)
    (cut7_4_8_up r 7 h29 h30)
    (cut7_6_8_up r 4 h31 h32)
    (cut7_8_z_up r 8 6 h33 h34)

theorem seed15461 (r : Model) : Yes (asgn r) (seeds 15461) :=
  moveClause r 15461 (sparseMask 0x10f05aa05ac05b005da05ec075207540756075a078e0790079e086908bc08c008c408de08e008e208f60909094209440946094a095c0960096e0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq939 r) rfl
  let h6 := pos h (eq940 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq1119 r) rfl
  let h9 := pos h (eq1121 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq1186 r) rfl
  let h12 := pos h (eq1187 r) rfl
  let h13 := pos h (eq1188 r) rfl
  let h14 := pos h (eq1190 r) rfl
  let h15 := pos h (eq726 r) rfl
  let h16 := pos h (eq727 r) rfl
  let h17 := pos h (eq729 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1199 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq750 r) rfl
  let h24 := pos h (eq968 r) rfl
  let h25 := pos h (eq969 r) rfl
  let h26 := pos h (eq1208 r) rfl
  let h27 := pos h (eq759 r) rfl
  let h28 := pos h (eq976 r) rfl
  let h29 := pos h (eq1148 r) rfl
  fourTest r.q 4 6 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_6_9_up r 4 h4 h5 h6 h7)
    (cut4_8_9_6p r h8 h9 h10)
    (cut4_9_z_8p r 9 h11 h12 h13 h14)
    (cut6_4_z_9p r 4 h15 h16 h17)
    (cut6_8_z_up r 4 6 h18 h19 h20)
    (cut6_9_z_8p r 4 h21 h22)
    (cut8_4_z_9p r 6 h23)
    (cut8_6_z_up r 6 4 h24 h25)
    (cut8_9_z_up r 6 8 h26)
    (cut9_4_z_up r 8 9 h27)
    (cut9_6_z_up r 8 4 h28)
    (cut9_8_z_up r 8 6 h29)

theorem seed15462 (r : Model) : Yes (asgn r) (seeds 15462) :=
  moveClause r 15462 (sparseMask 0xff059005920594059805aa05ac05ae05b005ec061b067c067e0680068406940696069a06d0075407560758075a0768076a076e079e090109460948094a095209540956095c095e09600b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq939 r) rfl
  let h5 := pos h (eq940 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq1188 r) rfl
  let h9 := pos h (eq1189 r) rfl
  let h10 := pos h (eq1190 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq832 r) rfl
  let h13 := pos h (eq833 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq726 r) rfl
  let h16 := pos h (eq727 r) rfl
  let h17 := pos h (eq728 r) rfl
  let h18 := pos h (eq729 r) rfl
  let h19 := pos h (eq1199 r) rfl
  let h20 := pos h (eq1200 r) rfl
  let h21 := pos h (eq1201 r) rfl
  let h22 := pos h (eq843 r) rfl
  let h23 := pos h (eq844 r) rfl
  let h24 := pos h (eq846 r) rfl
  let h25 := pos h (eq759 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq873 r) rfl
  let h28 := pos h (eq713 r) rfl
  let h29 := pos h (eq714 r) rfl
  let h30 := pos h (eq715 r) rfl
  let h31 := pos h (eq717 r) rfl
  let h32 := pos h (eq949 r) rfl
  let h33 := pos h (eq950 r) rfl
  let h34 := pos h (eq952 r) rfl
  let h35 := pos h (eq1194 r) rfl
  let h36 := pos h (eq1195 r) rfl
  let h37 := pos h (eq1196 r) rfl
  fourTest r.q 4 6 9 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_6_5_up r 4 h4 h5 h6 h7)
    (cut4_9_5_6p r h8 h9 h10)
    (cut4_5_z_9p r 5 h11 h12 h13 h14)
    (cut6_4_z_up r 4 5 h15 h16 h17 h18)
    (cut6_9_z_up r 4 6 h19 h20 h21)
    (cut6_5_z_9p r 4 h22 h23 h24)
    (cut9_4_z_up r 6 5 h25)
    (cut9_6_z_up r 6 4 h26)
    (cut9_5_z_up r 6 9 h27)
    (cut5_4_9_up r 5 h28 h29 h30 h31)
    (cut5_6_9_up r 4 h32 h33 h34)
    (cut5_9_z_6p r 9 h35 h36 h37)

theorem seed15463 (r : Model) : Yes (asgn r) (seeds 15463) :=
  moveClause r 15463 (sparseMask 0x10705ac05ae05b005c205c605ec075207560758075a077c0780079e07c1081208140816081a0838083c0856090109420948094a095c095e0960096609680b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq940 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq1186 r) rfl
  let h9 := pos h (eq1189 r) rfl
  let h10 := pos h (eq1190 r) rfl
  let h11 := pos h (eq1034 r) rfl
  let h12 := pos h (eq1035 r) rfl
  let h13 := pos h (eq1036 r) rfl
  let h14 := pos h (eq1038 r) rfl
  let h15 := pos h (eq727 r) rfl
  let h16 := pos h (eq728 r) rfl
  let h17 := pos h (eq729 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1055 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  let h25 := pos h (eq1068 r) rfl
  let h26 := pos h (eq738 r) rfl
  let h27 := pos h (eq740 r) rfl
  let h28 := pos h (eq959 r) rfl
  let h29 := pos h (eq961 r) rfl
  let h30 := pos h (eq1204 r) rfl
  let h31 := pos h (eq1205 r) rfl
  fourTest r.q 4 6 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_6_7_up r 4 h4 h5 h6 h7)
    (cut4_9_7_6p r h8 h9 h10)
    (cut4_7_z_9p r 7 h11 h12 h13 h14)
    (cut6_4_z_7p r 4 h15 h16 h17)
    (cut6_9_z_up r 4 6 h18 h19 h20)
    (cut6_7_z_9p r 4 h21 h22)
    (cut9_4_z_up r 6 7 h23)
    (cut9_6_z_up r 6 4 h24)
    (cut9_7_z_up r 6 9 h25)
    (cut7_4_9_up r 7 h26 h27)
    (cut7_6_9_up r 4 h28 h29)
    (cut7_9_z_up r 9 6 h30 h31)

theorem seed15464 (r : Model) : Yes (asgn r) (seeds 15464) :=
  moveClause r 15464 (sparseMask 0x10b05aa05ae05b005da05ec075207540758075a0790079e087308bc08be08c008c408de08e208f6090109420946094a095c095e0960096e0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq939 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq1186 r) rfl
  let h9 := pos h (eq1188 r) rfl
  let h10 := pos h (eq1190 r) rfl
  let h11 := pos h (eq1119 r) rfl
  let h12 := pos h (eq1120 r) rfl
  let h13 := pos h (eq1121 r) rfl
  let h14 := pos h (eq1123 r) rfl
  let h15 := pos h (eq726 r) rfl
  let h16 := pos h (eq728 r) rfl
  let h17 := pos h (eq729 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1138 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq750 r) rfl
  let h27 := pos h (eq969 r) rfl
  let h28 := pos h (eq1208 r) rfl
  fourTest r.q 4 6 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_6_8_up r 4 h4 h5 h6 h7)
    (cut4_9_8_6p r h8 h9 h10)
    (cut4_8_z_9p r 8 h11 h12 h13 h14)
    (cut6_4_z_8p r 4 h15 h16 h17)
    (cut6_9_z_up r 4 6 h18 h19 h20)
    (cut6_8_z_9p r 4 h21 h22)
    (cut9_4_z_up r 6 8 h23)
    (cut9_6_z_up r 6 4 h24)
    (cut9_8_z_up r 6 9 h25)
    (cut8_4_9_up r 8 h26)
    (cut8_6_9_up r 4 h27)
    (cut8_9_z_up r 9 6 h28)

theorem seed15465 (r : Model) : Yes (asgn r) (seeds 15465) :=
  moveClause r 15465 (sparseMask 0x11305aa05ac05ae0752075407560758079e0901094209460948095c095e0960098109ac09ae09b009b209c209c40b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq939 r) rfl
  let h6 := pos h (eq940 r) rfl
  let h7 := pos h (eq941 r) rfl
  let h8 := pos h (eq1186 r) rfl
  let h9 := pos h (eq1188 r) rfl
  let h10 := pos h (eq1189 r) rfl
  let h11 := pos h (eq1239 r) rfl
  let h12 := pos h (eq1240 r) rfl
  let h13 := pos h (eq1241 r) rfl
  let h14 := pos h (eq1242 r) rfl
  let h15 := pos h (eq726 r) rfl
  let h16 := pos h (eq727 r) rfl
  let h17 := pos h (eq728 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1251 r) rfl
  let h23 := pos h (eq976 r) rfl
  fourTest r.q 4 6 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_6_10_up r 4 h4 h5 h6 h7)
    (cut4_9_10_6p r h8 h9 h10)
    (cut4_10_z_9p r 10 h11 h12 h13 h14)
    (cut6_4_z_10p r 4 h15 h16 h17)
    (cut6_9_z_up r 4 6 h18 h19 h20)
    (cut6_10_z_9p r 4 h21 h22)
    (cut9_4_z_10p r 6)
    (cut9_6_z_up r 6 4 h23)
    (cut9_10_z_up r 6 9)
    (cut10_4_z_up r 9 10)
    (cut10_6_z_up r 9 4)
    (cut10_9_z_up r 9 6)

theorem seed15466 (r : Model) : Yes (asgn r) (seeds 15466) :=
  moveClause r 15466 (sparseMask 0xff059005920594059605aa05ac05ae05b00621067c067e06800682069406960698075407560758075a0768076a076c097509b009b209b409ba09bc09be09c209c409c60b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq939 r) rfl
  let h5 := pos h (eq940 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq1241 r) rfl
  let h9 := pos h (eq1242 r) rfl
  let h10 := pos h (eq1243 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq832 r) rfl
  let h13 := pos h (eq833 r) rfl
  let h14 := pos h (eq834 r) rfl
  let h15 := pos h (eq726 r) rfl
  let h16 := pos h (eq727 r) rfl
  let h17 := pos h (eq728 r) rfl
  let h18 := pos h (eq729 r) rfl
  let h19 := pos h (eq1250 r) rfl
  let h20 := pos h (eq1251 r) rfl
  let h21 := pos h (eq1252 r) rfl
  let h22 := pos h (eq843 r) rfl
  let h23 := pos h (eq844 r) rfl
  let h24 := pos h (eq845 r) rfl
  let h25 := pos h (eq713 r) rfl
  let h26 := pos h (eq714 r) rfl
  let h27 := pos h (eq715 r) rfl
  let h28 := pos h (eq716 r) rfl
  let h29 := pos h (eq949 r) rfl
  let h30 := pos h (eq950 r) rfl
  let h31 := pos h (eq951 r) rfl
  let h32 := pos h (eq1246 r) rfl
  let h33 := pos h (eq1247 r) rfl
  let h34 := pos h (eq1248 r) rfl
  fourTest r.q 4 6 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_6_5_up r 4 h4 h5 h6 h7)
    (cut4_10_5_6p r h8 h9 h10)
    (cut4_5_z_10p r 5 h11 h12 h13 h14)
    (cut6_4_z_up r 4 5 h15 h16 h17 h18)
    (cut6_10_z_up r 4 6 h19 h20 h21)
    (cut6_5_z_10p r 4 h22 h23 h24)
    (cut10_4_z_up r 6 5)
    (cut10_6_z_up r 6 4)
    (cut10_5_z_up r 6 10)
    (cut5_4_10_up r 5 h25 h26 h27 h28)
    (cut5_6_10_up r 4 h29 h30 h31)
    (cut5_10_z_6p r 10 h32 h33 h34)

theorem seed15467 (r : Model) : Yes (asgn r) (seeds 15467) :=
  moveClause r 15467 (sparseMask 0x10705ac05ae05b005c205c4075207560758075a077c077e07c708120814081608180838083a097509ac09b209b409c209c409c609ca09cc0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq940 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq1239 r) rfl
  let h9 := pos h (eq1242 r) rfl
  let h10 := pos h (eq1243 r) rfl
  let h11 := pos h (eq1034 r) rfl
  let h12 := pos h (eq1035 r) rfl
  let h13 := pos h (eq1036 r) rfl
  let h14 := pos h (eq1037 r) rfl
  let h15 := pos h (eq727 r) rfl
  let h16 := pos h (eq728 r) rfl
  let h17 := pos h (eq729 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1252 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1054 r) rfl
  let h23 := pos h (eq738 r) rfl
  let h24 := pos h (eq739 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq1254 r) rfl
  let h28 := pos h (eq1255 r) rfl
  fourTest r.q 4 6 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_6_7_up r 4 h4 h5 h6 h7)
    (cut4_10_7_6p r h8 h9 h10)
    (cut4_7_z_10p r 7 h11 h12 h13 h14)
    (cut6_4_z_7p r 4 h15 h16 h17)
    (cut6_10_z_up r 4 6 h18 h19 h20)
    (cut6_7_z_10p r 4 h21 h22)
    (cut10_4_z_up r 6 7)
    (cut10_6_z_up r 6 4)
    (cut10_7_z_up r 6 10)
    (cut7_4_10_up r 7 h23 h24)
    (cut7_6_10_up r 4 h25 h26)
    (cut7_10_z_up r 10 6 h27 h28)

theorem seed15468 (r : Model) : Yes (asgn r) (seeds 15468) :=
  moveClause r 15468 (sparseMask 0x10b05aa05ae05b005d8075207540758075a078e087908bc08be08c008c208de08e0097509ac09b009b409c209c409c609d00b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq939 r) rfl
  let h6 := pos h (eq941 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq1239 r) rfl
  let h9 := pos h (eq1241 r) rfl
  let h10 := pos h (eq1243 r) rfl
  let h11 := pos h (eq1119 r) rfl
  let h12 := pos h (eq1120 r) rfl
  let h13 := pos h (eq1121 r) rfl
  let h14 := pos h (eq1122 r) rfl
  let h15 := pos h (eq726 r) rfl
  let h16 := pos h (eq728 r) rfl
  let h17 := pos h (eq729 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1252 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1137 r) rfl
  let h23 := pos h (eq749 r) rfl
  let h24 := pos h (eq968 r) rfl
  let h25 := pos h (eq1257 r) rfl
  fourTest r.q 4 6 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_6_8_up r 4 h4 h5 h6 h7)
    (cut4_10_8_6p r h8 h9 h10)
    (cut4_8_z_10p r 8 h11 h12 h13 h14)
    (cut6_4_z_8p r 4 h15 h16 h17)
    (cut6_10_z_up r 4 6 h18 h19 h20)
    (cut6_8_z_10p r 4 h21 h22)
    (cut10_4_z_up r 6 8)
    (cut10_6_z_up r 6 4)
    (cut10_8_z_up r 6 10)
    (cut8_4_10_up r 8 h23)
    (cut8_6_10_up r 4 h24)
    (cut8_10_z_up r 10 6 h25)

theorem seed15469 (r : Model) : Yes (asgn r) (seeds 15469) :=
  moveClause r 15469 (sparseMask 0x10f05aa05ac05b0075207540756075a090f0942094409460948095c095e097509ac09b009b209c209c409c60b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1454 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq938 r) rfl
  let h5 := pos h (eq939 r) rfl
  let h6 := pos h (eq940 r) rfl
  let h7 := pos h (eq942 r) rfl
  let h8 := pos h (eq1239 r) rfl
  let h9 := pos h (eq1241 r) rfl
  let h10 := pos h (eq1242 r) rfl
  let h11 := pos h (eq1186 r) rfl
  let h12 := pos h (eq1187 r) rfl
  let h13 := pos h (eq1188 r) rfl
  let h14 := pos h (eq1189 r) rfl
  let h15 := pos h (eq726 r) rfl
  let h16 := pos h (eq727 r) rfl
  let h17 := pos h (eq729 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1252 r) rfl
  let h21 := pos h (eq1199 r) rfl
  let h22 := pos h (eq1200 r) rfl
  fourTest r.q 4 6 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_6_9_up r 4 h4 h5 h6 h7)
    (cut4_10_9_6p r h8 h9 h10)
    (cut4_9_z_10p r 9 h11 h12 h13 h14)
    (cut6_4_z_9p r 4 h15 h16 h17)
    (cut6_10_z_up r 4 6 h18 h19 h20)
    (cut6_9_z_10p r 4 h21 h22)
    (cut10_4_z_up r 6 9)
    (cut10_6_z_up r 6 4)
    (cut10_9_z_up r 6 10)
    (cut9_4_10_up r 9)
    (cut9_6_10_up r 4)
    (cut9_10_z_up r 10 6)

theorem seed15470 (r : Model) : Yes (asgn r) (seeds 15470) :=
  moveClause r 15470 (sparseMask 0x4700ff0106010e011201160134013c014001440186018a018e0512051e0524052a0590059205940596059805c205c405c6060c0618061e0624067c067e06800682068406aa06ac06ae07b407b807be07c407ca081408160818081a08260828082a082c0b630b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq1035 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq132 r) rfl
  let h9 := pos h (eq136 r) rfl
  let h10 := pos h (eq138 r) rfl
  let h11 := pos h (eq140 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq738 r) rfl
  let h18 := pos h (eq739 r) rfl
  let h19 := pos h (eq740 r) rfl
  let h20 := pos h (eq196 r) rfl
  let h21 := pos h (eq198 r) rfl
  let h22 := pos h (eq200 r) rfl
  let h23 := pos h (eq854 r) rfl
  let h24 := pos h (eq855 r) rfl
  let h25 := pos h (eq856 r) rfl
  let h26 := pos h (eq650 r) rfl
  let h27 := pos h (eq656 r) rfl
  let h28 := pos h (eq659 r) rfl
  let h29 := pos h (eq662 r) rfl
  let h30 := pos h (eq987 r) rfl
  let h31 := pos h (eq989 r) rfl
  let h32 := pos h (eq992 r) rfl
  let h33 := pos h (eq995 r) rfl
  let h34 := pos h (eq998 r) rfl
  let h35 := pos h (eq775 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq713 r) rfl
  let h40 := pos h (eq714 r) rfl
  let h41 := pos h (eq715 r) rfl
  let h42 := pos h (eq716 r) rfl
  let h43 := pos h (eq717 r) rfl
  let h44 := pos h (eq1044 r) rfl
  let h45 := pos h (eq1045 r) rfl
  let h46 := pos h (eq1046 r) rfl
  let h47 := pos h (eq1047 r) rfl
  let h48 := pos h (eq155 r) rfl
  let h49 := pos h (eq159 r) rfl
  let h50 := pos h (eq161 r) rfl
  let h51 := pos h (eq163 r) rfl
  fourTest r.q 4 7 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_7_5_up r 4 h4 h5 h6 h7)
    (cut4_0_5_7p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 0 h12 h13 h14 h15 h16)
    (cut7_4_z_up r 4 5 h17 h18 h19)
    (cut7_0_z_up r 4 7 h20 h21 h22)
    (cut7_5_z_up r 4 0 h23 h24 h25)
    (cut0_4_7_5p r h26 h27 h28 h29)
    (cut0_7_z_up r 7 4 h30 h31 h32 h33 h34)
    (cut0_5_7_up r 0 h35 h36 h37 h38)
    (cut5_4_z_up r 0 5 h39 h40 h41 h42 h43)
    (cut5_7_z_up r 0 4 h44 h45 h46 h47)
    (cut5_0_z_7p r 0 h48 h49 h50 h51)

theorem seed15471 (r : Model) : Yes (asgn r) (seeds 15471) :=
  moveClause r 15471 (sparseMask 0x4701020103010e0112011601640168016c0186018a018e050c051e0524052a05aa05ac05ae05b005c205c405c606ea06f606fc07020752075407560758075a077c077e078007b407b807be07c407ca081208160818081a0838083a083c0b630bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq130 r) rfl
  let h9 := pos h (eq136 r) rfl
  let h10 := pos h (eq138 r) rfl
  let h11 := pos h (eq140 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq738 r) rfl
  let h18 := pos h (eq739 r) rfl
  let h19 := pos h (eq740 r) rfl
  let h20 := pos h (eq196 r) rfl
  let h21 := pos h (eq198 r) rfl
  let h22 := pos h (eq200 r) rfl
  let h23 := pos h (eq959 r) rfl
  let h24 := pos h (eq960 r) rfl
  let h25 := pos h (eq961 r) rfl
  let h26 := pos h (eq647 r) rfl
  let h27 := pos h (eq656 r) rfl
  let h28 := pos h (eq659 r) rfl
  let h29 := pos h (eq662 r) rfl
  let h30 := pos h (eq987 r) rfl
  let h31 := pos h (eq989 r) rfl
  let h32 := pos h (eq992 r) rfl
  let h33 := pos h (eq995 r) rfl
  let h34 := pos h (eq998 r) rfl
  let h35 := pos h (eq886 r) rfl
  let h36 := pos h (eq892 r) rfl
  let h37 := pos h (eq895 r) rfl
  let h38 := pos h (eq898 r) rfl
  let h39 := pos h (eq726 r) rfl
  let h40 := pos h (eq727 r) rfl
  let h41 := pos h (eq728 r) rfl
  let h42 := pos h (eq729 r) rfl
  let h43 := pos h (eq1053 r) rfl
  let h44 := pos h (eq1054 r) rfl
  let h45 := pos h (eq1055 r) rfl
  let h46 := pos h (eq179 r) rfl
  let h47 := pos h (eq181 r) rfl
  let h48 := pos h (eq183 r) rfl
  fourTest r.q 4 7 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_7_6_up r 4 h4 h5 h6 h7)
    (cut4_0_6_7p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut7_4_z_up r 4 6 h17 h18 h19)
    (cut7_0_z_up r 4 7 h20 h21 h22)
    (cut7_6_z_up r 4 0 h23 h24 h25)
    (cut0_4_7_6p r h26 h27 h28 h29)
    (cut0_7_z_up r 7 4 h30 h31 h32 h33 h34)
    (cut0_6_7_up r 0 h35 h36 h37 h38)
    (cut6_4_z_up r 0 6 h39 h40 h41 h42)
    (cut6_7_z_up r 0 4 h43 h44 h45)
    (cut6_0_z_7p r 0 h46 h47 h48)

theorem seed15472 (r : Model) : Yes (asgn r) (seeds 15472) :=
  moveClause r 15472 (sparseMask 0xff01eb025e0262026402660278027c027e028002aa02ac02ae053e0542054405460590059205940596059805c205c405c606340638063a063c067c067e06800682068406aa06ac06ae07d607d807da07dc07de081408160818081a08260828082a082c0a1d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq1035 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq304 r) rfl
  let h9 := pos h (eq306 r) rfl
  let h10 := pos h (eq307 r) rfl
  let h11 := pos h (eq308 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq738 r) rfl
  let h18 := pos h (eq739 r) rfl
  let h19 := pos h (eq740 r) rfl
  let h20 := pos h (eq342 r) rfl
  let h21 := pos h (eq343 r) rfl
  let h22 := pos h (eq344 r) rfl
  let h23 := pos h (eq854 r) rfl
  let h24 := pos h (eq855 r) rfl
  let h25 := pos h (eq856 r) rfl
  let h26 := pos h (eq672 r) rfl
  let h27 := pos h (eq674 r) rfl
  let h28 := pos h (eq675 r) rfl
  let h29 := pos h (eq676 r) rfl
  let h30 := pos h (eq1004 r) rfl
  let h31 := pos h (eq1005 r) rfl
  let h32 := pos h (eq1006 r) rfl
  let h33 := pos h (eq1007 r) rfl
  let h34 := pos h (eq1008 r) rfl
  let h35 := pos h (eq795 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq713 r) rfl
  let h40 := pos h (eq714 r) rfl
  let h41 := pos h (eq715 r) rfl
  let h42 := pos h (eq716 r) rfl
  let h43 := pos h (eq717 r) rfl
  let h44 := pos h (eq1044 r) rfl
  let h45 := pos h (eq1045 r) rfl
  let h46 := pos h (eq1046 r) rfl
  let h47 := pos h (eq1047 r) rfl
  let h48 := pos h (eq317 r) rfl
  let h49 := pos h (eq319 r) rfl
  let h50 := pos h (eq320 r) rfl
  let h51 := pos h (eq321 r) rfl
  fourTest r.q 4 7 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_7_5_up r 4 h4 h5 h6 h7)
    (cut4_1_5_7p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 1 h12 h13 h14 h15 h16)
    (cut7_4_z_up r 4 5 h17 h18 h19)
    (cut7_1_z_up r 4 7 h20 h21 h22)
    (cut7_5_z_up r 4 1 h23 h24 h25)
    (cut1_4_7_5p r h26 h27 h28 h29)
    (cut1_7_z_up r 7 4 h30 h31 h32 h33 h34)
    (cut1_5_7_up r 1 h35 h36 h37 h38)
    (cut5_4_z_up r 1 5 h39 h40 h41 h42 h43)
    (cut5_7_z_up r 1 4 h44 h45 h46 h47)
    (cut5_1_z_7p r 1 h48 h49 h50 h51)

theorem seed15473 (r : Model) : Yes (asgn r) (seeds 15473) :=
  moveClause r 15473 (sparseMask 0x10301eb025c02620264026602940296029802aa02ac02ae053c05420544054605aa05ac05ae05b005c205c405c607100714071607180752075407560758075a077c077e078007d607d807da07dc07de081208160818081a0838083a083c0a2b0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq303 r) rfl
  let h9 := pos h (eq306 r) rfl
  let h10 := pos h (eq307 r) rfl
  let h11 := pos h (eq308 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq738 r) rfl
  let h18 := pos h (eq739 r) rfl
  let h19 := pos h (eq740 r) rfl
  let h20 := pos h (eq342 r) rfl
  let h21 := pos h (eq343 r) rfl
  let h22 := pos h (eq344 r) rfl
  let h23 := pos h (eq959 r) rfl
  let h24 := pos h (eq960 r) rfl
  let h25 := pos h (eq961 r) rfl
  let h26 := pos h (eq671 r) rfl
  let h27 := pos h (eq674 r) rfl
  let h28 := pos h (eq675 r) rfl
  let h29 := pos h (eq676 r) rfl
  let h30 := pos h (eq1004 r) rfl
  let h31 := pos h (eq1005 r) rfl
  let h32 := pos h (eq1006 r) rfl
  let h33 := pos h (eq1007 r) rfl
  let h34 := pos h (eq1008 r) rfl
  let h35 := pos h (eq905 r) rfl
  let h36 := pos h (eq907 r) rfl
  let h37 := pos h (eq908 r) rfl
  let h38 := pos h (eq909 r) rfl
  let h39 := pos h (eq726 r) rfl
  let h40 := pos h (eq727 r) rfl
  let h41 := pos h (eq728 r) rfl
  let h42 := pos h (eq729 r) rfl
  let h43 := pos h (eq1053 r) rfl
  let h44 := pos h (eq1054 r) rfl
  let h45 := pos h (eq1055 r) rfl
  let h46 := pos h (eq331 r) rfl
  let h47 := pos h (eq332 r) rfl
  let h48 := pos h (eq333 r) rfl
  fourTest r.q 4 7 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_7_6_up r 4 h4 h5 h6 h7)
    (cut4_1_6_7p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 1 h12 h13 h14 h15 h16)
    (cut7_4_z_up r 4 6 h17 h18 h19)
    (cut7_1_z_up r 4 7 h20 h21 h22)
    (cut7_6_z_up r 4 1 h23 h24 h25)
    (cut1_4_7_6p r h26 h27 h28 h29)
    (cut1_7_z_up r 7 4 h30 h31 h32 h33 h34)
    (cut1_6_7_up r 1 h35 h36 h37 h38)
    (cut6_4_z_up r 1 6 h39 h40 h41 h42)
    (cut6_7_z_up r 1 4 h43 h44 h45)
    (cut6_1_z_7p r 1 h46 h47 h48)

theorem seed15474 (r : Model) : Yes (asgn r) (seeds 15474) :=
  moveClause r 15474 (sparseMask 0xff02ff036c0370037203740386038a038c038e03b803ba03bc055a055e056005620590059205940596059805c205c405c6064c065006520654067c067e06800682068406aa06ac06ae07ea07ec07ee07f007f2081408160818081a08260828082a082c0a8b0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq1035 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq439 r) rfl
  let h9 := pos h (eq441 r) rfl
  let h10 := pos h (eq442 r) rfl
  let h11 := pos h (eq443 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq738 r) rfl
  let h18 := pos h (eq739 r) rfl
  let h19 := pos h (eq740 r) rfl
  let h20 := pos h (eq477 r) rfl
  let h21 := pos h (eq478 r) rfl
  let h22 := pos h (eq479 r) rfl
  let h23 := pos h (eq854 r) rfl
  let h24 := pos h (eq855 r) rfl
  let h25 := pos h (eq856 r) rfl
  let h26 := pos h (eq686 r) rfl
  let h27 := pos h (eq688 r) rfl
  let h28 := pos h (eq689 r) rfl
  let h29 := pos h (eq690 r) rfl
  let h30 := pos h (eq1014 r) rfl
  let h31 := pos h (eq1015 r) rfl
  let h32 := pos h (eq1016 r) rfl
  let h33 := pos h (eq1017 r) rfl
  let h34 := pos h (eq1018 r) rfl
  let h35 := pos h (eq807 r) rfl
  let h36 := pos h (eq809 r) rfl
  let h37 := pos h (eq810 r) rfl
  let h38 := pos h (eq811 r) rfl
  let h39 := pos h (eq713 r) rfl
  let h40 := pos h (eq714 r) rfl
  let h41 := pos h (eq715 r) rfl
  let h42 := pos h (eq716 r) rfl
  let h43 := pos h (eq717 r) rfl
  let h44 := pos h (eq1044 r) rfl
  let h45 := pos h (eq1045 r) rfl
  let h46 := pos h (eq1046 r) rfl
  let h47 := pos h (eq1047 r) rfl
  let h48 := pos h (eq452 r) rfl
  let h49 := pos h (eq454 r) rfl
  let h50 := pos h (eq455 r) rfl
  let h51 := pos h (eq456 r) rfl
  fourTest r.q 4 7 2 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_7_5_up r 4 h4 h5 h6 h7)
    (cut4_2_5_7p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 2 h12 h13 h14 h15 h16)
    (cut7_4_z_up r 4 5 h17 h18 h19)
    (cut7_2_z_up r 4 7 h20 h21 h22)
    (cut7_5_z_up r 4 2 h23 h24 h25)
    (cut2_4_7_5p r h26 h27 h28 h29)
    (cut2_7_z_up r 7 4 h30 h31 h32 h33 h34)
    (cut2_5_7_up r 2 h35 h36 h37 h38)
    (cut5_4_z_up r 2 5 h39 h40 h41 h42 h43)
    (cut5_7_z_up r 2 4 h44 h45 h46 h47)
    (cut5_2_z_7p r 2 h48 h49 h50 h51)

theorem seed15475 (r : Model) : Yes (asgn r) (seeds 15475) :=
  moveClause r 15475 (sparseMask 0x10302ff036a03700372037403a203a403a603b803ba03bc0558055e0560056205aa05ac05ae05b005c205c405c60726072a072c072e0752075407560758075a077c077e078007ea07ec07ee07f007f2081208160818081a0838083a083c0a970b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq438 r) rfl
  let h9 := pos h (eq441 r) rfl
  let h10 := pos h (eq442 r) rfl
  let h11 := pos h (eq443 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq738 r) rfl
  let h18 := pos h (eq739 r) rfl
  let h19 := pos h (eq740 r) rfl
  let h20 := pos h (eq477 r) rfl
  let h21 := pos h (eq478 r) rfl
  let h22 := pos h (eq479 r) rfl
  let h23 := pos h (eq959 r) rfl
  let h24 := pos h (eq960 r) rfl
  let h25 := pos h (eq961 r) rfl
  let h26 := pos h (eq685 r) rfl
  let h27 := pos h (eq688 r) rfl
  let h28 := pos h (eq689 r) rfl
  let h29 := pos h (eq690 r) rfl
  let h30 := pos h (eq1014 r) rfl
  let h31 := pos h (eq1015 r) rfl
  let h32 := pos h (eq1016 r) rfl
  let h33 := pos h (eq1017 r) rfl
  let h34 := pos h (eq1018 r) rfl
  let h35 := pos h (eq916 r) rfl
  let h36 := pos h (eq918 r) rfl
  let h37 := pos h (eq919 r) rfl
  let h38 := pos h (eq920 r) rfl
  let h39 := pos h (eq726 r) rfl
  let h40 := pos h (eq727 r) rfl
  let h41 := pos h (eq728 r) rfl
  let h42 := pos h (eq729 r) rfl
  let h43 := pos h (eq1053 r) rfl
  let h44 := pos h (eq1054 r) rfl
  let h45 := pos h (eq1055 r) rfl
  let h46 := pos h (eq466 r) rfl
  let h47 := pos h (eq467 r) rfl
  let h48 := pos h (eq468 r) rfl
  fourTest r.q 4 7 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_7_6_up r 4 h4 h5 h6 h7)
    (cut4_2_6_7p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 2 h12 h13 h14 h15 h16)
    (cut7_4_z_up r 4 6 h17 h18 h19)
    (cut7_2_z_up r 4 7 h20 h21 h22)
    (cut7_6_z_up r 4 2 h23 h24 h25)
    (cut2_4_7_6p r h26 h27 h28 h29)
    (cut2_7_z_up r 7 4 h30 h31 h32 h33 h34)
    (cut2_6_7_up r 2 h35 h36 h37 h38)
    (cut6_4_z_up r 2 6 h39 h40 h41 h42)
    (cut6_7_z_up r 2 4 h43 h44 h45)
    (cut6_2_z_7p r 2 h46 h47 h48)

theorem seed15476 (r : Model) : Yes (asgn r) (seeds 15476) :=
  moveClause r 15476 (sparseMask 0x11302ff036a036c0370037203b803ba03bc0558055a055e056005c205c407ea07ec07ee07f007f2081208140816081809940996099a099c09ac09ae09b009b209b409ca09cc0ab30b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1035 r) rfl
  let h6 := pos h (eq1036 r) rfl
  let h7 := pos h (eq1037 r) rfl
  let h8 := pos h (eq438 r) rfl
  let h9 := pos h (eq439 r) rfl
  let h10 := pos h (eq441 r) rfl
  let h11 := pos h (eq442 r) rfl
  let h12 := pos h (eq1239 r) rfl
  let h13 := pos h (eq1240 r) rfl
  let h14 := pos h (eq1241 r) rfl
  let h15 := pos h (eq1242 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq738 r) rfl
  let h18 := pos h (eq739 r) rfl
  let h19 := pos h (eq477 r) rfl
  let h20 := pos h (eq478 r) rfl
  let h21 := pos h (eq479 r) rfl
  let h22 := pos h (eq1254 r) rfl
  let h23 := pos h (eq1255 r) rfl
  let h24 := pos h (eq685 r) rfl
  let h25 := pos h (eq686 r) rfl
  let h26 := pos h (eq688 r) rfl
  let h27 := pos h (eq689 r) rfl
  let h28 := pos h (eq1014 r) rfl
  let h29 := pos h (eq1015 r) rfl
  let h30 := pos h (eq1016 r) rfl
  let h31 := pos h (eq1017 r) rfl
  let h32 := pos h (eq1018 r) rfl
  let h33 := pos h (eq1227 r) rfl
  let h34 := pos h (eq1228 r) rfl
  let h35 := pos h (eq1230 r) rfl
  let h36 := pos h (eq1231 r) rfl
  fourTest r.q 4 7 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_7_10_up r 4 h4 h5 h6 h7)
    (cut4_2_10_7p r h8 h9 h10 h11)
    (cut4_10_z_up r 10 2 h12 h13 h14 h15 h16)
    (cut7_4_z_10p r 4 h17 h18)
    (cut7_2_z_up r 4 7 h19 h20 h21)
    (cut7_10_z_up r 4 2 h22 h23)
    (cut2_4_7_10p r h24 h25 h26 h27)
    (cut2_7_z_up r 7 4 h28 h29 h30 h31 h32)
    (cut2_10_7_up r 2 h33 h34 h35 h36)
    (cut10_4_z_up r 2 10)
    (cut10_7_z_up r 2 4)
    (cut10_2_z_up r 2 7)

theorem seed15477 (r : Model) : Yes (asgn r) (seeds 15477) :=
  moveClause r 15477 (sparseMask 0xff040d04740478047a047c048e04920494049604c004c204c40576057a057c057e0590059205940596059805c205c405c606640668066a066c067c067e06800682068406aa06ac06ae07fe0800080208040806081408160818081a08260828082a082c0aed0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq1035 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq571 r) rfl
  let h9 := pos h (eq573 r) rfl
  let h10 := pos h (eq574 r) rfl
  let h11 := pos h (eq575 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq738 r) rfl
  let h18 := pos h (eq739 r) rfl
  let h19 := pos h (eq740 r) rfl
  let h20 := pos h (eq609 r) rfl
  let h21 := pos h (eq610 r) rfl
  let h22 := pos h (eq611 r) rfl
  let h23 := pos h (eq854 r) rfl
  let h24 := pos h (eq855 r) rfl
  let h25 := pos h (eq856 r) rfl
  let h26 := pos h (eq700 r) rfl
  let h27 := pos h (eq702 r) rfl
  let h28 := pos h (eq703 r) rfl
  let h29 := pos h (eq704 r) rfl
  let h30 := pos h (eq1024 r) rfl
  let h31 := pos h (eq1025 r) rfl
  let h32 := pos h (eq1026 r) rfl
  let h33 := pos h (eq1027 r) rfl
  let h34 := pos h (eq1028 r) rfl
  let h35 := pos h (eq819 r) rfl
  let h36 := pos h (eq821 r) rfl
  let h37 := pos h (eq822 r) rfl
  let h38 := pos h (eq823 r) rfl
  let h39 := pos h (eq713 r) rfl
  let h40 := pos h (eq714 r) rfl
  let h41 := pos h (eq715 r) rfl
  let h42 := pos h (eq716 r) rfl
  let h43 := pos h (eq717 r) rfl
  let h44 := pos h (eq1044 r) rfl
  let h45 := pos h (eq1045 r) rfl
  let h46 := pos h (eq1046 r) rfl
  let h47 := pos h (eq1047 r) rfl
  let h48 := pos h (eq584 r) rfl
  let h49 := pos h (eq586 r) rfl
  let h50 := pos h (eq587 r) rfl
  let h51 := pos h (eq588 r) rfl
  fourTest r.q 4 7 3 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_7_5_up r 4 h4 h5 h6 h7)
    (cut4_3_5_7p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 3 h12 h13 h14 h15 h16)
    (cut7_4_z_up r 4 5 h17 h18 h19)
    (cut7_3_z_up r 4 7 h20 h21 h22)
    (cut7_5_z_up r 4 3 h23 h24 h25)
    (cut3_4_7_5p r h26 h27 h28 h29)
    (cut3_7_z_up r 7 4 h30 h31 h32 h33 h34)
    (cut3_5_7_up r 3 h35 h36 h37 h38)
    (cut5_4_z_up r 3 5 h39 h40 h41 h42 h43)
    (cut5_7_z_up r 3 4 h44 h45 h46 h47)
    (cut5_3_z_7p r 3 h48 h49 h50 h51)

theorem seed15478 (r : Model) : Yes (asgn r) (seeds 15478) :=
  moveClause r 15478 (sparseMask 0x103040d04720478047a047c04aa04ac04ae04c004c204c40574057a057c057e05aa05ac05ae05b005c205c405c6073c0740074207440752075407560758075a077c077e078007fe0800080208040806081208160818081a0838083a083c0af90b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq570 r) rfl
  let h9 := pos h (eq573 r) rfl
  let h10 := pos h (eq574 r) rfl
  let h11 := pos h (eq575 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq738 r) rfl
  let h18 := pos h (eq739 r) rfl
  let h19 := pos h (eq740 r) rfl
  let h20 := pos h (eq609 r) rfl
  let h21 := pos h (eq610 r) rfl
  let h22 := pos h (eq611 r) rfl
  let h23 := pos h (eq959 r) rfl
  let h24 := pos h (eq960 r) rfl
  let h25 := pos h (eq961 r) rfl
  let h26 := pos h (eq699 r) rfl
  let h27 := pos h (eq702 r) rfl
  let h28 := pos h (eq703 r) rfl
  let h29 := pos h (eq704 r) rfl
  let h30 := pos h (eq1024 r) rfl
  let h31 := pos h (eq1025 r) rfl
  let h32 := pos h (eq1026 r) rfl
  let h33 := pos h (eq1027 r) rfl
  let h34 := pos h (eq1028 r) rfl
  let h35 := pos h (eq927 r) rfl
  let h36 := pos h (eq929 r) rfl
  let h37 := pos h (eq930 r) rfl
  let h38 := pos h (eq931 r) rfl
  let h39 := pos h (eq726 r) rfl
  let h40 := pos h (eq727 r) rfl
  let h41 := pos h (eq728 r) rfl
  let h42 := pos h (eq729 r) rfl
  let h43 := pos h (eq1053 r) rfl
  let h44 := pos h (eq1054 r) rfl
  let h45 := pos h (eq1055 r) rfl
  let h46 := pos h (eq598 r) rfl
  let h47 := pos h (eq599 r) rfl
  let h48 := pos h (eq600 r) rfl
  fourTest r.q 4 7 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_7_6_up r 4 h4 h5 h6 h7)
    (cut4_3_6_7p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 3 h12 h13 h14 h15 h16)
    (cut7_4_z_up r 4 6 h17 h18 h19)
    (cut7_3_z_up r 4 7 h20 h21 h22)
    (cut7_6_z_up r 4 3 h23 h24 h25)
    (cut3_4_7_6p r h26 h27 h28 h29)
    (cut3_7_z_up r 7 4 h30 h31 h32 h33 h34)
    (cut3_6_7_up r 3 h35 h36 h37 h38)
    (cut6_4_z_up r 3 6 h39 h40 h41 h42)
    (cut6_7_z_up r 3 4 h43 h44 h45)
    (cut6_3_z_7p r 3 h46 h47 h48)

theorem seed15479 (r : Model) : Yes (asgn r) (seeds 15479) :=
  moveClause r 15479 (sparseMask 0xff059205940596059805ac05ae05b005c205c405c60609067e06800682068406960698069a06aa06ac06ae06ed07560758075a076a076c076e077c077e0780081408160818081a0828082a082c0838083a083c0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq1035 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq940 r) rfl
  let h9 := pos h (eq941 r) rfl
  let h10 := pos h (eq942 r) rfl
  let h11 := pos h (eq832 r) rfl
  let h12 := pos h (eq833 r) rfl
  let h13 := pos h (eq834 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq739 r) rfl
  let h17 := pos h (eq740 r) rfl
  let h18 := pos h (eq959 r) rfl
  let h19 := pos h (eq960 r) rfl
  let h20 := pos h (eq961 r) rfl
  let h21 := pos h (eq854 r) rfl
  let h22 := pos h (eq855 r) rfl
  let h23 := pos h (eq856 r) rfl
  let h24 := pos h (eq727 r) rfl
  let h25 := pos h (eq728 r) rfl
  let h26 := pos h (eq729 r) rfl
  let h27 := pos h (eq1053 r) rfl
  let h28 := pos h (eq1054 r) rfl
  let h29 := pos h (eq1055 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq846 r) rfl
  let h33 := pos h (eq714 r) rfl
  let h34 := pos h (eq715 r) rfl
  let h35 := pos h (eq716 r) rfl
  let h36 := pos h (eq717 r) rfl
  let h37 := pos h (eq1045 r) rfl
  let h38 := pos h (eq1046 r) rfl
  let h39 := pos h (eq1047 r) rfl
  let h40 := pos h (eq950 r) rfl
  let h41 := pos h (eq951 r) rfl
  let h42 := pos h (eq952 r) rfl
  fourTest r.q 4 7 6 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_7_5_up r 4 h4 h5 h6 h7)
    (cut4_6_5_7p r h8 h9 h10)
    (cut4_5_z_6p r 5 h11 h12 h13 h14)
    (cut7_4_z_up r 4 5 h15 h16 h17)
    (cut7_6_z_up r 4 7 h18 h19 h20)
    (cut7_5_z_up r 4 6 h21 h22 h23)
    (cut6_4_7_up r 5 h24 h25 h26)
    (cut6_7_z_up r 7 4 h27 h28 h29)
    (cut6_5_7_up r 6 h30 h31 h32)
    (cut5_4_6_up r 5 h33 h34 h35 h36)
    (cut5_7_6_up r 4 h37 h38 h39)
    (cut5_6_z_7p r 6 h40 h41 h42)

theorem seed15480 (r : Model) : Yes (asgn r) (seeds 15480) :=
  moveClause r 15480 (sparseMask 0x10b05ae05b005c405c605d805da06ed07520758075a077c077e0780078e0790081208140818081a0838083a083c0848084a086908bc08c008c208c408e008e208ec08ee0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1035 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq938 r) rfl
  let h9 := pos h (eq941 r) rfl
  let h10 := pos h (eq942 r) rfl
  let h11 := pos h (eq1119 r) rfl
  let h12 := pos h (eq1121 r) rfl
  let h13 := pos h (eq1122 r) rfl
  let h14 := pos h (eq1123 r) rfl
  let h15 := pos h (eq739 r) rfl
  let h16 := pos h (eq740 r) rfl
  let h17 := pos h (eq959 r) rfl
  let h18 := pos h (eq960 r) rfl
  let h19 := pos h (eq961 r) rfl
  let h20 := pos h (eq1143 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq1137 r) rfl
  let h28 := pos h (eq1138 r) rfl
  let h29 := pos h (eq749 r) rfl
  let h30 := pos h (eq750 r) rfl
  let h31 := pos h (eq1061 r) rfl
  let h32 := pos h (eq1062 r) rfl
  let h33 := pos h (eq968 r) rfl
  let h34 := pos h (eq969 r) rfl
  fourTest r.q 4 7 6 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_7_8_up r 4 h4 h5 h6 h7)
    (cut4_6_8_7p r h8 h9 h10)
    (cut4_8_z_6p r 8 h11 h12 h13 h14)
    (cut7_4_z_8p r 4 h15 h16)
    (cut7_6_z_up r 4 7 h17 h18 h19)
    (cut7_8_z_up r 4 6 h20 h21)
    (cut6_4_7_8p r h22 h23)
    (cut6_7_z_up r 7 4 h24 h25 h26)
    (cut6_8_7_up r 6 h27 h28)
    (cut8_4_z_up r 6 8 h29 h30)
    (cut8_7_z_up r 6 4 h31 h32)
    (cut8_6_z_up r 6 7 h33 h34)

theorem seed15481 (r : Model) : Yes (asgn r) (seeds 15481) :=
  moveClause r 15481 (sparseMask 0x10f05ac05b005c205c605ec06ed07520756075a077c077e0780079e081208140816081a0838083a083c08560901094209460948094a095e0960096609680b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1035 r) rfl
  let h6 := pos h (eq1036 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq938 r) rfl
  let h9 := pos h (eq940 r) rfl
  let h10 := pos h (eq942 r) rfl
  let h11 := pos h (eq1186 r) rfl
  let h12 := pos h (eq1188 r) rfl
  let h13 := pos h (eq1189 r) rfl
  let h14 := pos h (eq1190 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq740 r) rfl
  let h17 := pos h (eq959 r) rfl
  let h18 := pos h (eq960 r) rfl
  let h19 := pos h (eq961 r) rfl
  let h20 := pos h (eq1204 r) rfl
  let h21 := pos h (eq1205 r) rfl
  let h22 := pos h (eq727 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq1200 r) rfl
  let h28 := pos h (eq1201 r) rfl
  let h29 := pos h (eq759 r) rfl
  let h30 := pos h (eq1068 r) rfl
  let h31 := pos h (eq976 r) rfl
  fourTest r.q 4 7 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_7_9_up r 4 h4 h5 h6 h7)
    (cut4_6_9_7p r h8 h9 h10)
    (cut4_9_z_6p r 9 h11 h12 h13 h14)
    (cut7_4_z_9p r 4 h15 h16)
    (cut7_6_z_up r 4 7 h17 h18 h19)
    (cut7_9_z_up r 4 6 h20 h21)
    (cut6_4_7_9p r h22 h23)
    (cut6_7_z_up r 7 4 h24 h25 h26)
    (cut6_9_7_up r 6 h27 h28)
    (cut9_4_z_up r 6 9 h29)
    (cut9_7_z_up r 6 4 h30)
    (cut9_6_z_up r 6 7 h31)

theorem seed15482 (r : Model) : Yes (asgn r) (seeds 15482) :=
  moveClause r 15482 (sparseMask 0x11305ac05ae05c205c406ed075207560758077c077e078008120814081608180838083a083c097509ac09b009b209b409c409c609ca09cc0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1035 r) rfl
  let h6 := pos h (eq1036 r) rfl
  let h7 := pos h (eq1037 r) rfl
  let h8 := pos h (eq938 r) rfl
  let h9 := pos h (eq940 r) rfl
  let h10 := pos h (eq941 r) rfl
  let h11 := pos h (eq1239 r) rfl
  let h12 := pos h (eq1241 r) rfl
  let h13 := pos h (eq1242 r) rfl
  let h14 := pos h (eq1243 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq739 r) rfl
  let h17 := pos h (eq959 r) rfl
  let h18 := pos h (eq960 r) rfl
  let h19 := pos h (eq961 r) rfl
  let h20 := pos h (eq1254 r) rfl
  let h21 := pos h (eq1255 r) rfl
  let h22 := pos h (eq727 r) rfl
  let h23 := pos h (eq728 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq1251 r) rfl
  let h28 := pos h (eq1252 r) rfl
  fourTest r.q 4 7 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_7_10_up r 4 h4 h5 h6 h7)
    (cut4_6_10_7p r h8 h9 h10)
    (cut4_10_z_6p r 10 h11 h12 h13 h14)
    (cut7_4_z_10p r 4 h15 h16)
    (cut7_6_z_up r 4 7 h17 h18 h19)
    (cut7_10_z_up r 4 6 h20 h21)
    (cut6_4_7_10p r h22 h23)
    (cut6_7_z_up r 7 4 h24 h25 h26)
    (cut6_10_7_up r 6 h27 h28)
    (cut10_4_z_up r 6 10)
    (cut10_7_z_up r 6 4)
    (cut10_6_z_up r 6 7)

theorem seed15483 (r : Model) : Yes (asgn r) (seeds 15483) :=
  moveClause r 15483 (sparseMask 0xff059005920596059805c205c405c605d805da0615067c067e0682068406ac06ae06be06c0081408160818081a0826082a082c0848084a086d08be08c208c408ce08d208d408ec08ee0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq1035 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq1120 r) rfl
  let h9 := pos h (eq1122 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq832 r) rfl
  let h13 := pos h (eq834 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq739 r) rfl
  let h17 := pos h (eq740 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1144 r) rfl
  let h20 := pos h (eq855 r) rfl
  let h21 := pos h (eq856 r) rfl
  let h22 := pos h (eq749 r) rfl
  let h23 := pos h (eq750 r) rfl
  let h24 := pos h (eq1061 r) rfl
  let h25 := pos h (eq1062 r) rfl
  let h26 := pos h (eq864 r) rfl
  let h27 := pos h (eq865 r) rfl
  let h28 := pos h (eq713 r) rfl
  let h29 := pos h (eq714 r) rfl
  let h30 := pos h (eq716 r) rfl
  let h31 := pos h (eq717 r) rfl
  let h32 := pos h (eq1044 r) rfl
  let h33 := pos h (eq1046 r) rfl
  let h34 := pos h (eq1047 r) rfl
  let h35 := pos h (eq1128 r) rfl
  let h36 := pos h (eq1130 r) rfl
  let h37 := pos h (eq1131 r) rfl
  fourTest r.q 4 7 8 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_7_5_up r 4 h4 h5 h6 h7)
    (cut4_8_5_7p r h8 h9 h10)
    (cut4_5_z_8p r 5 h11 h12 h13 h14)
    (cut7_4_z_up r 4 5 h15 h16 h17)
    (cut7_8_z_up r 4 7 h18 h19)
    (cut7_5_z_8p r 4 h20 h21)
    (cut8_4_z_up r 7 5 h22 h23)
    (cut8_7_z_up r 7 4 h24 h25)
    (cut8_5_z_up r 7 8 h26 h27)
    (cut5_4_8_up r 5 h28 h29 h30 h31)
    (cut5_7_8_up r 4 h32 h33 h34)
    (cut5_8_z_7p r 8 h35 h36 h37)

theorem seed15484 (r : Model) : Yes (asgn r) (seeds 15484) :=
  moveClause r 15484 (sparseMask 0x10305aa05ae05b005c205c405c605d805da06f3075207540758075a077e0780078e0790081208160818081a083a083c0848084a086d08bc08c208c408e008e208ec08ee0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq1119 r) rfl
  let h9 := pos h (eq1122 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq941 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq739 r) rfl
  let h17 := pos h (eq740 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1144 r) rfl
  let h20 := pos h (eq960 r) rfl
  let h21 := pos h (eq961 r) rfl
  let h22 := pos h (eq749 r) rfl
  let h23 := pos h (eq750 r) rfl
  let h24 := pos h (eq1061 r) rfl
  let h25 := pos h (eq1062 r) rfl
  let h26 := pos h (eq968 r) rfl
  let h27 := pos h (eq969 r) rfl
  let h28 := pos h (eq726 r) rfl
  let h29 := pos h (eq728 r) rfl
  let h30 := pos h (eq729 r) rfl
  let h31 := pos h (eq1054 r) rfl
  let h32 := pos h (eq1055 r) rfl
  let h33 := pos h (eq1137 r) rfl
  let h34 := pos h (eq1138 r) rfl
  fourTest r.q 4 7 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_7_6_up r 4 h4 h5 h6 h7)
    (cut4_8_6_7p r h8 h9 h10)
    (cut4_6_z_8p r 6 h11 h12 h13 h14)
    (cut7_4_z_up r 4 6 h15 h16 h17)
    (cut7_8_z_up r 4 7 h18 h19)
    (cut7_6_z_8p r 4 h20 h21)
    (cut8_4_z_up r 7 6 h22 h23)
    (cut8_7_z_up r 7 4 h24 h25)
    (cut8_6_z_up r 7 8 h26 h27)
    (cut6_4_8_up r 6 h28 h29 h30)
    (cut6_7_8_up r 4 h31 h32)
    (cut6_8_z_7p r 8 h33 h34)

theorem seed15485 (r : Model) : Yes (asgn r) (seeds 15485) :=
  moveClause r 15485 (sparseMask 0x10f05c205c605da05ec081208140816081a0848084a0856086d08bc08be08c408ec08ee08f60909094209440946094a0968096e0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1035 r) rfl
  let h6 := pos h (eq1036 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq1119 r) rfl
  let h9 := pos h (eq1120 r) rfl
  let h10 := pos h (eq1123 r) rfl
  let h11 := pos h (eq1186 r) rfl
  let h12 := pos h (eq1187 r) rfl
  let h13 := pos h (eq1188 r) rfl
  let h14 := pos h (eq1190 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq740 r) rfl
  let h17 := pos h (eq1143 r) rfl
  let h18 := pos h (eq1144 r) rfl
  let h19 := pos h (eq1205 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq1208 r) rfl
  let h24 := pos h (eq759 r) rfl
  let h25 := pos h (eq1068 r) rfl
  let h26 := pos h (eq1148 r) rfl
  fourTest r.q 4 7 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_7_9_up r 4 h4 h5 h6 h7)
    (cut4_8_9_7p r h8 h9 h10)
    (cut4_9_z_8p r 9 h11 h12 h13 h14)
    (cut7_4_z_9p r 4 h15 h16)
    (cut7_8_z_up r 4 7 h17 h18)
    (cut7_9_z_8p r 4 h19)
    (cut8_4_z_9p r 7 h20)
    (cut8_7_z_up r 7 4 h21 h22)
    (cut8_9_z_up r 7 8 h23)
    (cut9_4_z_up r 8 9 h24)
    (cut9_7_z_up r 8 4 h25)
    (cut9_8_z_up r 8 7 h26)

theorem seed15486 (r : Model) : Yes (asgn r) (seeds 15486) :=
  moveClause r 15486 (sparseMask 0x11305c205c405d808120814081608180848084a086d08bc08be08c208ec08ee097d09ac09ae09b009b409cc09d00b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1035 r) rfl
  let h6 := pos h (eq1036 r) rfl
  let h7 := pos h (eq1037 r) rfl
  let h8 := pos h (eq1119 r) rfl
  let h9 := pos h (eq1120 r) rfl
  let h10 := pos h (eq1122 r) rfl
  let h11 := pos h (eq1239 r) rfl
  let h12 := pos h (eq1240 r) rfl
  let h13 := pos h (eq1241 r) rfl
  let h14 := pos h (eq1243 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq739 r) rfl
  let h17 := pos h (eq1143 r) rfl
  let h18 := pos h (eq1144 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq749 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq1257 r) rfl
  fourTest r.q 4 7 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_7_10_up r 4 h4 h5 h6 h7)
    (cut4_8_10_7p r h8 h9 h10)
    (cut4_10_z_8p r 10 h11 h12 h13 h14)
    (cut7_4_z_10p r 4 h15 h16)
    (cut7_8_z_up r 4 7 h17 h18)
    (cut7_10_z_8p r 4 h19)
    (cut8_4_z_10p r 7 h20)
    (cut8_7_z_up r 7 4 h21 h22)
    (cut8_10_z_up r 7 8 h23)
    (cut10_4_z_up r 8 10)
    (cut10_7_z_up r 8 4)
    (cut10_8_z_up r 8 7)

theorem seed15487 (r : Model) : Yes (asgn r) (seeds 15487) :=
  moveClause r 15487 (sparseMask 0xff059005920594059805c205c405c605ec061b067c067e0680068406aa06ae06d0081408160818081a08260828082c0856090509440948094a095009540956096609680b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq1035 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq1187 r) rfl
  let h9 := pos h (eq1189 r) rfl
  let h10 := pos h (eq1190 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq832 r) rfl
  let h13 := pos h (eq833 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq739 r) rfl
  let h17 := pos h (eq740 r) rfl
  let h18 := pos h (eq1204 r) rfl
  let h19 := pos h (eq1205 r) rfl
  let h20 := pos h (eq854 r) rfl
  let h21 := pos h (eq856 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq873 r) rfl
  let h25 := pos h (eq713 r) rfl
  let h26 := pos h (eq714 r) rfl
  let h27 := pos h (eq715 r) rfl
  let h28 := pos h (eq717 r) rfl
  let h29 := pos h (eq1044 r) rfl
  let h30 := pos h (eq1045 r) rfl
  let h31 := pos h (eq1047 r) rfl
  let h32 := pos h (eq1193 r) rfl
  let h33 := pos h (eq1195 r) rfl
  let h34 := pos h (eq1196 r) rfl
  fourTest r.q 4 7 9 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_7_5_up r 4 h4 h5 h6 h7)
    (cut4_9_5_7p r h8 h9 h10)
    (cut4_5_z_9p r 5 h11 h12 h13 h14)
    (cut7_4_z_up r 4 5 h15 h16 h17)
    (cut7_9_z_up r 4 7 h18 h19)
    (cut7_5_z_9p r 4 h20 h21)
    (cut9_4_z_up r 7 5 h22)
    (cut9_7_z_up r 7 4 h23)
    (cut9_5_z_up r 7 9 h24)
    (cut5_4_9_up r 5 h25 h26 h27 h28)
    (cut5_7_9_up r 4 h29 h30 h31)
    (cut5_9_z_7p r 9 h32 h33 h34)

theorem seed15488 (r : Model) : Yes (asgn r) (seeds 15488) :=
  moveClause r 15488 (sparseMask 0x10305aa05ac05b005c205c405c605ec06f9075207540756075a077c0780079e081208160818081a0838083c0856090509420948094a095e0960096609680b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq1186 r) rfl
  let h9 := pos h (eq1189 r) rfl
  let h10 := pos h (eq1190 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq940 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq739 r) rfl
  let h17 := pos h (eq740 r) rfl
  let h18 := pos h (eq1204 r) rfl
  let h19 := pos h (eq1205 r) rfl
  let h20 := pos h (eq959 r) rfl
  let h21 := pos h (eq961 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq976 r) rfl
  let h25 := pos h (eq726 r) rfl
  let h26 := pos h (eq727 r) rfl
  let h27 := pos h (eq729 r) rfl
  let h28 := pos h (eq1053 r) rfl
  let h29 := pos h (eq1055 r) rfl
  let h30 := pos h (eq1200 r) rfl
  let h31 := pos h (eq1201 r) rfl
  fourTest r.q 4 7 9 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_7_6_up r 4 h4 h5 h6 h7)
    (cut4_9_6_7p r h8 h9 h10)
    (cut4_6_z_9p r 6 h11 h12 h13 h14)
    (cut7_4_z_up r 4 6 h15 h16 h17)
    (cut7_9_z_up r 4 7 h18 h19)
    (cut7_6_z_9p r 4 h20 h21)
    (cut9_4_z_up r 7 6 h22)
    (cut9_7_z_up r 7 4 h23)
    (cut9_6_z_up r 7 9 h24)
    (cut6_4_9_up r 6 h25 h26 h27)
    (cut6_7_9_up r 4 h28 h29)
    (cut6_9_z_7p r 9 h30 h31)

theorem seed15489 (r : Model) : Yes (asgn r) (seeds 15489) :=
  moveClause r 15489 (sparseMask 0x10b05c405c605da05ec081208140818081a084a0856087308bc08be08c008c408ee08f6090509420944094a09660968096e0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1035 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq1186 r) rfl
  let h9 := pos h (eq1187 r) rfl
  let h10 := pos h (eq1190 r) rfl
  let h11 := pos h (eq1119 r) rfl
  let h12 := pos h (eq1120 r) rfl
  let h13 := pos h (eq1121 r) rfl
  let h14 := pos h (eq1123 r) rfl
  let h15 := pos h (eq739 r) rfl
  let h16 := pos h (eq740 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1205 r) rfl
  let h19 := pos h (eq1144 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq750 r) rfl
  let h24 := pos h (eq1062 r) rfl
  let h25 := pos h (eq1208 r) rfl
  fourTest r.q 4 7 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_7_8_up r 4 h4 h5 h6 h7)
    (cut4_9_8_7p r h8 h9 h10)
    (cut4_8_z_9p r 8 h11 h12 h13 h14)
    (cut7_4_z_8p r 4 h15 h16)
    (cut7_9_z_up r 4 7 h17 h18)
    (cut7_8_z_9p r 4 h19)
    (cut9_4_z_up r 7 8 h20)
    (cut9_7_z_up r 7 4 h21)
    (cut9_8_z_up r 7 9 h22)
    (cut8_4_9_up r 8 h23)
    (cut8_7_9_up r 4 h24)
    (cut8_9_z_up r 9 7 h25)

theorem seed15490 (r : Model) : Yes (asgn r) (seeds 15490) :=
  moveClause r 15490 (sparseMask 0xff059005920594059605c205c405c60621067c067e0680068206aa06ac081408160818081a08260828082a097909ae09b209b409b809bc09be09ca09cc0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq1035 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq1240 r) rfl
  let h9 := pos h (eq1242 r) rfl
  let h10 := pos h (eq1243 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq832 r) rfl
  let h13 := pos h (eq833 r) rfl
  let h14 := pos h (eq834 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq739 r) rfl
  let h17 := pos h (eq740 r) rfl
  let h18 := pos h (eq1254 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq854 r) rfl
  let h21 := pos h (eq855 r) rfl
  let h22 := pos h (eq713 r) rfl
  let h23 := pos h (eq714 r) rfl
  let h24 := pos h (eq715 r) rfl
  let h25 := pos h (eq716 r) rfl
  let h26 := pos h (eq1044 r) rfl
  let h27 := pos h (eq1045 r) rfl
  let h28 := pos h (eq1046 r) rfl
  let h29 := pos h (eq1245 r) rfl
  let h30 := pos h (eq1247 r) rfl
  let h31 := pos h (eq1248 r) rfl
  fourTest r.q 4 7 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_7_5_up r 4 h4 h5 h6 h7)
    (cut4_10_5_7p r h8 h9 h10)
    (cut4_5_z_10p r 5 h11 h12 h13 h14)
    (cut7_4_z_up r 4 5 h15 h16 h17)
    (cut7_10_z_up r 4 7 h18 h19)
    (cut7_5_z_10p r 4 h20 h21)
    (cut10_4_z_up r 7 5)
    (cut10_7_z_up r 7 4)
    (cut10_5_z_up r 7 10)
    (cut5_4_10_up r 5 h22 h23 h24 h25)
    (cut5_7_10_up r 4 h26 h27 h28)
    (cut5_10_z_7p r 10 h29 h30 h31)

theorem seed15491 (r : Model) : Yes (asgn r) (seeds 15491) :=
  moveClause r 15491 (sparseMask 0x10305aa05ac05ae05c205c405c606ff0752075407560758077c077e081208160818081a0838083a097909ac09b209b409c409c609ca09cc0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1036 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq1239 r) rfl
  let h9 := pos h (eq1242 r) rfl
  let h10 := pos h (eq1243 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq940 r) rfl
  let h14 := pos h (eq941 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq739 r) rfl
  let h17 := pos h (eq740 r) rfl
  let h18 := pos h (eq1254 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq959 r) rfl
  let h21 := pos h (eq960 r) rfl
  let h22 := pos h (eq726 r) rfl
  let h23 := pos h (eq727 r) rfl
  let h24 := pos h (eq728 r) rfl
  let h25 := pos h (eq1053 r) rfl
  let h26 := pos h (eq1054 r) rfl
  let h27 := pos h (eq1251 r) rfl
  let h28 := pos h (eq1252 r) rfl
  fourTest r.q 4 7 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_7_6_up r 4 h4 h5 h6 h7)
    (cut4_10_6_7p r h8 h9 h10)
    (cut4_6_z_10p r 6 h11 h12 h13 h14)
    (cut7_4_z_up r 4 6 h15 h16 h17)
    (cut7_10_z_up r 4 7 h18 h19)
    (cut7_6_z_10p r 4 h20 h21)
    (cut10_4_z_up r 7 6)
    (cut10_7_z_up r 7 4)
    (cut10_6_z_up r 7 10)
    (cut6_4_10_up r 6 h22 h23 h24)
    (cut6_7_10_up r 4 h25 h26)
    (cut6_10_z_7p r 10 h27 h28)

theorem seed15492 (r : Model) : Yes (asgn r) (seeds 15492) :=
  moveClause r 15492 (sparseMask 0x10b05c405c605d8081208140818081a0848087908bc08be08c008c208ec097909ac09ae09b409ca09cc09d00b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1035 r) rfl
  let h6 := pos h (eq1037 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq1239 r) rfl
  let h9 := pos h (eq1240 r) rfl
  let h10 := pos h (eq1243 r) rfl
  let h11 := pos h (eq1119 r) rfl
  let h12 := pos h (eq1120 r) rfl
  let h13 := pos h (eq1121 r) rfl
  let h14 := pos h (eq1122 r) rfl
  let h15 := pos h (eq739 r) rfl
  let h16 := pos h (eq740 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq749 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1257 r) rfl
  fourTest r.q 4 7 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_7_8_up r 4 h4 h5 h6 h7)
    (cut4_10_8_7p r h8 h9 h10)
    (cut4_8_z_10p r 8 h11 h12 h13 h14)
    (cut7_4_z_8p r 4 h15 h16)
    (cut7_10_z_up r 4 7 h17 h18)
    (cut7_8_z_10p r 4 h19)
    (cut10_4_z_up r 7 8)
    (cut10_7_z_up r 7 4)
    (cut10_8_z_up r 7 10)
    (cut8_4_10_up r 8 h20)
    (cut8_7_10_up r 4 h21)
    (cut8_10_z_up r 10 7 h22)

theorem seed15493 (r : Model) : Yes (asgn r) (seeds 15493) :=
  moveClause r 15493 (sparseMask 0x10f05c205c6081208140816081a090f09420944094609480966097909ac09ae09b209ca09cc0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1459 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq1034 r) rfl
  let h5 := pos h (eq1035 r) rfl
  let h6 := pos h (eq1036 r) rfl
  let h7 := pos h (eq1038 r) rfl
  let h8 := pos h (eq1239 r) rfl
  let h9 := pos h (eq1240 r) rfl
  let h10 := pos h (eq1242 r) rfl
  let h11 := pos h (eq1186 r) rfl
  let h12 := pos h (eq1187 r) rfl
  let h13 := pos h (eq1188 r) rfl
  let h14 := pos h (eq1189 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq740 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq1204 r) rfl
  fourTest r.q 4 7 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_7_9_up r 4 h4 h5 h6 h7)
    (cut4_10_9_7p r h8 h9 h10)
    (cut4_9_z_10p r 9 h11 h12 h13 h14)
    (cut7_4_z_9p r 4 h15 h16)
    (cut7_10_z_up r 4 7 h17 h18)
    (cut7_9_z_10p r 4 h19)
    (cut10_4_z_up r 7 9)
    (cut10_7_z_up r 7 4)
    (cut10_9_z_up r 7 10)
    (cut9_4_10_up r 9)
    (cut9_7_10_up r 4)
    (cut9_10_z_up r 10 7)

theorem seed15494 (r : Model) : Yes (asgn r) (seeds 15494) :=
  moveClause r 15494 (sparseMask 0x5100ff0106010a01120116013401380140014401a601aa051205180524052a0590059205940596059805d805da060c0612061e0624067c067e06800682068406be06c00868086c08700876087c08be08c008c208c408ce08d008d208d40b6b0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq1120 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq132 r) rfl
  let h9 := pos h (eq134 r) rfl
  let h10 := pos h (eq138 r) rfl
  let h11 := pos h (eq140 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq214 r) rfl
  let h21 := pos h (eq864 r) rfl
  let h22 := pos h (eq865 r) rfl
  let h23 := pos h (eq650 r) rfl
  let h24 := pos h (eq653 r) rfl
  let h25 := pos h (eq659 r) rfl
  let h26 := pos h (eq662 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1084 r) rfl
  let h31 := pos h (eq1087 r) rfl
  let h32 := pos h (eq775 r) rfl
  let h33 := pos h (eq778 r) rfl
  let h34 := pos h (eq784 r) rfl
  let h35 := pos h (eq787 r) rfl
  let h36 := pos h (eq713 r) rfl
  let h37 := pos h (eq714 r) rfl
  let h38 := pos h (eq715 r) rfl
  let h39 := pos h (eq716 r) rfl
  let h40 := pos h (eq717 r) rfl
  let h41 := pos h (eq1128 r) rfl
  let h42 := pos h (eq1129 r) rfl
  let h43 := pos h (eq1130 r) rfl
  let h44 := pos h (eq1131 r) rfl
  let h45 := pos h (eq155 r) rfl
  let h46 := pos h (eq157 r) rfl
  let h47 := pos h (eq161 r) rfl
  let h48 := pos h (eq163 r) rfl
  fourTest r.q 4 8 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_5_up r 4 h4 h5 h6 h7)
    (cut4_0_5_8p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 0 h12 h13 h14 h15 h16)
    (cut8_4_z_up r 4 5 h17 h18)
    (cut8_0_z_up r 4 8 h19 h20)
    (cut8_5_z_up r 4 0 h21 h22)
    (cut0_4_8_5p r h23 h24 h25 h26)
    (cut0_8_z_up r 8 4 h27 h28 h29 h30 h31)
    (cut0_5_8_up r 0 h32 h33 h34 h35)
    (cut5_4_z_up r 0 5 h36 h37 h38 h39 h40)
    (cut5_8_z_up r 0 4 h41 h42 h43 h44)
    (cut5_0_z_8p r 0 h45 h46 h47 h48)

theorem seed15495 (r : Model) : Yes (asgn r) (seeds 15495) :=
  moveClause r 15495 (sparseMask 0x5101020103010a0112011601600168016c01a601aa050c05180524052a05aa05ac05ae05b005d805da06ea06f006fc07020752075407560758075a078e07900868086c08700876087c08bc08c008c208c408de08e008e20b6b0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq130 r) rfl
  let h9 := pos h (eq134 r) rfl
  let h10 := pos h (eq138 r) rfl
  let h11 := pos h (eq140 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq214 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq647 r) rfl
  let h24 := pos h (eq653 r) rfl
  let h25 := pos h (eq659 r) rfl
  let h26 := pos h (eq662 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1084 r) rfl
  let h31 := pos h (eq1087 r) rfl
  let h32 := pos h (eq886 r) rfl
  let h33 := pos h (eq889 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq726 r) rfl
  let h37 := pos h (eq727 r) rfl
  let h38 := pos h (eq728 r) rfl
  let h39 := pos h (eq729 r) rfl
  let h40 := pos h (eq1136 r) rfl
  let h41 := pos h (eq1137 r) rfl
  let h42 := pos h (eq1138 r) rfl
  let h43 := pos h (eq177 r) rfl
  let h44 := pos h (eq181 r) rfl
  let h45 := pos h (eq183 r) rfl
  fourTest r.q 4 8 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_6_up r 4 h4 h5 h6 h7)
    (cut4_0_6_8p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut8_4_z_up r 4 6 h17 h18)
    (cut8_0_z_up r 4 8 h19 h20)
    (cut8_6_z_up r 4 0 h21 h22)
    (cut0_4_8_6p r h23 h24 h25 h26)
    (cut0_8_z_up r 8 4 h27 h28 h29 h30 h31)
    (cut0_6_8_up r 0 h32 h33 h34 h35)
    (cut6_4_z_up r 0 6 h36 h37 h38 h39)
    (cut6_8_z_up r 0 4 h40 h41 h42)
    (cut6_0_z_8p r 0 h43 h44 h45)

theorem seed15496 (r : Model) : Yes (asgn r) (seeds 15496) :=
  moveClause r 15496 (sparseMask 0x5101020106010701120116018a018e01a601aa050c05120524052a05c205c405c605d805da07b407b807c407ca0812081408160818081a0848084a0868086c08700876087c08bc08be08c208c408ec08ee0b6b0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1120 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq130 r) rfl
  let h9 := pos h (eq132 r) rfl
  let h10 := pos h (eq138 r) rfl
  let h11 := pos h (eq140 r) rfl
  let h12 := pos h (eq1034 r) rfl
  let h13 := pos h (eq1035 r) rfl
  let h14 := pos h (eq1036 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq214 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq647 r) rfl
  let h24 := pos h (eq650 r) rfl
  let h25 := pos h (eq659 r) rfl
  let h26 := pos h (eq662 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1084 r) rfl
  let h31 := pos h (eq1087 r) rfl
  let h32 := pos h (eq987 r) rfl
  let h33 := pos h (eq989 r) rfl
  let h34 := pos h (eq995 r) rfl
  let h35 := pos h (eq998 r) rfl
  let h36 := pos h (eq738 r) rfl
  let h37 := pos h (eq739 r) rfl
  let h38 := pos h (eq740 r) rfl
  let h39 := pos h (eq1143 r) rfl
  let h40 := pos h (eq1144 r) rfl
  let h41 := pos h (eq198 r) rfl
  let h42 := pos h (eq200 r) rfl
  fourTest r.q 4 8 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_7_up r 4 h4 h5 h6 h7)
    (cut4_0_7_8p r h8 h9 h10 h11)
    (cut4_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut8_4_z_up r 4 7 h17 h18)
    (cut8_0_z_up r 4 8 h19 h20)
    (cut8_7_z_up r 4 0 h21 h22)
    (cut0_4_8_7p r h23 h24 h25 h26)
    (cut0_8_z_up r 8 4 h27 h28 h29 h30 h31)
    (cut0_7_8_up r 0 h32 h33 h34 h35)
    (cut7_4_z_up r 0 7 h36 h37 h38)
    (cut7_8_z_up r 0 4 h39 h40)
    (cut7_0_z_8p r 0 h41 h42)

theorem seed15497 (r : Model) : Yes (asgn r) (seeds 15497) :=
  moveClause r 15497 (sparseMask 0x5101020106010a010f011601a601aa01c0050c05120518052a05da05ec0868086c08700876087c08bc08be08c008c408f609000904090809120942094409460948094a096e0b6b0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1120 r) rfl
  let h6 := pos h (eq1121 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq130 r) rfl
  let h9 := pos h (eq132 r) rfl
  let h10 := pos h (eq134 r) rfl
  let h11 := pos h (eq140 r) rfl
  let h12 := pos h (eq1186 r) rfl
  let h13 := pos h (eq1187 r) rfl
  let h14 := pos h (eq1188 r) rfl
  let h15 := pos h (eq1189 r) rfl
  let h16 := pos h (eq1190 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq647 r) rfl
  let h22 := pos h (eq650 r) rfl
  let h23 := pos h (eq653 r) rfl
  let h24 := pos h (eq662 r) rfl
  let h25 := pos h (eq1077 r) rfl
  let h26 := pos h (eq1079 r) rfl
  let h27 := pos h (eq1081 r) rfl
  let h28 := pos h (eq1084 r) rfl
  let h29 := pos h (eq1087 r) rfl
  let h30 := pos h (eq1153 r) rfl
  let h31 := pos h (eq1155 r) rfl
  let h32 := pos h (eq1157 r) rfl
  let h33 := pos h (eq1162 r) rfl
  let h34 := pos h (eq759 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq225 r) rfl
  fourTest r.q 4 8 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_9_up r 4 h4 h5 h6 h7)
    (cut4_0_9_8p r h8 h9 h10 h11)
    (cut4_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut8_4_z_9p r 4 h17)
    (cut8_0_z_up r 4 8 h18 h19)
    (cut8_9_z_up r 4 0 h20)
    (cut0_4_8_9p r h21 h22 h23 h24)
    (cut0_8_z_up r 8 4 h25 h26 h27 h28 h29)
    (cut0_9_8_up r 0 h30 h31 h32 h33)
    (cut9_4_z_up r 0 9 h34)
    (cut9_8_z_up r 0 4 h35)
    (cut9_0_z_up r 0 8 h36)

theorem seed15498 (r : Model) : Yes (asgn r) (seeds 15498) :=
  moveClause r 15498 (sparseMask 0x5101020106010a0112011301a601aa050c05120518052405d80868086c08700876087c08bc08be08c008c209740978097c098409ac09ae09b009b209b409d00b6b0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1120 r) rfl
  let h6 := pos h (eq1121 r) rfl
  let h7 := pos h (eq1122 r) rfl
  let h8 := pos h (eq130 r) rfl
  let h9 := pos h (eq132 r) rfl
  let h10 := pos h (eq134 r) rfl
  let h11 := pos h (eq138 r) rfl
  let h12 := pos h (eq1239 r) rfl
  let h13 := pos h (eq1240 r) rfl
  let h14 := pos h (eq1241 r) rfl
  let h15 := pos h (eq1242 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq647 r) rfl
  let h22 := pos h (eq650 r) rfl
  let h23 := pos h (eq653 r) rfl
  let h24 := pos h (eq659 r) rfl
  let h25 := pos h (eq1077 r) rfl
  let h26 := pos h (eq1079 r) rfl
  let h27 := pos h (eq1081 r) rfl
  let h28 := pos h (eq1084 r) rfl
  let h29 := pos h (eq1087 r) rfl
  let h30 := pos h (eq1211 r) rfl
  let h31 := pos h (eq1213 r) rfl
  let h32 := pos h (eq1215 r) rfl
  let h33 := pos h (eq1219 r) rfl
  fourTest r.q 4 8 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_10_up r 4 h4 h5 h6 h7)
    (cut4_0_10_8p r h8 h9 h10 h11)
    (cut4_10_z_up r 10 0 h12 h13 h14 h15 h16)
    (cut8_4_z_10p r 4 h17)
    (cut8_0_z_up r 4 8 h18 h19)
    (cut8_10_z_up r 4 0 h20)
    (cut0_4_8_10p r h21 h22 h23 h24)
    (cut0_8_z_up r 8 4 h25 h26 h27 h28 h29)
    (cut0_10_8_up r 0 h30 h31 h32 h33)
    (cut10_4_z_up r 0 10)
    (cut10_8_z_up r 0 4)
    (cut10_0_z_up r 0 8)

theorem seed15499 (r : Model) : Yes (asgn r) (seeds 15499) :=
  moveClause r 15499 (sparseMask 0xff01f1025e0260026402660278027a027e028002c002c2053e0540054405460590059205940596059805d805da06340636063a063c067c067e06800682068406be06c008860888088a088c088e08be08c008c208c408ce08d008d208d40a1d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq1120 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq304 r) rfl
  let h9 := pos h (eq305 r) rfl
  let h10 := pos h (eq307 r) rfl
  let h11 := pos h (eq308 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq864 r) rfl
  let h22 := pos h (eq865 r) rfl
  let h23 := pos h (eq672 r) rfl
  let h24 := pos h (eq673 r) rfl
  let h25 := pos h (eq675 r) rfl
  let h26 := pos h (eq676 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1094 r) rfl
  let h30 := pos h (eq1095 r) rfl
  let h31 := pos h (eq1096 r) rfl
  let h32 := pos h (eq795 r) rfl
  let h33 := pos h (eq796 r) rfl
  let h34 := pos h (eq798 r) rfl
  let h35 := pos h (eq799 r) rfl
  let h36 := pos h (eq713 r) rfl
  let h37 := pos h (eq714 r) rfl
  let h38 := pos h (eq715 r) rfl
  let h39 := pos h (eq716 r) rfl
  let h40 := pos h (eq717 r) rfl
  let h41 := pos h (eq1128 r) rfl
  let h42 := pos h (eq1129 r) rfl
  let h43 := pos h (eq1130 r) rfl
  let h44 := pos h (eq1131 r) rfl
  let h45 := pos h (eq317 r) rfl
  let h46 := pos h (eq318 r) rfl
  let h47 := pos h (eq320 r) rfl
  let h48 := pos h (eq321 r) rfl
  fourTest r.q 4 8 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_5_up r 4 h4 h5 h6 h7)
    (cut4_1_5_8p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 1 h12 h13 h14 h15 h16)
    (cut8_4_z_up r 4 5 h17 h18)
    (cut8_1_z_up r 4 8 h19 h20)
    (cut8_5_z_up r 4 1 h21 h22)
    (cut1_4_8_5p r h23 h24 h25 h26)
    (cut1_8_z_up r 8 4 h27 h28 h29 h30 h31)
    (cut1_5_8_up r 1 h32 h33 h34 h35)
    (cut5_4_z_up r 1 5 h36 h37 h38 h39 h40)
    (cut5_8_z_up r 1 4 h41 h42 h43 h44)
    (cut5_1_z_8p r 1 h45 h46 h47 h48)

theorem seed15500 (r : Model) : Yes (asgn r) (seeds 15500) :=
  moveClause r 15500 (sparseMask 0x10301f1025c02600264026602920296029802c002c2053c05400544054605aa05ac05ae05b005d805da07100712071607180752075407560758075a078e079008860888088a088c088e08bc08c008c208c408de08e008e20a2b0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq303 r) rfl
  let h9 := pos h (eq305 r) rfl
  let h10 := pos h (eq307 r) rfl
  let h11 := pos h (eq308 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq671 r) rfl
  let h24 := pos h (eq673 r) rfl
  let h25 := pos h (eq675 r) rfl
  let h26 := pos h (eq676 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1094 r) rfl
  let h30 := pos h (eq1095 r) rfl
  let h31 := pos h (eq1096 r) rfl
  let h32 := pos h (eq905 r) rfl
  let h33 := pos h (eq906 r) rfl
  let h34 := pos h (eq908 r) rfl
  let h35 := pos h (eq909 r) rfl
  let h36 := pos h (eq726 r) rfl
  let h37 := pos h (eq727 r) rfl
  let h38 := pos h (eq728 r) rfl
  let h39 := pos h (eq729 r) rfl
  let h40 := pos h (eq1136 r) rfl
  let h41 := pos h (eq1137 r) rfl
  let h42 := pos h (eq1138 r) rfl
  let h43 := pos h (eq330 r) rfl
  let h44 := pos h (eq332 r) rfl
  let h45 := pos h (eq333 r) rfl
  fourTest r.q 4 8 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_6_up r 4 h4 h5 h6 h7)
    (cut4_1_6_8p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 1 h12 h13 h14 h15 h16)
    (cut8_4_z_up r 4 6 h17 h18)
    (cut8_1_z_up r 4 8 h19 h20)
    (cut8_6_z_up r 4 1 h21 h22)
    (cut1_4_8_6p r h23 h24 h25 h26)
    (cut1_8_z_up r 8 4 h27 h28 h29 h30 h31)
    (cut1_6_8_up r 1 h32 h33 h34 h35)
    (cut6_4_z_up r 1 6 h36 h37 h38 h39)
    (cut6_8_z_up r 1 4 h40 h41 h42)
    (cut6_1_z_8p r 1 h43 h44 h45)

theorem seed15501 (r : Model) : Yes (asgn r) (seeds 15501) :=
  moveClause r 15501 (sparseMask 0xff0305036c036e0372037403860388038c038e03ce03d0055a055c056005620590059205940596059805d805da064c064e06520654067c067e06800682068406be06c00898089a089c089e08a008be08c008c208c408ce08d008d208d40a8b0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq1120 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq439 r) rfl
  let h9 := pos h (eq440 r) rfl
  let h10 := pos h (eq442 r) rfl
  let h11 := pos h (eq443 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq864 r) rfl
  let h22 := pos h (eq865 r) rfl
  let h23 := pos h (eq686 r) rfl
  let h24 := pos h (eq687 r) rfl
  let h25 := pos h (eq689 r) rfl
  let h26 := pos h (eq690 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1103 r) rfl
  let h30 := pos h (eq1104 r) rfl
  let h31 := pos h (eq1105 r) rfl
  let h32 := pos h (eq807 r) rfl
  let h33 := pos h (eq808 r) rfl
  let h34 := pos h (eq810 r) rfl
  let h35 := pos h (eq811 r) rfl
  let h36 := pos h (eq713 r) rfl
  let h37 := pos h (eq714 r) rfl
  let h38 := pos h (eq715 r) rfl
  let h39 := pos h (eq716 r) rfl
  let h40 := pos h (eq717 r) rfl
  let h41 := pos h (eq1128 r) rfl
  let h42 := pos h (eq1129 r) rfl
  let h43 := pos h (eq1130 r) rfl
  let h44 := pos h (eq1131 r) rfl
  let h45 := pos h (eq452 r) rfl
  let h46 := pos h (eq453 r) rfl
  let h47 := pos h (eq455 r) rfl
  let h48 := pos h (eq456 r) rfl
  fourTest r.q 4 8 2 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_5_up r 4 h4 h5 h6 h7)
    (cut4_2_5_8p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 2 h12 h13 h14 h15 h16)
    (cut8_4_z_up r 4 5 h17 h18)
    (cut8_2_z_up r 4 8 h19 h20)
    (cut8_5_z_up r 4 2 h21 h22)
    (cut2_4_8_5p r h23 h24 h25 h26)
    (cut2_8_z_up r 8 4 h27 h28 h29 h30 h31)
    (cut2_5_8_up r 2 h32 h33 h34 h35)
    (cut5_4_z_up r 2 5 h36 h37 h38 h39 h40)
    (cut5_8_z_up r 2 4 h41 h42 h43 h44)
    (cut5_2_z_8p r 2 h45 h46 h47 h48)

theorem seed15502 (r : Model) : Yes (asgn r) (seeds 15502) :=
  moveClause r 15502 (sparseMask 0x1030305036a036e0372037403a003a403a603ce03d00558055c0560056205aa05ac05ae05b005d805da07260728072c072e0752075407560758075a078e07900898089a089c089e08a008bc08c008c208c408de08e008e20a970b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq438 r) rfl
  let h9 := pos h (eq440 r) rfl
  let h10 := pos h (eq442 r) rfl
  let h11 := pos h (eq443 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq685 r) rfl
  let h24 := pos h (eq687 r) rfl
  let h25 := pos h (eq689 r) rfl
  let h26 := pos h (eq690 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1103 r) rfl
  let h30 := pos h (eq1104 r) rfl
  let h31 := pos h (eq1105 r) rfl
  let h32 := pos h (eq916 r) rfl
  let h33 := pos h (eq917 r) rfl
  let h34 := pos h (eq919 r) rfl
  let h35 := pos h (eq920 r) rfl
  let h36 := pos h (eq726 r) rfl
  let h37 := pos h (eq727 r) rfl
  let h38 := pos h (eq728 r) rfl
  let h39 := pos h (eq729 r) rfl
  let h40 := pos h (eq1136 r) rfl
  let h41 := pos h (eq1137 r) rfl
  let h42 := pos h (eq1138 r) rfl
  let h43 := pos h (eq465 r) rfl
  let h44 := pos h (eq467 r) rfl
  let h45 := pos h (eq468 r) rfl
  fourTest r.q 4 8 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_6_up r 4 h4 h5 h6 h7)
    (cut4_2_6_8p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 2 h12 h13 h14 h15 h16)
    (cut8_4_z_up r 4 6 h17 h18)
    (cut8_2_z_up r 4 8 h19 h20)
    (cut8_6_z_up r 4 2 h21 h22)
    (cut2_4_8_6p r h23 h24 h25 h26)
    (cut2_8_z_up r 8 4 h27 h28 h29 h30 h31)
    (cut2_6_8_up r 2 h32 h33 h34 h35)
    (cut6_4_z_up r 2 6 h36 h37 h38 h39)
    (cut6_8_z_up r 2 4 h40 h41 h42)
    (cut6_2_z_8p r 2 h43 h44 h45)

theorem seed15503 (r : Model) : Yes (asgn r) (seeds 15503) :=
  moveClause r 15503 (sparseMask 0xff041304740476047a047c048e04900494049604d604d805760578057c057e0590059205940596059805d805da06640666066a066c067c067e06800682068406be06c008aa08ac08ae08b008b208be08c008c208c408ce08d008d208d40aed0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq1120 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq571 r) rfl
  let h9 := pos h (eq572 r) rfl
  let h10 := pos h (eq574 r) rfl
  let h11 := pos h (eq575 r) rfl
  let h12 := pos h (eq831 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq864 r) rfl
  let h22 := pos h (eq865 r) rfl
  let h23 := pos h (eq700 r) rfl
  let h24 := pos h (eq701 r) rfl
  let h25 := pos h (eq703 r) rfl
  let h26 := pos h (eq704 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1112 r) rfl
  let h30 := pos h (eq1113 r) rfl
  let h31 := pos h (eq1114 r) rfl
  let h32 := pos h (eq819 r) rfl
  let h33 := pos h (eq820 r) rfl
  let h34 := pos h (eq822 r) rfl
  let h35 := pos h (eq823 r) rfl
  let h36 := pos h (eq713 r) rfl
  let h37 := pos h (eq714 r) rfl
  let h38 := pos h (eq715 r) rfl
  let h39 := pos h (eq716 r) rfl
  let h40 := pos h (eq717 r) rfl
  let h41 := pos h (eq1128 r) rfl
  let h42 := pos h (eq1129 r) rfl
  let h43 := pos h (eq1130 r) rfl
  let h44 := pos h (eq1131 r) rfl
  let h45 := pos h (eq584 r) rfl
  let h46 := pos h (eq585 r) rfl
  let h47 := pos h (eq587 r) rfl
  let h48 := pos h (eq588 r) rfl
  fourTest r.q 4 8 3 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_5_up r 4 h4 h5 h6 h7)
    (cut4_3_5_8p r h8 h9 h10 h11)
    (cut4_5_z_up r 5 3 h12 h13 h14 h15 h16)
    (cut8_4_z_up r 4 5 h17 h18)
    (cut8_3_z_up r 4 8 h19 h20)
    (cut8_5_z_up r 4 3 h21 h22)
    (cut3_4_8_5p r h23 h24 h25 h26)
    (cut3_8_z_up r 8 4 h27 h28 h29 h30 h31)
    (cut3_5_8_up r 3 h32 h33 h34 h35)
    (cut5_4_z_up r 3 5 h36 h37 h38 h39 h40)
    (cut5_8_z_up r 3 4 h41 h42 h43 h44)
    (cut5_3_z_8p r 3 h45 h46 h47 h48)

theorem seed15504 (r : Model) : Yes (asgn r) (seeds 15504) :=
  moveClause r 15504 (sparseMask 0x103041304720476047a047c04a804ac04ae04d604d805740578057c057e05aa05ac05ae05b005d805da073c073e074207440752075407560758075a078e079008aa08ac08ae08b008b208bc08c008c208c408de08e008e20af90b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq570 r) rfl
  let h9 := pos h (eq572 r) rfl
  let h10 := pos h (eq574 r) rfl
  let h11 := pos h (eq575 r) rfl
  let h12 := pos h (eq938 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq620 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq699 r) rfl
  let h24 := pos h (eq701 r) rfl
  let h25 := pos h (eq703 r) rfl
  let h26 := pos h (eq704 r) rfl
  let h27 := pos h (eq1110 r) rfl
  let h28 := pos h (eq1111 r) rfl
  let h29 := pos h (eq1112 r) rfl
  let h30 := pos h (eq1113 r) rfl
  let h31 := pos h (eq1114 r) rfl
  let h32 := pos h (eq927 r) rfl
  let h33 := pos h (eq928 r) rfl
  let h34 := pos h (eq930 r) rfl
  let h35 := pos h (eq931 r) rfl
  let h36 := pos h (eq726 r) rfl
  let h37 := pos h (eq727 r) rfl
  let h38 := pos h (eq728 r) rfl
  let h39 := pos h (eq729 r) rfl
  let h40 := pos h (eq1136 r) rfl
  let h41 := pos h (eq1137 r) rfl
  let h42 := pos h (eq1138 r) rfl
  let h43 := pos h (eq597 r) rfl
  let h44 := pos h (eq599 r) rfl
  let h45 := pos h (eq600 r) rfl
  fourTest r.q 4 8 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_6_up r 4 h4 h5 h6 h7)
    (cut4_3_6_8p r h8 h9 h10 h11)
    (cut4_6_z_up r 6 3 h12 h13 h14 h15 h16)
    (cut8_4_z_up r 4 6 h17 h18)
    (cut8_3_z_up r 4 8 h19 h20)
    (cut8_6_z_up r 4 3 h21 h22)
    (cut3_4_8_6p r h23 h24 h25 h26)
    (cut3_8_z_up r 8 4 h27 h28 h29 h30 h31)
    (cut3_6_8_up r 3 h32 h33 h34 h35)
    (cut6_4_z_up r 3 6 h36 h37 h38 h39)
    (cut6_8_z_up r 3 4 h40 h41 h42)
    (cut6_3_z_8p r 3 h43 h44 h45)

theorem seed15505 (r : Model) : Yes (asgn r) (seeds 15505) :=
  moveClause r 15505 (sparseMask 0x10f0413047204740476047c04d604d804ea057405760578057e05da05ec08aa08ac08ae08b008b208bc08be08c008c408f6093409360938093c0942094409460948094a096e0b110b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1120 r) rfl
  let h6 := pos h (eq1121 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq570 r) rfl
  let h9 := pos h (eq571 r) rfl
  let h10 := pos h (eq572 r) rfl
  let h11 := pos h (eq575 r) rfl
  let h12 := pos h (eq1186 r) rfl
  let h13 := pos h (eq1187 r) rfl
  let h14 := pos h (eq1188 r) rfl
  let h15 := pos h (eq1189 r) rfl
  let h16 := pos h (eq1190 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq699 r) rfl
  let h22 := pos h (eq700 r) rfl
  let h23 := pos h (eq701 r) rfl
  let h24 := pos h (eq704 r) rfl
  let h25 := pos h (eq1110 r) rfl
  let h26 := pos h (eq1111 r) rfl
  let h27 := pos h (eq1112 r) rfl
  let h28 := pos h (eq1113 r) rfl
  let h29 := pos h (eq1114 r) rfl
  let h30 := pos h (eq1179 r) rfl
  let h31 := pos h (eq1180 r) rfl
  let h32 := pos h (eq1181 r) rfl
  let h33 := pos h (eq1183 r) rfl
  let h34 := pos h (eq759 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq630 r) rfl
  fourTest r.q 4 8 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_9_up r 4 h4 h5 h6 h7)
    (cut4_3_9_8p r h8 h9 h10 h11)
    (cut4_9_z_up r 9 3 h12 h13 h14 h15 h16)
    (cut8_4_z_9p r 4 h17)
    (cut8_3_z_up r 4 8 h18 h19)
    (cut8_9_z_up r 4 3 h20)
    (cut3_4_8_9p r h21 h22 h23 h24)
    (cut3_8_z_up r 8 4 h25 h26 h27 h28 h29)
    (cut3_9_8_up r 3 h30 h31 h32 h33)
    (cut9_4_z_up r 3 9 h34)
    (cut9_8_z_up r 3 4 h35)
    (cut9_3_z_up r 3 8 h36)

theorem seed15506 (r : Model) : Yes (asgn r) (seeds 15506) :=
  moveClause r 15506 (sparseMask 0x1130413047204740476047a04d604d8057405760578057c05d808aa08ac08ae08b008b208bc08be08c008c209a009a209a409a809ac09ae09b009b209b409d00b150b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1120 r) rfl
  let h6 := pos h (eq1121 r) rfl
  let h7 := pos h (eq1122 r) rfl
  let h8 := pos h (eq570 r) rfl
  let h9 := pos h (eq571 r) rfl
  let h10 := pos h (eq572 r) rfl
  let h11 := pos h (eq574 r) rfl
  let h12 := pos h (eq1239 r) rfl
  let h13 := pos h (eq1240 r) rfl
  let h14 := pos h (eq1241 r) rfl
  let h15 := pos h (eq1242 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq699 r) rfl
  let h22 := pos h (eq700 r) rfl
  let h23 := pos h (eq701 r) rfl
  let h24 := pos h (eq703 r) rfl
  let h25 := pos h (eq1110 r) rfl
  let h26 := pos h (eq1111 r) rfl
  let h27 := pos h (eq1112 r) rfl
  let h28 := pos h (eq1113 r) rfl
  let h29 := pos h (eq1114 r) rfl
  let h30 := pos h (eq1233 r) rfl
  let h31 := pos h (eq1234 r) rfl
  let h32 := pos h (eq1235 r) rfl
  let h33 := pos h (eq1237 r) rfl
  fourTest r.q 4 8 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_10_up r 4 h4 h5 h6 h7)
    (cut4_3_10_8p r h8 h9 h10 h11)
    (cut4_10_z_up r 10 3 h12 h13 h14 h15 h16)
    (cut8_4_z_10p r 4 h17)
    (cut8_3_z_up r 4 8 h18 h19)
    (cut8_10_z_up r 4 3 h20)
    (cut3_4_8_10p r h21 h22 h23 h24)
    (cut3_8_z_up r 8 4 h25 h26 h27 h28 h29)
    (cut3_10_8_up r 3 h30 h31 h32 h33)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut10_3_z_up r 3 8)

theorem seed15507 (r : Model) : Yes (asgn r) (seeds 15507) :=
  moveClause r 15507 (sparseMask 0x10705900596059805c205c405c605d805da0615067c0682068406ac06ae06be06c007b1081408160818081a0826082a082c0848084a08bc08be08c208c408ce08d008d208d408ec08ee0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1120 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq831 r) rfl
  let h9 := pos h (eq834 r) rfl
  let h10 := pos h (eq835 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1036 r) rfl
  let h13 := pos h (eq1037 r) rfl
  let h14 := pos h (eq1038 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq713 r) rfl
  let h22 := pos h (eq716 r) rfl
  let h23 := pos h (eq717 r) rfl
  let h24 := pos h (eq1128 r) rfl
  let h25 := pos h (eq1129 r) rfl
  let h26 := pos h (eq1130 r) rfl
  let h27 := pos h (eq1131 r) rfl
  let h28 := pos h (eq1044 r) rfl
  let h29 := pos h (eq1046 r) rfl
  let h30 := pos h (eq1047 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq740 r) rfl
  let h34 := pos h (eq1143 r) rfl
  let h35 := pos h (eq1144 r) rfl
  let h36 := pos h (eq855 r) rfl
  let h37 := pos h (eq856 r) rfl
  fourTest r.q 4 8 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_7_up r 4 h4 h5 h6 h7)
    (cut4_5_7_8p r h8 h9 h10)
    (cut4_7_z_5p r 7 h11 h12 h13 h14)
    (cut8_4_z_up r 4 7 h15 h16)
    (cut8_5_z_up r 4 8 h17 h18)
    (cut8_7_z_up r 4 5 h19 h20)
    (cut5_4_8_7p r h21 h22 h23)
    (cut5_8_z_up r 8 4 h24 h25 h26 h27)
    (cut5_7_8_up r 5 h28 h29 h30)
    (cut7_4_z_up r 5 7 h31 h32 h33)
    (cut7_8_z_up r 5 4 h34 h35)
    (cut7_5_z_8p r 5 h36 h37)

theorem seed15508 (r : Model) : Yes (asgn r) (seeds 15508) :=
  moveClause r 15508 (sparseMask 0xff059205940596059805aa05ae05b005d805da0609067e06800682068406940698069a06be06c006f307540758075a0768076c076e078e079008be08c008c208c408d008d208d408de08e008e20b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq1120 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq939 r) rfl
  let h9 := pos h (eq941 r) rfl
  let h10 := pos h (eq942 r) rfl
  let h11 := pos h (eq832 r) rfl
  let h12 := pos h (eq833 r) rfl
  let h13 := pos h (eq834 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq726 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq843 r) rfl
  let h28 := pos h (eq845 r) rfl
  let h29 := pos h (eq846 r) rfl
  let h30 := pos h (eq714 r) rfl
  let h31 := pos h (eq715 r) rfl
  let h32 := pos h (eq716 r) rfl
  let h33 := pos h (eq717 r) rfl
  let h34 := pos h (eq1129 r) rfl
  let h35 := pos h (eq1130 r) rfl
  let h36 := pos h (eq1131 r) rfl
  let h37 := pos h (eq949 r) rfl
  let h38 := pos h (eq951 r) rfl
  let h39 := pos h (eq952 r) rfl
  fourTest r.q 4 8 6 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_8_5_up r 4 h4 h5 h6 h7)
    (cut4_6_5_8p r h8 h9 h10)
    (cut4_5_z_6p r 5 h11 h12 h13 h14)
    (cut8_4_z_up r 4 5 h15 h16)
    (cut8_6_z_up r 4 8 h17 h18)
    (cut8_5_z_up r 4 6 h19 h20)
    (cut6_4_8_up r 5 h21 h22 h23)
    (cut6_8_z_up r 8 4 h24 h25 h26)
    (cut6_5_8_up r 6 h27 h28 h29)
    (cut5_4_6_up r 5 h30 h31 h32 h33)
    (cut5_8_6_up r 4 h34 h35 h36)
    (cut5_6_z_8p r 6 h37 h38 h39)

theorem seed15509 (r : Model) : Yes (asgn r) (seeds 15509) :=
  moveClause r 15509 (sparseMask 0x10f05aa05b005da05ec06f307520754075a078e0790079e08bc08be08c008c408de08e008e208f60901094209460948094a095c0960096e0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1120 r) rfl
  let h6 := pos h (eq1121 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq938 r) rfl
  let h9 := pos h (eq939 r) rfl
  let h10 := pos h (eq942 r) rfl
  let h11 := pos h (eq1186 r) rfl
  let h12 := pos h (eq1188 r) rfl
  let h13 := pos h (eq1189 r) rfl
  let h14 := pos h (eq1190 r) rfl
  let h15 := pos h (eq750 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq1208 r) rfl
  let h19 := pos h (eq726 r) rfl
  let h20 := pos h (eq729 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1137 r) rfl
  let h23 := pos h (eq1138 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1201 r) rfl
  let h26 := pos h (eq759 r) rfl
  let h27 := pos h (eq1148 r) rfl
  let h28 := pos h (eq976 r) rfl
  fourTest r.q 4 8 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_9_up r 4 h4 h5 h6 h7)
    (cut4_6_9_8p r h8 h9 h10)
    (cut4_9_z_6p r 9 h11 h12 h13 h14)
    (cut8_4_z_9p r 4 h15)
    (cut8_6_z_up r 4 8 h16 h17)
    (cut8_9_z_up r 4 6 h18)
    (cut6_4_8_9p r h19 h20)
    (cut6_8_z_up r 8 4 h21 h22 h23)
    (cut6_9_8_up r 6 h24 h25)
    (cut9_4_z_up r 6 9 h26)
    (cut9_8_z_up r 6 4 h27)
    (cut9_6_z_up r 6 8 h28)

theorem seed15510 (r : Model) : Yes (asgn r) (seeds 15510) :=
  moveClause r 15510 (sparseMask 0xff059005940596059805c405c605d805da060f067c06800682068406ac06ae06be06c007bb08140818081a0826082a082c0848084a08be08c008c208c408ce08d208d408ec08ee0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq1120 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq1035 r) rfl
  let h9 := pos h (eq1037 r) rfl
  let h10 := pos h (eq1038 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq833 r) rfl
  let h13 := pos h (eq834 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq739 r) rfl
  let h22 := pos h (eq740 r) rfl
  let h23 := pos h (eq1143 r) rfl
  let h24 := pos h (eq1144 r) rfl
  let h25 := pos h (eq855 r) rfl
  let h26 := pos h (eq856 r) rfl
  let h27 := pos h (eq713 r) rfl
  let h28 := pos h (eq715 r) rfl
  let h29 := pos h (eq716 r) rfl
  let h30 := pos h (eq717 r) rfl
  let h31 := pos h (eq1128 r) rfl
  let h32 := pos h (eq1130 r) rfl
  let h33 := pos h (eq1131 r) rfl
  let h34 := pos h (eq1044 r) rfl
  let h35 := pos h (eq1046 r) rfl
  let h36 := pos h (eq1047 r) rfl
  fourTest r.q 4 8 7 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_8_5_up r 4 h4 h5 h6 h7)
    (cut4_7_5_8p r h8 h9 h10)
    (cut4_5_z_7p r 5 h11 h12 h13 h14)
    (cut8_4_z_up r 4 5 h15 h16)
    (cut8_7_z_up r 4 8 h17 h18)
    (cut8_5_z_up r 4 7 h19 h20)
    (cut7_4_8_up r 5 h21 h22)
    (cut7_8_z_up r 8 4 h23 h24)
    (cut7_5_8_up r 7 h25 h26)
    (cut5_4_7_up r 5 h27 h28 h29 h30)
    (cut5_8_7_up r 4 h31 h32 h33)
    (cut5_7_z_8p r 7 h34 h35 h36)

theorem seed15511 (r : Model) : Yes (asgn r) (seeds 15511) :=
  moveClause r 15511 (sparseMask 0x10305ac05ae05b005c405c605d805da06ed075207560758075a077e0780078e079007bb08120818081a083a083c0848084a08bc08c008c208c408e008e208ec08ee0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1037 r) rfl
  let h10 := pos h (eq1038 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq940 r) rfl
  let h13 := pos h (eq941 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq969 r) rfl
  let h21 := pos h (eq739 r) rfl
  let h22 := pos h (eq740 r) rfl
  let h23 := pos h (eq1143 r) rfl
  let h24 := pos h (eq1144 r) rfl
  let h25 := pos h (eq960 r) rfl
  let h26 := pos h (eq961 r) rfl
  let h27 := pos h (eq727 r) rfl
  let h28 := pos h (eq728 r) rfl
  let h29 := pos h (eq729 r) rfl
  let h30 := pos h (eq1137 r) rfl
  let h31 := pos h (eq1138 r) rfl
  let h32 := pos h (eq1054 r) rfl
  let h33 := pos h (eq1055 r) rfl
  fourTest r.q 4 8 7 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_8_6_up r 4 h4 h5 h6 h7)
    (cut4_7_6_8p r h8 h9 h10)
    (cut4_6_z_7p r 6 h11 h12 h13 h14)
    (cut8_4_z_up r 4 6 h15 h16)
    (cut8_7_z_up r 4 8 h17 h18)
    (cut8_6_z_up r 4 7 h19 h20)
    (cut7_4_8_up r 6 h21 h22)
    (cut7_8_z_up r 8 4 h23 h24)
    (cut7_6_8_up r 7 h25 h26)
    (cut6_4_7_up r 6 h27 h28 h29)
    (cut6_8_7_up r 4 h30 h31)
    (cut6_7_z_8p r 7 h32 h33)

theorem seed15512 (r : Model) : Yes (asgn r) (seeds 15512) :=
  moveClause r 15512 (sparseMask 0xff059005920594059805d805da05ec061b067c067e0680068406c006d008be08c008c208c408ce08d008d408f6090909440946094a095009520956096e0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq1120 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq1187 r) rfl
  let h9 := pos h (eq1188 r) rfl
  let h10 := pos h (eq1190 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq832 r) rfl
  let h13 := pos h (eq833 r) rfl
  let h14 := pos h (eq835 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1148 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq713 r) rfl
  let h23 := pos h (eq714 r) rfl
  let h24 := pos h (eq715 r) rfl
  let h25 := pos h (eq717 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1131 r) rfl
  let h29 := pos h (eq1193 r) rfl
  let h30 := pos h (eq1194 r) rfl
  let h31 := pos h (eq1196 r) rfl
  fourTest r.q 4 8 9 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_8_5_up r 4 h4 h5 h6 h7)
    (cut4_9_5_8p r h8 h9 h10)
    (cut4_5_z_9p r 5 h11 h12 h13 h14)
    (cut8_4_z_up r 4 5 h15 h16)
    (cut8_9_z_up r 4 8 h17)
    (cut8_5_z_9p r 4 h18)
    (cut9_4_z_up r 8 5 h19)
    (cut9_8_z_up r 8 4 h20)
    (cut9_5_z_up r 8 9 h21)
    (cut5_4_9_up r 5 h22 h23 h24 h25)
    (cut5_8_9_up r 4 h26 h27 h28)
    (cut5_9_z_8p r 9 h29 h30 h31)

theorem seed15513 (r : Model) : Yes (asgn r) (seeds 15513) :=
  moveClause r 15513 (sparseMask 0x10305aa05ac05b005d805da05ec06f9075207540756075a0790079e08bc08c008c208c408de08e208f6090909420946094a095c0960096e0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq1186 r) rfl
  let h9 := pos h (eq1188 r) rfl
  let h10 := pos h (eq1190 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq940 r) rfl
  let h14 := pos h (eq942 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1148 r) rfl
  let h21 := pos h (eq976 r) rfl
  let h22 := pos h (eq726 r) rfl
  let h23 := pos h (eq727 r) rfl
  let h24 := pos h (eq729 r) rfl
  let h25 := pos h (eq1136 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq1199 r) rfl
  let h28 := pos h (eq1201 r) rfl
  fourTest r.q 4 8 9 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_8_6_up r 4 h4 h5 h6 h7)
    (cut4_9_6_8p r h8 h9 h10)
    (cut4_6_z_9p r 6 h11 h12 h13 h14)
    (cut8_4_z_up r 4 6 h15 h16)
    (cut8_9_z_up r 4 8 h17)
    (cut8_6_z_9p r 4 h18)
    (cut9_4_z_up r 8 6 h19)
    (cut9_8_z_up r 8 4 h20)
    (cut9_6_z_up r 8 9 h21)
    (cut6_4_9_up r 6 h22 h23 h24)
    (cut6_8_9_up r 4 h25 h26)
    (cut6_9_z_8p r 9 h27 h28)

theorem seed15514 (r : Model) : Yes (asgn r) (seeds 15514) :=
  moveClause r 15514 (sparseMask 0x10705c205c605d805da05ec07c1081208140816081a084a085608bc08be08c208c408ee08f6090909420944094a0968096e0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1120 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq1186 r) rfl
  let h9 := pos h (eq1187 r) rfl
  let h10 := pos h (eq1190 r) rfl
  let h11 := pos h (eq1034 r) rfl
  let h12 := pos h (eq1035 r) rfl
  let h13 := pos h (eq1036 r) rfl
  let h14 := pos h (eq1038 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1148 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq738 r) rfl
  let h23 := pos h (eq740 r) rfl
  let h24 := pos h (eq1144 r) rfl
  let h25 := pos h (eq1205 r) rfl
  fourTest r.q 4 8 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_8_7_up r 4 h4 h5 h6 h7)
    (cut4_9_7_8p r h8 h9 h10)
    (cut4_7_z_9p r 7 h11 h12 h13 h14)
    (cut8_4_z_up r 4 7 h15 h16)
    (cut8_9_z_up r 4 8 h17)
    (cut8_7_z_9p r 4 h18)
    (cut9_4_z_up r 8 7 h19)
    (cut9_8_z_up r 8 4 h20)
    (cut9_7_z_up r 8 9 h21)
    (cut7_4_9_up r 7 h22 h23)
    (cut7_8_9_up r 4 h24)
    (cut7_9_z_8p r 9 h25)

theorem seed15515 (r : Model) : Yes (asgn r) (seeds 15515) :=
  moveClause r 15515 (sparseMask 0x11305d808bc08be08c008c208f60909094209440946096e098109ac09ae09b009b20b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1120 r) rfl
  let h6 := pos h (eq1121 r) rfl
  let h7 := pos h (eq1122 r) rfl
  let h8 := pos h (eq1186 r) rfl
  let h9 := pos h (eq1187 r) rfl
  let h10 := pos h (eq1188 r) rfl
  let h11 := pos h (eq1239 r) rfl
  let h12 := pos h (eq1240 r) rfl
  let h13 := pos h (eq1241 r) rfl
  let h14 := pos h (eq1242 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1148 r) rfl
  fourTest r.q 4 8 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_8_10_up r 4 h4 h5 h6 h7)
    (cut4_9_10_8p r h8 h9 h10)
    (cut4_10_z_9p r 10 h11 h12 h13 h14)
    (cut8_4_z_10p r 4 h15)
    (cut8_9_z_up r 4 8 h16)
    (cut8_10_z_9p r 4)
    (cut9_4_z_10p r 8)
    (cut9_8_z_up r 8 4 h17)
    (cut9_10_z_up r 8 9)
    (cut10_4_z_up r 9 10)
    (cut10_8_z_up r 9 4)
    (cut10_9_z_up r 9 8)

theorem seed15516 (r : Model) : Yes (asgn r) (seeds 15516) :=
  moveClause r 15516 (sparseMask 0xff059005920594059605d805da0621067c067e0680068206be08be08c008c208c408ce08d008d2097d09ae09b009b409b809ba09be09d00b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq1120 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq1240 r) rfl
  let h9 := pos h (eq1241 r) rfl
  let h10 := pos h (eq1243 r) rfl
  let h11 := pos h (eq831 r) rfl
  let h12 := pos h (eq832 r) rfl
  let h13 := pos h (eq833 r) rfl
  let h14 := pos h (eq834 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq1257 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq713 r) rfl
  let h20 := pos h (eq714 r) rfl
  let h21 := pos h (eq715 r) rfl
  let h22 := pos h (eq716 r) rfl
  let h23 := pos h (eq1128 r) rfl
  let h24 := pos h (eq1129 r) rfl
  let h25 := pos h (eq1130 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1248 r) rfl
  fourTest r.q 4 8 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_8_5_up r 4 h4 h5 h6 h7)
    (cut4_10_5_8p r h8 h9 h10)
    (cut4_5_z_10p r 5 h11 h12 h13 h14)
    (cut8_4_z_up r 4 5 h15 h16)
    (cut8_10_z_up r 4 8 h17)
    (cut8_5_z_10p r 4 h18)
    (cut10_4_z_up r 8 5)
    (cut10_8_z_up r 8 4)
    (cut10_5_z_up r 8 10)
    (cut5_4_10_up r 5 h19 h20 h21 h22)
    (cut5_8_10_up r 4 h23 h24 h25)
    (cut5_10_z_8p r 10 h26 h27 h28)

theorem seed15517 (r : Model) : Yes (asgn r) (seeds 15517) :=
  moveClause r 15517 (sparseMask 0x10305aa05ac05ae05d805da06ff0752075407560758078e08bc08c008c208c408de08e0097d09ac09b009b409c209c609d00b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1121 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq1239 r) rfl
  let h9 := pos h (eq1241 r) rfl
  let h10 := pos h (eq1243 r) rfl
  let h11 := pos h (eq938 r) rfl
  let h12 := pos h (eq939 r) rfl
  let h13 := pos h (eq940 r) rfl
  let h14 := pos h (eq941 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq1257 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq726 r) rfl
  let h20 := pos h (eq727 r) rfl
  let h21 := pos h (eq728 r) rfl
  let h22 := pos h (eq1136 r) rfl
  let h23 := pos h (eq1137 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1252 r) rfl
  fourTest r.q 4 8 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_8_6_up r 4 h4 h5 h6 h7)
    (cut4_10_6_8p r h8 h9 h10)
    (cut4_6_z_10p r 6 h11 h12 h13 h14)
    (cut8_4_z_up r 4 6 h15 h16)
    (cut8_10_z_up r 4 8 h17)
    (cut8_6_z_10p r 4 h18)
    (cut10_4_z_up r 8 6)
    (cut10_8_z_up r 8 4)
    (cut10_6_z_up r 8 10)
    (cut6_4_10_up r 6 h19 h20 h21)
    (cut6_8_10_up r 4 h22 h23)
    (cut6_10_z_8p r 10 h24 h25)

theorem seed15518 (r : Model) : Yes (asgn r) (seeds 15518) :=
  moveClause r 15518 (sparseMask 0x10705c205c405d805da07c70812081408160818084808bc08be08c208c408ec097d09ac09ae09b409cc09d00b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1120 r) rfl
  let h6 := pos h (eq1122 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq1239 r) rfl
  let h9 := pos h (eq1240 r) rfl
  let h10 := pos h (eq1243 r) rfl
  let h11 := pos h (eq1034 r) rfl
  let h12 := pos h (eq1035 r) rfl
  let h13 := pos h (eq1036 r) rfl
  let h14 := pos h (eq1037 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq1257 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq738 r) rfl
  let h20 := pos h (eq739 r) rfl
  let h21 := pos h (eq1143 r) rfl
  let h22 := pos h (eq1255 r) rfl
  fourTest r.q 4 8 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_8_7_up r 4 h4 h5 h6 h7)
    (cut4_10_7_8p r h8 h9 h10)
    (cut4_7_z_10p r 7 h11 h12 h13 h14)
    (cut8_4_z_up r 4 7 h15 h16)
    (cut8_10_z_up r 4 8 h17)
    (cut8_7_z_10p r 4 h18)
    (cut10_4_z_up r 8 7)
    (cut10_8_z_up r 8 4)
    (cut10_7_z_up r 8 10)
    (cut7_4_10_up r 7 h19 h20)
    (cut7_8_10_up r 4 h21)
    (cut7_10_z_8p r 10 h22)

theorem seed15519 (r : Model) : Yes (asgn r) (seeds 15519) :=
  moveClause r 15519 (sparseMask 0x10f05da08bc08be08c008c4090f0942094409460948097d09ac09ae09b009d00b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq1119 r) rfl
  let h5 := pos h (eq1120 r) rfl
  let h6 := pos h (eq1121 r) rfl
  let h7 := pos h (eq1123 r) rfl
  let h8 := pos h (eq1239 r) rfl
  let h9 := pos h (eq1240 r) rfl
  let h10 := pos h (eq1241 r) rfl
  let h11 := pos h (eq1186 r) rfl
  let h12 := pos h (eq1187 r) rfl
  let h13 := pos h (eq1188 r) rfl
  let h14 := pos h (eq1189 r) rfl
  let h15 := pos h (eq750 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fourTest r.q 4 8 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_8_9_up r 4 h4 h5 h6 h7)
    (cut4_10_9_8p r h8 h9 h10)
    (cut4_9_z_10p r 9 h11 h12 h13 h14)
    (cut8_4_z_9p r 4 h15)
    (cut8_10_z_up r 4 8 h16)
    (cut8_9_z_10p r 4)
    (cut10_4_z_up r 8 9)
    (cut10_8_z_up r 8 4)
    (cut10_9_z_up r 8 10)
    (cut9_4_10_up r 9)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)

end ElevenFiveSAT
