import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed16000 (r : Model) : Yes (asgn r) (seeds 16000) :=
  moveClause r 16000 (sparseMask 0x4700c800cc00d400d800dc01860187018e01c00404040a0416041c042204c004c404ea07b407b807be07ca07fe080008020806085609000904090c0912093409360938093a093c096609680ac10b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq196 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq609 r) rfl
  let h7 := pos h (eq611 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq992 r) rfl
  let h13 := pos h (eq998 r) rfl
  let h14 := pos h (eq515 r) rfl
  let h15 := pos h (eq518 r) rfl
  let h16 := pos h (eq524 r) rfl
  let h17 := pos h (eq527 r) rfl
  let h18 := pos h (eq530 r) rfl
  let h19 := pos h (eq1153 r) rfl
  let h20 := pos h (eq1155 r) rfl
  let h21 := pos h (eq1159 r) rfl
  let h22 := pos h (eq1162 r) rfl
  let h23 := pos h (eq1024 r) rfl
  let h24 := pos h (eq1025 r) rfl
  let h25 := pos h (eq1026 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq101 r) rfl
  let h28 := pos h (eq103 r) rfl
  let h29 := pos h (eq107 r) rfl
  let h30 := pos h (eq109 r) rfl
  let h31 := pos h (eq111 r) rfl
  let h32 := pos h (eq1179 r) rfl
  let h33 := pos h (eq1180 r) rfl
  let h34 := pos h (eq1181 r) rfl
  let h35 := pos h (eq1182 r) rfl
  let h36 := pos h (eq1183 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq225 r) rfl
  let h39 := pos h (eq630 r) rfl
  fourTest r.q 7 0 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_9_up r 7 h4 h5)
    (cut7_3_9_up r 0 h6 h7)
    (cut7_9_z_up r 9 3 h8 h9)
    (cut0_7_z_9p r 7 h10 h11 h12 h13)
    (cut0_3_7_up r 0 h14 h15 h16 h17 h18)
    (cut0_9_7_up r 3 h19 h20 h21 h22)
    (cut3_7_z_9p r 0 h23 h24 h25 h26)
    (cut3_0_z_7p r 0 h27 h28 h29 h30 h31)
    (cut3_9_z_up r 0 3 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 3 9 h37)
    (cut9_0_z_up r 3 7 h38)
    (cut9_3_z_up r 3 0 h39)

theorem seed16001 (r : Model) : Yes (asgn r) (seeds 16001) :=
  moveClause r 16001 (sparseMask 0x4700c800cc00d400d800dc0186018a018b0404040a0416041c042204c004c207b407b807be07c407fe080008020804097409780980098409a009a209a409a609a809ca09cc0ac10b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq196 r) rfl
  let h5 := pos h (eq198 r) rfl
  let h6 := pos h (eq609 r) rfl
  let h7 := pos h (eq610 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq992 r) rfl
  let h13 := pos h (eq995 r) rfl
  let h14 := pos h (eq515 r) rfl
  let h15 := pos h (eq518 r) rfl
  let h16 := pos h (eq524 r) rfl
  let h17 := pos h (eq527 r) rfl
  let h18 := pos h (eq530 r) rfl
  let h19 := pos h (eq1211 r) rfl
  let h20 := pos h (eq1213 r) rfl
  let h21 := pos h (eq1217 r) rfl
  let h22 := pos h (eq1219 r) rfl
  let h23 := pos h (eq1024 r) rfl
  let h24 := pos h (eq1025 r) rfl
  let h25 := pos h (eq1026 r) rfl
  let h26 := pos h (eq1027 r) rfl
  let h27 := pos h (eq101 r) rfl
  let h28 := pos h (eq103 r) rfl
  let h29 := pos h (eq107 r) rfl
  let h30 := pos h (eq109 r) rfl
  let h31 := pos h (eq111 r) rfl
  let h32 := pos h (eq1233 r) rfl
  let h33 := pos h (eq1234 r) rfl
  let h34 := pos h (eq1235 r) rfl
  let h35 := pos h (eq1236 r) rfl
  let h36 := pos h (eq1237 r) rfl
  fourTest r.q 7 0 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_10_up r 7 h4 h5)
    (cut7_3_10_up r 0 h6 h7)
    (cut7_10_z_up r 10 3 h8 h9)
    (cut0_7_z_10p r 7 h10 h11 h12 h13)
    (cut0_3_7_up r 0 h14 h15 h16 h17 h18)
    (cut0_10_7_up r 3 h19 h20 h21 h22)
    (cut3_7_z_10p r 0 h23 h24 h25 h26)
    (cut3_0_z_7p r 0 h27 h28 h29 h30 h31)
    (cut3_10_z_up r 0 3 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 3 10)
    (cut10_0_z_up r 3 7)
    (cut10_3_z_up r 3 0)

theorem seed16002 (r : Model) : Yes (asgn r) (seeds 16002) :=
  moveClause r 16002 (sparseMask 0x4701020106010e011201160183018a018e01a601aa050c0512051e0524052a05c405c605d805da07b407b807c407ca081208140818081a0848084a0868086c0876087c08bc08be08c008c208c408ec08ee0b230b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq198 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq739 r) rfl
  let h7 := pos h (eq740 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq995 r) rfl
  let h13 := pos h (eq998 r) rfl
  let h14 := pos h (eq647 r) rfl
  let h15 := pos h (eq650 r) rfl
  let h16 := pos h (eq656 r) rfl
  let h17 := pos h (eq659 r) rfl
  let h18 := pos h (eq662 r) rfl
  let h19 := pos h (eq1077 r) rfl
  let h20 := pos h (eq1079 r) rfl
  let h21 := pos h (eq1084 r) rfl
  let h22 := pos h (eq1087 r) rfl
  let h23 := pos h (eq1034 r) rfl
  let h24 := pos h (eq1035 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq130 r) rfl
  let h28 := pos h (eq132 r) rfl
  let h29 := pos h (eq136 r) rfl
  let h30 := pos h (eq138 r) rfl
  let h31 := pos h (eq140 r) rfl
  let h32 := pos h (eq1119 r) rfl
  let h33 := pos h (eq1120 r) rfl
  let h34 := pos h (eq1121 r) rfl
  let h35 := pos h (eq1122 r) rfl
  let h36 := pos h (eq1123 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq212 r) rfl
  let h40 := pos h (eq214 r) rfl
  let h41 := pos h (eq749 r) rfl
  let h42 := pos h (eq750 r) rfl
  fourTest r.q 7 0 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_8_up r 7 h4 h5)
    (cut7_4_8_up r 0 h6 h7)
    (cut7_8_z_up r 8 4 h8 h9)
    (cut0_7_z_8p r 7 h10 h11 h12 h13)
    (cut0_4_7_up r 0 h14 h15 h16 h17 h18)
    (cut0_8_7_up r 4 h19 h20 h21 h22)
    (cut4_7_z_8p r 0 h23 h24 h25 h26)
    (cut4_0_z_7p r 0 h27 h28 h29 h30 h31)
    (cut4_8_z_up r 0 4 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 4 8 h37 h38)
    (cut8_0_z_up r 4 7 h39 h40)
    (cut8_4_z_up r 4 0 h41 h42)

theorem seed16003 (r : Model) : Yes (asgn r) (seeds 16003) :=
  moveClause r 16003 (sparseMask 0x4701020106010e0112011601860187018e01c0050c0512051e0524052a05c205c605ec07b407b807be07ca081208140816081a085609000904090c09120942094409460948094a096609680b230b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq196 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq738 r) rfl
  let h7 := pos h (eq740 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq992 r) rfl
  let h13 := pos h (eq998 r) rfl
  let h14 := pos h (eq647 r) rfl
  let h15 := pos h (eq650 r) rfl
  let h16 := pos h (eq656 r) rfl
  let h17 := pos h (eq659 r) rfl
  let h18 := pos h (eq662 r) rfl
  let h19 := pos h (eq1153 r) rfl
  let h20 := pos h (eq1155 r) rfl
  let h21 := pos h (eq1159 r) rfl
  let h22 := pos h (eq1162 r) rfl
  let h23 := pos h (eq1034 r) rfl
  let h24 := pos h (eq1035 r) rfl
  let h25 := pos h (eq1036 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq130 r) rfl
  let h28 := pos h (eq132 r) rfl
  let h29 := pos h (eq136 r) rfl
  let h30 := pos h (eq138 r) rfl
  let h31 := pos h (eq140 r) rfl
  let h32 := pos h (eq1186 r) rfl
  let h33 := pos h (eq1187 r) rfl
  let h34 := pos h (eq1188 r) rfl
  let h35 := pos h (eq1189 r) rfl
  let h36 := pos h (eq1190 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq225 r) rfl
  let h39 := pos h (eq759 r) rfl
  fourTest r.q 7 0 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_9_up r 7 h4 h5)
    (cut7_4_9_up r 0 h6 h7)
    (cut7_9_z_up r 9 4 h8 h9)
    (cut0_7_z_9p r 7 h10 h11 h12 h13)
    (cut0_4_7_up r 0 h14 h15 h16 h17 h18)
    (cut0_9_7_up r 4 h19 h20 h21 h22)
    (cut4_7_z_9p r 0 h23 h24 h25 h26)
    (cut4_0_z_7p r 0 h27 h28 h29 h30 h31)
    (cut4_9_z_up r 0 4 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 4 9 h37)
    (cut9_0_z_up r 4 7 h38)
    (cut9_4_z_up r 4 0 h39)

theorem seed16004 (r : Model) : Yes (asgn r) (seeds 16004) :=
  moveClause r 16004 (sparseMask 0x4701020106010e011201160186018a018b050c0512051e0524052a05c205c407b407b807be07c40812081408160818097409780980098409ac09ae09b009b209b409ca09cc0b230b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq196 r) rfl
  let h5 := pos h (eq198 r) rfl
  let h6 := pos h (eq738 r) rfl
  let h7 := pos h (eq739 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq992 r) rfl
  let h13 := pos h (eq995 r) rfl
  let h14 := pos h (eq647 r) rfl
  let h15 := pos h (eq650 r) rfl
  let h16 := pos h (eq656 r) rfl
  let h17 := pos h (eq659 r) rfl
  let h18 := pos h (eq662 r) rfl
  let h19 := pos h (eq1211 r) rfl
  let h20 := pos h (eq1213 r) rfl
  let h21 := pos h (eq1217 r) rfl
  let h22 := pos h (eq1219 r) rfl
  let h23 := pos h (eq1034 r) rfl
  let h24 := pos h (eq1035 r) rfl
  let h25 := pos h (eq1036 r) rfl
  let h26 := pos h (eq1037 r) rfl
  let h27 := pos h (eq130 r) rfl
  let h28 := pos h (eq132 r) rfl
  let h29 := pos h (eq136 r) rfl
  let h30 := pos h (eq138 r) rfl
  let h31 := pos h (eq140 r) rfl
  let h32 := pos h (eq1239 r) rfl
  let h33 := pos h (eq1240 r) rfl
  let h34 := pos h (eq1241 r) rfl
  let h35 := pos h (eq1242 r) rfl
  let h36 := pos h (eq1243 r) rfl
  fourTest r.q 7 0 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_10_up r 7 h4 h5)
    (cut7_4_10_up r 0 h6 h7)
    (cut7_10_z_up r 10 4 h8 h9)
    (cut0_7_z_10p r 7 h10 h11 h12 h13)
    (cut0_4_7_up r 0 h14 h15 h16 h17 h18)
    (cut0_10_7_up r 4 h19 h20 h21 h22)
    (cut4_7_z_10p r 0 h23 h24 h25 h26)
    (cut4_0_z_7p r 0 h27 h28 h29 h30 h31)
    (cut4_10_z_up r 0 4 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 4 10)
    (cut10_0_z_up r 4 7)
    (cut10_4_z_up r 4 0)

theorem seed16005 (r : Model) : Yes (asgn r) (seeds 16005) :=
  moveClause r 16005 (sparseMask 0x470134013c014001440183018a018e01a601aa060c0618061e062406ac06ae06be06c007b407b807c407ca0826082a082c0848084a0865086c0876087c08ce08d008d208d408ec08ee0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq198 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq855 r) rfl
  let h7 := pos h (eq856 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq995 r) rfl
  let h13 := pos h (eq998 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq781 r) rfl
  let h16 := pos h (eq784 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq1079 r) rfl
  let h19 := pos h (eq1084 r) rfl
  let h20 := pos h (eq1087 r) rfl
  let h21 := pos h (eq1044 r) rfl
  let h22 := pos h (eq1046 r) rfl
  let h23 := pos h (eq1047 r) rfl
  let h24 := pos h (eq155 r) rfl
  let h25 := pos h (eq159 r) rfl
  let h26 := pos h (eq161 r) rfl
  let h27 := pos h (eq163 r) rfl
  let h28 := pos h (eq1128 r) rfl
  let h29 := pos h (eq1129 r) rfl
  let h30 := pos h (eq1130 r) rfl
  let h31 := pos h (eq1131 r) rfl
  let h32 := pos h (eq1061 r) rfl
  let h33 := pos h (eq1062 r) rfl
  let h34 := pos h (eq212 r) rfl
  let h35 := pos h (eq214 r) rfl
  let h36 := pos h (eq864 r) rfl
  let h37 := pos h (eq865 r) rfl
  fourTest r.q 7 0 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_8_up r 7 h4 h5)
    (cut7_5_8_up r 0 h6 h7)
    (cut7_8_z_up r 8 5 h8 h9)
    (cut0_7_z_8p r 7 h10 h11 h12 h13)
    (cut0_5_7_up r 0 h14 h15 h16 h17)
    (cut0_8_7_5p r h18 h19 h20)
    (cut5_7_z_8p r 0 h21 h22 h23)
    (cut5_0_z_7p r 0 h24 h25 h26 h27)
    (cut5_8_z_up r 0 5 h28 h29 h30 h31)
    (cut8_7_z_up r 5 8 h32 h33)
    (cut8_0_z_up r 5 7 h34 h35)
    (cut8_5_z_up r 5 0 h36 h37)

theorem seed16006 (r : Model) : Yes (asgn r) (seeds 16006) :=
  moveClause r 16006 (sparseMask 0x470134013c0140014401860187018e01c0060c0618061e062406aa06ae06d007b407b807be07ca08260828082c085608fd0904090c09120950095209540956096609680b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq196 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq854 r) rfl
  let h7 := pos h (eq856 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq992 r) rfl
  let h13 := pos h (eq998 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq781 r) rfl
  let h16 := pos h (eq784 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq1155 r) rfl
  let h19 := pos h (eq1159 r) rfl
  let h20 := pos h (eq1162 r) rfl
  let h21 := pos h (eq1044 r) rfl
  let h22 := pos h (eq1045 r) rfl
  let h23 := pos h (eq1047 r) rfl
  let h24 := pos h (eq155 r) rfl
  let h25 := pos h (eq159 r) rfl
  let h26 := pos h (eq161 r) rfl
  let h27 := pos h (eq163 r) rfl
  let h28 := pos h (eq1193 r) rfl
  let h29 := pos h (eq1194 r) rfl
  let h30 := pos h (eq1195 r) rfl
  let h31 := pos h (eq1196 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq225 r) rfl
  let h34 := pos h (eq873 r) rfl
  fourTest r.q 7 0 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_9_up r 7 h4 h5)
    (cut7_5_9_up r 0 h6 h7)
    (cut7_9_z_up r 9 5 h8 h9)
    (cut0_7_z_9p r 7 h10 h11 h12 h13)
    (cut0_5_7_up r 0 h14 h15 h16 h17)
    (cut0_9_7_5p r h18 h19 h20)
    (cut5_7_z_9p r 0 h21 h22 h23)
    (cut5_0_z_7p r 0 h24 h25 h26 h27)
    (cut5_9_z_up r 0 5 h28 h29 h30 h31)
    (cut9_7_z_up r 5 9 h32)
    (cut9_0_z_up r 5 7 h33)
    (cut9_5_z_up r 5 0 h34)

theorem seed16007 (r : Model) : Yes (asgn r) (seeds 16007) :=
  moveClause r 16007 (sparseMask 0x470134013c014001440186018a018b060c0618061e062406aa06ac07b407b807be07c408260828082a097109780980098409b809ba09bc09be09ca09cc0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq196 r) rfl
  let h5 := pos h (eq198 r) rfl
  let h6 := pos h (eq854 r) rfl
  let h7 := pos h (eq855 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq992 r) rfl
  let h13 := pos h (eq995 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq781 r) rfl
  let h16 := pos h (eq784 r) rfl
  let h17 := pos h (eq787 r) rfl
  let h18 := pos h (eq1213 r) rfl
  let h19 := pos h (eq1217 r) rfl
  let h20 := pos h (eq1219 r) rfl
  let h21 := pos h (eq1044 r) rfl
  let h22 := pos h (eq1045 r) rfl
  let h23 := pos h (eq1046 r) rfl
  let h24 := pos h (eq155 r) rfl
  let h25 := pos h (eq159 r) rfl
  let h26 := pos h (eq161 r) rfl
  let h27 := pos h (eq163 r) rfl
  let h28 := pos h (eq1245 r) rfl
  let h29 := pos h (eq1246 r) rfl
  let h30 := pos h (eq1247 r) rfl
  let h31 := pos h (eq1248 r) rfl
  fourTest r.q 7 0 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_10_up r 7 h4 h5)
    (cut7_5_10_up r 0 h6 h7)
    (cut7_10_z_up r 10 5 h8 h9)
    (cut0_7_z_10p r 7 h10 h11 h12 h13)
    (cut0_5_7_up r 0 h14 h15 h16 h17)
    (cut0_10_7_5p r h18 h19 h20)
    (cut5_7_z_10p r 0 h21 h22 h23)
    (cut5_0_z_7p r 0 h24 h25 h26 h27)
    (cut5_10_z_up r 0 5 h28 h29 h30 h31)
    (cut10_7_z_up r 5 10)
    (cut10_0_z_up r 5 7)
    (cut10_5_z_up r 5 0)

theorem seed16008 (r : Model) : Yes (asgn r) (seeds 16008) :=
  moveClause r 16008 (sparseMask 0x4701640168016c0183018a018e01a601aa06ea06f606fc0702077e0780078e079007b407b807c407ca083a083c0848084a086808690876087c08de08e008e208ec08ee0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq198 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq960 r) rfl
  let h7 := pos h (eq961 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq995 r) rfl
  let h13 := pos h (eq998 r) rfl
  let h14 := pos h (eq886 r) rfl
  let h15 := pos h (eq892 r) rfl
  let h16 := pos h (eq895 r) rfl
  let h17 := pos h (eq898 r) rfl
  let h18 := pos h (eq1077 r) rfl
  let h19 := pos h (eq1084 r) rfl
  let h20 := pos h (eq1087 r) rfl
  let h21 := pos h (eq1054 r) rfl
  let h22 := pos h (eq1055 r) rfl
  let h23 := pos h (eq179 r) rfl
  let h24 := pos h (eq181 r) rfl
  let h25 := pos h (eq183 r) rfl
  let h26 := pos h (eq1136 r) rfl
  let h27 := pos h (eq1137 r) rfl
  let h28 := pos h (eq1138 r) rfl
  let h29 := pos h (eq1061 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq212 r) rfl
  let h32 := pos h (eq214 r) rfl
  let h33 := pos h (eq968 r) rfl
  let h34 := pos h (eq969 r) rfl
  fourTest r.q 7 0 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_8_up r 7 h4 h5)
    (cut7_6_8_up r 0 h6 h7)
    (cut7_8_z_up r 8 6 h8 h9)
    (cut0_7_z_8p r 7 h10 h11 h12 h13)
    (cut0_6_7_up r 0 h14 h15 h16 h17)
    (cut0_8_7_6p r h18 h19 h20)
    (cut6_7_z_8p r 0 h21 h22)
    (cut6_0_z_7p r 0 h23 h24 h25)
    (cut6_8_z_up r 0 6 h26 h27 h28)
    (cut8_7_z_up r 6 8 h29 h30)
    (cut8_0_z_up r 6 7 h31 h32)
    (cut8_6_z_up r 6 0 h33 h34)

theorem seed16009 (r : Model) : Yes (asgn r) (seeds 16009) :=
  moveClause r 16009 (sparseMask 0x4701640168016c01860187018e01c006ea06f606fc0702077c0780079e07b407b807be07ca0838083c085609000901090c0912095c095e0960096609680bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq196 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq959 r) rfl
  let h7 := pos h (eq961 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq992 r) rfl
  let h13 := pos h (eq998 r) rfl
  let h14 := pos h (eq886 r) rfl
  let h15 := pos h (eq892 r) rfl
  let h16 := pos h (eq895 r) rfl
  let h17 := pos h (eq898 r) rfl
  let h18 := pos h (eq1153 r) rfl
  let h19 := pos h (eq1159 r) rfl
  let h20 := pos h (eq1162 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1055 r) rfl
  let h23 := pos h (eq179 r) rfl
  let h24 := pos h (eq181 r) rfl
  let h25 := pos h (eq183 r) rfl
  let h26 := pos h (eq1199 r) rfl
  let h27 := pos h (eq1200 r) rfl
  let h28 := pos h (eq1201 r) rfl
  let h29 := pos h (eq1068 r) rfl
  let h30 := pos h (eq225 r) rfl
  let h31 := pos h (eq976 r) rfl
  fourTest r.q 7 0 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_9_up r 7 h4 h5)
    (cut7_6_9_up r 0 h6 h7)
    (cut7_9_z_up r 9 6 h8 h9)
    (cut0_7_z_9p r 7 h10 h11 h12 h13)
    (cut0_6_7_up r 0 h14 h15 h16 h17)
    (cut0_9_7_6p r h18 h19 h20)
    (cut6_7_z_9p r 0 h21 h22)
    (cut6_0_z_7p r 0 h23 h24 h25)
    (cut6_9_z_up r 0 6 h26 h27 h28)
    (cut9_7_z_up r 6 9 h29)
    (cut9_0_z_up r 6 7 h30)
    (cut9_6_z_up r 6 0 h31)

theorem seed16010 (r : Model) : Yes (asgn r) (seeds 16010) :=
  moveClause r 16010 (sparseMask 0x4701640168016c0186018a018b06ea06f606fc0702077c077e07b407b807be07c40838083a097409750980098409c209c409c609ca09cc0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq196 r) rfl
  let h5 := pos h (eq198 r) rfl
  let h6 := pos h (eq959 r) rfl
  let h7 := pos h (eq960 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq987 r) rfl
  let h11 := pos h (eq989 r) rfl
  let h12 := pos h (eq992 r) rfl
  let h13 := pos h (eq995 r) rfl
  let h14 := pos h (eq886 r) rfl
  let h15 := pos h (eq892 r) rfl
  let h16 := pos h (eq895 r) rfl
  let h17 := pos h (eq898 r) rfl
  let h18 := pos h (eq1211 r) rfl
  let h19 := pos h (eq1217 r) rfl
  let h20 := pos h (eq1219 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1054 r) rfl
  let h23 := pos h (eq179 r) rfl
  let h24 := pos h (eq181 r) rfl
  let h25 := pos h (eq183 r) rfl
  let h26 := pos h (eq1250 r) rfl
  let h27 := pos h (eq1251 r) rfl
  let h28 := pos h (eq1252 r) rfl
  fourTest r.q 7 0 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_10_up r 7 h4 h5)
    (cut7_6_10_up r 0 h6 h7)
    (cut7_10_z_up r 10 6 h8 h9)
    (cut0_7_z_10p r 7 h10 h11 h12 h13)
    (cut0_6_7_up r 0 h14 h15 h16 h17)
    (cut0_10_7_6p r h18 h19 h20)
    (cut6_7_z_10p r 0 h21 h22)
    (cut6_0_z_7p r 0 h23 h24 h25)
    (cut6_10_z_up r 0 6 h26 h27 h28)
    (cut10_7_z_up r 6 10)
    (cut10_0_z_up r 6 7)
    (cut10_6_z_up r 6 0)

theorem seed16011 (r : Model) : Yes (asgn r) (seeds 16011) :=
  moveClause r 16011 (sparseMask 0x4701860187018e01a601aa01c007b407b807be07ca084a08560868086c0876087c08ee08f609000904090909120968096e0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq196 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq1144 r) rfl
  let h7 := pos h (eq1205 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq989 r) rfl
  let h10 := pos h (eq992 r) rfl
  let h11 := pos h (eq998 r) rfl
  let h12 := pos h (eq1077 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1084 r) rfl
  let h15 := pos h (eq1087 r) rfl
  let h16 := pos h (eq1153 r) rfl
  let h17 := pos h (eq1155 r) rfl
  let h18 := pos h (eq1162 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq212 r) rfl
  let h21 := pos h (eq214 r) rfl
  let h22 := pos h (eq1208 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq225 r) rfl
  let h25 := pos h (eq1148 r) rfl
  fourTest r.q 7 0 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_9_up r 7 h4 h5)
    (cut7_8_9_up r 0 h6)
    (cut7_9_z_8p r 9 h7)
    (cut0_7_z_9p r 7 h8 h9 h10 h11)
    (cut0_8_7_up r 0 h12 h13 h14 h15)
    (cut0_9_7_8p r h16 h17 h18)
    (cut8_7_z_9p r 0 h19)
    (cut8_0_z_up r 0 7 h20 h21)
    (cut8_9_z_up r 0 8 h22)
    (cut9_7_z_up r 8 9 h23)
    (cut9_0_z_up r 8 7 h24)
    (cut9_8_z_up r 8 0 h25)

theorem seed16012 (r : Model) : Yes (asgn r) (seeds 16012) :=
  moveClause r 16012 (sparseMask 0x470186018a018b01a601aa07b407b807be07c408480868086c0876087c08ec09740978097d098409cc09d00c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq196 r) rfl
  let h5 := pos h (eq198 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1255 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq989 r) rfl
  let h10 := pos h (eq992 r) rfl
  let h11 := pos h (eq995 r) rfl
  let h12 := pos h (eq1077 r) rfl
  let h13 := pos h (eq1079 r) rfl
  let h14 := pos h (eq1084 r) rfl
  let h15 := pos h (eq1087 r) rfl
  let h16 := pos h (eq1211 r) rfl
  let h17 := pos h (eq1213 r) rfl
  let h18 := pos h (eq1219 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq212 r) rfl
  let h21 := pos h (eq214 r) rfl
  let h22 := pos h (eq1257 r) rfl
  fourTest r.q 7 0 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_10_up r 7 h4 h5)
    (cut7_8_10_up r 0 h6)
    (cut7_10_z_8p r 10 h7)
    (cut0_7_z_10p r 7 h8 h9 h10 h11)
    (cut0_8_7_up r 0 h12 h13 h14 h15)
    (cut0_10_7_8p r h16 h17 h18)
    (cut8_7_z_10p r 0 h19)
    (cut8_0_z_up r 0 7 h20 h21)
    (cut8_10_z_up r 0 8 h22)
    (cut10_7_z_up r 8 10)
    (cut10_0_z_up r 8 7)
    (cut10_8_z_up r 8 0)

theorem seed16013 (r : Model) : Yes (asgn r) (seeds 16013) :=
  moveClause r 16013 (sparseMask 0x470183018a018e01aa01c007b407b807c407ca084a08560868086c0873087c08ee08f609000904090c09120968096e0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq198 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq1205 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq989 r) rfl
  let h10 := pos h (eq995 r) rfl
  let h11 := pos h (eq998 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1159 r) rfl
  let h15 := pos h (eq1162 r) rfl
  let h16 := pos h (eq1077 r) rfl
  let h17 := pos h (eq1079 r) rfl
  let h18 := pos h (eq1087 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq1148 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq214 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fourTest r.q 7 0 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_0_8_up r 7 h4 h5)
    (cut7_9_8_up r 0 h6)
    (cut7_8_z_9p r 8 h7)
    (cut0_7_z_8p r 7 h8 h9 h10 h11)
    (cut0_9_7_up r 0 h12 h13 h14 h15)
    (cut0_8_7_9p r h16 h17 h18)
    (cut9_7_z_up r 0 8 h19)
    (cut9_0_z_up r 0 7 h20)
    (cut9_8_z_up r 0 9 h21)
    (cut8_7_9_up r 8 h22)
    (cut8_0_9_up r 7 h23)
    (cut8_9_z_up r 9 0 h24)

theorem seed16014 (r : Model) : Yes (asgn r) (seeds 16014) :=
  moveClause r 16014 (sparseMask 0x470186018a018b01c007b407b807be07c409000904090c09120966097409780980098109ca0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq196 r) rfl
  let h5 := pos h (eq198 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1254 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq989 r) rfl
  let h10 := pos h (eq992 r) rfl
  let h11 := pos h (eq995 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1159 r) rfl
  let h15 := pos h (eq1162 r) rfl
  let h16 := pos h (eq1211 r) rfl
  let h17 := pos h (eq1213 r) rfl
  let h18 := pos h (eq1217 r) rfl
  let h19 := pos h (eq225 r) rfl
  fourTest r.q 7 0 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_0_10_up r 7 h4 h5)
    (cut7_9_10_up r 0 h6)
    (cut7_10_z_9p r 10 h7)
    (cut0_7_z_10p r 7 h8 h9 h10 h11)
    (cut0_9_7_up r 0 h12 h13 h14 h15)
    (cut0_10_7_9p r h16 h17 h18)
    (cut9_7_z_10p r 0)
    (cut9_0_z_up r 0 7 h19)
    (cut9_10_z_up r 0 9)
    (cut10_7_z_up r 9 10)
    (cut10_0_z_up r 9 7)
    (cut10_9_z_up r 9 0)

theorem seed16015 (r : Model) : Yes (asgn r) (seeds 16015) :=
  moveClause r 16015 (sparseMask 0x470183018a018e01a607b407b807c407ca08480868086c0876087908ec097409780980098409cc09d00ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq198 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq1255 r) rfl
  let h7 := pos h (eq1143 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq989 r) rfl
  let h10 := pos h (eq995 r) rfl
  let h11 := pos h (eq998 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1217 r) rfl
  let h15 := pos h (eq1219 r) rfl
  let h16 := pos h (eq1077 r) rfl
  let h17 := pos h (eq1079 r) rfl
  let h18 := pos h (eq1084 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq212 r) rfl
  let h21 := pos h (eq1257 r) rfl
  fourTest r.q 7 0 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_0_8_up r 7 h4 h5)
    (cut7_10_8_up r 0 h6)
    (cut7_8_z_10p r 8 h7)
    (cut0_7_z_8p r 7 h8 h9 h10 h11)
    (cut0_10_7_up r 0 h12 h13 h14 h15)
    (cut0_8_7_10p r h16 h17 h18)
    (cut10_7_z_up r 0 8)
    (cut10_0_z_up r 0 7)
    (cut10_8_z_up r 0 10)
    (cut8_7_10_up r 8 h19)
    (cut8_0_10_up r 7 h20)
    (cut8_10_z_up r 10 0 h21)

theorem seed16016 (r : Model) : Yes (asgn r) (seeds 16016) :=
  moveClause r 16016 (sparseMask 0x4701860187018e07b407b807be07ca09000904090c090f0966097409780980098409ca0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq37 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq196 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq1254 r) rfl
  let h7 := pos h (eq1204 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq989 r) rfl
  let h10 := pos h (eq992 r) rfl
  let h11 := pos h (eq998 r) rfl
  let h12 := pos h (eq1211 r) rfl
  let h13 := pos h (eq1213 r) rfl
  let h14 := pos h (eq1217 r) rfl
  let h15 := pos h (eq1219 r) rfl
  let h16 := pos h (eq1153 r) rfl
  let h17 := pos h (eq1155 r) rfl
  let h18 := pos h (eq1159 r) rfl
  fourTest r.q 7 0 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_0_9_up r 7 h4 h5)
    (cut7_10_9_up r 0 h6)
    (cut7_9_z_10p r 9 h7)
    (cut0_7_z_9p r 7 h8 h9 h10 h11)
    (cut0_10_7_up r 0 h12 h13 h14 h15)
    (cut0_9_7_10p r h16 h17 h18)
    (cut10_7_z_up r 0 9)
    (cut10_0_z_up r 0 7)
    (cut10_9_z_up r 0 10)
    (cut9_7_10_up r 9)
    (cut9_0_10_up r 7)
    (cut9_10_z_up r 10 0)

theorem seed16017 (r : Model) : Yes (asgn r) (seeds 16017) :=
  moveClause r 16017 (sparseMask 0x3600400054005e00680183018a018e01a601aa01e201e801eb01f401fa020002ac02ae02c002c207b407b807c407ca07d607d807dc07de0848084a0868086c08700876087c08860888088c088e08ec08ee0a4f0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq343 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq198 r) rfl
  let h7 := pos h (eq200 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1007 r) rfl
  let h13 := pos h (eq1008 r) rfl
  let h14 := pos h (eq28 r) rfl
  let h15 := pos h (eq33 r) rfl
  let h16 := pos h (eq43 r) rfl
  let h17 := pos h (eq48 r) rfl
  let h18 := pos h (eq53 r) rfl
  let h19 := pos h (eq1092 r) rfl
  let h20 := pos h (eq1093 r) rfl
  let h21 := pos h (eq1095 r) rfl
  let h22 := pos h (eq1096 r) rfl
  let h23 := pos h (eq987 r) rfl
  let h24 := pos h (eq989 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq242 r) rfl
  let h28 := pos h (eq245 r) rfl
  let h29 := pos h (eq251 r) rfl
  let h30 := pos h (eq254 r) rfl
  let h31 := pos h (eq257 r) rfl
  let h32 := pos h (eq1077 r) rfl
  let h33 := pos h (eq1079 r) rfl
  let h34 := pos h (eq1081 r) rfl
  let h35 := pos h (eq1084 r) rfl
  let h36 := pos h (eq1087 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq353 r) rfl
  let h40 := pos h (eq354 r) rfl
  let h41 := pos h (eq212 r) rfl
  let h42 := pos h (eq214 r) rfl
  fourTest r.q 7 1 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_8_up r 7 h4 h5)
    (cut7_0_8_up r 1 h6 h7)
    (cut7_8_z_up r 8 0 h8 h9)
    (cut1_7_z_8p r 7 h10 h11 h12 h13)
    (cut1_0_7_up r 1 h14 h15 h16 h17 h18)
    (cut1_8_7_up r 0 h19 h20 h21 h22)
    (cut0_7_z_8p r 1 h23 h24 h25 h26)
    (cut0_1_z_7p r 1 h27 h28 h29 h30 h31)
    (cut0_8_z_up r 1 0 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 0 8 h37 h38)
    (cut8_1_z_up r 0 7 h39 h40)
    (cut8_0_z_up r 0 1 h41 h42)

theorem seed16018 (r : Model) : Yes (asgn r) (seeds 16018) :=
  moveClause r 16018 (sparseMask 0x3600400054005e006801860187018e01c001e201e801eb01f401fa020002aa02ae02d407b407b807be07ca07d607d807da07de0856090009040908090c09120918091a091e0920096609680a4f0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq342 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq196 r) rfl
  let h7 := pos h (eq200 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1008 r) rfl
  let h14 := pos h (eq28 r) rfl
  let h15 := pos h (eq33 r) rfl
  let h16 := pos h (eq43 r) rfl
  let h17 := pos h (eq48 r) rfl
  let h18 := pos h (eq53 r) rfl
  let h19 := pos h (eq1165 r) rfl
  let h20 := pos h (eq1166 r) rfl
  let h21 := pos h (eq1168 r) rfl
  let h22 := pos h (eq1169 r) rfl
  let h23 := pos h (eq987 r) rfl
  let h24 := pos h (eq989 r) rfl
  let h25 := pos h (eq992 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq242 r) rfl
  let h28 := pos h (eq245 r) rfl
  let h29 := pos h (eq251 r) rfl
  let h30 := pos h (eq254 r) rfl
  let h31 := pos h (eq257 r) rfl
  let h32 := pos h (eq1153 r) rfl
  let h33 := pos h (eq1155 r) rfl
  let h34 := pos h (eq1157 r) rfl
  let h35 := pos h (eq1159 r) rfl
  let h36 := pos h (eq1162 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq363 r) rfl
  let h39 := pos h (eq225 r) rfl
  fourTest r.q 7 1 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_9_up r 7 h4 h5)
    (cut7_0_9_up r 1 h6 h7)
    (cut7_9_z_up r 9 0 h8 h9)
    (cut1_7_z_9p r 7 h10 h11 h12 h13)
    (cut1_0_7_up r 1 h14 h15 h16 h17 h18)
    (cut1_9_7_up r 0 h19 h20 h21 h22)
    (cut0_7_z_9p r 1 h23 h24 h25 h26)
    (cut0_1_z_7p r 1 h27 h28 h29 h30 h31)
    (cut0_9_z_up r 1 0 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 0 9 h37)
    (cut9_1_z_up r 0 7 h38)
    (cut9_0_z_up r 0 1 h39)

theorem seed16019 (r : Model) : Yes (asgn r) (seeds 16019) :=
  moveClause r 16019 (sparseMask 0x18301eb0218021a021e0220022202ac02ae02c002c203260328032c032e033003ba03bc03ce03d007d607d807dc07de07ea07ec07f007f20848084a08860888088c088e0898089a089c089e08a008ec08ee09e30aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq343 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq478 r) rfl
  let h7 := pos h (eq479 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1007 r) rfl
  let h13 := pos h (eq1008 r) rfl
  let h14 := pos h (eq404 r) rfl
  let h15 := pos h (eq405 r) rfl
  let h16 := pos h (eq407 r) rfl
  let h17 := pos h (eq408 r) rfl
  let h18 := pos h (eq409 r) rfl
  let h19 := pos h (eq1092 r) rfl
  let h20 := pos h (eq1093 r) rfl
  let h21 := pos h (eq1095 r) rfl
  let h22 := pos h (eq1096 r) rfl
  let h23 := pos h (eq1014 r) rfl
  let h24 := pos h (eq1015 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq269 r) rfl
  let h28 := pos h (eq270 r) rfl
  let h29 := pos h (eq272 r) rfl
  let h30 := pos h (eq273 r) rfl
  let h31 := pos h (eq274 r) rfl
  let h32 := pos h (eq1101 r) rfl
  let h33 := pos h (eq1102 r) rfl
  let h34 := pos h (eq1103 r) rfl
  let h35 := pos h (eq1104 r) rfl
  let h36 := pos h (eq1105 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq353 r) rfl
  let h40 := pos h (eq354 r) rfl
  let h41 := pos h (eq488 r) rfl
  let h42 := pos h (eq489 r) rfl
  fourTest r.q 7 1 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_8_up r 7 h4 h5)
    (cut7_2_8_up r 1 h6 h7)
    (cut7_8_z_up r 8 2 h8 h9)
    (cut1_7_z_8p r 7 h10 h11 h12 h13)
    (cut1_2_7_up r 1 h14 h15 h16 h17 h18)
    (cut1_8_7_up r 2 h19 h20 h21 h22)
    (cut2_7_z_8p r 1 h23 h24 h25 h26)
    (cut2_1_z_7p r 1 h27 h28 h29 h30 h31)
    (cut2_8_z_up r 1 2 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 2 8 h37 h38)
    (cut8_1_z_up r 2 7 h39 h40)
    (cut8_2_z_up r 2 1 h41 h42)

theorem seed16020 (r : Model) : Yes (asgn r) (seeds 16020) :=
  moveClause r 16020 (sparseMask 0x18701eb0218021a021e0220022202aa02ae02d403260328032c032e033003b803bc03e207d607d807da07de07ea07ec07ee07f208560918091a091e092009260928092a092c092e0966096809e30aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq342 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq477 r) rfl
  let h7 := pos h (eq479 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1008 r) rfl
  let h14 := pos h (eq404 r) rfl
  let h15 := pos h (eq405 r) rfl
  let h16 := pos h (eq407 r) rfl
  let h17 := pos h (eq408 r) rfl
  let h18 := pos h (eq409 r) rfl
  let h19 := pos h (eq1165 r) rfl
  let h20 := pos h (eq1166 r) rfl
  let h21 := pos h (eq1168 r) rfl
  let h22 := pos h (eq1169 r) rfl
  let h23 := pos h (eq1014 r) rfl
  let h24 := pos h (eq1015 r) rfl
  let h25 := pos h (eq1016 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq269 r) rfl
  let h28 := pos h (eq270 r) rfl
  let h29 := pos h (eq272 r) rfl
  let h30 := pos h (eq273 r) rfl
  let h31 := pos h (eq274 r) rfl
  let h32 := pos h (eq1172 r) rfl
  let h33 := pos h (eq1173 r) rfl
  let h34 := pos h (eq1174 r) rfl
  let h35 := pos h (eq1175 r) rfl
  let h36 := pos h (eq1176 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq363 r) rfl
  let h39 := pos h (eq498 r) rfl
  fourTest r.q 7 1 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_9_up r 7 h4 h5)
    (cut7_2_9_up r 1 h6 h7)
    (cut7_9_z_up r 9 2 h8 h9)
    (cut1_7_z_9p r 7 h10 h11 h12 h13)
    (cut1_2_7_up r 1 h14 h15 h16 h17 h18)
    (cut1_9_7_up r 2 h19 h20 h21 h22)
    (cut2_7_z_9p r 1 h23 h24 h25 h26)
    (cut2_1_z_7p r 1 h27 h28 h29 h30 h31)
    (cut2_9_z_up r 1 2 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 2 9 h37)
    (cut9_1_z_up r 2 7 h38)
    (cut9_2_z_up r 2 1 h39)

theorem seed16021 (r : Model) : Yes (asgn r) (seeds 16021) :=
  moveClause r 16021 (sparseMask 0x18b01eb0218021a021e0220022202aa02ac03260328032c032e033003b803ba07d607d807da07dc07ea07ec07ee07f00988098a098e0990099409960998099a099c09ca09cc09e30ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq342 r) rfl
  let h5 := pos h (eq343 r) rfl
  let h6 := pos h (eq477 r) rfl
  let h7 := pos h (eq478 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1007 r) rfl
  let h14 := pos h (eq404 r) rfl
  let h15 := pos h (eq405 r) rfl
  let h16 := pos h (eq407 r) rfl
  let h17 := pos h (eq408 r) rfl
  let h18 := pos h (eq409 r) rfl
  let h19 := pos h (eq1221 r) rfl
  let h20 := pos h (eq1222 r) rfl
  let h21 := pos h (eq1224 r) rfl
  let h22 := pos h (eq1225 r) rfl
  let h23 := pos h (eq1014 r) rfl
  let h24 := pos h (eq1015 r) rfl
  let h25 := pos h (eq1016 r) rfl
  let h26 := pos h (eq1017 r) rfl
  let h27 := pos h (eq269 r) rfl
  let h28 := pos h (eq270 r) rfl
  let h29 := pos h (eq272 r) rfl
  let h30 := pos h (eq273 r) rfl
  let h31 := pos h (eq274 r) rfl
  let h32 := pos h (eq1227 r) rfl
  let h33 := pos h (eq1228 r) rfl
  let h34 := pos h (eq1229 r) rfl
  let h35 := pos h (eq1230 r) rfl
  let h36 := pos h (eq1231 r) rfl
  fourTest r.q 7 1 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_10_up r 7 h4 h5)
    (cut7_2_10_up r 1 h6 h7)
    (cut7_10_z_up r 10 2 h8 h9)
    (cut1_7_z_10p r 7 h10 h11 h12 h13)
    (cut1_2_7_up r 1 h14 h15 h16 h17 h18)
    (cut1_10_7_up r 2 h19 h20 h21 h22)
    (cut2_7_z_10p r 1 h23 h24 h25 h26)
    (cut2_1_z_7p r 1 h27 h28 h29 h30 h31)
    (cut2_10_z_up r 1 2 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 2 10)
    (cut10_1_z_up r 2 7)
    (cut10_2_z_up r 2 1)

theorem seed16022 (r : Model) : Yes (asgn r) (seeds 16022) :=
  moveClause r 16022 (sparseMask 0x18301eb023a023c02400242024402ac02ae02c002c204340436043a043c043e04c204c404d604d807d607d807dc07de07fe0800080408060848084a08860888088c088e08aa08ac08ae08b008b208ec08ee09f90b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq343 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq610 r) rfl
  let h7 := pos h (eq611 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1007 r) rfl
  let h13 := pos h (eq1008 r) rfl
  let h14 := pos h (eq539 r) rfl
  let h15 := pos h (eq540 r) rfl
  let h16 := pos h (eq542 r) rfl
  let h17 := pos h (eq543 r) rfl
  let h18 := pos h (eq544 r) rfl
  let h19 := pos h (eq1092 r) rfl
  let h20 := pos h (eq1093 r) rfl
  let h21 := pos h (eq1095 r) rfl
  let h22 := pos h (eq1096 r) rfl
  let h23 := pos h (eq1024 r) rfl
  let h24 := pos h (eq1025 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq286 r) rfl
  let h28 := pos h (eq287 r) rfl
  let h29 := pos h (eq289 r) rfl
  let h30 := pos h (eq290 r) rfl
  let h31 := pos h (eq291 r) rfl
  let h32 := pos h (eq1110 r) rfl
  let h33 := pos h (eq1111 r) rfl
  let h34 := pos h (eq1112 r) rfl
  let h35 := pos h (eq1113 r) rfl
  let h36 := pos h (eq1114 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq353 r) rfl
  let h40 := pos h (eq354 r) rfl
  let h41 := pos h (eq620 r) rfl
  let h42 := pos h (eq621 r) rfl
  fourTest r.q 7 1 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_8_up r 7 h4 h5)
    (cut7_3_8_up r 1 h6 h7)
    (cut7_8_z_up r 8 3 h8 h9)
    (cut1_7_z_8p r 7 h10 h11 h12 h13)
    (cut1_3_7_up r 1 h14 h15 h16 h17 h18)
    (cut1_8_7_up r 3 h19 h20 h21 h22)
    (cut3_7_z_8p r 1 h23 h24 h25 h26)
    (cut3_1_z_7p r 1 h27 h28 h29 h30 h31)
    (cut3_8_z_up r 1 3 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 3 8 h37 h38)
    (cut8_1_z_up r 3 7 h39 h40)
    (cut8_3_z_up r 3 1 h41 h42)

theorem seed16023 (r : Model) : Yes (asgn r) (seeds 16023) :=
  moveClause r 16023 (sparseMask 0x18701eb023a023c02400242024402aa02ae02d404340436043a043c043e04c004c404ea07d607d807da07de07fe08000802080608560918091a091e0920093409360938093a093c0966096809f90b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq342 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq609 r) rfl
  let h7 := pos h (eq611 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1008 r) rfl
  let h14 := pos h (eq539 r) rfl
  let h15 := pos h (eq540 r) rfl
  let h16 := pos h (eq542 r) rfl
  let h17 := pos h (eq543 r) rfl
  let h18 := pos h (eq544 r) rfl
  let h19 := pos h (eq1165 r) rfl
  let h20 := pos h (eq1166 r) rfl
  let h21 := pos h (eq1168 r) rfl
  let h22 := pos h (eq1169 r) rfl
  let h23 := pos h (eq1024 r) rfl
  let h24 := pos h (eq1025 r) rfl
  let h25 := pos h (eq1026 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq286 r) rfl
  let h28 := pos h (eq287 r) rfl
  let h29 := pos h (eq289 r) rfl
  let h30 := pos h (eq290 r) rfl
  let h31 := pos h (eq291 r) rfl
  let h32 := pos h (eq1179 r) rfl
  let h33 := pos h (eq1180 r) rfl
  let h34 := pos h (eq1181 r) rfl
  let h35 := pos h (eq1182 r) rfl
  let h36 := pos h (eq1183 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq363 r) rfl
  let h39 := pos h (eq630 r) rfl
  fourTest r.q 7 1 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_9_up r 7 h4 h5)
    (cut7_3_9_up r 1 h6 h7)
    (cut7_9_z_up r 9 3 h8 h9)
    (cut1_7_z_9p r 7 h10 h11 h12 h13)
    (cut1_3_7_up r 1 h14 h15 h16 h17 h18)
    (cut1_9_7_up r 3 h19 h20 h21 h22)
    (cut3_7_z_9p r 1 h23 h24 h25 h26)
    (cut3_1_z_7p r 1 h27 h28 h29 h30 h31)
    (cut3_9_z_up r 1 3 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 3 9 h37)
    (cut9_1_z_up r 3 7 h38)
    (cut9_3_z_up r 3 1 h39)

theorem seed16024 (r : Model) : Yes (asgn r) (seeds 16024) :=
  moveClause r 16024 (sparseMask 0x18b01eb023a023c02400242024402aa02ac04340436043a043c043e04c004c207d607d807da07dc07fe0800080208040988098a098e099009a009a209a409a609a809ca09cc09f90b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq342 r) rfl
  let h5 := pos h (eq343 r) rfl
  let h6 := pos h (eq609 r) rfl
  let h7 := pos h (eq610 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1007 r) rfl
  let h14 := pos h (eq539 r) rfl
  let h15 := pos h (eq540 r) rfl
  let h16 := pos h (eq542 r) rfl
  let h17 := pos h (eq543 r) rfl
  let h18 := pos h (eq544 r) rfl
  let h19 := pos h (eq1221 r) rfl
  let h20 := pos h (eq1222 r) rfl
  let h21 := pos h (eq1224 r) rfl
  let h22 := pos h (eq1225 r) rfl
  let h23 := pos h (eq1024 r) rfl
  let h24 := pos h (eq1025 r) rfl
  let h25 := pos h (eq1026 r) rfl
  let h26 := pos h (eq1027 r) rfl
  let h27 := pos h (eq286 r) rfl
  let h28 := pos h (eq287 r) rfl
  let h29 := pos h (eq289 r) rfl
  let h30 := pos h (eq290 r) rfl
  let h31 := pos h (eq291 r) rfl
  let h32 := pos h (eq1233 r) rfl
  let h33 := pos h (eq1234 r) rfl
  let h34 := pos h (eq1235 r) rfl
  let h35 := pos h (eq1236 r) rfl
  let h36 := pos h (eq1237 r) rfl
  fourTest r.q 7 1 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_10_up r 7 h4 h5)
    (cut7_3_10_up r 1 h6 h7)
    (cut7_10_z_up r 10 3 h8 h9)
    (cut1_7_z_10p r 7 h10 h11 h12 h13)
    (cut1_3_7_up r 1 h14 h15 h16 h17 h18)
    (cut1_10_7_up r 3 h19 h20 h21 h22)
    (cut3_7_z_10p r 1 h23 h24 h25 h26)
    (cut3_1_z_7p r 1 h27 h28 h29 h30 h31)
    (cut3_10_z_up r 1 3 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 3 10)
    (cut10_1_z_up r 3 7)
    (cut10_3_z_up r 3 1)

theorem seed16025 (r : Model) : Yes (asgn r) (seeds 16025) :=
  moveClause r 16025 (sparseMask 0x18301eb025c025e02620264026602ac02ae02c002c2053c053e05420544054605c405c605d805da07d607d807dc07de081208140818081a0848084a08860888088c088e08bc08be08c008c208c408ec08ee0a0d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq343 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq739 r) rfl
  let h7 := pos h (eq740 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1007 r) rfl
  let h13 := pos h (eq1008 r) rfl
  let h14 := pos h (eq671 r) rfl
  let h15 := pos h (eq672 r) rfl
  let h16 := pos h (eq674 r) rfl
  let h17 := pos h (eq675 r) rfl
  let h18 := pos h (eq676 r) rfl
  let h19 := pos h (eq1092 r) rfl
  let h20 := pos h (eq1093 r) rfl
  let h21 := pos h (eq1095 r) rfl
  let h22 := pos h (eq1096 r) rfl
  let h23 := pos h (eq1034 r) rfl
  let h24 := pos h (eq1035 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq303 r) rfl
  let h28 := pos h (eq304 r) rfl
  let h29 := pos h (eq306 r) rfl
  let h30 := pos h (eq307 r) rfl
  let h31 := pos h (eq308 r) rfl
  let h32 := pos h (eq1119 r) rfl
  let h33 := pos h (eq1120 r) rfl
  let h34 := pos h (eq1121 r) rfl
  let h35 := pos h (eq1122 r) rfl
  let h36 := pos h (eq1123 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq353 r) rfl
  let h40 := pos h (eq354 r) rfl
  let h41 := pos h (eq749 r) rfl
  let h42 := pos h (eq750 r) rfl
  fourTest r.q 7 1 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_8_up r 7 h4 h5)
    (cut7_4_8_up r 1 h6 h7)
    (cut7_8_z_up r 8 4 h8 h9)
    (cut1_7_z_8p r 7 h10 h11 h12 h13)
    (cut1_4_7_up r 1 h14 h15 h16 h17 h18)
    (cut1_8_7_up r 4 h19 h20 h21 h22)
    (cut4_7_z_8p r 1 h23 h24 h25 h26)
    (cut4_1_z_7p r 1 h27 h28 h29 h30 h31)
    (cut4_8_z_up r 1 4 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 4 8 h37 h38)
    (cut8_1_z_up r 4 7 h39 h40)
    (cut8_4_z_up r 4 1 h41 h42)

theorem seed16026 (r : Model) : Yes (asgn r) (seeds 16026) :=
  moveClause r 16026 (sparseMask 0x18701eb025c025e02620264026602aa02ae02d4053c053e05420544054605c205c605ec07d607d807da07de081208140816081a08560918091a091e09200942094409460948094a096609680a0d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq342 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq738 r) rfl
  let h7 := pos h (eq740 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1008 r) rfl
  let h14 := pos h (eq671 r) rfl
  let h15 := pos h (eq672 r) rfl
  let h16 := pos h (eq674 r) rfl
  let h17 := pos h (eq675 r) rfl
  let h18 := pos h (eq676 r) rfl
  let h19 := pos h (eq1165 r) rfl
  let h20 := pos h (eq1166 r) rfl
  let h21 := pos h (eq1168 r) rfl
  let h22 := pos h (eq1169 r) rfl
  let h23 := pos h (eq1034 r) rfl
  let h24 := pos h (eq1035 r) rfl
  let h25 := pos h (eq1036 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq303 r) rfl
  let h28 := pos h (eq304 r) rfl
  let h29 := pos h (eq306 r) rfl
  let h30 := pos h (eq307 r) rfl
  let h31 := pos h (eq308 r) rfl
  let h32 := pos h (eq1186 r) rfl
  let h33 := pos h (eq1187 r) rfl
  let h34 := pos h (eq1188 r) rfl
  let h35 := pos h (eq1189 r) rfl
  let h36 := pos h (eq1190 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq363 r) rfl
  let h39 := pos h (eq759 r) rfl
  fourTest r.q 7 1 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_9_up r 7 h4 h5)
    (cut7_4_9_up r 1 h6 h7)
    (cut7_9_z_up r 9 4 h8 h9)
    (cut1_7_z_9p r 7 h10 h11 h12 h13)
    (cut1_4_7_up r 1 h14 h15 h16 h17 h18)
    (cut1_9_7_up r 4 h19 h20 h21 h22)
    (cut4_7_z_9p r 1 h23 h24 h25 h26)
    (cut4_1_z_7p r 1 h27 h28 h29 h30 h31)
    (cut4_9_z_up r 1 4 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 4 9 h37)
    (cut9_1_z_up r 4 7 h38)
    (cut9_4_z_up r 4 1 h39)

theorem seed16027 (r : Model) : Yes (asgn r) (seeds 16027) :=
  moveClause r 16027 (sparseMask 0x18b01eb025c025e02620264026602aa02ac053c053e05420544054605c205c407d607d807da07dc08120814081608180988098a098e099009ac09ae09b009b209b409ca09cc0a0d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq342 r) rfl
  let h5 := pos h (eq343 r) rfl
  let h6 := pos h (eq738 r) rfl
  let h7 := pos h (eq739 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1007 r) rfl
  let h14 := pos h (eq671 r) rfl
  let h15 := pos h (eq672 r) rfl
  let h16 := pos h (eq674 r) rfl
  let h17 := pos h (eq675 r) rfl
  let h18 := pos h (eq676 r) rfl
  let h19 := pos h (eq1221 r) rfl
  let h20 := pos h (eq1222 r) rfl
  let h21 := pos h (eq1224 r) rfl
  let h22 := pos h (eq1225 r) rfl
  let h23 := pos h (eq1034 r) rfl
  let h24 := pos h (eq1035 r) rfl
  let h25 := pos h (eq1036 r) rfl
  let h26 := pos h (eq1037 r) rfl
  let h27 := pos h (eq303 r) rfl
  let h28 := pos h (eq304 r) rfl
  let h29 := pos h (eq306 r) rfl
  let h30 := pos h (eq307 r) rfl
  let h31 := pos h (eq308 r) rfl
  let h32 := pos h (eq1239 r) rfl
  let h33 := pos h (eq1240 r) rfl
  let h34 := pos h (eq1241 r) rfl
  let h35 := pos h (eq1242 r) rfl
  let h36 := pos h (eq1243 r) rfl
  fourTest r.q 7 1 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_10_up r 7 h4 h5)
    (cut7_4_10_up r 1 h6 h7)
    (cut7_10_z_up r 10 4 h8 h9)
    (cut1_7_z_10p r 7 h10 h11 h12 h13)
    (cut1_4_7_up r 1 h14 h15 h16 h17 h18)
    (cut1_10_7_up r 4 h19 h20 h21 h22)
    (cut4_7_z_10p r 1 h23 h24 h25 h26)
    (cut4_1_z_7p r 1 h27 h28 h29 h30 h31)
    (cut4_10_z_up r 1 4 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 4 10)
    (cut10_1_z_up r 4 7)
    (cut10_4_z_up r 4 1)

theorem seed16028 (r : Model) : Yes (asgn r) (seeds 16028) :=
  moveClause r 16028 (sparseMask 0x18301eb0278027c027e028002ac02ae02c002c206340638063a063c06ac06ae06be06c007d607d807dc07de0826082a082c0848084a08650888088c088e08ce08d008d208d408ec08ee0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq343 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq855 r) rfl
  let h7 := pos h (eq856 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1007 r) rfl
  let h13 := pos h (eq1008 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq797 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq799 r) rfl
  let h18 := pos h (eq1093 r) rfl
  let h19 := pos h (eq1095 r) rfl
  let h20 := pos h (eq1096 r) rfl
  let h21 := pos h (eq1044 r) rfl
  let h22 := pos h (eq1046 r) rfl
  let h23 := pos h (eq1047 r) rfl
  let h24 := pos h (eq317 r) rfl
  let h25 := pos h (eq319 r) rfl
  let h26 := pos h (eq320 r) rfl
  let h27 := pos h (eq321 r) rfl
  let h28 := pos h (eq1128 r) rfl
  let h29 := pos h (eq1129 r) rfl
  let h30 := pos h (eq1130 r) rfl
  let h31 := pos h (eq1131 r) rfl
  let h32 := pos h (eq1061 r) rfl
  let h33 := pos h (eq1062 r) rfl
  let h34 := pos h (eq353 r) rfl
  let h35 := pos h (eq354 r) rfl
  let h36 := pos h (eq864 r) rfl
  let h37 := pos h (eq865 r) rfl
  fourTest r.q 7 1 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_8_up r 7 h4 h5)
    (cut7_5_8_up r 1 h6 h7)
    (cut7_8_z_up r 8 5 h8 h9)
    (cut1_7_z_8p r 7 h10 h11 h12 h13)
    (cut1_5_7_up r 1 h14 h15 h16 h17)
    (cut1_8_7_5p r h18 h19 h20)
    (cut5_7_z_8p r 1 h21 h22 h23)
    (cut5_1_z_7p r 1 h24 h25 h26 h27)
    (cut5_8_z_up r 1 5 h28 h29 h30 h31)
    (cut8_7_z_up r 5 8 h32 h33)
    (cut8_1_z_up r 5 7 h34 h35)
    (cut8_5_z_up r 5 1 h36 h37)

theorem seed16029 (r : Model) : Yes (asgn r) (seeds 16029) :=
  moveClause r 16029 (sparseMask 0x18701eb0278027c027e028002aa02ae02d406340638063a063c06aa06ae06d007d607d807da07de08260828082c085608fd091a091e09200950095209540956096609680a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq342 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq854 r) rfl
  let h7 := pos h (eq856 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1008 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq797 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq799 r) rfl
  let h18 := pos h (eq1166 r) rfl
  let h19 := pos h (eq1168 r) rfl
  let h20 := pos h (eq1169 r) rfl
  let h21 := pos h (eq1044 r) rfl
  let h22 := pos h (eq1045 r) rfl
  let h23 := pos h (eq1047 r) rfl
  let h24 := pos h (eq317 r) rfl
  let h25 := pos h (eq319 r) rfl
  let h26 := pos h (eq320 r) rfl
  let h27 := pos h (eq321 r) rfl
  let h28 := pos h (eq1193 r) rfl
  let h29 := pos h (eq1194 r) rfl
  let h30 := pos h (eq1195 r) rfl
  let h31 := pos h (eq1196 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq363 r) rfl
  let h34 := pos h (eq873 r) rfl
  fourTest r.q 7 1 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_9_up r 7 h4 h5)
    (cut7_5_9_up r 1 h6 h7)
    (cut7_9_z_up r 9 5 h8 h9)
    (cut1_7_z_9p r 7 h10 h11 h12 h13)
    (cut1_5_7_up r 1 h14 h15 h16 h17)
    (cut1_9_7_5p r h18 h19 h20)
    (cut5_7_z_9p r 1 h21 h22 h23)
    (cut5_1_z_7p r 1 h24 h25 h26 h27)
    (cut5_9_z_up r 1 5 h28 h29 h30 h31)
    (cut9_7_z_up r 5 9 h32)
    (cut9_1_z_up r 5 7 h33)
    (cut9_5_z_up r 5 1 h34)

theorem seed16030 (r : Model) : Yes (asgn r) (seeds 16030) :=
  moveClause r 16030 (sparseMask 0x18b01eb0278027c027e028002aa02ac06340638063a063c06aa06ac07d607d807da07dc08260828082a0971098a098e099009b809ba09bc09be09ca09cc0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq342 r) rfl
  let h5 := pos h (eq343 r) rfl
  let h6 := pos h (eq854 r) rfl
  let h7 := pos h (eq855 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1007 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq797 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq799 r) rfl
  let h18 := pos h (eq1222 r) rfl
  let h19 := pos h (eq1224 r) rfl
  let h20 := pos h (eq1225 r) rfl
  let h21 := pos h (eq1044 r) rfl
  let h22 := pos h (eq1045 r) rfl
  let h23 := pos h (eq1046 r) rfl
  let h24 := pos h (eq317 r) rfl
  let h25 := pos h (eq319 r) rfl
  let h26 := pos h (eq320 r) rfl
  let h27 := pos h (eq321 r) rfl
  let h28 := pos h (eq1245 r) rfl
  let h29 := pos h (eq1246 r) rfl
  let h30 := pos h (eq1247 r) rfl
  let h31 := pos h (eq1248 r) rfl
  fourTest r.q 7 1 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_10_up r 7 h4 h5)
    (cut7_5_10_up r 1 h6 h7)
    (cut7_10_z_up r 10 5 h8 h9)
    (cut1_7_z_10p r 7 h10 h11 h12 h13)
    (cut1_5_7_up r 1 h14 h15 h16 h17)
    (cut1_10_7_5p r h18 h19 h20)
    (cut5_7_z_10p r 1 h21 h22 h23)
    (cut5_1_z_7p r 1 h24 h25 h26 h27)
    (cut5_10_z_up r 1 5 h28 h29 h30 h31)
    (cut10_7_z_up r 5 10)
    (cut10_1_z_up r 5 7)
    (cut10_5_z_up r 5 1)

theorem seed16031 (r : Model) : Yes (asgn r) (seeds 16031) :=
  moveClause r 16031 (sparseMask 0x18301eb02940296029802ac02ae02c002c20710071407160718077e0780078e079007d607d807dc07de083a083c0848084a08690886088c088e08de08e008e208ec08ee0a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq343 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq960 r) rfl
  let h7 := pos h (eq961 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1007 r) rfl
  let h13 := pos h (eq1008 r) rfl
  let h14 := pos h (eq905 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq908 r) rfl
  let h17 := pos h (eq909 r) rfl
  let h18 := pos h (eq1092 r) rfl
  let h19 := pos h (eq1095 r) rfl
  let h20 := pos h (eq1096 r) rfl
  let h21 := pos h (eq1054 r) rfl
  let h22 := pos h (eq1055 r) rfl
  let h23 := pos h (eq331 r) rfl
  let h24 := pos h (eq332 r) rfl
  let h25 := pos h (eq333 r) rfl
  let h26 := pos h (eq1136 r) rfl
  let h27 := pos h (eq1137 r) rfl
  let h28 := pos h (eq1138 r) rfl
  let h29 := pos h (eq1061 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq353 r) rfl
  let h32 := pos h (eq354 r) rfl
  let h33 := pos h (eq968 r) rfl
  let h34 := pos h (eq969 r) rfl
  fourTest r.q 7 1 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_8_up r 7 h4 h5)
    (cut7_6_8_up r 1 h6 h7)
    (cut7_8_z_up r 8 6 h8 h9)
    (cut1_7_z_8p r 7 h10 h11 h12 h13)
    (cut1_6_7_up r 1 h14 h15 h16 h17)
    (cut1_8_7_6p r h18 h19 h20)
    (cut6_7_z_8p r 1 h21 h22)
    (cut6_1_z_7p r 1 h23 h24 h25)
    (cut6_8_z_up r 1 6 h26 h27 h28)
    (cut8_7_z_up r 6 8 h29 h30)
    (cut8_1_z_up r 6 7 h31 h32)
    (cut8_6_z_up r 6 1 h33 h34)

theorem seed16032 (r : Model) : Yes (asgn r) (seeds 16032) :=
  moveClause r 16032 (sparseMask 0x18b01eb02940296029802aa02ac0710071407160718077c077e07d607d807da07dc0838083a09750988098e099009c209c409c609ca09cc0a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq342 r) rfl
  let h5 := pos h (eq343 r) rfl
  let h6 := pos h (eq959 r) rfl
  let h7 := pos h (eq960 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1004 r) rfl
  let h11 := pos h (eq1005 r) rfl
  let h12 := pos h (eq1006 r) rfl
  let h13 := pos h (eq1007 r) rfl
  let h14 := pos h (eq905 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq908 r) rfl
  let h17 := pos h (eq909 r) rfl
  let h18 := pos h (eq1221 r) rfl
  let h19 := pos h (eq1224 r) rfl
  let h20 := pos h (eq1225 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1054 r) rfl
  let h23 := pos h (eq331 r) rfl
  let h24 := pos h (eq332 r) rfl
  let h25 := pos h (eq333 r) rfl
  let h26 := pos h (eq1250 r) rfl
  let h27 := pos h (eq1251 r) rfl
  let h28 := pos h (eq1252 r) rfl
  fourTest r.q 7 1 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_10_up r 7 h4 h5)
    (cut7_6_10_up r 1 h6 h7)
    (cut7_10_z_up r 10 6 h8 h9)
    (cut1_7_z_10p r 7 h10 h11 h12 h13)
    (cut1_6_7_up r 1 h14 h15 h16 h17)
    (cut1_10_7_6p r h18 h19 h20)
    (cut6_7_z_10p r 1 h21 h22)
    (cut6_1_z_7p r 1 h23 h24 h25)
    (cut6_10_z_up r 1 6 h26 h27 h28)
    (cut10_7_z_up r 6 10)
    (cut10_1_z_up r 6 7)
    (cut10_6_z_up r 6 1)

theorem seed16033 (r : Model) : Yes (asgn r) (seeds 16033) :=
  moveClause r 16033 (sparseMask 0x18b01eb02aa02ac02c002c207d607d807da07dc084808860888088c088e08ec097d0988098a099009cc09d00a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq342 r) rfl
  let h5 := pos h (eq343 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1255 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1005 r) rfl
  let h10 := pos h (eq1006 r) rfl
  let h11 := pos h (eq1007 r) rfl
  let h12 := pos h (eq1092 r) rfl
  let h13 := pos h (eq1093 r) rfl
  let h14 := pos h (eq1095 r) rfl
  let h15 := pos h (eq1096 r) rfl
  let h16 := pos h (eq1221 r) rfl
  let h17 := pos h (eq1222 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq353 r) rfl
  let h21 := pos h (eq354 r) rfl
  let h22 := pos h (eq1257 r) rfl
  fourTest r.q 7 1 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_1_10_up r 7 h4 h5)
    (cut7_8_10_up r 1 h6)
    (cut7_10_z_8p r 10 h7)
    (cut1_7_z_10p r 7 h8 h9 h10 h11)
    (cut1_8_7_up r 1 h12 h13 h14 h15)
    (cut1_10_7_8p r h16 h17 h18)
    (cut8_7_z_10p r 1 h19)
    (cut8_1_z_up r 1 7 h20 h21)
    (cut8_10_z_up r 1 8 h22)
    (cut10_7_z_up r 8 10)
    (cut10_1_z_up r 8 7)
    (cut10_8_z_up r 8 1)

theorem seed16034 (r : Model) : Yes (asgn r) (seeds 16034) :=
  moveClause r 16034 (sparseMask 0x18301eb02ac02ae02c202d407d607d807dc07de084a0856087308860888088e08ee08f60918091a091e09200968096e0a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq343 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq1205 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1005 r) rfl
  let h10 := pos h (eq1007 r) rfl
  let h11 := pos h (eq1008 r) rfl
  let h12 := pos h (eq1165 r) rfl
  let h13 := pos h (eq1166 r) rfl
  let h14 := pos h (eq1168 r) rfl
  let h15 := pos h (eq1169 r) rfl
  let h16 := pos h (eq1092 r) rfl
  let h17 := pos h (eq1093 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq1148 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq354 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fourTest r.q 7 1 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_1_8_up r 7 h4 h5)
    (cut7_9_8_up r 1 h6)
    (cut7_8_z_9p r 8 h7)
    (cut1_7_z_8p r 7 h8 h9 h10 h11)
    (cut1_9_7_up r 1 h12 h13 h14 h15)
    (cut1_8_7_9p r h16 h17 h18)
    (cut9_7_z_up r 1 8 h19)
    (cut9_1_z_up r 1 7 h20)
    (cut9_8_z_up r 1 9 h21)
    (cut8_7_9_up r 8 h22)
    (cut8_1_9_up r 7 h23)
    (cut8_9_z_up r 9 1 h24)

theorem seed16035 (r : Model) : Yes (asgn r) (seeds 16035) :=
  moveClause r 16035 (sparseMask 0x18301eb02ac02ae02c007d607d807dc07de0848087908860888088c08ec0988098a098e099009cc09d00a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq343 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq1255 r) rfl
  let h7 := pos h (eq1143 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1005 r) rfl
  let h10 := pos h (eq1007 r) rfl
  let h11 := pos h (eq1008 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1224 r) rfl
  let h15 := pos h (eq1225 r) rfl
  let h16 := pos h (eq1092 r) rfl
  let h17 := pos h (eq1093 r) rfl
  let h18 := pos h (eq1095 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq353 r) rfl
  let h21 := pos h (eq1257 r) rfl
  fourTest r.q 7 1 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_1_8_up r 7 h4 h5)
    (cut7_10_8_up r 1 h6)
    (cut7_8_z_10p r 8 h7)
    (cut1_7_z_8p r 7 h8 h9 h10 h11)
    (cut1_10_7_up r 1 h12 h13 h14 h15)
    (cut1_8_7_10p r h16 h17 h18)
    (cut10_7_z_up r 1 8)
    (cut10_1_z_up r 1 7)
    (cut10_8_z_up r 1 10)
    (cut8_7_10_up r 8 h19)
    (cut8_1_10_up r 7 h20)
    (cut8_10_z_up r 10 1 h21)

theorem seed16036 (r : Model) : Yes (asgn r) (seeds 16036) :=
  moveClause r 16036 (sparseMask 0x18701eb02aa02ae07d607d807da07de090f0918091a091e09660988098a098e099009ca0a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq247 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq342 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq1254 r) rfl
  let h7 := pos h (eq1204 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1005 r) rfl
  let h10 := pos h (eq1006 r) rfl
  let h11 := pos h (eq1008 r) rfl
  let h12 := pos h (eq1221 r) rfl
  let h13 := pos h (eq1222 r) rfl
  let h14 := pos h (eq1224 r) rfl
  let h15 := pos h (eq1225 r) rfl
  let h16 := pos h (eq1165 r) rfl
  let h17 := pos h (eq1166 r) rfl
  let h18 := pos h (eq1168 r) rfl
  fourTest r.q 7 1 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_1_9_up r 7 h4 h5)
    (cut7_10_9_up r 1 h6)
    (cut7_9_z_10p r 9 h7)
    (cut1_7_z_9p r 7 h8 h9 h10 h11)
    (cut1_10_7_up r 1 h12 h13 h14 h15)
    (cut1_9_7_10p r h16 h17 h18)
    (cut10_7_z_up r 1 9)
    (cut10_1_z_up r 1 7)
    (cut10_9_z_up r 1 10)
    (cut9_7_10_up r 9)
    (cut9_1_10_up r 7)
    (cut9_10_z_up r 10 1)

theorem seed16037 (r : Model) : Yes (asgn r) (seeds 16037) :=
  moveClause r 16037 (sparseMask 0x8e0092009a009e00a20183018a018e01a601aa02f602fc02ff0308030e031403ba03bc03ce03d007b407b807c407ca07ea07ec07f007f20848084a0868086c08700876087c0898089a089e08a008ec08ee09d10c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq478 r) rfl
  let h5 := pos h (eq479 r) rfl
  let h6 := pos h (eq198 r) rfl
  let h7 := pos h (eq200 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1017 r) rfl
  let h13 := pos h (eq1018 r) rfl
  let h14 := pos h (eq72 r) rfl
  let h15 := pos h (eq74 r) rfl
  let h16 := pos h (eq78 r) rfl
  let h17 := pos h (eq80 r) rfl
  let h18 := pos h (eq82 r) rfl
  let h19 := pos h (eq1101 r) rfl
  let h20 := pos h (eq1102 r) rfl
  let h21 := pos h (eq1104 r) rfl
  let h22 := pos h (eq1105 r) rfl
  let h23 := pos h (eq987 r) rfl
  let h24 := pos h (eq989 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq380 r) rfl
  let h28 := pos h (eq383 r) rfl
  let h29 := pos h (eq389 r) rfl
  let h30 := pos h (eq392 r) rfl
  let h31 := pos h (eq395 r) rfl
  let h32 := pos h (eq1077 r) rfl
  let h33 := pos h (eq1079 r) rfl
  let h34 := pos h (eq1081 r) rfl
  let h35 := pos h (eq1084 r) rfl
  let h36 := pos h (eq1087 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq488 r) rfl
  let h40 := pos h (eq489 r) rfl
  let h41 := pos h (eq212 r) rfl
  let h42 := pos h (eq214 r) rfl
  fourTest r.q 7 2 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_8_up r 7 h4 h5)
    (cut7_0_8_up r 2 h6 h7)
    (cut7_8_z_up r 8 0 h8 h9)
    (cut2_7_z_8p r 7 h10 h11 h12 h13)
    (cut2_0_7_up r 2 h14 h15 h16 h17 h18)
    (cut2_8_7_up r 0 h19 h20 h21 h22)
    (cut0_7_z_8p r 2 h23 h24 h25 h26)
    (cut0_2_z_7p r 2 h27 h28 h29 h30 h31)
    (cut0_8_z_up r 2 0 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 0 8 h37 h38)
    (cut8_2_z_up r 0 7 h39 h40)
    (cut8_0_z_up r 0 2 h41 h42)

theorem seed16038 (r : Model) : Yes (asgn r) (seeds 16038) :=
  moveClause r 16038 (sparseMask 0x8e0092009a009e00a201860187018e01c002f602fc02ff0308030e031403b803bc03e207b407b807be07ca07ea07ec07ee07f20856090009040908090c091209260928092c092e0966096809d10c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq477 r) rfl
  let h5 := pos h (eq479 r) rfl
  let h6 := pos h (eq196 r) rfl
  let h7 := pos h (eq200 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1018 r) rfl
  let h14 := pos h (eq72 r) rfl
  let h15 := pos h (eq74 r) rfl
  let h16 := pos h (eq78 r) rfl
  let h17 := pos h (eq80 r) rfl
  let h18 := pos h (eq82 r) rfl
  let h19 := pos h (eq1172 r) rfl
  let h20 := pos h (eq1173 r) rfl
  let h21 := pos h (eq1175 r) rfl
  let h22 := pos h (eq1176 r) rfl
  let h23 := pos h (eq987 r) rfl
  let h24 := pos h (eq989 r) rfl
  let h25 := pos h (eq992 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq380 r) rfl
  let h28 := pos h (eq383 r) rfl
  let h29 := pos h (eq389 r) rfl
  let h30 := pos h (eq392 r) rfl
  let h31 := pos h (eq395 r) rfl
  let h32 := pos h (eq1153 r) rfl
  let h33 := pos h (eq1155 r) rfl
  let h34 := pos h (eq1157 r) rfl
  let h35 := pos h (eq1159 r) rfl
  let h36 := pos h (eq1162 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq498 r) rfl
  let h39 := pos h (eq225 r) rfl
  fourTest r.q 7 2 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_9_up r 7 h4 h5)
    (cut7_0_9_up r 2 h6 h7)
    (cut7_9_z_up r 9 0 h8 h9)
    (cut2_7_z_9p r 7 h10 h11 h12 h13)
    (cut2_0_7_up r 2 h14 h15 h16 h17 h18)
    (cut2_9_7_up r 0 h19 h20 h21 h22)
    (cut0_7_z_9p r 2 h23 h24 h25 h26)
    (cut0_2_z_7p r 2 h27 h28 h29 h30 h31)
    (cut0_9_z_up r 2 0 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 0 9 h37)
    (cut9_2_z_up r 0 7 h38)
    (cut9_0_z_up r 0 2 h39)

theorem seed16039 (r : Model) : Yes (asgn r) (seeds 16039) :=
  moveClause r 16039 (sparseMask 0x1830218021a021e0220022202ac02ae02c002c202ff03260328032c032e033003ba03bc03ce03d007d607d807dc07de07ea07ec07f007f20848084a08860888088a088c088e0898089a089e08a008ec08ee0a410a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq478 r) rfl
  let h5 := pos h (eq479 r) rfl
  let h6 := pos h (eq343 r) rfl
  let h7 := pos h (eq344 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1017 r) rfl
  let h13 := pos h (eq1018 r) rfl
  let h14 := pos h (eq269 r) rfl
  let h15 := pos h (eq270 r) rfl
  let h16 := pos h (eq272 r) rfl
  let h17 := pos h (eq273 r) rfl
  let h18 := pos h (eq274 r) rfl
  let h19 := pos h (eq1101 r) rfl
  let h20 := pos h (eq1102 r) rfl
  let h21 := pos h (eq1104 r) rfl
  let h22 := pos h (eq1105 r) rfl
  let h23 := pos h (eq1004 r) rfl
  let h24 := pos h (eq1005 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq404 r) rfl
  let h28 := pos h (eq405 r) rfl
  let h29 := pos h (eq407 r) rfl
  let h30 := pos h (eq408 r) rfl
  let h31 := pos h (eq409 r) rfl
  let h32 := pos h (eq1092 r) rfl
  let h33 := pos h (eq1093 r) rfl
  let h34 := pos h (eq1094 r) rfl
  let h35 := pos h (eq1095 r) rfl
  let h36 := pos h (eq1096 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq488 r) rfl
  let h40 := pos h (eq489 r) rfl
  let h41 := pos h (eq353 r) rfl
  let h42 := pos h (eq354 r) rfl
  fourTest r.q 7 2 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_8_up r 7 h4 h5)
    (cut7_1_8_up r 2 h6 h7)
    (cut7_8_z_up r 8 1 h8 h9)
    (cut2_7_z_8p r 7 h10 h11 h12 h13)
    (cut2_1_7_up r 2 h14 h15 h16 h17 h18)
    (cut2_8_7_up r 1 h19 h20 h21 h22)
    (cut1_7_z_8p r 2 h23 h24 h25 h26)
    (cut1_2_z_7p r 2 h27 h28 h29 h30 h31)
    (cut1_8_z_up r 2 1 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 1 8 h37 h38)
    (cut8_2_z_up r 1 7 h39 h40)
    (cut8_1_z_up r 1 2 h41 h42)

theorem seed16040 (r : Model) : Yes (asgn r) (seeds 16040) :=
  moveClause r 16040 (sparseMask 0x18b0218021a021e0220022202aa02ac02ff03260328032c032e033003b803ba07d607d807da07dc07ea07ec07ee07f00988098a098c098e099009940996099a099c09ca09cc0a4d0a5f) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq477 r) rfl
  let h5 := pos h (eq478 r) rfl
  let h6 := pos h (eq342 r) rfl
  let h7 := pos h (eq343 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq269 r) rfl
  let h15 := pos h (eq270 r) rfl
  let h16 := pos h (eq272 r) rfl
  let h17 := pos h (eq273 r) rfl
  let h18 := pos h (eq274 r) rfl
  let h19 := pos h (eq1227 r) rfl
  let h20 := pos h (eq1228 r) rfl
  let h21 := pos h (eq1230 r) rfl
  let h22 := pos h (eq1231 r) rfl
  let h23 := pos h (eq1004 r) rfl
  let h24 := pos h (eq1005 r) rfl
  let h25 := pos h (eq1006 r) rfl
  let h26 := pos h (eq1007 r) rfl
  let h27 := pos h (eq404 r) rfl
  let h28 := pos h (eq405 r) rfl
  let h29 := pos h (eq407 r) rfl
  let h30 := pos h (eq408 r) rfl
  let h31 := pos h (eq409 r) rfl
  let h32 := pos h (eq1221 r) rfl
  let h33 := pos h (eq1222 r) rfl
  let h34 := pos h (eq1223 r) rfl
  let h35 := pos h (eq1224 r) rfl
  let h36 := pos h (eq1225 r) rfl
  fourTest r.q 7 2 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_10_up r 7 h4 h5)
    (cut7_1_10_up r 2 h6 h7)
    (cut7_10_z_up r 10 1 h8 h9)
    (cut2_7_z_10p r 7 h10 h11 h12 h13)
    (cut2_1_7_up r 2 h14 h15 h16 h17 h18)
    (cut2_10_7_up r 1 h19 h20 h21 h22)
    (cut1_7_z_10p r 2 h23 h24 h25 h26)
    (cut1_2_z_7p r 2 h27 h28 h29 h30 h31)
    (cut1_10_z_up r 2 1 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 1 10)
    (cut10_2_z_up r 1 7)
    (cut10_1_z_up r 1 2)

theorem seed16041 (r : Model) : Yes (asgn r) (seeds 16041) :=
  moveClause r 16041 (sparseMask 0x18302ff0348034a034e0350035203ba03bc03ce03d00450045204560458045a04c204c404d604d807ea07ec07f007f207fe0800080408060848084a0898089a089e08a008aa08ac08ae08b008b208ec08ee0a6d0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq478 r) rfl
  let h5 := pos h (eq479 r) rfl
  let h6 := pos h (eq610 r) rfl
  let h7 := pos h (eq611 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1017 r) rfl
  let h13 := pos h (eq1018 r) rfl
  let h14 := pos h (eq553 r) rfl
  let h15 := pos h (eq554 r) rfl
  let h16 := pos h (eq556 r) rfl
  let h17 := pos h (eq557 r) rfl
  let h18 := pos h (eq558 r) rfl
  let h19 := pos h (eq1101 r) rfl
  let h20 := pos h (eq1102 r) rfl
  let h21 := pos h (eq1104 r) rfl
  let h22 := pos h (eq1105 r) rfl
  let h23 := pos h (eq1024 r) rfl
  let h24 := pos h (eq1025 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq421 r) rfl
  let h28 := pos h (eq422 r) rfl
  let h29 := pos h (eq424 r) rfl
  let h30 := pos h (eq425 r) rfl
  let h31 := pos h (eq426 r) rfl
  let h32 := pos h (eq1110 r) rfl
  let h33 := pos h (eq1111 r) rfl
  let h34 := pos h (eq1112 r) rfl
  let h35 := pos h (eq1113 r) rfl
  let h36 := pos h (eq1114 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq488 r) rfl
  let h40 := pos h (eq489 r) rfl
  let h41 := pos h (eq620 r) rfl
  let h42 := pos h (eq621 r) rfl
  fourTest r.q 7 2 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_8_up r 7 h4 h5)
    (cut7_3_8_up r 2 h6 h7)
    (cut7_8_z_up r 8 3 h8 h9)
    (cut2_7_z_8p r 7 h10 h11 h12 h13)
    (cut2_3_7_up r 2 h14 h15 h16 h17 h18)
    (cut2_8_7_up r 3 h19 h20 h21 h22)
    (cut3_7_z_8p r 2 h23 h24 h25 h26)
    (cut3_2_z_7p r 2 h27 h28 h29 h30 h31)
    (cut3_8_z_up r 2 3 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 3 8 h37 h38)
    (cut8_2_z_up r 3 7 h39 h40)
    (cut8_3_z_up r 3 2 h41 h42)

theorem seed16042 (r : Model) : Yes (asgn r) (seeds 16042) :=
  moveClause r 16042 (sparseMask 0x18702ff0348034a034e0350035203b803bc03e20450045204560458045a04c004c404ea07ea07ec07ee07f207fe080008020806085609260928092c092e093409360938093a093c096609680a6d0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq477 r) rfl
  let h5 := pos h (eq479 r) rfl
  let h6 := pos h (eq609 r) rfl
  let h7 := pos h (eq611 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1018 r) rfl
  let h14 := pos h (eq553 r) rfl
  let h15 := pos h (eq554 r) rfl
  let h16 := pos h (eq556 r) rfl
  let h17 := pos h (eq557 r) rfl
  let h18 := pos h (eq558 r) rfl
  let h19 := pos h (eq1172 r) rfl
  let h20 := pos h (eq1173 r) rfl
  let h21 := pos h (eq1175 r) rfl
  let h22 := pos h (eq1176 r) rfl
  let h23 := pos h (eq1024 r) rfl
  let h24 := pos h (eq1025 r) rfl
  let h25 := pos h (eq1026 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq421 r) rfl
  let h28 := pos h (eq422 r) rfl
  let h29 := pos h (eq424 r) rfl
  let h30 := pos h (eq425 r) rfl
  let h31 := pos h (eq426 r) rfl
  let h32 := pos h (eq1179 r) rfl
  let h33 := pos h (eq1180 r) rfl
  let h34 := pos h (eq1181 r) rfl
  let h35 := pos h (eq1182 r) rfl
  let h36 := pos h (eq1183 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq498 r) rfl
  let h39 := pos h (eq630 r) rfl
  fourTest r.q 7 2 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_9_up r 7 h4 h5)
    (cut7_3_9_up r 2 h6 h7)
    (cut7_9_z_up r 9 3 h8 h9)
    (cut2_7_z_9p r 7 h10 h11 h12 h13)
    (cut2_3_7_up r 2 h14 h15 h16 h17 h18)
    (cut2_9_7_up r 3 h19 h20 h21 h22)
    (cut3_7_z_9p r 2 h23 h24 h25 h26)
    (cut3_2_z_7p r 2 h27 h28 h29 h30 h31)
    (cut3_9_z_up r 2 3 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 3 9 h37)
    (cut9_2_z_up r 3 7 h38)
    (cut9_3_z_up r 3 2 h39)

theorem seed16043 (r : Model) : Yes (asgn r) (seeds 16043) :=
  moveClause r 16043 (sparseMask 0x18b02ff0348034a034e0350035203b803ba0450045204560458045a04c004c207ea07ec07ee07f007fe08000802080409940996099a099c09a009a209a409a609a809ca09cc0a6d0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq477 r) rfl
  let h5 := pos h (eq478 r) rfl
  let h6 := pos h (eq609 r) rfl
  let h7 := pos h (eq610 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq553 r) rfl
  let h15 := pos h (eq554 r) rfl
  let h16 := pos h (eq556 r) rfl
  let h17 := pos h (eq557 r) rfl
  let h18 := pos h (eq558 r) rfl
  let h19 := pos h (eq1227 r) rfl
  let h20 := pos h (eq1228 r) rfl
  let h21 := pos h (eq1230 r) rfl
  let h22 := pos h (eq1231 r) rfl
  let h23 := pos h (eq1024 r) rfl
  let h24 := pos h (eq1025 r) rfl
  let h25 := pos h (eq1026 r) rfl
  let h26 := pos h (eq1027 r) rfl
  let h27 := pos h (eq421 r) rfl
  let h28 := pos h (eq422 r) rfl
  let h29 := pos h (eq424 r) rfl
  let h30 := pos h (eq425 r) rfl
  let h31 := pos h (eq426 r) rfl
  let h32 := pos h (eq1233 r) rfl
  let h33 := pos h (eq1234 r) rfl
  let h34 := pos h (eq1235 r) rfl
  let h35 := pos h (eq1236 r) rfl
  let h36 := pos h (eq1237 r) rfl
  fourTest r.q 7 2 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_10_up r 7 h4 h5)
    (cut7_3_10_up r 2 h6 h7)
    (cut7_10_z_up r 10 3 h8 h9)
    (cut2_7_z_10p r 7 h10 h11 h12 h13)
    (cut2_3_7_up r 2 h14 h15 h16 h17 h18)
    (cut2_10_7_up r 3 h19 h20 h21 h22)
    (cut3_7_z_10p r 2 h23 h24 h25 h26)
    (cut3_2_z_7p r 2 h27 h28 h29 h30 h31)
    (cut3_10_z_up r 2 3 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 3 10)
    (cut10_2_z_up r 3 7)
    (cut10_3_z_up r 3 2)

theorem seed16044 (r : Model) : Yes (asgn r) (seeds 16044) :=
  moveClause r 16044 (sparseMask 0x18302ff036a036c03700372037403ba03bc03ce03d00558055a055e0560056205c405c605d805da07ea07ec07f007f2081208140818081a0848084a0898089a089e08a008bc08be08c008c208c408ec08ee0a7d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq478 r) rfl
  let h5 := pos h (eq479 r) rfl
  let h6 := pos h (eq739 r) rfl
  let h7 := pos h (eq740 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1017 r) rfl
  let h13 := pos h (eq1018 r) rfl
  let h14 := pos h (eq685 r) rfl
  let h15 := pos h (eq686 r) rfl
  let h16 := pos h (eq688 r) rfl
  let h17 := pos h (eq689 r) rfl
  let h18 := pos h (eq690 r) rfl
  let h19 := pos h (eq1101 r) rfl
  let h20 := pos h (eq1102 r) rfl
  let h21 := pos h (eq1104 r) rfl
  let h22 := pos h (eq1105 r) rfl
  let h23 := pos h (eq1034 r) rfl
  let h24 := pos h (eq1035 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq438 r) rfl
  let h28 := pos h (eq439 r) rfl
  let h29 := pos h (eq441 r) rfl
  let h30 := pos h (eq442 r) rfl
  let h31 := pos h (eq443 r) rfl
  let h32 := pos h (eq1119 r) rfl
  let h33 := pos h (eq1120 r) rfl
  let h34 := pos h (eq1121 r) rfl
  let h35 := pos h (eq1122 r) rfl
  let h36 := pos h (eq1123 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq488 r) rfl
  let h40 := pos h (eq489 r) rfl
  let h41 := pos h (eq749 r) rfl
  let h42 := pos h (eq750 r) rfl
  fourTest r.q 7 2 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_8_up r 7 h4 h5)
    (cut7_4_8_up r 2 h6 h7)
    (cut7_8_z_up r 8 4 h8 h9)
    (cut2_7_z_8p r 7 h10 h11 h12 h13)
    (cut2_4_7_up r 2 h14 h15 h16 h17 h18)
    (cut2_8_7_up r 4 h19 h20 h21 h22)
    (cut4_7_z_8p r 2 h23 h24 h25 h26)
    (cut4_2_z_7p r 2 h27 h28 h29 h30 h31)
    (cut4_8_z_up r 2 4 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 4 8 h37 h38)
    (cut8_2_z_up r 4 7 h39 h40)
    (cut8_4_z_up r 4 2 h41 h42)

theorem seed16045 (r : Model) : Yes (asgn r) (seeds 16045) :=
  moveClause r 16045 (sparseMask 0x18702ff036a036c03700372037403b803bc03e20558055a055e0560056205c205c605ec07ea07ec07ee07f2081208140816081a085609260928092c092e0942094409460948094a096609680a7d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq477 r) rfl
  let h5 := pos h (eq479 r) rfl
  let h6 := pos h (eq738 r) rfl
  let h7 := pos h (eq740 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1018 r) rfl
  let h14 := pos h (eq685 r) rfl
  let h15 := pos h (eq686 r) rfl
  let h16 := pos h (eq688 r) rfl
  let h17 := pos h (eq689 r) rfl
  let h18 := pos h (eq690 r) rfl
  let h19 := pos h (eq1172 r) rfl
  let h20 := pos h (eq1173 r) rfl
  let h21 := pos h (eq1175 r) rfl
  let h22 := pos h (eq1176 r) rfl
  let h23 := pos h (eq1034 r) rfl
  let h24 := pos h (eq1035 r) rfl
  let h25 := pos h (eq1036 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq438 r) rfl
  let h28 := pos h (eq439 r) rfl
  let h29 := pos h (eq441 r) rfl
  let h30 := pos h (eq442 r) rfl
  let h31 := pos h (eq443 r) rfl
  let h32 := pos h (eq1186 r) rfl
  let h33 := pos h (eq1187 r) rfl
  let h34 := pos h (eq1188 r) rfl
  let h35 := pos h (eq1189 r) rfl
  let h36 := pos h (eq1190 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq498 r) rfl
  let h39 := pos h (eq759 r) rfl
  fourTest r.q 7 2 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_9_up r 7 h4 h5)
    (cut7_4_9_up r 2 h6 h7)
    (cut7_9_z_up r 9 4 h8 h9)
    (cut2_7_z_9p r 7 h10 h11 h12 h13)
    (cut2_4_7_up r 2 h14 h15 h16 h17 h18)
    (cut2_9_7_up r 4 h19 h20 h21 h22)
    (cut4_7_z_9p r 2 h23 h24 h25 h26)
    (cut4_2_z_7p r 2 h27 h28 h29 h30 h31)
    (cut4_9_z_up r 2 4 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 4 9 h37)
    (cut9_2_z_up r 4 7 h38)
    (cut9_4_z_up r 4 2 h39)

theorem seed16046 (r : Model) : Yes (asgn r) (seeds 16046) :=
  moveClause r 16046 (sparseMask 0x18b02ff036a036c03700372037403b803ba0558055a055e0560056205c205c407ea07ec07ee07f0081208140816081809940996099a099c09ac09ae09b009b209b409ca09cc0a7d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq477 r) rfl
  let h5 := pos h (eq478 r) rfl
  let h6 := pos h (eq738 r) rfl
  let h7 := pos h (eq739 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq685 r) rfl
  let h15 := pos h (eq686 r) rfl
  let h16 := pos h (eq688 r) rfl
  let h17 := pos h (eq689 r) rfl
  let h18 := pos h (eq690 r) rfl
  let h19 := pos h (eq1227 r) rfl
  let h20 := pos h (eq1228 r) rfl
  let h21 := pos h (eq1230 r) rfl
  let h22 := pos h (eq1231 r) rfl
  let h23 := pos h (eq1034 r) rfl
  let h24 := pos h (eq1035 r) rfl
  let h25 := pos h (eq1036 r) rfl
  let h26 := pos h (eq1037 r) rfl
  let h27 := pos h (eq438 r) rfl
  let h28 := pos h (eq439 r) rfl
  let h29 := pos h (eq441 r) rfl
  let h30 := pos h (eq442 r) rfl
  let h31 := pos h (eq443 r) rfl
  let h32 := pos h (eq1239 r) rfl
  let h33 := pos h (eq1240 r) rfl
  let h34 := pos h (eq1241 r) rfl
  let h35 := pos h (eq1242 r) rfl
  let h36 := pos h (eq1243 r) rfl
  fourTest r.q 7 2 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_10_up r 7 h4 h5)
    (cut7_4_10_up r 2 h6 h7)
    (cut7_10_z_up r 10 4 h8 h9)
    (cut2_7_z_10p r 7 h10 h11 h12 h13)
    (cut2_4_7_up r 2 h14 h15 h16 h17 h18)
    (cut2_10_7_up r 4 h19 h20 h21 h22)
    (cut4_7_z_10p r 2 h23 h24 h25 h26)
    (cut4_2_z_7p r 2 h27 h28 h29 h30 h31)
    (cut4_10_z_up r 2 4 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 4 10)
    (cut10_2_z_up r 4 7)
    (cut10_4_z_up r 4 2)

theorem seed16047 (r : Model) : Yes (asgn r) (seeds 16047) :=
  moveClause r 16047 (sparseMask 0x18302ff0386038a038c038e03ba03bc03ce03d0064c06500652065406ac06ae06be06c007ea07ec07f007f20826082a082c0848084a0865089a089e08a008ce08d008d208d408ec08ee0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq478 r) rfl
  let h5 := pos h (eq479 r) rfl
  let h6 := pos h (eq855 r) rfl
  let h7 := pos h (eq856 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1017 r) rfl
  let h13 := pos h (eq1018 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq811 r) rfl
  let h18 := pos h (eq1102 r) rfl
  let h19 := pos h (eq1104 r) rfl
  let h20 := pos h (eq1105 r) rfl
  let h21 := pos h (eq1044 r) rfl
  let h22 := pos h (eq1046 r) rfl
  let h23 := pos h (eq1047 r) rfl
  let h24 := pos h (eq452 r) rfl
  let h25 := pos h (eq454 r) rfl
  let h26 := pos h (eq455 r) rfl
  let h27 := pos h (eq456 r) rfl
  let h28 := pos h (eq1128 r) rfl
  let h29 := pos h (eq1129 r) rfl
  let h30 := pos h (eq1130 r) rfl
  let h31 := pos h (eq1131 r) rfl
  let h32 := pos h (eq1061 r) rfl
  let h33 := pos h (eq1062 r) rfl
  let h34 := pos h (eq488 r) rfl
  let h35 := pos h (eq489 r) rfl
  let h36 := pos h (eq864 r) rfl
  let h37 := pos h (eq865 r) rfl
  fourTest r.q 7 2 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_8_up r 7 h4 h5)
    (cut7_5_8_up r 2 h6 h7)
    (cut7_8_z_up r 8 5 h8 h9)
    (cut2_7_z_8p r 7 h10 h11 h12 h13)
    (cut2_5_7_up r 2 h14 h15 h16 h17)
    (cut2_8_7_5p r h18 h19 h20)
    (cut5_7_z_8p r 2 h21 h22 h23)
    (cut5_2_z_7p r 2 h24 h25 h26 h27)
    (cut5_8_z_up r 2 5 h28 h29 h30 h31)
    (cut8_7_z_up r 5 8 h32 h33)
    (cut8_2_z_up r 5 7 h34 h35)
    (cut8_5_z_up r 5 2 h36 h37)

theorem seed16048 (r : Model) : Yes (asgn r) (seeds 16048) :=
  moveClause r 16048 (sparseMask 0x18702ff0386038a038c038e03b803bc03e2064c06500652065406aa06ae06d007ea07ec07ee07f208260828082c085608fd0928092c092e0950095209540956096609680a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq477 r) rfl
  let h5 := pos h (eq479 r) rfl
  let h6 := pos h (eq854 r) rfl
  let h7 := pos h (eq856 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1018 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq811 r) rfl
  let h18 := pos h (eq1173 r) rfl
  let h19 := pos h (eq1175 r) rfl
  let h20 := pos h (eq1176 r) rfl
  let h21 := pos h (eq1044 r) rfl
  let h22 := pos h (eq1045 r) rfl
  let h23 := pos h (eq1047 r) rfl
  let h24 := pos h (eq452 r) rfl
  let h25 := pos h (eq454 r) rfl
  let h26 := pos h (eq455 r) rfl
  let h27 := pos h (eq456 r) rfl
  let h28 := pos h (eq1193 r) rfl
  let h29 := pos h (eq1194 r) rfl
  let h30 := pos h (eq1195 r) rfl
  let h31 := pos h (eq1196 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq498 r) rfl
  let h34 := pos h (eq873 r) rfl
  fourTest r.q 7 2 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_9_up r 7 h4 h5)
    (cut7_5_9_up r 2 h6 h7)
    (cut7_9_z_up r 9 5 h8 h9)
    (cut2_7_z_9p r 7 h10 h11 h12 h13)
    (cut2_5_7_up r 2 h14 h15 h16 h17)
    (cut2_9_7_5p r h18 h19 h20)
    (cut5_7_z_9p r 2 h21 h22 h23)
    (cut5_2_z_7p r 2 h24 h25 h26 h27)
    (cut5_9_z_up r 2 5 h28 h29 h30 h31)
    (cut9_7_z_up r 5 9 h32)
    (cut9_2_z_up r 5 7 h33)
    (cut9_5_z_up r 5 2 h34)

theorem seed16049 (r : Model) : Yes (asgn r) (seeds 16049) :=
  moveClause r 16049 (sparseMask 0x18b02ff0386038a038c038e03b803ba064c06500652065406aa06ac07ea07ec07ee07f008260828082a09710996099a099c09b809ba09bc09be09ca09cc0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq477 r) rfl
  let h5 := pos h (eq478 r) rfl
  let h6 := pos h (eq854 r) rfl
  let h7 := pos h (eq855 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq811 r) rfl
  let h18 := pos h (eq1228 r) rfl
  let h19 := pos h (eq1230 r) rfl
  let h20 := pos h (eq1231 r) rfl
  let h21 := pos h (eq1044 r) rfl
  let h22 := pos h (eq1045 r) rfl
  let h23 := pos h (eq1046 r) rfl
  let h24 := pos h (eq452 r) rfl
  let h25 := pos h (eq454 r) rfl
  let h26 := pos h (eq455 r) rfl
  let h27 := pos h (eq456 r) rfl
  let h28 := pos h (eq1245 r) rfl
  let h29 := pos h (eq1246 r) rfl
  let h30 := pos h (eq1247 r) rfl
  let h31 := pos h (eq1248 r) rfl
  fourTest r.q 7 2 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_10_up r 7 h4 h5)
    (cut7_5_10_up r 2 h6 h7)
    (cut7_10_z_up r 10 5 h8 h9)
    (cut2_7_z_10p r 7 h10 h11 h12 h13)
    (cut2_5_7_up r 2 h14 h15 h16 h17)
    (cut2_10_7_5p r h18 h19 h20)
    (cut5_7_z_10p r 2 h21 h22 h23)
    (cut5_2_z_7p r 2 h24 h25 h26 h27)
    (cut5_10_z_up r 2 5 h28 h29 h30 h31)
    (cut10_7_z_up r 5 10)
    (cut10_2_z_up r 5 7)
    (cut10_5_z_up r 5 2)

theorem seed16050 (r : Model) : Yes (asgn r) (seeds 16050) :=
  moveClause r 16050 (sparseMask 0x18302ff03a203a403a603ba03bc03ce03d00726072a072c072e077e0780078e079007ea07ec07f007f2083a083c0848084a08690898089e08a008de08e008e208ec08ee0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq478 r) rfl
  let h5 := pos h (eq479 r) rfl
  let h6 := pos h (eq960 r) rfl
  let h7 := pos h (eq961 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1017 r) rfl
  let h13 := pos h (eq1018 r) rfl
  let h14 := pos h (eq916 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq919 r) rfl
  let h17 := pos h (eq920 r) rfl
  let h18 := pos h (eq1101 r) rfl
  let h19 := pos h (eq1104 r) rfl
  let h20 := pos h (eq1105 r) rfl
  let h21 := pos h (eq1054 r) rfl
  let h22 := pos h (eq1055 r) rfl
  let h23 := pos h (eq466 r) rfl
  let h24 := pos h (eq467 r) rfl
  let h25 := pos h (eq468 r) rfl
  let h26 := pos h (eq1136 r) rfl
  let h27 := pos h (eq1137 r) rfl
  let h28 := pos h (eq1138 r) rfl
  let h29 := pos h (eq1061 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq488 r) rfl
  let h32 := pos h (eq489 r) rfl
  let h33 := pos h (eq968 r) rfl
  let h34 := pos h (eq969 r) rfl
  fourTest r.q 7 2 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_8_up r 7 h4 h5)
    (cut7_6_8_up r 2 h6 h7)
    (cut7_8_z_up r 8 6 h8 h9)
    (cut2_7_z_8p r 7 h10 h11 h12 h13)
    (cut2_6_7_up r 2 h14 h15 h16 h17)
    (cut2_8_7_6p r h18 h19 h20)
    (cut6_7_z_8p r 2 h21 h22)
    (cut6_2_z_7p r 2 h23 h24 h25)
    (cut6_8_z_up r 2 6 h26 h27 h28)
    (cut8_7_z_up r 6 8 h29 h30)
    (cut8_2_z_up r 6 7 h31 h32)
    (cut8_6_z_up r 6 2 h33 h34)

theorem seed16051 (r : Model) : Yes (asgn r) (seeds 16051) :=
  moveClause r 16051 (sparseMask 0x18b02ff03a203a403a603b803ba0726072a072c072e077c077e07ea07ec07ee07f00838083a09750994099a099c09c209c409c609ca09cc0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq477 r) rfl
  let h5 := pos h (eq478 r) rfl
  let h6 := pos h (eq959 r) rfl
  let h7 := pos h (eq960 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1014 r) rfl
  let h11 := pos h (eq1015 r) rfl
  let h12 := pos h (eq1016 r) rfl
  let h13 := pos h (eq1017 r) rfl
  let h14 := pos h (eq916 r) rfl
  let h15 := pos h (eq918 r) rfl
  let h16 := pos h (eq919 r) rfl
  let h17 := pos h (eq920 r) rfl
  let h18 := pos h (eq1227 r) rfl
  let h19 := pos h (eq1230 r) rfl
  let h20 := pos h (eq1231 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1054 r) rfl
  let h23 := pos h (eq466 r) rfl
  let h24 := pos h (eq467 r) rfl
  let h25 := pos h (eq468 r) rfl
  let h26 := pos h (eq1250 r) rfl
  let h27 := pos h (eq1251 r) rfl
  let h28 := pos h (eq1252 r) rfl
  fourTest r.q 7 2 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_10_up r 7 h4 h5)
    (cut7_6_10_up r 2 h6 h7)
    (cut7_10_z_up r 10 6 h8 h9)
    (cut2_7_z_10p r 7 h10 h11 h12 h13)
    (cut2_6_7_up r 2 h14 h15 h16 h17)
    (cut2_10_7_6p r h18 h19 h20)
    (cut6_7_z_10p r 2 h21 h22)
    (cut6_2_z_7p r 2 h23 h24 h25)
    (cut6_10_z_up r 2 6 h26 h27 h28)
    (cut10_7_z_up r 6 10)
    (cut10_2_z_up r 6 7)
    (cut10_6_z_up r 6 2)

theorem seed16052 (r : Model) : Yes (asgn r) (seeds 16052) :=
  moveClause r 16052 (sparseMask 0x18302ff03ba03bc03d003e207ea07ec07f007f2084a085608730898089a08a008ee08f609260928092c092e0968096e0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq478 r) rfl
  let h5 := pos h (eq479 r) rfl
  let h6 := pos h (eq1205 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1015 r) rfl
  let h10 := pos h (eq1017 r) rfl
  let h11 := pos h (eq1018 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1175 r) rfl
  let h15 := pos h (eq1176 r) rfl
  let h16 := pos h (eq1101 r) rfl
  let h17 := pos h (eq1102 r) rfl
  let h18 := pos h (eq1105 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq1148 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq489 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fourTest r.q 7 2 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_2_8_up r 7 h4 h5)
    (cut7_9_8_up r 2 h6)
    (cut7_8_z_9p r 8 h7)
    (cut2_7_z_8p r 7 h8 h9 h10 h11)
    (cut2_9_7_up r 2 h12 h13 h14 h15)
    (cut2_8_7_9p r h16 h17 h18)
    (cut9_7_z_up r 2 8 h19)
    (cut9_2_z_up r 2 7 h20)
    (cut9_8_z_up r 2 9 h21)
    (cut8_7_9_up r 8 h22)
    (cut8_2_9_up r 7 h23)
    (cut8_9_z_up r 9 2 h24)

theorem seed16053 (r : Model) : Yes (asgn r) (seeds 16053) :=
  moveClause r 16053 (sparseMask 0x18b02ff03b803ba03e207ea07ec07ee07f009260928092c092e0966098109940996099a09ca0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq477 r) rfl
  let h5 := pos h (eq478 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1254 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1015 r) rfl
  let h10 := pos h (eq1016 r) rfl
  let h11 := pos h (eq1017 r) rfl
  let h12 := pos h (eq1172 r) rfl
  let h13 := pos h (eq1173 r) rfl
  let h14 := pos h (eq1175 r) rfl
  let h15 := pos h (eq1176 r) rfl
  let h16 := pos h (eq1227 r) rfl
  let h17 := pos h (eq1228 r) rfl
  let h18 := pos h (eq1230 r) rfl
  let h19 := pos h (eq498 r) rfl
  fourTest r.q 7 2 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_2_10_up r 7 h4 h5)
    (cut7_9_10_up r 2 h6)
    (cut7_10_z_9p r 10 h7)
    (cut2_7_z_10p r 7 h8 h9 h10 h11)
    (cut2_9_7_up r 2 h12 h13 h14 h15)
    (cut2_10_7_9p r h16 h17 h18)
    (cut9_7_z_10p r 2)
    (cut9_2_z_up r 2 7 h19)
    (cut9_10_z_up r 2 9)
    (cut10_7_z_up r 9 10)
    (cut10_2_z_up r 9 7)
    (cut10_9_z_up r 9 2)

theorem seed16054 (r : Model) : Yes (asgn r) (seeds 16054) :=
  moveClause r 16054 (sparseMask 0x18302ff03ba03bc03ce07ea07ec07f007f2084808790898089a089e08ec09940996099a099c09cc09d00ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq478 r) rfl
  let h5 := pos h (eq479 r) rfl
  let h6 := pos h (eq1255 r) rfl
  let h7 := pos h (eq1143 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1015 r) rfl
  let h10 := pos h (eq1017 r) rfl
  let h11 := pos h (eq1018 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1230 r) rfl
  let h15 := pos h (eq1231 r) rfl
  let h16 := pos h (eq1101 r) rfl
  let h17 := pos h (eq1102 r) rfl
  let h18 := pos h (eq1104 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq488 r) rfl
  let h21 := pos h (eq1257 r) rfl
  fourTest r.q 7 2 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_2_8_up r 7 h4 h5)
    (cut7_10_8_up r 2 h6)
    (cut7_8_z_10p r 8 h7)
    (cut2_7_z_8p r 7 h8 h9 h10 h11)
    (cut2_10_7_up r 2 h12 h13 h14 h15)
    (cut2_8_7_10p r h16 h17 h18)
    (cut10_7_z_up r 2 8)
    (cut10_2_z_up r 2 7)
    (cut10_8_z_up r 2 10)
    (cut8_7_10_up r 8 h19)
    (cut8_2_10_up r 7 h20)
    (cut8_10_z_up r 10 2 h21)

theorem seed16055 (r : Model) : Yes (asgn r) (seeds 16055) :=
  moveClause r 16055 (sparseMask 0x18702ff03b803bc07ea07ec07ee07f2090f09260928092c096609940996099a099c09ca0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq385 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq477 r) rfl
  let h5 := pos h (eq479 r) rfl
  let h6 := pos h (eq1254 r) rfl
  let h7 := pos h (eq1204 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1015 r) rfl
  let h10 := pos h (eq1016 r) rfl
  let h11 := pos h (eq1018 r) rfl
  let h12 := pos h (eq1227 r) rfl
  let h13 := pos h (eq1228 r) rfl
  let h14 := pos h (eq1230 r) rfl
  let h15 := pos h (eq1231 r) rfl
  let h16 := pos h (eq1172 r) rfl
  let h17 := pos h (eq1173 r) rfl
  let h18 := pos h (eq1175 r) rfl
  fourTest r.q 7 2 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_2_9_up r 7 h4 h5)
    (cut7_10_9_up r 2 h6)
    (cut7_9_z_10p r 9 h7)
    (cut2_7_z_9p r 7 h8 h9 h10 h11)
    (cut2_10_7_up r 2 h12 h13 h14 h15)
    (cut2_9_7_10p r h16 h17 h18)
    (cut10_7_z_up r 2 9)
    (cut10_2_z_up r 2 7)
    (cut10_9_z_up r 2 10)
    (cut9_7_10_up r 9)
    (cut9_2_10_up r 7)
    (cut9_10_z_up r 10 2)

theorem seed16056 (r : Model) : Yes (asgn r) (seeds 16056) :=
  moveClause r 16056 (sparseMask 0xc800cc00d400d800dc0183018a018e01a601aa0404040a040d0416041c042204c204c404d604d807b407b807c407ca07fe0800080408060848084a0868086c08700876087c08aa08ac08b008b208ec08ee09e90c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq610 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq198 r) rfl
  let h7 := pos h (eq200 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1024 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1027 r) rfl
  let h13 := pos h (eq1028 r) rfl
  let h14 := pos h (eq101 r) rfl
  let h15 := pos h (eq103 r) rfl
  let h16 := pos h (eq107 r) rfl
  let h17 := pos h (eq109 r) rfl
  let h18 := pos h (eq111 r) rfl
  let h19 := pos h (eq1110 r) rfl
  let h20 := pos h (eq1111 r) rfl
  let h21 := pos h (eq1113 r) rfl
  let h22 := pos h (eq1114 r) rfl
  let h23 := pos h (eq987 r) rfl
  let h24 := pos h (eq989 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq515 r) rfl
  let h28 := pos h (eq518 r) rfl
  let h29 := pos h (eq524 r) rfl
  let h30 := pos h (eq527 r) rfl
  let h31 := pos h (eq530 r) rfl
  let h32 := pos h (eq1077 r) rfl
  let h33 := pos h (eq1079 r) rfl
  let h34 := pos h (eq1081 r) rfl
  let h35 := pos h (eq1084 r) rfl
  let h36 := pos h (eq1087 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq620 r) rfl
  let h40 := pos h (eq621 r) rfl
  let h41 := pos h (eq212 r) rfl
  let h42 := pos h (eq214 r) rfl
  fourTest r.q 7 3 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_8_up r 7 h4 h5)
    (cut7_0_8_up r 3 h6 h7)
    (cut7_8_z_up r 8 0 h8 h9)
    (cut3_7_z_8p r 7 h10 h11 h12 h13)
    (cut3_0_7_up r 3 h14 h15 h16 h17 h18)
    (cut3_8_7_up r 0 h19 h20 h21 h22)
    (cut0_7_z_8p r 3 h23 h24 h25 h26)
    (cut0_3_z_7p r 3 h27 h28 h29 h30 h31)
    (cut0_8_z_up r 3 0 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 0 8 h37 h38)
    (cut8_3_z_up r 0 7 h39 h40)
    (cut8_0_z_up r 0 3 h41 h42)

theorem seed16057 (r : Model) : Yes (asgn r) (seeds 16057) :=
  moveClause r 16057 (sparseMask 0xc800cc00d400d800dc01860187018e01c00404040a040d0416041c042204c004c404ea07b407b807be07ca07fe0800080208060856090009040908090c091209340936093a093c0966096809e90c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq609 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq196 r) rfl
  let h7 := pos h (eq200 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1024 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1026 r) rfl
  let h13 := pos h (eq1028 r) rfl
  let h14 := pos h (eq101 r) rfl
  let h15 := pos h (eq103 r) rfl
  let h16 := pos h (eq107 r) rfl
  let h17 := pos h (eq109 r) rfl
  let h18 := pos h (eq111 r) rfl
  let h19 := pos h (eq1179 r) rfl
  let h20 := pos h (eq1180 r) rfl
  let h21 := pos h (eq1182 r) rfl
  let h22 := pos h (eq1183 r) rfl
  let h23 := pos h (eq987 r) rfl
  let h24 := pos h (eq989 r) rfl
  let h25 := pos h (eq992 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq515 r) rfl
  let h28 := pos h (eq518 r) rfl
  let h29 := pos h (eq524 r) rfl
  let h30 := pos h (eq527 r) rfl
  let h31 := pos h (eq530 r) rfl
  let h32 := pos h (eq1153 r) rfl
  let h33 := pos h (eq1155 r) rfl
  let h34 := pos h (eq1157 r) rfl
  let h35 := pos h (eq1159 r) rfl
  let h36 := pos h (eq1162 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq630 r) rfl
  let h39 := pos h (eq225 r) rfl
  fourTest r.q 7 3 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_9_up r 7 h4 h5)
    (cut7_0_9_up r 3 h6 h7)
    (cut7_9_z_up r 9 0 h8 h9)
    (cut3_7_z_9p r 7 h10 h11 h12 h13)
    (cut3_0_7_up r 3 h14 h15 h16 h17 h18)
    (cut3_9_7_up r 0 h19 h20 h21 h22)
    (cut0_7_z_9p r 3 h23 h24 h25 h26)
    (cut0_3_z_7p r 3 h27 h28 h29 h30 h31)
    (cut0_9_z_up r 3 0 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 0 9 h37)
    (cut9_3_z_up r 0 7 h38)
    (cut9_0_z_up r 0 3 h39)

theorem seed16058 (r : Model) : Yes (asgn r) (seeds 16058) :=
  moveClause r 16058 (sparseMask 0xc800cc00d400d800dc0186018a018b0404040a040d0416041c042204c004c207b407b807be07c407fe08000802080409740978097c0980098409a009a209a609a809ca09cc09e90ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq609 r) rfl
  let h5 := pos h (eq610 r) rfl
  let h6 := pos h (eq196 r) rfl
  let h7 := pos h (eq198 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1024 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1026 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq101 r) rfl
  let h15 := pos h (eq103 r) rfl
  let h16 := pos h (eq107 r) rfl
  let h17 := pos h (eq109 r) rfl
  let h18 := pos h (eq111 r) rfl
  let h19 := pos h (eq1233 r) rfl
  let h20 := pos h (eq1234 r) rfl
  let h21 := pos h (eq1236 r) rfl
  let h22 := pos h (eq1237 r) rfl
  let h23 := pos h (eq987 r) rfl
  let h24 := pos h (eq989 r) rfl
  let h25 := pos h (eq992 r) rfl
  let h26 := pos h (eq995 r) rfl
  let h27 := pos h (eq515 r) rfl
  let h28 := pos h (eq518 r) rfl
  let h29 := pos h (eq524 r) rfl
  let h30 := pos h (eq527 r) rfl
  let h31 := pos h (eq530 r) rfl
  let h32 := pos h (eq1211 r) rfl
  let h33 := pos h (eq1213 r) rfl
  let h34 := pos h (eq1215 r) rfl
  let h35 := pos h (eq1217 r) rfl
  let h36 := pos h (eq1219 r) rfl
  fourTest r.q 7 3 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_10_up r 7 h4 h5)
    (cut7_0_10_up r 3 h6 h7)
    (cut7_10_z_up r 10 0 h8 h9)
    (cut3_7_z_10p r 7 h10 h11 h12 h13)
    (cut3_0_7_up r 3 h14 h15 h16 h17 h18)
    (cut3_10_7_up r 0 h19 h20 h21 h22)
    (cut0_7_z_10p r 3 h23 h24 h25 h26)
    (cut0_3_z_7p r 3 h27 h28 h29 h30 h31)
    (cut0_10_z_up r 3 0 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 0 10)
    (cut10_3_z_up r 0 7)
    (cut10_0_z_up r 0 3)

theorem seed16059 (r : Model) : Yes (asgn r) (seeds 16059) :=
  moveClause r 16059 (sparseMask 0x183023a023c02400242024402ac02ae02c002c2040d04340436043a043c043e04c204c404d604d807d607d807dc07de07fe0800080408060848084a08860888088a088c088e08aa08ac08b008b208ec08ee0a410ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq610 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq343 r) rfl
  let h7 := pos h (eq344 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1024 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1027 r) rfl
  let h13 := pos h (eq1028 r) rfl
  let h14 := pos h (eq286 r) rfl
  let h15 := pos h (eq287 r) rfl
  let h16 := pos h (eq289 r) rfl
  let h17 := pos h (eq290 r) rfl
  let h18 := pos h (eq291 r) rfl
  let h19 := pos h (eq1110 r) rfl
  let h20 := pos h (eq1111 r) rfl
  let h21 := pos h (eq1113 r) rfl
  let h22 := pos h (eq1114 r) rfl
  let h23 := pos h (eq1004 r) rfl
  let h24 := pos h (eq1005 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq539 r) rfl
  let h28 := pos h (eq540 r) rfl
  let h29 := pos h (eq542 r) rfl
  let h30 := pos h (eq543 r) rfl
  let h31 := pos h (eq544 r) rfl
  let h32 := pos h (eq1092 r) rfl
  let h33 := pos h (eq1093 r) rfl
  let h34 := pos h (eq1094 r) rfl
  let h35 := pos h (eq1095 r) rfl
  let h36 := pos h (eq1096 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq620 r) rfl
  let h40 := pos h (eq621 r) rfl
  let h41 := pos h (eq353 r) rfl
  let h42 := pos h (eq354 r) rfl
  fourTest r.q 7 3 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_8_up r 7 h4 h5)
    (cut7_1_8_up r 3 h6 h7)
    (cut7_8_z_up r 8 1 h8 h9)
    (cut3_7_z_8p r 7 h10 h11 h12 h13)
    (cut3_1_7_up r 3 h14 h15 h16 h17 h18)
    (cut3_8_7_up r 1 h19 h20 h21 h22)
    (cut1_7_z_8p r 3 h23 h24 h25 h26)
    (cut1_3_z_7p r 3 h27 h28 h29 h30 h31)
    (cut1_8_z_up r 3 1 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 1 8 h37 h38)
    (cut8_3_z_up r 1 7 h39 h40)
    (cut8_1_z_up r 1 3 h41 h42)

theorem seed16060 (r : Model) : Yes (asgn r) (seeds 16060) :=
  moveClause r 16060 (sparseMask 0x187023a023c02400242024402aa02ae02d4040d04340436043a043c043e04c004c404ea07d607d807da07de07fe08000802080608560918091a091c091e092009340936093a093c096609680a490ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq609 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq342 r) rfl
  let h7 := pos h (eq344 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1024 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1026 r) rfl
  let h13 := pos h (eq1028 r) rfl
  let h14 := pos h (eq286 r) rfl
  let h15 := pos h (eq287 r) rfl
  let h16 := pos h (eq289 r) rfl
  let h17 := pos h (eq290 r) rfl
  let h18 := pos h (eq291 r) rfl
  let h19 := pos h (eq1179 r) rfl
  let h20 := pos h (eq1180 r) rfl
  let h21 := pos h (eq1182 r) rfl
  let h22 := pos h (eq1183 r) rfl
  let h23 := pos h (eq1004 r) rfl
  let h24 := pos h (eq1005 r) rfl
  let h25 := pos h (eq1006 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq539 r) rfl
  let h28 := pos h (eq540 r) rfl
  let h29 := pos h (eq542 r) rfl
  let h30 := pos h (eq543 r) rfl
  let h31 := pos h (eq544 r) rfl
  let h32 := pos h (eq1165 r) rfl
  let h33 := pos h (eq1166 r) rfl
  let h34 := pos h (eq1167 r) rfl
  let h35 := pos h (eq1168 r) rfl
  let h36 := pos h (eq1169 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq630 r) rfl
  let h39 := pos h (eq363 r) rfl
  fourTest r.q 7 3 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_9_up r 7 h4 h5)
    (cut7_1_9_up r 3 h6 h7)
    (cut7_9_z_up r 9 1 h8 h9)
    (cut3_7_z_9p r 7 h10 h11 h12 h13)
    (cut3_1_7_up r 3 h14 h15 h16 h17 h18)
    (cut3_9_7_up r 1 h19 h20 h21 h22)
    (cut1_7_z_9p r 3 h23 h24 h25 h26)
    (cut1_3_z_7p r 3 h27 h28 h29 h30 h31)
    (cut1_9_z_up r 3 1 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 1 9 h37)
    (cut9_3_z_up r 1 7 h38)
    (cut9_1_z_up r 1 3 h39)

theorem seed16061 (r : Model) : Yes (asgn r) (seeds 16061) :=
  moveClause r 16061 (sparseMask 0x18b023a023c02400242024402aa02ac040d04340436043a043c043e04c004c207d607d807da07dc07fe0800080208040988098a098c098e099009a009a209a609a809ca09cc0a4d0ac3) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq609 r) rfl
  let h5 := pos h (eq610 r) rfl
  let h6 := pos h (eq342 r) rfl
  let h7 := pos h (eq343 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1024 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1026 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq286 r) rfl
  let h15 := pos h (eq287 r) rfl
  let h16 := pos h (eq289 r) rfl
  let h17 := pos h (eq290 r) rfl
  let h18 := pos h (eq291 r) rfl
  let h19 := pos h (eq1233 r) rfl
  let h20 := pos h (eq1234 r) rfl
  let h21 := pos h (eq1236 r) rfl
  let h22 := pos h (eq1237 r) rfl
  let h23 := pos h (eq1004 r) rfl
  let h24 := pos h (eq1005 r) rfl
  let h25 := pos h (eq1006 r) rfl
  let h26 := pos h (eq1007 r) rfl
  let h27 := pos h (eq539 r) rfl
  let h28 := pos h (eq540 r) rfl
  let h29 := pos h (eq542 r) rfl
  let h30 := pos h (eq543 r) rfl
  let h31 := pos h (eq544 r) rfl
  let h32 := pos h (eq1221 r) rfl
  let h33 := pos h (eq1222 r) rfl
  let h34 := pos h (eq1223 r) rfl
  let h35 := pos h (eq1224 r) rfl
  let h36 := pos h (eq1225 r) rfl
  fourTest r.q 7 3 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_10_up r 7 h4 h5)
    (cut7_1_10_up r 3 h6 h7)
    (cut7_10_z_up r 10 1 h8 h9)
    (cut3_7_z_10p r 7 h10 h11 h12 h13)
    (cut3_1_7_up r 3 h14 h15 h16 h17 h18)
    (cut3_10_7_up r 1 h19 h20 h21 h22)
    (cut1_7_z_10p r 3 h23 h24 h25 h26)
    (cut1_3_z_7p r 3 h27 h28 h29 h30 h31)
    (cut1_10_z_up r 3 1 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 1 10)
    (cut10_3_z_up r 1 7)
    (cut10_1_z_up r 1 3)

theorem seed16062 (r : Model) : Yes (asgn r) (seeds 16062) :=
  moveClause r 16062 (sparseMask 0x1830348034a034e0350035203ba03bc03ce03d0040d0450045204560458045a04c204c404d604d807ea07ec07f007f207fe0800080408060848084a0898089a089c089e08a008aa08ac08b008b208ec08ee0aa90ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq610 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq478 r) rfl
  let h7 := pos h (eq479 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1024 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1027 r) rfl
  let h13 := pos h (eq1028 r) rfl
  let h14 := pos h (eq421 r) rfl
  let h15 := pos h (eq422 r) rfl
  let h16 := pos h (eq424 r) rfl
  let h17 := pos h (eq425 r) rfl
  let h18 := pos h (eq426 r) rfl
  let h19 := pos h (eq1110 r) rfl
  let h20 := pos h (eq1111 r) rfl
  let h21 := pos h (eq1113 r) rfl
  let h22 := pos h (eq1114 r) rfl
  let h23 := pos h (eq1014 r) rfl
  let h24 := pos h (eq1015 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq553 r) rfl
  let h28 := pos h (eq554 r) rfl
  let h29 := pos h (eq556 r) rfl
  let h30 := pos h (eq557 r) rfl
  let h31 := pos h (eq558 r) rfl
  let h32 := pos h (eq1101 r) rfl
  let h33 := pos h (eq1102 r) rfl
  let h34 := pos h (eq1103 r) rfl
  let h35 := pos h (eq1104 r) rfl
  let h36 := pos h (eq1105 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq620 r) rfl
  let h40 := pos h (eq621 r) rfl
  let h41 := pos h (eq488 r) rfl
  let h42 := pos h (eq489 r) rfl
  fourTest r.q 7 3 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_8_up r 7 h4 h5)
    (cut7_2_8_up r 3 h6 h7)
    (cut7_8_z_up r 8 2 h8 h9)
    (cut3_7_z_8p r 7 h10 h11 h12 h13)
    (cut3_2_7_up r 3 h14 h15 h16 h17 h18)
    (cut3_8_7_up r 2 h19 h20 h21 h22)
    (cut2_7_z_8p r 3 h23 h24 h25 h26)
    (cut2_3_z_7p r 3 h27 h28 h29 h30 h31)
    (cut2_8_z_up r 3 2 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 2 8 h37 h38)
    (cut8_3_z_up r 2 7 h39 h40)
    (cut8_2_z_up r 2 3 h41 h42)

theorem seed16063 (r : Model) : Yes (asgn r) (seeds 16063) :=
  moveClause r 16063 (sparseMask 0x18b0348034a034e0350035203b803ba040d0450045204560458045a04c004c207ea07ec07ee07f007fe080008020804099409960998099a099c09a009a209a609a809ca09cc0ab30ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq609 r) rfl
  let h5 := pos h (eq610 r) rfl
  let h6 := pos h (eq477 r) rfl
  let h7 := pos h (eq478 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1024 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1026 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq421 r) rfl
  let h15 := pos h (eq422 r) rfl
  let h16 := pos h (eq424 r) rfl
  let h17 := pos h (eq425 r) rfl
  let h18 := pos h (eq426 r) rfl
  let h19 := pos h (eq1233 r) rfl
  let h20 := pos h (eq1234 r) rfl
  let h21 := pos h (eq1236 r) rfl
  let h22 := pos h (eq1237 r) rfl
  let h23 := pos h (eq1014 r) rfl
  let h24 := pos h (eq1015 r) rfl
  let h25 := pos h (eq1016 r) rfl
  let h26 := pos h (eq1017 r) rfl
  let h27 := pos h (eq553 r) rfl
  let h28 := pos h (eq554 r) rfl
  let h29 := pos h (eq556 r) rfl
  let h30 := pos h (eq557 r) rfl
  let h31 := pos h (eq558 r) rfl
  let h32 := pos h (eq1227 r) rfl
  let h33 := pos h (eq1228 r) rfl
  let h34 := pos h (eq1229 r) rfl
  let h35 := pos h (eq1230 r) rfl
  let h36 := pos h (eq1231 r) rfl
  fourTest r.q 7 3 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_10_up r 7 h4 h5)
    (cut7_2_10_up r 3 h6 h7)
    (cut7_10_z_up r 10 2 h8 h9)
    (cut3_7_z_10p r 7 h10 h11 h12 h13)
    (cut3_2_7_up r 3 h14 h15 h16 h17 h18)
    (cut3_10_7_up r 2 h19 h20 h21 h22)
    (cut2_7_z_10p r 3 h23 h24 h25 h26)
    (cut2_3_z_7p r 3 h27 h28 h29 h30 h31)
    (cut2_10_z_up r 3 2 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 2 10)
    (cut10_3_z_up r 2 7)
    (cut10_2_z_up r 2 3)

theorem seed16064 (r : Model) : Yes (asgn r) (seeds 16064) :=
  moveClause r 16064 (sparseMask 0x183040d047204740478047a047c04c204c404d604d805740576057a057c057e05c405c605d805da07fe080008040806081208140818081a0848084a08aa08ac08b008b208bc08be08c008c208c408ec08ee0adf0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq610 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq739 r) rfl
  let h7 := pos h (eq740 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1024 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1027 r) rfl
  let h13 := pos h (eq1028 r) rfl
  let h14 := pos h (eq699 r) rfl
  let h15 := pos h (eq700 r) rfl
  let h16 := pos h (eq702 r) rfl
  let h17 := pos h (eq703 r) rfl
  let h18 := pos h (eq704 r) rfl
  let h19 := pos h (eq1110 r) rfl
  let h20 := pos h (eq1111 r) rfl
  let h21 := pos h (eq1113 r) rfl
  let h22 := pos h (eq1114 r) rfl
  let h23 := pos h (eq1034 r) rfl
  let h24 := pos h (eq1035 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq570 r) rfl
  let h28 := pos h (eq571 r) rfl
  let h29 := pos h (eq573 r) rfl
  let h30 := pos h (eq574 r) rfl
  let h31 := pos h (eq575 r) rfl
  let h32 := pos h (eq1119 r) rfl
  let h33 := pos h (eq1120 r) rfl
  let h34 := pos h (eq1121 r) rfl
  let h35 := pos h (eq1122 r) rfl
  let h36 := pos h (eq1123 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq620 r) rfl
  let h40 := pos h (eq621 r) rfl
  let h41 := pos h (eq749 r) rfl
  let h42 := pos h (eq750 r) rfl
  fourTest r.q 7 3 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_8_up r 7 h4 h5)
    (cut7_4_8_up r 3 h6 h7)
    (cut7_8_z_up r 8 4 h8 h9)
    (cut3_7_z_8p r 7 h10 h11 h12 h13)
    (cut3_4_7_up r 3 h14 h15 h16 h17 h18)
    (cut3_8_7_up r 4 h19 h20 h21 h22)
    (cut4_7_z_8p r 3 h23 h24 h25 h26)
    (cut4_3_z_7p r 3 h27 h28 h29 h30 h31)
    (cut4_8_z_up r 3 4 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 4 8 h37 h38)
    (cut8_3_z_up r 4 7 h39 h40)
    (cut8_4_z_up r 4 3 h41 h42)

theorem seed16065 (r : Model) : Yes (asgn r) (seeds 16065) :=
  moveClause r 16065 (sparseMask 0x187040d047204740478047a047c04c004c404ea05740576057a057c057e05c205c605ec07fe080008020806081208140816081a085609340936093a093c0942094409460948094a096609680adf0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq609 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq738 r) rfl
  let h7 := pos h (eq740 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1024 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1026 r) rfl
  let h13 := pos h (eq1028 r) rfl
  let h14 := pos h (eq699 r) rfl
  let h15 := pos h (eq700 r) rfl
  let h16 := pos h (eq702 r) rfl
  let h17 := pos h (eq703 r) rfl
  let h18 := pos h (eq704 r) rfl
  let h19 := pos h (eq1179 r) rfl
  let h20 := pos h (eq1180 r) rfl
  let h21 := pos h (eq1182 r) rfl
  let h22 := pos h (eq1183 r) rfl
  let h23 := pos h (eq1034 r) rfl
  let h24 := pos h (eq1035 r) rfl
  let h25 := pos h (eq1036 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq570 r) rfl
  let h28 := pos h (eq571 r) rfl
  let h29 := pos h (eq573 r) rfl
  let h30 := pos h (eq574 r) rfl
  let h31 := pos h (eq575 r) rfl
  let h32 := pos h (eq1186 r) rfl
  let h33 := pos h (eq1187 r) rfl
  let h34 := pos h (eq1188 r) rfl
  let h35 := pos h (eq1189 r) rfl
  let h36 := pos h (eq1190 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq630 r) rfl
  let h39 := pos h (eq759 r) rfl
  fourTest r.q 7 3 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_9_up r 7 h4 h5)
    (cut7_4_9_up r 3 h6 h7)
    (cut7_9_z_up r 9 4 h8 h9)
    (cut3_7_z_9p r 7 h10 h11 h12 h13)
    (cut3_4_7_up r 3 h14 h15 h16 h17 h18)
    (cut3_9_7_up r 4 h19 h20 h21 h22)
    (cut4_7_z_9p r 3 h23 h24 h25 h26)
    (cut4_3_z_7p r 3 h27 h28 h29 h30 h31)
    (cut4_9_z_up r 3 4 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 4 9 h37)
    (cut9_3_z_up r 4 7 h38)
    (cut9_4_z_up r 4 3 h39)

theorem seed16066 (r : Model) : Yes (asgn r) (seeds 16066) :=
  moveClause r 16066 (sparseMask 0x183040d048e04920494049604c204c404d604d806640668066a066c06ac06ae06be06c007fe0800080408060826082a082c0848084a086508ac08b008b208ce08d008d208d408ec08ee0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq610 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq855 r) rfl
  let h7 := pos h (eq856 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1024 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1027 r) rfl
  let h13 := pos h (eq1028 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1111 r) rfl
  let h19 := pos h (eq1113 r) rfl
  let h20 := pos h (eq1114 r) rfl
  let h21 := pos h (eq1044 r) rfl
  let h22 := pos h (eq1046 r) rfl
  let h23 := pos h (eq1047 r) rfl
  let h24 := pos h (eq584 r) rfl
  let h25 := pos h (eq586 r) rfl
  let h26 := pos h (eq587 r) rfl
  let h27 := pos h (eq588 r) rfl
  let h28 := pos h (eq1128 r) rfl
  let h29 := pos h (eq1129 r) rfl
  let h30 := pos h (eq1130 r) rfl
  let h31 := pos h (eq1131 r) rfl
  let h32 := pos h (eq1061 r) rfl
  let h33 := pos h (eq1062 r) rfl
  let h34 := pos h (eq620 r) rfl
  let h35 := pos h (eq621 r) rfl
  let h36 := pos h (eq864 r) rfl
  let h37 := pos h (eq865 r) rfl
  fourTest r.q 7 3 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_8_up r 7 h4 h5)
    (cut7_5_8_up r 3 h6 h7)
    (cut7_8_z_up r 8 5 h8 h9)
    (cut3_7_z_8p r 7 h10 h11 h12 h13)
    (cut3_5_7_up r 3 h14 h15 h16 h17)
    (cut3_8_7_5p r h18 h19 h20)
    (cut5_7_z_8p r 3 h21 h22 h23)
    (cut5_3_z_7p r 3 h24 h25 h26 h27)
    (cut5_8_z_up r 3 5 h28 h29 h30 h31)
    (cut8_7_z_up r 5 8 h32 h33)
    (cut8_3_z_up r 5 7 h34 h35)
    (cut8_5_z_up r 5 3 h36 h37)

theorem seed16067 (r : Model) : Yes (asgn r) (seeds 16067) :=
  moveClause r 16067 (sparseMask 0x187040d048e04920494049604c004c404ea06640668066a066c06aa06ae06d007fe08000802080608260828082c085608fd0936093a093c0950095209540956096609680aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq609 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq854 r) rfl
  let h7 := pos h (eq856 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1024 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1026 r) rfl
  let h13 := pos h (eq1028 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1180 r) rfl
  let h19 := pos h (eq1182 r) rfl
  let h20 := pos h (eq1183 r) rfl
  let h21 := pos h (eq1044 r) rfl
  let h22 := pos h (eq1045 r) rfl
  let h23 := pos h (eq1047 r) rfl
  let h24 := pos h (eq584 r) rfl
  let h25 := pos h (eq586 r) rfl
  let h26 := pos h (eq587 r) rfl
  let h27 := pos h (eq588 r) rfl
  let h28 := pos h (eq1193 r) rfl
  let h29 := pos h (eq1194 r) rfl
  let h30 := pos h (eq1195 r) rfl
  let h31 := pos h (eq1196 r) rfl
  let h32 := pos h (eq1068 r) rfl
  let h33 := pos h (eq630 r) rfl
  let h34 := pos h (eq873 r) rfl
  fourTest r.q 7 3 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_9_up r 7 h4 h5)
    (cut7_5_9_up r 3 h6 h7)
    (cut7_9_z_up r 9 5 h8 h9)
    (cut3_7_z_9p r 7 h10 h11 h12 h13)
    (cut3_5_7_up r 3 h14 h15 h16 h17)
    (cut3_9_7_5p r h18 h19 h20)
    (cut5_7_z_9p r 3 h21 h22 h23)
    (cut5_3_z_7p r 3 h24 h25 h26 h27)
    (cut5_9_z_up r 3 5 h28 h29 h30 h31)
    (cut9_7_z_up r 5 9 h32)
    (cut9_3_z_up r 5 7 h33)
    (cut9_5_z_up r 5 3 h34)

theorem seed16068 (r : Model) : Yes (asgn r) (seeds 16068) :=
  moveClause r 16068 (sparseMask 0x18b040d048e04920494049604c004c206640668066a066c06aa06ac07fe08000802080408260828082a097109a209a609a809b809ba09bc09be09ca09cc0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq609 r) rfl
  let h5 := pos h (eq610 r) rfl
  let h6 := pos h (eq854 r) rfl
  let h7 := pos h (eq855 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1024 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1026 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1234 r) rfl
  let h19 := pos h (eq1236 r) rfl
  let h20 := pos h (eq1237 r) rfl
  let h21 := pos h (eq1044 r) rfl
  let h22 := pos h (eq1045 r) rfl
  let h23 := pos h (eq1046 r) rfl
  let h24 := pos h (eq584 r) rfl
  let h25 := pos h (eq586 r) rfl
  let h26 := pos h (eq587 r) rfl
  let h27 := pos h (eq588 r) rfl
  let h28 := pos h (eq1245 r) rfl
  let h29 := pos h (eq1246 r) rfl
  let h30 := pos h (eq1247 r) rfl
  let h31 := pos h (eq1248 r) rfl
  fourTest r.q 7 3 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_10_up r 7 h4 h5)
    (cut7_5_10_up r 3 h6 h7)
    (cut7_10_z_up r 10 5 h8 h9)
    (cut3_7_z_10p r 7 h10 h11 h12 h13)
    (cut3_5_7_up r 3 h14 h15 h16 h17)
    (cut3_10_7_5p r h18 h19 h20)
    (cut5_7_z_10p r 3 h21 h22 h23)
    (cut5_3_z_7p r 3 h24 h25 h26 h27)
    (cut5_10_z_up r 3 5 h28 h29 h30 h31)
    (cut10_7_z_up r 5 10)
    (cut10_3_z_up r 5 7)
    (cut10_5_z_up r 5 3)

theorem seed16069 (r : Model) : Yes (asgn r) (seeds 16069) :=
  moveClause r 16069 (sparseMask 0x183040d04aa04ac04ae04c204c404d604d8073c074007420744077e0780078e079007fe080008040806083a083c0848084a086908aa08b008b208de08e008e208ec08ee0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1406 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq610 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq960 r) rfl
  let h7 := pos h (eq961 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1024 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1027 r) rfl
  let h13 := pos h (eq1028 r) rfl
  let h14 := pos h (eq927 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq930 r) rfl
  let h17 := pos h (eq931 r) rfl
  let h18 := pos h (eq1110 r) rfl
  let h19 := pos h (eq1113 r) rfl
  let h20 := pos h (eq1114 r) rfl
  let h21 := pos h (eq1054 r) rfl
  let h22 := pos h (eq1055 r) rfl
  let h23 := pos h (eq598 r) rfl
  let h24 := pos h (eq599 r) rfl
  let h25 := pos h (eq600 r) rfl
  let h26 := pos h (eq1136 r) rfl
  let h27 := pos h (eq1137 r) rfl
  let h28 := pos h (eq1138 r) rfl
  let h29 := pos h (eq1061 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq621 r) rfl
  let h33 := pos h (eq968 r) rfl
  let h34 := pos h (eq969 r) rfl
  fourTest r.q 7 3 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_8_up r 7 h4 h5)
    (cut7_6_8_up r 3 h6 h7)
    (cut7_8_z_up r 8 6 h8 h9)
    (cut3_7_z_8p r 7 h10 h11 h12 h13)
    (cut3_6_7_up r 3 h14 h15 h16 h17)
    (cut3_8_7_6p r h18 h19 h20)
    (cut6_7_z_8p r 3 h21 h22)
    (cut6_3_z_7p r 3 h23 h24 h25)
    (cut6_8_z_up r 3 6 h26 h27 h28)
    (cut8_7_z_up r 6 8 h29 h30)
    (cut8_3_z_up r 6 7 h31 h32)
    (cut8_6_z_up r 6 3 h33 h34)

theorem seed16070 (r : Model) : Yes (asgn r) (seeds 16070) :=
  moveClause r 16070 (sparseMask 0x18b040d04c004c204d604d807fe080008020804084808aa08ac08b008b208ec097d09a009a209a809cc09d00b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq609 r) rfl
  let h5 := pos h (eq610 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1255 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1026 r) rfl
  let h11 := pos h (eq1027 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1113 r) rfl
  let h15 := pos h (eq1114 r) rfl
  let h16 := pos h (eq1233 r) rfl
  let h17 := pos h (eq1234 r) rfl
  let h18 := pos h (eq1237 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq620 r) rfl
  let h21 := pos h (eq621 r) rfl
  let h22 := pos h (eq1257 r) rfl
  fourTest r.q 7 3 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_10_up r 7 h4 h5)
    (cut7_8_10_up r 3 h6)
    (cut7_10_z_8p r 10 h7)
    (cut3_7_z_10p r 7 h8 h9 h10 h11)
    (cut3_8_7_up r 3 h12 h13 h14 h15)
    (cut3_10_7_8p r h16 h17 h18)
    (cut8_7_z_10p r 3 h19)
    (cut8_3_z_up r 3 7 h20 h21)
    (cut8_10_z_up r 3 8 h22)
    (cut10_7_z_up r 8 10)
    (cut10_3_z_up r 8 7)
    (cut10_8_z_up r 8 3)

theorem seed16071 (r : Model) : Yes (asgn r) (seeds 16071) :=
  moveClause r 16071 (sparseMask 0x183040d04c204c404d804ea07fe080008040806084a0856087308aa08ac08b208ee08f609340936093a093c0968096e0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq610 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq1205 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1027 r) rfl
  let h11 := pos h (eq1028 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1182 r) rfl
  let h15 := pos h (eq1183 r) rfl
  let h16 := pos h (eq1110 r) rfl
  let h17 := pos h (eq1111 r) rfl
  let h18 := pos h (eq1114 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq1148 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq621 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fourTest r.q 7 3 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_3_8_up r 7 h4 h5)
    (cut7_9_8_up r 3 h6)
    (cut7_8_z_9p r 8 h7)
    (cut3_7_z_8p r 7 h8 h9 h10 h11)
    (cut3_9_7_up r 3 h12 h13 h14 h15)
    (cut3_8_7_9p r h16 h17 h18)
    (cut9_7_z_up r 3 8 h19)
    (cut9_3_z_up r 3 7 h20)
    (cut9_8_z_up r 3 9 h21)
    (cut8_7_9_up r 8 h22)
    (cut8_3_9_up r 7 h23)
    (cut8_9_z_up r 9 3 h24)

theorem seed16072 (r : Model) : Yes (asgn r) (seeds 16072) :=
  moveClause r 16072 (sparseMask 0x18b040d04c004c204ea07fe08000802080409340936093a093c0966098109a009a209a609ca0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq609 r) rfl
  let h5 := pos h (eq610 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1254 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1026 r) rfl
  let h11 := pos h (eq1027 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1182 r) rfl
  let h15 := pos h (eq1183 r) rfl
  let h16 := pos h (eq1233 r) rfl
  let h17 := pos h (eq1234 r) rfl
  let h18 := pos h (eq1236 r) rfl
  let h19 := pos h (eq630 r) rfl
  fourTest r.q 7 3 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_3_10_up r 7 h4 h5)
    (cut7_9_10_up r 3 h6)
    (cut7_10_z_9p r 10 h7)
    (cut3_7_z_10p r 7 h8 h9 h10 h11)
    (cut3_9_7_up r 3 h12 h13 h14 h15)
    (cut3_10_7_9p r h16 h17 h18)
    (cut9_7_z_10p r 3)
    (cut9_3_z_up r 3 7 h19)
    (cut9_10_z_up r 3 9)
    (cut10_7_z_up r 9 10)
    (cut10_3_z_up r 9 7)
    (cut10_9_z_up r 9 3)

theorem seed16073 (r : Model) : Yes (asgn r) (seeds 16073) :=
  moveClause r 16073 (sparseMask 0x183040d04c204c404d607fe0800080408060848087908aa08ac08b008ec09a009a209a609a809cc09d00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq610 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq1255 r) rfl
  let h7 := pos h (eq1143 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1027 r) rfl
  let h11 := pos h (eq1028 r) rfl
  let h12 := pos h (eq1233 r) rfl
  let h13 := pos h (eq1234 r) rfl
  let h14 := pos h (eq1236 r) rfl
  let h15 := pos h (eq1237 r) rfl
  let h16 := pos h (eq1110 r) rfl
  let h17 := pos h (eq1111 r) rfl
  let h18 := pos h (eq1113 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq620 r) rfl
  let h21 := pos h (eq1257 r) rfl
  fourTest r.q 7 3 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_3_8_up r 7 h4 h5)
    (cut7_10_8_up r 3 h6)
    (cut7_8_z_10p r 8 h7)
    (cut3_7_z_8p r 7 h8 h9 h10 h11)
    (cut3_10_7_up r 3 h12 h13 h14 h15)
    (cut3_8_7_10p r h16 h17 h18)
    (cut10_7_z_up r 3 8)
    (cut10_3_z_up r 3 7)
    (cut10_8_z_up r 3 10)
    (cut8_7_10_up r 8 h19)
    (cut8_3_10_up r 7 h20)
    (cut8_10_z_up r 10 3 h21)

theorem seed16074 (r : Model) : Yes (asgn r) (seeds 16074) :=
  moveClause r 16074 (sparseMask 0x187040d04c004c407fe080008020806090f09340936093a096609a009a209a609a809ca0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq520 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq609 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq1254 r) rfl
  let h7 := pos h (eq1204 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1026 r) rfl
  let h11 := pos h (eq1028 r) rfl
  let h12 := pos h (eq1233 r) rfl
  let h13 := pos h (eq1234 r) rfl
  let h14 := pos h (eq1236 r) rfl
  let h15 := pos h (eq1237 r) rfl
  let h16 := pos h (eq1179 r) rfl
  let h17 := pos h (eq1180 r) rfl
  let h18 := pos h (eq1182 r) rfl
  fourTest r.q 7 3 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_3_9_up r 7 h4 h5)
    (cut7_10_9_up r 3 h6)
    (cut7_9_z_10p r 9 h7)
    (cut3_7_z_9p r 7 h8 h9 h10 h11)
    (cut3_10_7_up r 3 h12 h13 h14 h15)
    (cut3_9_7_10p r h16 h17 h18)
    (cut10_7_z_up r 3 9)
    (cut10_3_z_up r 3 7)
    (cut10_9_z_up r 3 10)
    (cut9_7_10_up r 9)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)

theorem seed16075 (r : Model) : Yes (asgn r) (seeds 16075) :=
  moveClause r 16075 (sparseMask 0x1020106010e011201160183018a018e01a601aa050c05120515051e0524052a05c405c605d805da07b407b807c407ca081208140818081a0848084a0868086c08700876087c08bc08be08c208c408ec08ee09fd0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq739 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq198 r) rfl
  let h7 := pos h (eq200 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1037 r) rfl
  let h13 := pos h (eq1038 r) rfl
  let h14 := pos h (eq130 r) rfl
  let h15 := pos h (eq132 r) rfl
  let h16 := pos h (eq136 r) rfl
  let h17 := pos h (eq138 r) rfl
  let h18 := pos h (eq140 r) rfl
  let h19 := pos h (eq1119 r) rfl
  let h20 := pos h (eq1120 r) rfl
  let h21 := pos h (eq1122 r) rfl
  let h22 := pos h (eq1123 r) rfl
  let h23 := pos h (eq987 r) rfl
  let h24 := pos h (eq989 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq647 r) rfl
  let h28 := pos h (eq650 r) rfl
  let h29 := pos h (eq656 r) rfl
  let h30 := pos h (eq659 r) rfl
  let h31 := pos h (eq662 r) rfl
  let h32 := pos h (eq1077 r) rfl
  let h33 := pos h (eq1079 r) rfl
  let h34 := pos h (eq1081 r) rfl
  let h35 := pos h (eq1084 r) rfl
  let h36 := pos h (eq1087 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq749 r) rfl
  let h40 := pos h (eq750 r) rfl
  let h41 := pos h (eq212 r) rfl
  let h42 := pos h (eq214 r) rfl
  fourTest r.q 7 4 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_8_up r 7 h4 h5)
    (cut7_0_8_up r 4 h6 h7)
    (cut7_8_z_up r 8 0 h8 h9)
    (cut4_7_z_8p r 7 h10 h11 h12 h13)
    (cut4_0_7_up r 4 h14 h15 h16 h17 h18)
    (cut4_8_7_up r 0 h19 h20 h21 h22)
    (cut0_7_z_8p r 4 h23 h24 h25 h26)
    (cut0_4_z_7p r 4 h27 h28 h29 h30 h31)
    (cut0_8_z_up r 4 0 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 0 8 h37 h38)
    (cut8_4_z_up r 0 7 h39 h40)
    (cut8_0_z_up r 0 4 h41 h42)

theorem seed16076 (r : Model) : Yes (asgn r) (seeds 16076) :=
  moveClause r 16076 (sparseMask 0x1020106010e0112011601860187018e01c0050c05120515051e0524052a05c205c605ec07b407b807be07ca081208140816081a0856090009040908090c0912094209440948094a0966096809fd0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq738 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq196 r) rfl
  let h7 := pos h (eq200 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1036 r) rfl
  let h13 := pos h (eq1038 r) rfl
  let h14 := pos h (eq130 r) rfl
  let h15 := pos h (eq132 r) rfl
  let h16 := pos h (eq136 r) rfl
  let h17 := pos h (eq138 r) rfl
  let h18 := pos h (eq140 r) rfl
  let h19 := pos h (eq1186 r) rfl
  let h20 := pos h (eq1187 r) rfl
  let h21 := pos h (eq1189 r) rfl
  let h22 := pos h (eq1190 r) rfl
  let h23 := pos h (eq987 r) rfl
  let h24 := pos h (eq989 r) rfl
  let h25 := pos h (eq992 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq647 r) rfl
  let h28 := pos h (eq650 r) rfl
  let h29 := pos h (eq656 r) rfl
  let h30 := pos h (eq659 r) rfl
  let h31 := pos h (eq662 r) rfl
  let h32 := pos h (eq1153 r) rfl
  let h33 := pos h (eq1155 r) rfl
  let h34 := pos h (eq1157 r) rfl
  let h35 := pos h (eq1159 r) rfl
  let h36 := pos h (eq1162 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq759 r) rfl
  let h39 := pos h (eq225 r) rfl
  fourTest r.q 7 4 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_9_up r 7 h4 h5)
    (cut7_0_9_up r 4 h6 h7)
    (cut7_9_z_up r 9 0 h8 h9)
    (cut4_7_z_9p r 7 h10 h11 h12 h13)
    (cut4_0_7_up r 4 h14 h15 h16 h17 h18)
    (cut4_9_7_up r 0 h19 h20 h21 h22)
    (cut0_7_z_9p r 4 h23 h24 h25 h26)
    (cut0_4_z_7p r 4 h27 h28 h29 h30 h31)
    (cut0_9_z_up r 4 0 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 0 9 h37)
    (cut9_4_z_up r 0 7 h38)
    (cut9_0_z_up r 0 4 h39)

theorem seed16077 (r : Model) : Yes (asgn r) (seeds 16077) :=
  moveClause r 16077 (sparseMask 0x1020106010e011201160186018a018b050c05120515051e0524052a05c205c407b407b807be07c4081208140816081809740978097c0980098409ac09ae09b209b409ca09cc09fd0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq738 r) rfl
  let h5 := pos h (eq739 r) rfl
  let h6 := pos h (eq196 r) rfl
  let h7 := pos h (eq198 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1036 r) rfl
  let h13 := pos h (eq1037 r) rfl
  let h14 := pos h (eq130 r) rfl
  let h15 := pos h (eq132 r) rfl
  let h16 := pos h (eq136 r) rfl
  let h17 := pos h (eq138 r) rfl
  let h18 := pos h (eq140 r) rfl
  let h19 := pos h (eq1239 r) rfl
  let h20 := pos h (eq1240 r) rfl
  let h21 := pos h (eq1242 r) rfl
  let h22 := pos h (eq1243 r) rfl
  let h23 := pos h (eq987 r) rfl
  let h24 := pos h (eq989 r) rfl
  let h25 := pos h (eq992 r) rfl
  let h26 := pos h (eq995 r) rfl
  let h27 := pos h (eq647 r) rfl
  let h28 := pos h (eq650 r) rfl
  let h29 := pos h (eq656 r) rfl
  let h30 := pos h (eq659 r) rfl
  let h31 := pos h (eq662 r) rfl
  let h32 := pos h (eq1211 r) rfl
  let h33 := pos h (eq1213 r) rfl
  let h34 := pos h (eq1215 r) rfl
  let h35 := pos h (eq1217 r) rfl
  let h36 := pos h (eq1219 r) rfl
  fourTest r.q 7 4 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_10_up r 7 h4 h5)
    (cut7_0_10_up r 4 h6 h7)
    (cut7_10_z_up r 10 0 h8 h9)
    (cut4_7_z_10p r 7 h10 h11 h12 h13)
    (cut4_0_7_up r 4 h14 h15 h16 h17 h18)
    (cut4_10_7_up r 0 h19 h20 h21 h22)
    (cut0_7_z_10p r 4 h23 h24 h25 h26)
    (cut0_4_z_7p r 4 h27 h28 h29 h30 h31)
    (cut0_10_z_up r 4 0 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 0 10)
    (cut10_4_z_up r 0 7)
    (cut10_0_z_up r 0 4)

theorem seed16078 (r : Model) : Yes (asgn r) (seeds 16078) :=
  moveClause r 16078 (sparseMask 0x183025c025e02620264026602ac02ae02c002c20515053c053e05420544054605c405c605d805da07d607d807dc07de081208140818081a0848084a08860888088a088c088e08bc08be08c208c408ec08ee0a410b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq739 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq343 r) rfl
  let h7 := pos h (eq344 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1037 r) rfl
  let h13 := pos h (eq1038 r) rfl
  let h14 := pos h (eq303 r) rfl
  let h15 := pos h (eq304 r) rfl
  let h16 := pos h (eq306 r) rfl
  let h17 := pos h (eq307 r) rfl
  let h18 := pos h (eq308 r) rfl
  let h19 := pos h (eq1119 r) rfl
  let h20 := pos h (eq1120 r) rfl
  let h21 := pos h (eq1122 r) rfl
  let h22 := pos h (eq1123 r) rfl
  let h23 := pos h (eq1004 r) rfl
  let h24 := pos h (eq1005 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq671 r) rfl
  let h28 := pos h (eq672 r) rfl
  let h29 := pos h (eq674 r) rfl
  let h30 := pos h (eq675 r) rfl
  let h31 := pos h (eq676 r) rfl
  let h32 := pos h (eq1092 r) rfl
  let h33 := pos h (eq1093 r) rfl
  let h34 := pos h (eq1094 r) rfl
  let h35 := pos h (eq1095 r) rfl
  let h36 := pos h (eq1096 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq749 r) rfl
  let h40 := pos h (eq750 r) rfl
  let h41 := pos h (eq353 r) rfl
  let h42 := pos h (eq354 r) rfl
  fourTest r.q 7 4 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_8_up r 7 h4 h5)
    (cut7_1_8_up r 4 h6 h7)
    (cut7_8_z_up r 8 1 h8 h9)
    (cut4_7_z_8p r 7 h10 h11 h12 h13)
    (cut4_1_7_up r 4 h14 h15 h16 h17 h18)
    (cut4_8_7_up r 1 h19 h20 h21 h22)
    (cut1_7_z_8p r 4 h23 h24 h25 h26)
    (cut1_4_z_7p r 4 h27 h28 h29 h30 h31)
    (cut1_8_z_up r 4 1 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 1 8 h37 h38)
    (cut8_4_z_up r 1 7 h39 h40)
    (cut8_1_z_up r 1 4 h41 h42)

theorem seed16079 (r : Model) : Yes (asgn r) (seeds 16079) :=
  moveClause r 16079 (sparseMask 0x187025c025e02620264026602aa02ae02d40515053c053e05420544054605c205c605ec07d607d807da07de081208140816081a08560918091a091c091e0920094209440948094a096609680a490b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq738 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq342 r) rfl
  let h7 := pos h (eq344 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1036 r) rfl
  let h13 := pos h (eq1038 r) rfl
  let h14 := pos h (eq303 r) rfl
  let h15 := pos h (eq304 r) rfl
  let h16 := pos h (eq306 r) rfl
  let h17 := pos h (eq307 r) rfl
  let h18 := pos h (eq308 r) rfl
  let h19 := pos h (eq1186 r) rfl
  let h20 := pos h (eq1187 r) rfl
  let h21 := pos h (eq1189 r) rfl
  let h22 := pos h (eq1190 r) rfl
  let h23 := pos h (eq1004 r) rfl
  let h24 := pos h (eq1005 r) rfl
  let h25 := pos h (eq1006 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq671 r) rfl
  let h28 := pos h (eq672 r) rfl
  let h29 := pos h (eq674 r) rfl
  let h30 := pos h (eq675 r) rfl
  let h31 := pos h (eq676 r) rfl
  let h32 := pos h (eq1165 r) rfl
  let h33 := pos h (eq1166 r) rfl
  let h34 := pos h (eq1167 r) rfl
  let h35 := pos h (eq1168 r) rfl
  let h36 := pos h (eq1169 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq759 r) rfl
  let h39 := pos h (eq363 r) rfl
  fourTest r.q 7 4 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_9_up r 7 h4 h5)
    (cut7_1_9_up r 4 h6 h7)
    (cut7_9_z_up r 9 1 h8 h9)
    (cut4_7_z_9p r 7 h10 h11 h12 h13)
    (cut4_1_7_up r 4 h14 h15 h16 h17 h18)
    (cut4_9_7_up r 1 h19 h20 h21 h22)
    (cut1_7_z_9p r 4 h23 h24 h25 h26)
    (cut1_4_z_7p r 4 h27 h28 h29 h30 h31)
    (cut1_9_z_up r 4 1 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 1 9 h37)
    (cut9_4_z_up r 1 7 h38)
    (cut9_1_z_up r 1 4 h39)

theorem seed16080 (r : Model) : Yes (asgn r) (seeds 16080) :=
  moveClause r 16080 (sparseMask 0x18b025c025e02620264026602aa02ac0515053c053e05420544054605c205c407d607d807da07dc08120814081608180988098a098c098e099009ac09ae09b209b409ca09cc0a4d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq738 r) rfl
  let h5 := pos h (eq739 r) rfl
  let h6 := pos h (eq342 r) rfl
  let h7 := pos h (eq343 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1036 r) rfl
  let h13 := pos h (eq1037 r) rfl
  let h14 := pos h (eq303 r) rfl
  let h15 := pos h (eq304 r) rfl
  let h16 := pos h (eq306 r) rfl
  let h17 := pos h (eq307 r) rfl
  let h18 := pos h (eq308 r) rfl
  let h19 := pos h (eq1239 r) rfl
  let h20 := pos h (eq1240 r) rfl
  let h21 := pos h (eq1242 r) rfl
  let h22 := pos h (eq1243 r) rfl
  let h23 := pos h (eq1004 r) rfl
  let h24 := pos h (eq1005 r) rfl
  let h25 := pos h (eq1006 r) rfl
  let h26 := pos h (eq1007 r) rfl
  let h27 := pos h (eq671 r) rfl
  let h28 := pos h (eq672 r) rfl
  let h29 := pos h (eq674 r) rfl
  let h30 := pos h (eq675 r) rfl
  let h31 := pos h (eq676 r) rfl
  let h32 := pos h (eq1221 r) rfl
  let h33 := pos h (eq1222 r) rfl
  let h34 := pos h (eq1223 r) rfl
  let h35 := pos h (eq1224 r) rfl
  let h36 := pos h (eq1225 r) rfl
  fourTest r.q 7 4 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_10_up r 7 h4 h5)
    (cut7_1_10_up r 4 h6 h7)
    (cut7_10_z_up r 10 1 h8 h9)
    (cut4_7_z_10p r 7 h10 h11 h12 h13)
    (cut4_1_7_up r 4 h14 h15 h16 h17 h18)
    (cut4_10_7_up r 1 h19 h20 h21 h22)
    (cut1_7_z_10p r 4 h23 h24 h25 h26)
    (cut1_4_z_7p r 4 h27 h28 h29 h30 h31)
    (cut1_10_z_up r 4 1 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 1 10)
    (cut10_4_z_up r 1 7)
    (cut10_1_z_up r 1 4)

theorem seed16081 (r : Model) : Yes (asgn r) (seeds 16081) :=
  moveClause r 16081 (sparseMask 0x183036a036c03700372037403ba03bc03ce03d005150558055a055e0560056205c405c605d805da07ea07ec07f007f2081208140818081a0848084a0898089a089c089e08a008bc08be08c208c408ec08ee0aa90b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq739 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq478 r) rfl
  let h7 := pos h (eq479 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1037 r) rfl
  let h13 := pos h (eq1038 r) rfl
  let h14 := pos h (eq438 r) rfl
  let h15 := pos h (eq439 r) rfl
  let h16 := pos h (eq441 r) rfl
  let h17 := pos h (eq442 r) rfl
  let h18 := pos h (eq443 r) rfl
  let h19 := pos h (eq1119 r) rfl
  let h20 := pos h (eq1120 r) rfl
  let h21 := pos h (eq1122 r) rfl
  let h22 := pos h (eq1123 r) rfl
  let h23 := pos h (eq1014 r) rfl
  let h24 := pos h (eq1015 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq685 r) rfl
  let h28 := pos h (eq686 r) rfl
  let h29 := pos h (eq688 r) rfl
  let h30 := pos h (eq689 r) rfl
  let h31 := pos h (eq690 r) rfl
  let h32 := pos h (eq1101 r) rfl
  let h33 := pos h (eq1102 r) rfl
  let h34 := pos h (eq1103 r) rfl
  let h35 := pos h (eq1104 r) rfl
  let h36 := pos h (eq1105 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq749 r) rfl
  let h40 := pos h (eq750 r) rfl
  let h41 := pos h (eq488 r) rfl
  let h42 := pos h (eq489 r) rfl
  fourTest r.q 7 4 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_8_up r 7 h4 h5)
    (cut7_2_8_up r 4 h6 h7)
    (cut7_8_z_up r 8 2 h8 h9)
    (cut4_7_z_8p r 7 h10 h11 h12 h13)
    (cut4_2_7_up r 4 h14 h15 h16 h17 h18)
    (cut4_8_7_up r 2 h19 h20 h21 h22)
    (cut2_7_z_8p r 4 h23 h24 h25 h26)
    (cut2_4_z_7p r 4 h27 h28 h29 h30 h31)
    (cut2_8_z_up r 4 2 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 2 8 h37 h38)
    (cut8_4_z_up r 2 7 h39 h40)
    (cut8_2_z_up r 2 4 h41 h42)

theorem seed16082 (r : Model) : Yes (asgn r) (seeds 16082) :=
  moveClause r 16082 (sparseMask 0x187036a036c03700372037403b803bc03e205150558055a055e0560056205c205c605ec07ea07ec07ee07f2081208140816081a085609260928092a092c092e094209440948094a096609680aaf0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq738 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq477 r) rfl
  let h7 := pos h (eq479 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1036 r) rfl
  let h13 := pos h (eq1038 r) rfl
  let h14 := pos h (eq438 r) rfl
  let h15 := pos h (eq439 r) rfl
  let h16 := pos h (eq441 r) rfl
  let h17 := pos h (eq442 r) rfl
  let h18 := pos h (eq443 r) rfl
  let h19 := pos h (eq1186 r) rfl
  let h20 := pos h (eq1187 r) rfl
  let h21 := pos h (eq1189 r) rfl
  let h22 := pos h (eq1190 r) rfl
  let h23 := pos h (eq1014 r) rfl
  let h24 := pos h (eq1015 r) rfl
  let h25 := pos h (eq1016 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq685 r) rfl
  let h28 := pos h (eq686 r) rfl
  let h29 := pos h (eq688 r) rfl
  let h30 := pos h (eq689 r) rfl
  let h31 := pos h (eq690 r) rfl
  let h32 := pos h (eq1172 r) rfl
  let h33 := pos h (eq1173 r) rfl
  let h34 := pos h (eq1174 r) rfl
  let h35 := pos h (eq1175 r) rfl
  let h36 := pos h (eq1176 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq759 r) rfl
  let h39 := pos h (eq498 r) rfl
  fourTest r.q 7 4 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_9_up r 7 h4 h5)
    (cut7_2_9_up r 4 h6 h7)
    (cut7_9_z_up r 9 2 h8 h9)
    (cut4_7_z_9p r 7 h10 h11 h12 h13)
    (cut4_2_7_up r 4 h14 h15 h16 h17 h18)
    (cut4_9_7_up r 2 h19 h20 h21 h22)
    (cut2_7_z_9p r 4 h23 h24 h25 h26)
    (cut2_4_z_7p r 4 h27 h28 h29 h30 h31)
    (cut2_9_z_up r 4 2 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 2 9 h37)
    (cut9_4_z_up r 2 7 h38)
    (cut9_2_z_up r 2 4 h39)

theorem seed16083 (r : Model) : Yes (asgn r) (seeds 16083) :=
  moveClause r 16083 (sparseMask 0x18b036a036c03700372037403b803ba05150558055a055e0560056205c205c407ea07ec07ee07f00812081408160818099409960998099a099c09ac09ae09b209b409ca09cc0ab30b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq738 r) rfl
  let h5 := pos h (eq739 r) rfl
  let h6 := pos h (eq477 r) rfl
  let h7 := pos h (eq478 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1036 r) rfl
  let h13 := pos h (eq1037 r) rfl
  let h14 := pos h (eq438 r) rfl
  let h15 := pos h (eq439 r) rfl
  let h16 := pos h (eq441 r) rfl
  let h17 := pos h (eq442 r) rfl
  let h18 := pos h (eq443 r) rfl
  let h19 := pos h (eq1239 r) rfl
  let h20 := pos h (eq1240 r) rfl
  let h21 := pos h (eq1242 r) rfl
  let h22 := pos h (eq1243 r) rfl
  let h23 := pos h (eq1014 r) rfl
  let h24 := pos h (eq1015 r) rfl
  let h25 := pos h (eq1016 r) rfl
  let h26 := pos h (eq1017 r) rfl
  let h27 := pos h (eq685 r) rfl
  let h28 := pos h (eq686 r) rfl
  let h29 := pos h (eq688 r) rfl
  let h30 := pos h (eq689 r) rfl
  let h31 := pos h (eq690 r) rfl
  let h32 := pos h (eq1227 r) rfl
  let h33 := pos h (eq1228 r) rfl
  let h34 := pos h (eq1229 r) rfl
  let h35 := pos h (eq1230 r) rfl
  let h36 := pos h (eq1231 r) rfl
  fourTest r.q 7 4 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_10_up r 7 h4 h5)
    (cut7_2_10_up r 4 h6 h7)
    (cut7_10_z_up r 10 2 h8 h9)
    (cut4_7_z_10p r 7 h10 h11 h12 h13)
    (cut4_2_7_up r 4 h14 h15 h16 h17 h18)
    (cut4_10_7_up r 2 h19 h20 h21 h22)
    (cut2_7_z_10p r 4 h23 h24 h25 h26)
    (cut2_4_z_7p r 4 h27 h28 h29 h30 h31)
    (cut2_10_z_up r 4 2 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 2 10)
    (cut10_4_z_up r 2 7)
    (cut10_2_z_up r 2 4)

theorem seed16084 (r : Model) : Yes (asgn r) (seeds 16084) :=
  moveClause r 16084 (sparseMask 0x183047204740478047a047c04c204c404d604d8051505740576057a057c057e05c405c605d805da07fe080008040806081208140818081a0848084a08aa08ac08ae08b008b208bc08be08c208c408ec08ee0b0b0b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq739 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq610 r) rfl
  let h7 := pos h (eq611 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1037 r) rfl
  let h13 := pos h (eq1038 r) rfl
  let h14 := pos h (eq570 r) rfl
  let h15 := pos h (eq571 r) rfl
  let h16 := pos h (eq573 r) rfl
  let h17 := pos h (eq574 r) rfl
  let h18 := pos h (eq575 r) rfl
  let h19 := pos h (eq1119 r) rfl
  let h20 := pos h (eq1120 r) rfl
  let h21 := pos h (eq1122 r) rfl
  let h22 := pos h (eq1123 r) rfl
  let h23 := pos h (eq1024 r) rfl
  let h24 := pos h (eq1025 r) rfl
  let h25 := pos h (eq1027 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq699 r) rfl
  let h28 := pos h (eq700 r) rfl
  let h29 := pos h (eq702 r) rfl
  let h30 := pos h (eq703 r) rfl
  let h31 := pos h (eq704 r) rfl
  let h32 := pos h (eq1110 r) rfl
  let h33 := pos h (eq1111 r) rfl
  let h34 := pos h (eq1112 r) rfl
  let h35 := pos h (eq1113 r) rfl
  let h36 := pos h (eq1114 r) rfl
  let h37 := pos h (eq1061 r) rfl
  let h38 := pos h (eq1062 r) rfl
  let h39 := pos h (eq749 r) rfl
  let h40 := pos h (eq750 r) rfl
  let h41 := pos h (eq620 r) rfl
  let h42 := pos h (eq621 r) rfl
  fourTest r.q 7 4 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_8_up r 7 h4 h5)
    (cut7_3_8_up r 4 h6 h7)
    (cut7_8_z_up r 8 3 h8 h9)
    (cut4_7_z_8p r 7 h10 h11 h12 h13)
    (cut4_3_7_up r 4 h14 h15 h16 h17 h18)
    (cut4_8_7_up r 3 h19 h20 h21 h22)
    (cut3_7_z_8p r 4 h23 h24 h25 h26)
    (cut3_4_z_7p r 4 h27 h28 h29 h30 h31)
    (cut3_8_z_up r 4 3 h32 h33 h34 h35 h36)
    (cut8_7_z_up r 3 8 h37 h38)
    (cut8_4_z_up r 3 7 h39 h40)
    (cut8_3_z_up r 3 4 h41 h42)

theorem seed16085 (r : Model) : Yes (asgn r) (seeds 16085) :=
  moveClause r 16085 (sparseMask 0x187047204740478047a047c04c004c404ea051505740576057a057c057e05c205c605ec07fe080008020806081208140816081a0856093409360938093a093c094209440948094a096609680b110b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq738 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq609 r) rfl
  let h7 := pos h (eq611 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1036 r) rfl
  let h13 := pos h (eq1038 r) rfl
  let h14 := pos h (eq570 r) rfl
  let h15 := pos h (eq571 r) rfl
  let h16 := pos h (eq573 r) rfl
  let h17 := pos h (eq574 r) rfl
  let h18 := pos h (eq575 r) rfl
  let h19 := pos h (eq1186 r) rfl
  let h20 := pos h (eq1187 r) rfl
  let h21 := pos h (eq1189 r) rfl
  let h22 := pos h (eq1190 r) rfl
  let h23 := pos h (eq1024 r) rfl
  let h24 := pos h (eq1025 r) rfl
  let h25 := pos h (eq1026 r) rfl
  let h26 := pos h (eq1028 r) rfl
  let h27 := pos h (eq699 r) rfl
  let h28 := pos h (eq700 r) rfl
  let h29 := pos h (eq702 r) rfl
  let h30 := pos h (eq703 r) rfl
  let h31 := pos h (eq704 r) rfl
  let h32 := pos h (eq1179 r) rfl
  let h33 := pos h (eq1180 r) rfl
  let h34 := pos h (eq1181 r) rfl
  let h35 := pos h (eq1182 r) rfl
  let h36 := pos h (eq1183 r) rfl
  let h37 := pos h (eq1068 r) rfl
  let h38 := pos h (eq759 r) rfl
  let h39 := pos h (eq630 r) rfl
  fourTest r.q 7 4 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_9_up r 7 h4 h5)
    (cut7_3_9_up r 4 h6 h7)
    (cut7_9_z_up r 9 3 h8 h9)
    (cut4_7_z_9p r 7 h10 h11 h12 h13)
    (cut4_3_7_up r 4 h14 h15 h16 h17 h18)
    (cut4_9_7_up r 3 h19 h20 h21 h22)
    (cut3_7_z_9p r 4 h23 h24 h25 h26)
    (cut3_4_z_7p r 4 h27 h28 h29 h30 h31)
    (cut3_9_z_up r 4 3 h32 h33 h34 h35 h36)
    (cut9_7_z_up r 3 9 h37)
    (cut9_4_z_up r 3 7 h38)
    (cut9_3_z_up r 3 4 h39)

theorem seed16086 (r : Model) : Yes (asgn r) (seeds 16086) :=
  moveClause r 16086 (sparseMask 0x18b047204740478047a047c04c004c2051505740576057a057c057e05c205c407fe080008020804081208140816081809a009a209a409a609a809ac09ae09b209b409ca09cc0b150b41) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1442 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq738 r) rfl
  let h5 := pos h (eq739 r) rfl
  let h6 := pos h (eq609 r) rfl
  let h7 := pos h (eq610 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1036 r) rfl
  let h13 := pos h (eq1037 r) rfl
  let h14 := pos h (eq570 r) rfl
  let h15 := pos h (eq571 r) rfl
  let h16 := pos h (eq573 r) rfl
  let h17 := pos h (eq574 r) rfl
  let h18 := pos h (eq575 r) rfl
  let h19 := pos h (eq1239 r) rfl
  let h20 := pos h (eq1240 r) rfl
  let h21 := pos h (eq1242 r) rfl
  let h22 := pos h (eq1243 r) rfl
  let h23 := pos h (eq1024 r) rfl
  let h24 := pos h (eq1025 r) rfl
  let h25 := pos h (eq1026 r) rfl
  let h26 := pos h (eq1027 r) rfl
  let h27 := pos h (eq699 r) rfl
  let h28 := pos h (eq700 r) rfl
  let h29 := pos h (eq702 r) rfl
  let h30 := pos h (eq703 r) rfl
  let h31 := pos h (eq704 r) rfl
  let h32 := pos h (eq1233 r) rfl
  let h33 := pos h (eq1234 r) rfl
  let h34 := pos h (eq1235 r) rfl
  let h35 := pos h (eq1236 r) rfl
  let h36 := pos h (eq1237 r) rfl
  fourTest r.q 7 4 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_10_up r 7 h4 h5)
    (cut7_3_10_up r 4 h6 h7)
    (cut7_10_z_up r 10 3 h8 h9)
    (cut4_7_z_10p r 7 h10 h11 h12 h13)
    (cut4_3_7_up r 4 h14 h15 h16 h17 h18)
    (cut4_10_7_up r 3 h19 h20 h21 h22)
    (cut3_7_z_10p r 4 h23 h24 h25 h26)
    (cut3_4_z_7p r 4 h27 h28 h29 h30 h31)
    (cut3_10_z_up r 4 3 h32 h33 h34 h35 h36)
    (cut10_7_z_up r 3 10)
    (cut10_4_z_up r 3 7)
    (cut10_3_z_up r 3 4)

theorem seed16087 (r : Model) : Yes (asgn r) (seeds 16087) :=
  moveClause r 16087 (sparseMask 0x1830515059005940596059805c405c605d805da067c06800682068406ac06ae06be06c0081208140818081a0826082a082c0848084a086508be08c208c408ce08d008d208d408ec08ee0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1448 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq739 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq855 r) rfl
  let h7 := pos h (eq856 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1037 r) rfl
  let h13 := pos h (eq1038 r) rfl
  let h14 := pos h (eq831 r) rfl
  let h15 := pos h (eq833 r) rfl
  let h16 := pos h (eq834 r) rfl
  let h17 := pos h (eq835 r) rfl
  let h18 := pos h (eq1120 r) rfl
  let h19 := pos h (eq1122 r) rfl
  let h20 := pos h (eq1123 r) rfl
  let h21 := pos h (eq1044 r) rfl
  let h22 := pos h (eq1046 r) rfl
  let h23 := pos h (eq1047 r) rfl
  let h24 := pos h (eq713 r) rfl
  let h25 := pos h (eq715 r) rfl
  let h26 := pos h (eq716 r) rfl
  let h27 := pos h (eq717 r) rfl
  let h28 := pos h (eq1128 r) rfl
  let h29 := pos h (eq1129 r) rfl
  let h30 := pos h (eq1130 r) rfl
  let h31 := pos h (eq1131 r) rfl
  let h32 := pos h (eq1061 r) rfl
  let h33 := pos h (eq1062 r) rfl
  let h34 := pos h (eq749 r) rfl
  let h35 := pos h (eq750 r) rfl
  let h36 := pos h (eq864 r) rfl
  let h37 := pos h (eq865 r) rfl
  fourTest r.q 7 4 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_8_up r 7 h4 h5)
    (cut7_5_8_up r 4 h6 h7)
    (cut7_8_z_up r 8 5 h8 h9)
    (cut4_7_z_8p r 7 h10 h11 h12 h13)
    (cut4_5_7_up r 4 h14 h15 h16 h17)
    (cut4_8_7_5p r h18 h19 h20)
    (cut5_7_z_8p r 4 h21 h22 h23)
    (cut5_4_z_7p r 4 h24 h25 h26 h27)
    (cut5_8_z_up r 4 5 h28 h29 h30 h31)
    (cut8_7_z_up r 5 8 h32 h33)
    (cut8_4_z_up r 5 7 h34 h35)
    (cut8_5_z_up r 5 4 h36 h37)

theorem seed16088 (r : Model) : Yes (asgn r) (seeds 16088) :=
  moveClause r 16088 (sparseMask 0x183051505ac05ae05b005c405c605d805da075207560758075a077e0780078e0790081208140818081a083a083c0848084a086908bc08c208c408de08e008e208ec08ee0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq739 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq960 r) rfl
  let h7 := pos h (eq961 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1037 r) rfl
  let h13 := pos h (eq1038 r) rfl
  let h14 := pos h (eq938 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq941 r) rfl
  let h17 := pos h (eq942 r) rfl
  let h18 := pos h (eq1119 r) rfl
  let h19 := pos h (eq1122 r) rfl
  let h20 := pos h (eq1123 r) rfl
  let h21 := pos h (eq1054 r) rfl
  let h22 := pos h (eq1055 r) rfl
  let h23 := pos h (eq727 r) rfl
  let h24 := pos h (eq728 r) rfl
  let h25 := pos h (eq729 r) rfl
  let h26 := pos h (eq1136 r) rfl
  let h27 := pos h (eq1137 r) rfl
  let h28 := pos h (eq1138 r) rfl
  let h29 := pos h (eq1061 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq750 r) rfl
  let h33 := pos h (eq968 r) rfl
  let h34 := pos h (eq969 r) rfl
  fourTest r.q 7 4 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_8_up r 7 h4 h5)
    (cut7_6_8_up r 4 h6 h7)
    (cut7_8_z_up r 8 6 h8 h9)
    (cut4_7_z_8p r 7 h10 h11 h12 h13)
    (cut4_6_7_up r 4 h14 h15 h16 h17)
    (cut4_8_7_6p r h18 h19 h20)
    (cut6_7_z_8p r 4 h21 h22)
    (cut6_4_z_7p r 4 h23 h24 h25)
    (cut6_8_z_up r 4 6 h26 h27 h28)
    (cut8_7_z_up r 6 8 h29 h30)
    (cut8_4_z_up r 6 7 h31 h32)
    (cut8_6_z_up r 6 4 h33 h34)

theorem seed16089 (r : Model) : Yes (asgn r) (seeds 16089) :=
  moveClause r 16089 (sparseMask 0x187051505ac05ae05b005c205c605ec075207560758075a077c0780079e081208140816081a0838083c0856090109420948094a095c095e0960096609680b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq738 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq959 r) rfl
  let h7 := pos h (eq961 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1036 r) rfl
  let h13 := pos h (eq1038 r) rfl
  let h14 := pos h (eq938 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq941 r) rfl
  let h17 := pos h (eq942 r) rfl
  let h18 := pos h (eq1186 r) rfl
  let h19 := pos h (eq1189 r) rfl
  let h20 := pos h (eq1190 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1055 r) rfl
  let h23 := pos h (eq727 r) rfl
  let h24 := pos h (eq728 r) rfl
  let h25 := pos h (eq729 r) rfl
  let h26 := pos h (eq1199 r) rfl
  let h27 := pos h (eq1200 r) rfl
  let h28 := pos h (eq1201 r) rfl
  let h29 := pos h (eq1068 r) rfl
  let h30 := pos h (eq759 r) rfl
  let h31 := pos h (eq976 r) rfl
  fourTest r.q 7 4 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_9_up r 7 h4 h5)
    (cut7_6_9_up r 4 h6 h7)
    (cut7_9_z_up r 9 6 h8 h9)
    (cut4_7_z_9p r 7 h10 h11 h12 h13)
    (cut4_6_7_up r 4 h14 h15 h16 h17)
    (cut4_9_7_6p r h18 h19 h20)
    (cut6_7_z_9p r 4 h21 h22)
    (cut6_4_z_7p r 4 h23 h24 h25)
    (cut6_9_z_up r 4 6 h26 h27 h28)
    (cut9_7_z_up r 6 9 h29)
    (cut9_4_z_up r 6 7 h30)
    (cut9_6_z_up r 6 4 h31)

theorem seed16090 (r : Model) : Yes (asgn r) (seeds 16090) :=
  moveClause r 16090 (sparseMask 0x18b051505ac05ae05b005c205c4075207560758075a077c077e08120814081608180838083a097509ac09b209b409c209c409c609ca09cc0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq738 r) rfl
  let h5 := pos h (eq739 r) rfl
  let h6 := pos h (eq959 r) rfl
  let h7 := pos h (eq960 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1034 r) rfl
  let h11 := pos h (eq1035 r) rfl
  let h12 := pos h (eq1036 r) rfl
  let h13 := pos h (eq1037 r) rfl
  let h14 := pos h (eq938 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq941 r) rfl
  let h17 := pos h (eq942 r) rfl
  let h18 := pos h (eq1239 r) rfl
  let h19 := pos h (eq1242 r) rfl
  let h20 := pos h (eq1243 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1054 r) rfl
  let h23 := pos h (eq727 r) rfl
  let h24 := pos h (eq728 r) rfl
  let h25 := pos h (eq729 r) rfl
  let h26 := pos h (eq1250 r) rfl
  let h27 := pos h (eq1251 r) rfl
  let h28 := pos h (eq1252 r) rfl
  fourTest r.q 7 4 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_10_up r 7 h4 h5)
    (cut7_6_10_up r 4 h6 h7)
    (cut7_10_z_up r 10 6 h8 h9)
    (cut4_7_z_10p r 7 h10 h11 h12 h13)
    (cut4_6_7_up r 4 h14 h15 h16 h17)
    (cut4_10_7_6p r h18 h19 h20)
    (cut6_7_z_10p r 4 h21 h22)
    (cut6_4_z_7p r 4 h23 h24 h25)
    (cut6_10_z_up r 4 6 h26 h27 h28)
    (cut10_7_z_up r 6 10)
    (cut10_4_z_up r 6 7)
    (cut10_6_z_up r 6 4)

theorem seed16091 (r : Model) : Yes (asgn r) (seeds 16091) :=
  moveClause r 16091 (sparseMask 0x187051505c205c605d805da05ec081208140816081a084a085608bc08be08c208c408ee08f6090909420944094a0968096e0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq738 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq1144 r) rfl
  let h7 := pos h (eq1205 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1038 r) rfl
  let h12 := pos h (eq1119 r) rfl
  let h13 := pos h (eq1120 r) rfl
  let h14 := pos h (eq1122 r) rfl
  let h15 := pos h (eq1123 r) rfl
  let h16 := pos h (eq1186 r) rfl
  let h17 := pos h (eq1187 r) rfl
  let h18 := pos h (eq1190 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq749 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq1208 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq759 r) rfl
  let h25 := pos h (eq1148 r) rfl
  fourTest r.q 7 4 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_9_up r 7 h4 h5)
    (cut7_8_9_up r 4 h6)
    (cut7_9_z_8p r 9 h7)
    (cut4_7_z_9p r 7 h8 h9 h10 h11)
    (cut4_8_7_up r 4 h12 h13 h14 h15)
    (cut4_9_7_8p r h16 h17 h18)
    (cut8_7_z_9p r 4 h19)
    (cut8_4_z_up r 4 7 h20 h21)
    (cut8_9_z_up r 4 8 h22)
    (cut9_7_z_up r 8 9 h23)
    (cut9_4_z_up r 8 7 h24)
    (cut9_8_z_up r 8 4 h25)

theorem seed16092 (r : Model) : Yes (asgn r) (seeds 16092) :=
  moveClause r 16092 (sparseMask 0x18b051505c205c405d805da0812081408160818084808bc08be08c208c408ec097d09ac09ae09b409cc09d00b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq738 r) rfl
  let h5 := pos h (eq739 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1255 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1037 r) rfl
  let h12 := pos h (eq1119 r) rfl
  let h13 := pos h (eq1120 r) rfl
  let h14 := pos h (eq1122 r) rfl
  let h15 := pos h (eq1123 r) rfl
  let h16 := pos h (eq1239 r) rfl
  let h17 := pos h (eq1240 r) rfl
  let h18 := pos h (eq1243 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq749 r) rfl
  let h21 := pos h (eq750 r) rfl
  let h22 := pos h (eq1257 r) rfl
  fourTest r.q 7 4 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_10_up r 7 h4 h5)
    (cut7_8_10_up r 4 h6)
    (cut7_10_z_8p r 10 h7)
    (cut4_7_z_10p r 7 h8 h9 h10 h11)
    (cut4_8_7_up r 4 h12 h13 h14 h15)
    (cut4_10_7_8p r h16 h17 h18)
    (cut8_7_z_10p r 4 h19)
    (cut8_4_z_up r 4 7 h20 h21)
    (cut8_10_z_up r 4 8 h22)
    (cut10_7_z_up r 8 10)
    (cut10_4_z_up r 8 7)
    (cut10_8_z_up r 8 4)

theorem seed16093 (r : Model) : Yes (asgn r) (seeds 16093) :=
  moveClause r 16093 (sparseMask 0x183051505c405c605da05ec081208140818081a084a0856087308bc08be08c408ee08f6094209440948094a0968096e0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq739 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq1205 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1037 r) rfl
  let h11 := pos h (eq1038 r) rfl
  let h12 := pos h (eq1186 r) rfl
  let h13 := pos h (eq1187 r) rfl
  let h14 := pos h (eq1189 r) rfl
  let h15 := pos h (eq1190 r) rfl
  let h16 := pos h (eq1119 r) rfl
  let h17 := pos h (eq1120 r) rfl
  let h18 := pos h (eq1123 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1148 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq750 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fourTest r.q 7 4 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_4_8_up r 7 h4 h5)
    (cut7_9_8_up r 4 h6)
    (cut7_8_z_9p r 8 h7)
    (cut4_7_z_8p r 7 h8 h9 h10 h11)
    (cut4_9_7_up r 4 h12 h13 h14 h15)
    (cut4_8_7_9p r h16 h17 h18)
    (cut9_7_z_up r 4 8 h19)
    (cut9_4_z_up r 4 7 h20)
    (cut9_8_z_up r 4 9 h21)
    (cut8_7_9_up r 8 h22)
    (cut8_4_9_up r 7 h23)
    (cut8_9_z_up r 9 4 h24)

theorem seed16094 (r : Model) : Yes (asgn r) (seeds 16094) :=
  moveClause r 16094 (sparseMask 0x18b051505c205c405ec0812081408160818094209440948094a0966098109ac09ae09b209ca0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq738 r) rfl
  let h5 := pos h (eq739 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1254 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1037 r) rfl
  let h12 := pos h (eq1186 r) rfl
  let h13 := pos h (eq1187 r) rfl
  let h14 := pos h (eq1189 r) rfl
  let h15 := pos h (eq1190 r) rfl
  let h16 := pos h (eq1239 r) rfl
  let h17 := pos h (eq1240 r) rfl
  let h18 := pos h (eq1242 r) rfl
  let h19 := pos h (eq759 r) rfl
  fourTest r.q 7 4 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_4_10_up r 7 h4 h5)
    (cut7_9_10_up r 4 h6)
    (cut7_10_z_9p r 10 h7)
    (cut4_7_z_10p r 7 h8 h9 h10 h11)
    (cut4_9_7_up r 4 h12 h13 h14 h15)
    (cut4_10_7_9p r h16 h17 h18)
    (cut9_7_z_10p r 4)
    (cut9_4_z_up r 4 7 h19)
    (cut9_10_z_up r 4 9)
    (cut10_7_z_up r 9 10)
    (cut10_4_z_up r 9 7)
    (cut10_9_z_up r 9 4)

theorem seed16095 (r : Model) : Yes (asgn r) (seeds 16095) :=
  moveClause r 16095 (sparseMask 0x183051505c405c605d8081208140818081a0848087908bc08be08c208ec09ac09ae09b209b409cc09d00b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq739 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq1255 r) rfl
  let h7 := pos h (eq1143 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1037 r) rfl
  let h11 := pos h (eq1038 r) rfl
  let h12 := pos h (eq1239 r) rfl
  let h13 := pos h (eq1240 r) rfl
  let h14 := pos h (eq1242 r) rfl
  let h15 := pos h (eq1243 r) rfl
  let h16 := pos h (eq1119 r) rfl
  let h17 := pos h (eq1120 r) rfl
  let h18 := pos h (eq1122 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq749 r) rfl
  let h21 := pos h (eq1257 r) rfl
  fourTest r.q 7 4 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_4_8_up r 7 h4 h5)
    (cut7_10_8_up r 4 h6)
    (cut7_8_z_10p r 8 h7)
    (cut4_7_z_8p r 7 h8 h9 h10 h11)
    (cut4_10_7_up r 4 h12 h13 h14 h15)
    (cut4_8_7_10p r h16 h17 h18)
    (cut10_7_z_up r 4 8)
    (cut10_4_z_up r 4 7)
    (cut10_8_z_up r 4 10)
    (cut8_7_10_up r 8 h19)
    (cut8_4_10_up r 7 h20)
    (cut8_10_z_up r 10 4 h21)

theorem seed16096 (r : Model) : Yes (asgn r) (seeds 16096) :=
  moveClause r 16096 (sparseMask 0x187051505c205c6081208140816081a090f094209440948096609ac09ae09b209b409ca0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq652 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq738 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq1254 r) rfl
  let h7 := pos h (eq1204 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1038 r) rfl
  let h12 := pos h (eq1239 r) rfl
  let h13 := pos h (eq1240 r) rfl
  let h14 := pos h (eq1242 r) rfl
  let h15 := pos h (eq1243 r) rfl
  let h16 := pos h (eq1186 r) rfl
  let h17 := pos h (eq1187 r) rfl
  let h18 := pos h (eq1189 r) rfl
  fourTest r.q 7 4 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_4_9_up r 7 h4 h5)
    (cut7_10_9_up r 4 h6)
    (cut7_9_z_10p r 9 h7)
    (cut4_7_z_9p r 7 h8 h9 h10 h11)
    (cut4_10_7_up r 4 h12 h13 h14 h15)
    (cut4_9_7_10p r h16 h17 h18)
    (cut10_7_z_up r 4 9)
    (cut10_4_z_up r 4 7)
    (cut10_9_z_up r 4 10)
    (cut9_7_10_up r 9)
    (cut9_4_10_up r 7)
    (cut9_10_z_up r 10 4)

theorem seed16097 (r : Model) : Yes (asgn r) (seeds 16097) :=
  moveClause r 16097 (sparseMask 0x330134013c014001440183018a018e01a601aa060c060f0618061e062406ac06ae06be06c007b807c407ca0826082a082c0848084a086c08700876087c08ce08d208d408ec08ee0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq855 r) rfl
  let h5 := pos h (eq856 r) rfl
  let h6 := pos h (eq198 r) rfl
  let h7 := pos h (eq200 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1046 r) rfl
  let h12 := pos h (eq1047 r) rfl
  let h13 := pos h (eq155 r) rfl
  let h14 := pos h (eq159 r) rfl
  let h15 := pos h (eq161 r) rfl
  let h16 := pos h (eq163 r) rfl
  let h17 := pos h (eq1128 r) rfl
  let h18 := pos h (eq1130 r) rfl
  let h19 := pos h (eq1131 r) rfl
  let h20 := pos h (eq989 r) rfl
  let h21 := pos h (eq995 r) rfl
  let h22 := pos h (eq998 r) rfl
  let h23 := pos h (eq775 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq1079 r) rfl
  let h28 := pos h (eq1081 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq1061 r) rfl
  let h32 := pos h (eq1062 r) rfl
  let h33 := pos h (eq864 r) rfl
  let h34 := pos h (eq865 r) rfl
  let h35 := pos h (eq212 r) rfl
  let h36 := pos h (eq214 r) rfl
  fourTest r.q 7 5 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_5_8_up r 7 h4 h5)
    (cut7_0_8_up r 5 h6 h7)
    (cut7_8_z_up r 8 0 h8 h9)
    (cut5_7_z_8p r 7 h10 h11 h12)
    (cut5_0_7_up r 5 h13 h14 h15 h16)
    (cut5_8_7_up r 0 h17 h18 h19)
    (cut0_7_5_8p r h20 h21 h22)
    (cut0_5_z_7p r 5 h23 h24 h25 h26)
    (cut0_8_5_up r 0 h27 h28 h29 h30)
    (cut8_7_z_up r 0 8 h31 h32)
    (cut8_5_z_up r 0 7 h33 h34)
    (cut8_0_z_up r 0 5 h35 h36)

theorem seed16098 (r : Model) : Yes (asgn r) (seeds 16098) :=
  moveClause r 16098 (sparseMask 0x18301df0278027c027e028002ac02ae02c002c2060f06340638063a063c06ac06ae06be06c007d807dc07de0826082a082c0848084a0888088a088c088e08ce08d208d408ec08ee0a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq855 r) rfl
  let h5 := pos h (eq856 r) rfl
  let h6 := pos h (eq343 r) rfl
  let h7 := pos h (eq344 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1046 r) rfl
  let h12 := pos h (eq1047 r) rfl
  let h13 := pos h (eq317 r) rfl
  let h14 := pos h (eq319 r) rfl
  let h15 := pos h (eq320 r) rfl
  let h16 := pos h (eq321 r) rfl
  let h17 := pos h (eq1128 r) rfl
  let h18 := pos h (eq1130 r) rfl
  let h19 := pos h (eq1131 r) rfl
  let h20 := pos h (eq1005 r) rfl
  let h21 := pos h (eq1007 r) rfl
  let h22 := pos h (eq1008 r) rfl
  let h23 := pos h (eq795 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1093 r) rfl
  let h28 := pos h (eq1094 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq1061 r) rfl
  let h32 := pos h (eq1062 r) rfl
  let h33 := pos h (eq864 r) rfl
  let h34 := pos h (eq865 r) rfl
  let h35 := pos h (eq353 r) rfl
  let h36 := pos h (eq354 r) rfl
  fourTest r.q 7 5 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_5_8_up r 7 h4 h5)
    (cut7_1_8_up r 5 h6 h7)
    (cut7_8_z_up r 8 1 h8 h9)
    (cut5_7_z_8p r 7 h10 h11 h12)
    (cut5_1_7_up r 5 h13 h14 h15 h16)
    (cut5_8_7_up r 1 h17 h18 h19)
    (cut1_7_5_8p r h20 h21 h22)
    (cut1_5_z_7p r 5 h23 h24 h25 h26)
    (cut1_8_5_up r 1 h27 h28 h29 h30)
    (cut8_7_z_up r 1 8 h31 h32)
    (cut8_5_z_up r 1 7 h33 h34)
    (cut8_1_z_up r 1 5 h35 h36)

theorem seed16099 (r : Model) : Yes (asgn r) (seeds 16099) :=
  moveClause r 16099 (sparseMask 0x18b01df0278027c027e028002aa02ac060f06340638063a063c06aa06ac07d807da07dc08260828082a098a098c098e099009b809bc09be09ca09cc0a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq854 r) rfl
  let h5 := pos h (eq855 r) rfl
  let h6 := pos h (eq342 r) rfl
  let h7 := pos h (eq343 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq317 r) rfl
  let h14 := pos h (eq319 r) rfl
  let h15 := pos h (eq320 r) rfl
  let h16 := pos h (eq321 r) rfl
  let h17 := pos h (eq1245 r) rfl
  let h18 := pos h (eq1247 r) rfl
  let h19 := pos h (eq1248 r) rfl
  let h20 := pos h (eq1005 r) rfl
  let h21 := pos h (eq1006 r) rfl
  let h22 := pos h (eq1007 r) rfl
  let h23 := pos h (eq795 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1222 r) rfl
  let h28 := pos h (eq1223 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  fourTest r.q 7 5 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_5_10_up r 7 h4 h5)
    (cut7_1_10_up r 5 h6 h7)
    (cut7_10_z_up r 10 1 h8 h9)
    (cut5_7_z_10p r 7 h10 h11 h12)
    (cut5_1_7_up r 5 h13 h14 h15 h16)
    (cut5_10_7_up r 1 h17 h18 h19)
    (cut1_7_5_10p r h20 h21 h22)
    (cut1_5_z_7p r 5 h23 h24 h25 h26)
    (cut1_10_5_up r 1 h27 h28 h29 h30)
    (cut10_7_z_up r 1 10)
    (cut10_5_z_up r 1 7)
    (cut10_1_z_up r 1 5)

theorem seed16100 (r : Model) : Yes (asgn r) (seeds 16100) :=
  moveClause r 16100 (sparseMask 0x18302f30386038a038c038e03ba03bc03ce03d0060f064c06500652065406ac06ae06be06c007ec07f007f20826082a082c0848084a089a089c089e08a008ce08d208d408ec08ee0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq855 r) rfl
  let h5 := pos h (eq856 r) rfl
  let h6 := pos h (eq478 r) rfl
  let h7 := pos h (eq479 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1046 r) rfl
  let h12 := pos h (eq1047 r) rfl
  let h13 := pos h (eq452 r) rfl
  let h14 := pos h (eq454 r) rfl
  let h15 := pos h (eq455 r) rfl
  let h16 := pos h (eq456 r) rfl
  let h17 := pos h (eq1128 r) rfl
  let h18 := pos h (eq1130 r) rfl
  let h19 := pos h (eq1131 r) rfl
  let h20 := pos h (eq1015 r) rfl
  let h21 := pos h (eq1017 r) rfl
  let h22 := pos h (eq1018 r) rfl
  let h23 := pos h (eq807 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq1102 r) rfl
  let h28 := pos h (eq1103 r) rfl
  let h29 := pos h (eq1104 r) rfl
  let h30 := pos h (eq1105 r) rfl
  let h31 := pos h (eq1061 r) rfl
  let h32 := pos h (eq1062 r) rfl
  let h33 := pos h (eq864 r) rfl
  let h34 := pos h (eq865 r) rfl
  let h35 := pos h (eq488 r) rfl
  let h36 := pos h (eq489 r) rfl
  fourTest r.q 7 5 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_5_8_up r 7 h4 h5)
    (cut7_2_8_up r 5 h6 h7)
    (cut7_8_z_up r 8 2 h8 h9)
    (cut5_7_z_8p r 7 h10 h11 h12)
    (cut5_2_7_up r 5 h13 h14 h15 h16)
    (cut5_8_7_up r 2 h17 h18 h19)
    (cut2_7_5_8p r h20 h21 h22)
    (cut2_5_z_7p r 5 h23 h24 h25 h26)
    (cut2_8_5_up r 2 h27 h28 h29 h30)
    (cut8_7_z_up r 2 8 h31 h32)
    (cut8_5_z_up r 2 7 h33 h34)
    (cut8_2_z_up r 2 5 h35 h36)

theorem seed16101 (r : Model) : Yes (asgn r) (seeds 16101) :=
  moveClause r 16101 (sparseMask 0x18702f30386038a038c038e03b803bc03e2060f064c06500652065406aa06ae06d007ec07ee07f208260828082c08560928092a092c092e095009540956096609680aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq854 r) rfl
  let h5 := pos h (eq856 r) rfl
  let h6 := pos h (eq477 r) rfl
  let h7 := pos h (eq479 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1047 r) rfl
  let h13 := pos h (eq452 r) rfl
  let h14 := pos h (eq454 r) rfl
  let h15 := pos h (eq455 r) rfl
  let h16 := pos h (eq456 r) rfl
  let h17 := pos h (eq1193 r) rfl
  let h18 := pos h (eq1195 r) rfl
  let h19 := pos h (eq1196 r) rfl
  let h20 := pos h (eq1015 r) rfl
  let h21 := pos h (eq1016 r) rfl
  let h22 := pos h (eq1018 r) rfl
  let h23 := pos h (eq807 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq1173 r) rfl
  let h28 := pos h (eq1174 r) rfl
  let h29 := pos h (eq1175 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq1068 r) rfl
  let h32 := pos h (eq873 r) rfl
  let h33 := pos h (eq498 r) rfl
  fourTest r.q 7 5 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_5_9_up r 7 h4 h5)
    (cut7_2_9_up r 5 h6 h7)
    (cut7_9_z_up r 9 2 h8 h9)
    (cut5_7_z_9p r 7 h10 h11 h12)
    (cut5_2_7_up r 5 h13 h14 h15 h16)
    (cut5_9_7_up r 2 h17 h18 h19)
    (cut2_7_5_9p r h20 h21 h22)
    (cut2_5_z_7p r 5 h23 h24 h25 h26)
    (cut2_9_5_up r 2 h27 h28 h29 h30)
    (cut9_7_z_up r 2 9 h31)
    (cut9_5_z_up r 2 7 h32)
    (cut9_2_z_up r 2 5 h33)

theorem seed16102 (r : Model) : Yes (asgn r) (seeds 16102) :=
  moveClause r 16102 (sparseMask 0x1830401048e04920494049604c204c404d604d8060f06640668066a066c06ac06ae06be06c00800080408060826082a082c0848084a08ac08ae08b008b208ce08d208d408ec08ee0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq514 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq855 r) rfl
  let h5 := pos h (eq856 r) rfl
  let h6 := pos h (eq610 r) rfl
  let h7 := pos h (eq611 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1046 r) rfl
  let h12 := pos h (eq1047 r) rfl
  let h13 := pos h (eq584 r) rfl
  let h14 := pos h (eq586 r) rfl
  let h15 := pos h (eq587 r) rfl
  let h16 := pos h (eq588 r) rfl
  let h17 := pos h (eq1128 r) rfl
  let h18 := pos h (eq1130 r) rfl
  let h19 := pos h (eq1131 r) rfl
  let h20 := pos h (eq1025 r) rfl
  let h21 := pos h (eq1027 r) rfl
  let h22 := pos h (eq1028 r) rfl
  let h23 := pos h (eq819 r) rfl
  let h24 := pos h (eq821 r) rfl
  let h25 := pos h (eq822 r) rfl
  let h26 := pos h (eq823 r) rfl
  let h27 := pos h (eq1111 r) rfl
  let h28 := pos h (eq1112 r) rfl
  let h29 := pos h (eq1113 r) rfl
  let h30 := pos h (eq1114 r) rfl
  let h31 := pos h (eq1061 r) rfl
  let h32 := pos h (eq1062 r) rfl
  let h33 := pos h (eq864 r) rfl
  let h34 := pos h (eq865 r) rfl
  let h35 := pos h (eq620 r) rfl
  let h36 := pos h (eq621 r) rfl
  fourTest r.q 7 5 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_5_8_up r 7 h4 h5)
    (cut7_3_8_up r 5 h6 h7)
    (cut7_8_z_up r 8 3 h8 h9)
    (cut5_7_z_8p r 7 h10 h11 h12)
    (cut5_3_7_up r 5 h13 h14 h15 h16)
    (cut5_8_7_up r 3 h17 h18 h19)
    (cut3_7_5_8p r h20 h21 h22)
    (cut3_5_z_7p r 5 h23 h24 h25 h26)
    (cut3_8_5_up r 3 h27 h28 h29 h30)
    (cut8_7_z_up r 3 8 h31 h32)
    (cut8_5_z_up r 3 7 h33 h34)
    (cut8_3_z_up r 3 5 h35 h36)

theorem seed16103 (r : Model) : Yes (asgn r) (seeds 16103) :=
  moveClause r 16103 (sparseMask 0x183060f06960698069a06ac06ae06be06c006e7076a076c076e077e0780078e07900826082a082c083a083c0848084a086908d208d408de08e008e208ec08ee) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq855 r) rfl
  let h5 := pos h (eq856 r) rfl
  let h6 := pos h (eq960 r) rfl
  let h7 := pos h (eq961 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1046 r) rfl
  let h12 := pos h (eq1047 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq1130 r) rfl
  let h17 := pos h (eq1131 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1055 r) rfl
  let h20 := pos h (eq844 r) rfl
  let h21 := pos h (eq845 r) rfl
  let h22 := pos h (eq846 r) rfl
  let h23 := pos h (eq1136 r) rfl
  let h24 := pos h (eq1137 r) rfl
  let h25 := pos h (eq1138 r) rfl
  let h26 := pos h (eq1061 r) rfl
  let h27 := pos h (eq1062 r) rfl
  let h28 := pos h (eq864 r) rfl
  let h29 := pos h (eq865 r) rfl
  let h30 := pos h (eq968 r) rfl
  let h31 := pos h (eq969 r) rfl
  fourTest r.q 7 5 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_5_8_up r 7 h4 h5)
    (cut7_6_8_up r 5 h6 h7)
    (cut7_8_z_up r 8 6 h8 h9)
    (cut5_7_z_8p r 7 h10 h11 h12)
    (cut5_6_7_up r 5 h13 h14 h15)
    (cut5_8_7_6p r h16 h17)
    (cut6_7_z_8p r 5 h18 h19)
    (cut6_5_z_7p r 5 h20 h21 h22)
    (cut6_8_z_up r 5 6 h23 h24 h25)
    (cut8_7_z_up r 6 8 h26 h27)
    (cut8_5_z_up r 6 7 h28 h29)
    (cut8_6_z_up r 6 5 h30 h31)

theorem seed16104 (r : Model) : Yes (asgn r) (seeds 16104) :=
  moveClause r 16104 (sparseMask 0x187060f06960698069a06aa06ae06d006e7076a076c076e077c0780079e08260828082c0838083c0856090109540956095c095e096009660968) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq854 r) rfl
  let h5 := pos h (eq856 r) rfl
  let h6 := pos h (eq959 r) rfl
  let h7 := pos h (eq961 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1047 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq1195 r) rfl
  let h17 := pos h (eq1196 r) rfl
  let h18 := pos h (eq1053 r) rfl
  let h19 := pos h (eq1055 r) rfl
  let h20 := pos h (eq844 r) rfl
  let h21 := pos h (eq845 r) rfl
  let h22 := pos h (eq846 r) rfl
  let h23 := pos h (eq1199 r) rfl
  let h24 := pos h (eq1200 r) rfl
  let h25 := pos h (eq1201 r) rfl
  let h26 := pos h (eq1068 r) rfl
  let h27 := pos h (eq873 r) rfl
  let h28 := pos h (eq976 r) rfl
  fourTest r.q 7 5 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_5_9_up r 7 h4 h5)
    (cut7_6_9_up r 5 h6 h7)
    (cut7_9_z_up r 9 6 h8 h9)
    (cut5_7_z_9p r 7 h10 h11 h12)
    (cut5_6_7_up r 5 h13 h14 h15)
    (cut5_9_7_6p r h16 h17)
    (cut6_7_z_9p r 5 h18 h19)
    (cut6_5_z_7p r 5 h20 h21 h22)
    (cut6_9_z_up r 5 6 h23 h24 h25)
    (cut9_7_z_up r 6 9 h26)
    (cut9_5_z_up r 6 7 h27)
    (cut9_6_z_up r 6 5 h28)

theorem seed16105 (r : Model) : Yes (asgn r) (seeds 16105) :=
  moveClause r 16105 (sparseMask 0x18b060f06960698069a06aa06ac06e7076a076c076e077c077e08260828082a0838083a097509bc09be09c209c409c609ca09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq885 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq854 r) rfl
  let h5 := pos h (eq855 r) rfl
  let h6 := pos h (eq959 r) rfl
  let h7 := pos h (eq960 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq1247 r) rfl
  let h17 := pos h (eq1248 r) rfl
  let h18 := pos h (eq1053 r) rfl
  let h19 := pos h (eq1054 r) rfl
  let h20 := pos h (eq844 r) rfl
  let h21 := pos h (eq845 r) rfl
  let h22 := pos h (eq846 r) rfl
  let h23 := pos h (eq1250 r) rfl
  let h24 := pos h (eq1251 r) rfl
  let h25 := pos h (eq1252 r) rfl
  fourTest r.q 7 5 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_5_10_up r 7 h4 h5)
    (cut7_6_10_up r 5 h6 h7)
    (cut7_10_z_up r 10 6 h8 h9)
    (cut5_7_z_10p r 7 h10 h11 h12)
    (cut5_6_7_up r 5 h13 h14 h15)
    (cut5_10_7_6p r h16 h17)
    (cut6_7_z_10p r 5 h18 h19)
    (cut6_5_z_7p r 5 h20 h21 h22)
    (cut6_10_z_up r 5 6 h23 h24 h25)
    (cut10_7_z_up r 6 10)
    (cut10_5_z_up r 6 7)
    (cut10_6_z_up r 6 5)

theorem seed16106 (r : Model) : Yes (asgn r) (seeds 16106) :=
  moveClause r 16106 (sparseMask 0x187060f06aa06ae06be06c006d008260828082c084a0856086508ce08d208d408ee08f60909095009560968096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq854 r) rfl
  let h5 := pos h (eq856 r) rfl
  let h6 := pos h (eq1144 r) rfl
  let h7 := pos h (eq1205 r) rfl
  let h8 := pos h (eq1044 r) rfl
  let h9 := pos h (eq1045 r) rfl
  let h10 := pos h (eq1047 r) rfl
  let h11 := pos h (eq1128 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq1193 r) rfl
  let h15 := pos h (eq1196 r) rfl
  let h16 := pos h (eq1062 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq1208 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq1148 r) rfl
  fourTest r.q 7 5 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_5_9_up r 7 h4 h5)
    (cut7_8_9_up r 5 h6)
    (cut7_9_z_8p r 9 h7)
    (cut5_7_z_9p r 7 h8 h9 h10)
    (cut5_8_7_up r 5 h11 h12 h13)
    (cut5_9_7_8p r h14 h15)
    (cut8_7_z_9p r 5 h16)
    (cut8_5_z_up r 5 7 h17 h18)
    (cut8_9_z_up r 5 8 h19)
    (cut9_7_z_up r 8 9 h20)
    (cut9_5_z_up r 8 7 h21)
    (cut9_8_z_up r 8 5 h22)

theorem seed16107 (r : Model) : Yes (asgn r) (seeds 16107) :=
  moveClause r 16107 (sparseMask 0x18b060f06aa06ac06be06c008260828082a0848086508ce08d208d408ec097d09b809be09cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq854 r) rfl
  let h5 := pos h (eq855 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1255 r) rfl
  let h8 := pos h (eq1044 r) rfl
  let h9 := pos h (eq1045 r) rfl
  let h10 := pos h (eq1046 r) rfl
  let h11 := pos h (eq1128 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq1245 r) rfl
  let h15 := pos h (eq1248 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq1257 r) rfl
  fourTest r.q 7 5 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_5_10_up r 7 h4 h5)
    (cut7_8_10_up r 5 h6)
    (cut7_10_z_8p r 10 h7)
    (cut5_7_z_10p r 7 h8 h9 h10)
    (cut5_8_7_up r 5 h11 h12 h13)
    (cut5_10_7_8p r h14 h15)
    (cut8_7_z_10p r 5 h16)
    (cut8_5_z_up r 5 7 h17 h18)
    (cut8_10_z_up r 5 8 h19)
    (cut10_7_z_up r 8 10)
    (cut10_5_z_up r 8 7)
    (cut10_8_z_up r 8 5)

theorem seed16108 (r : Model) : Yes (asgn r) (seeds 16108) :=
  moveClause r 16108 (sparseMask 0x183060f06ac06ae06c006d00826082a082c084a0856087308ce08d408ee08f608fd0950095409560968096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq855 r) rfl
  let h5 := pos h (eq856 r) rfl
  let h6 := pos h (eq1205 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1044 r) rfl
  let h9 := pos h (eq1046 r) rfl
  let h10 := pos h (eq1047 r) rfl
  let h11 := pos h (eq1193 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq1128 r) rfl
  let h15 := pos h (eq1131 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1148 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq1208 r) rfl
  fourTest r.q 7 5 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_5_8_up r 7 h4 h5)
    (cut7_9_8_up r 5 h6)
    (cut7_8_z_9p r 8 h7)
    (cut5_7_z_8p r 7 h8 h9 h10)
    (cut5_9_7_up r 5 h11 h12 h13)
    (cut5_8_7_9p r h14 h15)
    (cut9_7_z_up r 5 8 h16)
    (cut9_5_z_up r 5 7 h17)
    (cut9_8_z_up r 5 9 h18)
    (cut8_7_9_up r 8 h19)
    (cut8_5_9_up r 7 h20)
    (cut8_9_z_up r 9 5 h21)

theorem seed16109 (r : Model) : Yes (asgn r) (seeds 16109) :=
  moveClause r 16109 (sparseMask 0x183060f06ac06ae06be0826082a082c0848087908ce08d208ec097109b809bc09be09cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq855 r) rfl
  let h5 := pos h (eq856 r) rfl
  let h6 := pos h (eq1255 r) rfl
  let h7 := pos h (eq1143 r) rfl
  let h8 := pos h (eq1044 r) rfl
  let h9 := pos h (eq1046 r) rfl
  let h10 := pos h (eq1047 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq1128 r) rfl
  let h15 := pos h (eq1130 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fourTest r.q 7 5 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_5_8_up r 7 h4 h5)
    (cut7_10_8_up r 5 h6)
    (cut7_8_z_10p r 8 h7)
    (cut5_7_z_8p r 7 h8 h9 h10)
    (cut5_10_7_up r 5 h11 h12 h13)
    (cut5_8_7_10p r h14 h15)
    (cut10_7_z_up r 5 8)
    (cut10_5_z_up r 5 7)
    (cut10_8_z_up r 5 10)
    (cut8_7_10_up r 8 h16)
    (cut8_5_10_up r 7 h17)
    (cut8_10_z_up r 10 5 h18)

theorem seed16110 (r : Model) : Yes (asgn r) (seeds 16110) :=
  moveClause r 16110 (sparseMask 0x187060f06aa06ae08260828082c090f095009540966097109b809bc09be09ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq777 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq854 r) rfl
  let h5 := pos h (eq856 r) rfl
  let h6 := pos h (eq1254 r) rfl
  let h7 := pos h (eq1204 r) rfl
  let h8 := pos h (eq1044 r) rfl
  let h9 := pos h (eq1045 r) rfl
  let h10 := pos h (eq1047 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq1193 r) rfl
  let h15 := pos h (eq1195 r) rfl
  fourTest r.q 7 5 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_5_9_up r 7 h4 h5)
    (cut7_10_9_up r 5 h6)
    (cut7_9_z_10p r 9 h7)
    (cut5_7_z_9p r 7 h8 h9 h10)
    (cut5_10_7_up r 5 h11 h12 h13)
    (cut5_9_7_10p r h14 h15)
    (cut10_7_z_up r 5 9)
    (cut10_5_z_up r 5 7)
    (cut10_9_z_up r 5 10)
    (cut9_7_10_up r 9)
    (cut9_5_10_up r 7)
    (cut9_10_z_up r 10 5)

theorem seed16111 (r : Model) : Yes (asgn r) (seeds 16111) :=
  moveClause r 16111 (sparseMask 0x3d01640168016c0183018a018e01a601aa06ea06ed06f606fc0702077e0780078e079007b407c407ca083a083c0848084a086808700876087c08e008e208ec08ee0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq960 r) rfl
  let h5 := pos h (eq961 r) rfl
  let h6 := pos h (eq198 r) rfl
  let h7 := pos h (eq200 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1054 r) rfl
  let h11 := pos h (eq1055 r) rfl
  let h12 := pos h (eq179 r) rfl
  let h13 := pos h (eq181 r) rfl
  let h14 := pos h (eq183 r) rfl
  let h15 := pos h (eq1137 r) rfl
  let h16 := pos h (eq1138 r) rfl
  let h17 := pos h (eq987 r) rfl
  let h18 := pos h (eq995 r) rfl
  let h19 := pos h (eq998 r) rfl
  let h20 := pos h (eq886 r) rfl
  let h21 := pos h (eq892 r) rfl
  let h22 := pos h (eq895 r) rfl
  let h23 := pos h (eq898 r) rfl
  let h24 := pos h (eq1077 r) rfl
  let h25 := pos h (eq1081 r) rfl
  let h26 := pos h (eq1084 r) rfl
  let h27 := pos h (eq1087 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1062 r) rfl
  let h30 := pos h (eq968 r) rfl
  let h31 := pos h (eq969 r) rfl
  let h32 := pos h (eq212 r) rfl
  let h33 := pos h (eq214 r) rfl
  fourTest r.q 7 6 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_6_8_up r 7 h4 h5)
    (cut7_0_8_up r 6 h6 h7)
    (cut7_8_z_up r 8 0 h8 h9)
    (cut6_7_z_8p r 7 h10 h11)
    (cut6_0_7_up r 6 h12 h13 h14)
    (cut6_8_7_up r 0 h15 h16)
    (cut0_7_6_8p r h17 h18 h19)
    (cut0_6_z_7p r 6 h20 h21 h22 h23)
    (cut0_8_6_up r 0 h24 h25 h26 h27)
    (cut8_7_z_up r 0 8 h28 h29)
    (cut8_6_z_up r 0 7 h30 h31)
    (cut8_0_z_up r 0 6 h32 h33)

theorem seed16112 (r : Model) : Yes (asgn r) (seeds 16112) :=
  moveClause r 16112 (sparseMask 0x3d01640168016c0186018a018b06ea06ed06f606fc0702077c077e07b407be07c40838083a0974097c0980098409c409c609ca09cc0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq959 r) rfl
  let h5 := pos h (eq960 r) rfl
  let h6 := pos h (eq196 r) rfl
  let h7 := pos h (eq198 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq179 r) rfl
  let h13 := pos h (eq181 r) rfl
  let h14 := pos h (eq183 r) rfl
  let h15 := pos h (eq1251 r) rfl
  let h16 := pos h (eq1252 r) rfl
  let h17 := pos h (eq987 r) rfl
  let h18 := pos h (eq992 r) rfl
  let h19 := pos h (eq995 r) rfl
  let h20 := pos h (eq886 r) rfl
  let h21 := pos h (eq892 r) rfl
  let h22 := pos h (eq895 r) rfl
  let h23 := pos h (eq898 r) rfl
  let h24 := pos h (eq1211 r) rfl
  let h25 := pos h (eq1215 r) rfl
  let h26 := pos h (eq1217 r) rfl
  let h27 := pos h (eq1219 r) rfl
  fourTest r.q 7 6 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_6_10_up r 7 h4 h5)
    (cut7_0_10_up r 6 h6 h7)
    (cut7_10_z_up r 10 0 h8 h9)
    (cut6_7_z_10p r 7 h10 h11)
    (cut6_0_7_up r 6 h12 h13 h14)
    (cut6_10_7_up r 0 h15 h16)
    (cut0_7_6_10p r h17 h18 h19)
    (cut0_6_z_7p r 6 h20 h21 h22 h23)
    (cut0_10_6_up r 0 h24 h25 h26 h27)
    (cut10_7_z_up r 0 10)
    (cut10_6_z_up r 0 7)
    (cut10_0_z_up r 0 6)

theorem seed16113 (r : Model) : Yes (asgn r) (seeds 16113) :=
  moveClause r 16113 (sparseMask 0x18301e502940296029802ac02ae02c002c206ed0710071407160718077e0780078e079007d607dc07de083a083c0848084a0886088a088c088e08e008e208ec08ee0a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq960 r) rfl
  let h5 := pos h (eq961 r) rfl
  let h6 := pos h (eq343 r) rfl
  let h7 := pos h (eq344 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1054 r) rfl
  let h11 := pos h (eq1055 r) rfl
  let h12 := pos h (eq331 r) rfl
  let h13 := pos h (eq332 r) rfl
  let h14 := pos h (eq333 r) rfl
  let h15 := pos h (eq1137 r) rfl
  let h16 := pos h (eq1138 r) rfl
  let h17 := pos h (eq1004 r) rfl
  let h18 := pos h (eq1007 r) rfl
  let h19 := pos h (eq1008 r) rfl
  let h20 := pos h (eq905 r) rfl
  let h21 := pos h (eq907 r) rfl
  let h22 := pos h (eq908 r) rfl
  let h23 := pos h (eq909 r) rfl
  let h24 := pos h (eq1092 r) rfl
  let h25 := pos h (eq1094 r) rfl
  let h26 := pos h (eq1095 r) rfl
  let h27 := pos h (eq1096 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1062 r) rfl
  let h30 := pos h (eq968 r) rfl
  let h31 := pos h (eq969 r) rfl
  let h32 := pos h (eq353 r) rfl
  let h33 := pos h (eq354 r) rfl
  fourTest r.q 7 6 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_6_8_up r 7 h4 h5)
    (cut7_1_8_up r 6 h6 h7)
    (cut7_8_z_up r 8 1 h8 h9)
    (cut6_7_z_8p r 7 h10 h11)
    (cut6_1_7_up r 6 h12 h13 h14)
    (cut6_8_7_up r 1 h15 h16)
    (cut1_7_6_8p r h17 h18 h19)
    (cut1_6_z_7p r 6 h20 h21 h22 h23)
    (cut1_8_6_up r 1 h24 h25 h26 h27)
    (cut8_7_z_up r 1 8 h28 h29)
    (cut8_6_z_up r 1 7 h30 h31)
    (cut8_1_z_up r 1 6 h32 h33)

theorem seed16114 (r : Model) : Yes (asgn r) (seeds 16114) :=
  moveClause r 16114 (sparseMask 0x18701e502940296029802aa02ae02d406ed0710071407160718077c0780079e07d607da07de0838083c08560918091c091e0920095e0960096609680a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq959 r) rfl
  let h5 := pos h (eq961 r) rfl
  let h6 := pos h (eq342 r) rfl
  let h7 := pos h (eq344 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1055 r) rfl
  let h12 := pos h (eq331 r) rfl
  let h13 := pos h (eq332 r) rfl
  let h14 := pos h (eq333 r) rfl
  let h15 := pos h (eq1200 r) rfl
  let h16 := pos h (eq1201 r) rfl
  let h17 := pos h (eq1004 r) rfl
  let h18 := pos h (eq1006 r) rfl
  let h19 := pos h (eq1008 r) rfl
  let h20 := pos h (eq905 r) rfl
  let h21 := pos h (eq907 r) rfl
  let h22 := pos h (eq908 r) rfl
  let h23 := pos h (eq909 r) rfl
  let h24 := pos h (eq1165 r) rfl
  let h25 := pos h (eq1167 r) rfl
  let h26 := pos h (eq1168 r) rfl
  let h27 := pos h (eq1169 r) rfl
  let h28 := pos h (eq1068 r) rfl
  let h29 := pos h (eq976 r) rfl
  let h30 := pos h (eq363 r) rfl
  fourTest r.q 7 6 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_6_9_up r 7 h4 h5)
    (cut7_1_9_up r 6 h6 h7)
    (cut7_9_z_up r 9 1 h8 h9)
    (cut6_7_z_9p r 7 h10 h11)
    (cut6_1_7_up r 6 h12 h13 h14)
    (cut6_9_7_up r 1 h15 h16)
    (cut1_7_6_9p r h17 h18 h19)
    (cut1_6_z_7p r 6 h20 h21 h22 h23)
    (cut1_9_6_up r 1 h24 h25 h26 h27)
    (cut9_7_z_up r 1 9 h28)
    (cut9_6_z_up r 1 7 h29)
    (cut9_1_z_up r 1 6 h30)

theorem seed16115 (r : Model) : Yes (asgn r) (seeds 16115) :=
  moveClause r 16115 (sparseMask 0x18b01e502940296029802aa02ac06ed0710071407160718077c077e07d607da07dc0838083a0988098c098e099009c409c609ca09cc0a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq959 r) rfl
  let h5 := pos h (eq960 r) rfl
  let h6 := pos h (eq342 r) rfl
  let h7 := pos h (eq343 r) rfl
  let h8 := pos h (eq1254 r) rfl
  let h9 := pos h (eq1255 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq331 r) rfl
  let h13 := pos h (eq332 r) rfl
  let h14 := pos h (eq333 r) rfl
  let h15 := pos h (eq1251 r) rfl
  let h16 := pos h (eq1252 r) rfl
  let h17 := pos h (eq1004 r) rfl
  let h18 := pos h (eq1006 r) rfl
  let h19 := pos h (eq1007 r) rfl
  let h20 := pos h (eq905 r) rfl
  let h21 := pos h (eq907 r) rfl
  let h22 := pos h (eq908 r) rfl
  let h23 := pos h (eq909 r) rfl
  let h24 := pos h (eq1221 r) rfl
  let h25 := pos h (eq1223 r) rfl
  let h26 := pos h (eq1224 r) rfl
  let h27 := pos h (eq1225 r) rfl
  fourTest r.q 7 6 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_6_10_up r 7 h4 h5)
    (cut7_1_10_up r 6 h6 h7)
    (cut7_10_z_up r 10 1 h8 h9)
    (cut6_7_z_10p r 7 h10 h11)
    (cut6_1_7_up r 6 h12 h13 h14)
    (cut6_10_7_up r 1 h15 h16)
    (cut1_7_6_10p r h17 h18 h19)
    (cut1_6_z_7p r 6 h20 h21 h22 h23)
    (cut1_10_6_up r 1 h24 h25 h26 h27)
    (cut10_7_z_up r 1 10)
    (cut10_6_z_up r 1 7)
    (cut10_1_z_up r 1 6)

theorem seed16116 (r : Model) : Yes (asgn r) (seeds 16116) :=
  moveClause r 16116 (sparseMask 0x18302f903a203a403a603ba03bc03ce03d006ed0726072a072c072e077e0780078e079007ea07f007f2083a083c0848084a0898089c089e08a008e008e208ec08ee0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq960 r) rfl
  let h5 := pos h (eq961 r) rfl
  let h6 := pos h (eq478 r) rfl
  let h7 := pos h (eq479 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1054 r) rfl
  let h11 := pos h (eq1055 r) rfl
  let h12 := pos h (eq466 r) rfl
  let h13 := pos h (eq467 r) rfl
  let h14 := pos h (eq468 r) rfl
  let h15 := pos h (eq1137 r) rfl
  let h16 := pos h (eq1138 r) rfl
  let h17 := pos h (eq1014 r) rfl
  let h18 := pos h (eq1017 r) rfl
  let h19 := pos h (eq1018 r) rfl
  let h20 := pos h (eq916 r) rfl
  let h21 := pos h (eq918 r) rfl
  let h22 := pos h (eq919 r) rfl
  let h23 := pos h (eq920 r) rfl
  let h24 := pos h (eq1101 r) rfl
  let h25 := pos h (eq1103 r) rfl
  let h26 := pos h (eq1104 r) rfl
  let h27 := pos h (eq1105 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1062 r) rfl
  let h30 := pos h (eq968 r) rfl
  let h31 := pos h (eq969 r) rfl
  let h32 := pos h (eq488 r) rfl
  let h33 := pos h (eq489 r) rfl
  fourTest r.q 7 6 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_6_8_up r 7 h4 h5)
    (cut7_2_8_up r 6 h6 h7)
    (cut7_8_z_up r 8 2 h8 h9)
    (cut6_7_z_8p r 7 h10 h11)
    (cut6_2_7_up r 6 h12 h13 h14)
    (cut6_8_7_up r 2 h15 h16)
    (cut2_7_6_8p r h17 h18 h19)
    (cut2_6_z_7p r 6 h20 h21 h22 h23)
    (cut2_8_6_up r 2 h24 h25 h26 h27)
    (cut8_7_z_up r 2 8 h28 h29)
    (cut8_6_z_up r 2 7 h30 h31)
    (cut8_2_z_up r 2 6 h32 h33)

theorem seed16117 (r : Model) : Yes (asgn r) (seeds 16117) :=
  moveClause r 16117 (sparseMask 0x18702f903a203a403a603b803bc03e206ed0726072a072c072e077c0780079e07ea07ee07f20838083c08560926092a092c092e095e0960096609680aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq959 r) rfl
  let h5 := pos h (eq961 r) rfl
  let h6 := pos h (eq477 r) rfl
  let h7 := pos h (eq479 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1055 r) rfl
  let h12 := pos h (eq466 r) rfl
  let h13 := pos h (eq467 r) rfl
  let h14 := pos h (eq468 r) rfl
  let h15 := pos h (eq1200 r) rfl
  let h16 := pos h (eq1201 r) rfl
  let h17 := pos h (eq1014 r) rfl
  let h18 := pos h (eq1016 r) rfl
  let h19 := pos h (eq1018 r) rfl
  let h20 := pos h (eq916 r) rfl
  let h21 := pos h (eq918 r) rfl
  let h22 := pos h (eq919 r) rfl
  let h23 := pos h (eq920 r) rfl
  let h24 := pos h (eq1172 r) rfl
  let h25 := pos h (eq1174 r) rfl
  let h26 := pos h (eq1175 r) rfl
  let h27 := pos h (eq1176 r) rfl
  let h28 := pos h (eq1068 r) rfl
  let h29 := pos h (eq976 r) rfl
  let h30 := pos h (eq498 r) rfl
  fourTest r.q 7 6 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_6_9_up r 7 h4 h5)
    (cut7_2_9_up r 6 h6 h7)
    (cut7_9_z_up r 9 2 h8 h9)
    (cut6_7_z_9p r 7 h10 h11)
    (cut6_2_7_up r 6 h12 h13 h14)
    (cut6_9_7_up r 2 h15 h16)
    (cut2_7_6_9p r h17 h18 h19)
    (cut2_6_z_7p r 6 h20 h21 h22 h23)
    (cut2_9_6_up r 2 h24 h25 h26 h27)
    (cut9_7_z_up r 2 9 h28)
    (cut9_6_z_up r 2 7 h29)
    (cut9_2_z_up r 2 6 h30)

theorem seed16118 (r : Model) : Yes (asgn r) (seeds 16118) :=
  moveClause r 16118 (sparseMask 0x183040704aa04ac04ae04c204c404d604d806ed073c074007420744077e0780078e079007fe08040806083a083c0848084a08aa08ae08b008b208e008e208ec08ee0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq517 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq960 r) rfl
  let h5 := pos h (eq961 r) rfl
  let h6 := pos h (eq610 r) rfl
  let h7 := pos h (eq611 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1054 r) rfl
  let h11 := pos h (eq1055 r) rfl
  let h12 := pos h (eq598 r) rfl
  let h13 := pos h (eq599 r) rfl
  let h14 := pos h (eq600 r) rfl
  let h15 := pos h (eq1137 r) rfl
  let h16 := pos h (eq1138 r) rfl
  let h17 := pos h (eq1024 r) rfl
  let h18 := pos h (eq1027 r) rfl
  let h19 := pos h (eq1028 r) rfl
  let h20 := pos h (eq927 r) rfl
  let h21 := pos h (eq929 r) rfl
  let h22 := pos h (eq930 r) rfl
  let h23 := pos h (eq931 r) rfl
  let h24 := pos h (eq1110 r) rfl
  let h25 := pos h (eq1112 r) rfl
  let h26 := pos h (eq1113 r) rfl
  let h27 := pos h (eq1114 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1062 r) rfl
  let h30 := pos h (eq968 r) rfl
  let h31 := pos h (eq969 r) rfl
  let h32 := pos h (eq620 r) rfl
  let h33 := pos h (eq621 r) rfl
  fourTest r.q 7 6 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_6_8_up r 7 h4 h5)
    (cut7_3_8_up r 6 h6 h7)
    (cut7_8_z_up r 8 3 h8 h9)
    (cut6_7_z_8p r 7 h10 h11)
    (cut6_3_7_up r 6 h12 h13 h14)
    (cut6_8_7_up r 3 h15 h16)
    (cut3_7_6_8p r h17 h18 h19)
    (cut3_6_z_7p r 6 h20 h21 h22 h23)
    (cut3_8_6_up r 3 h24 h25 h26 h27)
    (cut8_7_z_up r 3 8 h28 h29)
    (cut8_6_z_up r 3 7 h30 h31)
    (cut8_3_z_up r 3 6 h32 h33)

theorem seed16119 (r : Model) : Yes (asgn r) (seeds 16119) :=
  moveClause r 16119 (sparseMask 0x183050f05ac05ae05b005c405c605d805da06ed075207560758075a077e0780078e079008120818081a083a083c0848084a08bc08c008c208c408e008e208ec08ee0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq960 r) rfl
  let h5 := pos h (eq961 r) rfl
  let h6 := pos h (eq739 r) rfl
  let h7 := pos h (eq740 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1054 r) rfl
  let h11 := pos h (eq1055 r) rfl
  let h12 := pos h (eq727 r) rfl
  let h13 := pos h (eq728 r) rfl
  let h14 := pos h (eq729 r) rfl
  let h15 := pos h (eq1137 r) rfl
  let h16 := pos h (eq1138 r) rfl
  let h17 := pos h (eq1034 r) rfl
  let h18 := pos h (eq1037 r) rfl
  let h19 := pos h (eq1038 r) rfl
  let h20 := pos h (eq938 r) rfl
  let h21 := pos h (eq940 r) rfl
  let h22 := pos h (eq941 r) rfl
  let h23 := pos h (eq942 r) rfl
  let h24 := pos h (eq1119 r) rfl
  let h25 := pos h (eq1121 r) rfl
  let h26 := pos h (eq1122 r) rfl
  let h27 := pos h (eq1123 r) rfl
  let h28 := pos h (eq1061 r) rfl
  let h29 := pos h (eq1062 r) rfl
  let h30 := pos h (eq968 r) rfl
  let h31 := pos h (eq969 r) rfl
  let h32 := pos h (eq749 r) rfl
  let h33 := pos h (eq750 r) rfl
  fourTest r.q 7 6 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_6_8_up r 7 h4 h5)
    (cut7_4_8_up r 6 h6 h7)
    (cut7_8_z_up r 8 4 h8 h9)
    (cut6_7_z_8p r 7 h10 h11)
    (cut6_4_7_up r 6 h12 h13 h14)
    (cut6_8_7_up r 4 h15 h16)
    (cut4_7_6_8p r h17 h18 h19)
    (cut4_6_z_7p r 6 h20 h21 h22 h23)
    (cut4_8_6_up r 4 h24 h25 h26 h27)
    (cut8_7_z_up r 4 8 h28 h29)
    (cut8_6_z_up r 4 7 h30 h31)
    (cut8_4_z_up r 4 6 h32 h33)

theorem seed16120 (r : Model) : Yes (asgn r) (seeds 16120) :=
  moveClause r 16120 (sparseMask 0x183060906960698069a06ac06ae06be06c006ed076a076c076e077e0780078e0790082a082c083a083c0848084a086508d008d208d408e008e208ec08ee) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq960 r) rfl
  let h5 := pos h (eq961 r) rfl
  let h6 := pos h (eq855 r) rfl
  let h7 := pos h (eq856 r) rfl
  let h8 := pos h (eq1143 r) rfl
  let h9 := pos h (eq1144 r) rfl
  let h10 := pos h (eq1054 r) rfl
  let h11 := pos h (eq1055 r) rfl
  let h12 := pos h (eq844 r) rfl
  let h13 := pos h (eq845 r) rfl
  let h14 := pos h (eq846 r) rfl
  let h15 := pos h (eq1137 r) rfl
  let h16 := pos h (eq1138 r) rfl
  let h17 := pos h (eq1046 r) rfl
  let h18 := pos h (eq1047 r) rfl
  let h19 := pos h (eq950 r) rfl
  let h20 := pos h (eq951 r) rfl
  let h21 := pos h (eq952 r) rfl
  let h22 := pos h (eq1129 r) rfl
  let h23 := pos h (eq1130 r) rfl
  let h24 := pos h (eq1131 r) rfl
  let h25 := pos h (eq1061 r) rfl
  let h26 := pos h (eq1062 r) rfl
  let h27 := pos h (eq968 r) rfl
  let h28 := pos h (eq969 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq865 r) rfl
  fourTest r.q 7 6 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_6_8_up r 7 h4 h5)
    (cut7_5_8_up r 6 h6 h7)
    (cut7_8_z_up r 8 5 h8 h9)
    (cut6_7_z_8p r 7 h10 h11)
    (cut6_5_7_up r 6 h12 h13 h14)
    (cut6_8_7_up r 5 h15 h16)
    (cut5_7_6_8p r h17 h18)
    (cut5_6_z_7p r 6 h19 h20 h21)
    (cut5_8_6_up r 5 h22 h23 h24)
    (cut8_7_z_up r 5 8 h25 h26)
    (cut8_6_z_up r 5 7 h27 h28)
    (cut8_5_z_up r 5 6 h29 h30)

theorem seed16121 (r : Model) : Yes (asgn r) (seeds 16121) :=
  moveClause r 16121 (sparseMask 0x187060906960698069a06aa06ae06d006ed076a076c076e077c0780079e0828082c0838083c085608fd095209540956095e096009660968) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq959 r) rfl
  let h5 := pos h (eq961 r) rfl
  let h6 := pos h (eq854 r) rfl
  let h7 := pos h (eq856 r) rfl
  let h8 := pos h (eq1204 r) rfl
  let h9 := pos h (eq1205 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1055 r) rfl
  let h12 := pos h (eq844 r) rfl
  let h13 := pos h (eq845 r) rfl
  let h14 := pos h (eq846 r) rfl
  let h15 := pos h (eq1200 r) rfl
  let h16 := pos h (eq1201 r) rfl
  let h17 := pos h (eq1045 r) rfl
  let h18 := pos h (eq1047 r) rfl
  let h19 := pos h (eq950 r) rfl
  let h20 := pos h (eq951 r) rfl
  let h21 := pos h (eq952 r) rfl
  let h22 := pos h (eq1194 r) rfl
  let h23 := pos h (eq1195 r) rfl
  let h24 := pos h (eq1196 r) rfl
  let h25 := pos h (eq1068 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq873 r) rfl
  fourTest r.q 7 6 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_6_9_up r 7 h4 h5)
    (cut7_5_9_up r 6 h6 h7)
    (cut7_9_z_up r 9 5 h8 h9)
    (cut6_7_z_9p r 7 h10 h11)
    (cut6_5_7_up r 6 h12 h13 h14)
    (cut6_9_7_up r 5 h15 h16)
    (cut5_7_6_9p r h17 h18)
    (cut5_6_z_7p r 6 h19 h20 h21)
    (cut5_9_6_up r 5 h22 h23 h24)
    (cut9_7_z_up r 5 9 h25)
    (cut9_6_z_up r 5 7 h26)
    (cut9_5_z_up r 5 6 h27)

theorem seed16122 (r : Model) : Yes (asgn r) (seeds 16122) :=
  moveClause r 16122 (sparseMask 0x18b06ed077c077e078e07900838083a0848086908e008e208ec097d09c609cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq959 r) rfl
  let h5 := pos h (eq960 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1255 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1137 r) rfl
  let h11 := pos h (eq1138 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq1061 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq969 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fourTest r.q 7 6 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_6_10_up r 7 h4 h5)
    (cut7_8_10_up r 6 h6)
    (cut7_10_z_8p r 10 h7)
    (cut6_7_z_10p r 7 h8 h9)
    (cut6_8_7_up r 6 h10 h11)
    (cut6_10_7_8p r h12)
    (cut8_7_z_10p r 6 h13)
    (cut8_6_z_up r 6 7 h14 h15)
    (cut8_10_z_up r 6 8 h16)
    (cut10_7_z_up r 8 10)
    (cut10_6_z_up r 8 7)
    (cut10_8_z_up r 8 6)

theorem seed16123 (r : Model) : Yes (asgn r) (seeds 16123) :=
  moveClause r 16123 (sparseMask 0x18306ed077e0780078e083a083c0848087908e008ec097509c409c609cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq960 r) rfl
  let h5 := pos h (eq961 r) rfl
  let h6 := pos h (eq1255 r) rfl
  let h7 := pos h (eq1143 r) rfl
  let h8 := pos h (eq1054 r) rfl
  let h9 := pos h (eq1055 r) rfl
  let h10 := pos h (eq1251 r) rfl
  let h11 := pos h (eq1252 r) rfl
  let h12 := pos h (eq1137 r) rfl
  let h13 := pos h (eq1061 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fourTest r.q 7 6 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_6_8_up r 7 h4 h5)
    (cut7_10_8_up r 6 h6)
    (cut7_8_z_10p r 8 h7)
    (cut6_7_z_8p r 7 h8 h9)
    (cut6_10_7_up r 6 h10 h11)
    (cut6_8_7_10p r h12)
    (cut10_7_z_up r 6 8)
    (cut10_6_z_up r 6 7)
    (cut10_8_z_up r 6 10)
    (cut8_7_10_up r 8 h13)
    (cut8_6_10_up r 7 h14)
    (cut8_10_z_up r 10 6 h15)

theorem seed16124 (r : Model) : Yes (asgn r) (seeds 16124) :=
  moveClause r 16124 (sparseMask 0x18706ed077c07800838083c090f095e0966097509c409c609ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq888 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq959 r) rfl
  let h5 := pos h (eq961 r) rfl
  let h6 := pos h (eq1254 r) rfl
  let h7 := pos h (eq1204 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1055 r) rfl
  let h10 := pos h (eq1251 r) rfl
  let h11 := pos h (eq1252 r) rfl
  let h12 := pos h (eq1200 r) rfl
  fourTest r.q 7 6 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_6_9_up r 7 h4 h5)
    (cut7_10_9_up r 6 h6)
    (cut7_9_z_10p r 9 h7)
    (cut6_7_z_9p r 7 h8 h9)
    (cut6_10_7_up r 6 h10 h11)
    (cut6_9_7_10p r h12)
    (cut10_7_z_up r 6 9)
    (cut10_6_z_up r 6 7)
    (cut10_9_z_up r 6 10)
    (cut9_7_10_up r 9)
    (cut9_6_10_up r 7)
    (cut9_10_z_up r 10 6)

theorem seed16125 (r : Model) : Yes (asgn r) (seeds 16125) :=
  moveClause r 16125 (sparseMask 0x510187018e01a601aa01c007b407b807ca084a08560868086c086d0876087c08ee08f6090009040908091209660968096e0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1144 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1205 r) rfl
  let h8 := pos h (eq1062 r) rfl
  let h9 := pos h (eq212 r) rfl
  let h10 := pos h (eq214 r) rfl
  let h11 := pos h (eq1208 r) rfl
  let h12 := pos h (eq987 r) rfl
  let h13 := pos h (eq989 r) rfl
  let h14 := pos h (eq998 r) rfl
  let h15 := pos h (eq1077 r) rfl
  let h16 := pos h (eq1079 r) rfl
  let h17 := pos h (eq1084 r) rfl
  let h18 := pos h (eq1087 r) rfl
  let h19 := pos h (eq1153 r) rfl
  let h20 := pos h (eq1155 r) rfl
  let h21 := pos h (eq1157 r) rfl
  let h22 := pos h (eq1162 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq1148 r) rfl
  let h25 := pos h (eq225 r) rfl
  fourTest r.q 7 8 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_8_9_up r 7 h4)
    (cut7_0_9_8p r h5)
    (cut7_9_z_up r 9 0 h6 h7)
    (cut8_7_z_9p r 7 h8)
    (cut8_0_z_up r 7 8 h9 h10)
    (cut8_9_z_up r 7 0 h11)
    (cut0_7_8_9p r h12 h13 h14)
    (cut0_8_z_7p r 8 h15 h16 h17 h18)
    (cut0_9_8_up r 0 h19 h20 h21 h22)
    (cut9_7_z_up r 0 9 h23)
    (cut9_8_z_up r 0 7 h24)
    (cut9_0_z_up r 0 8 h25)

theorem seed16126 (r : Model) : Yes (asgn r) (seeds 16126) :=
  moveClause r 16126 (sparseMask 0x187030503bc03ce03d003e207ea07ec07f2084a0856086d0898089a089e08a008ee08f609260928092a092e09660968096e0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq1144 r) rfl
  let h5 := pos h (eq479 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1205 r) rfl
  let h8 := pos h (eq1062 r) rfl
  let h9 := pos h (eq488 r) rfl
  let h10 := pos h (eq489 r) rfl
  let h11 := pos h (eq1208 r) rfl
  let h12 := pos h (eq1014 r) rfl
  let h13 := pos h (eq1015 r) rfl
  let h14 := pos h (eq1018 r) rfl
  let h15 := pos h (eq1101 r) rfl
  let h16 := pos h (eq1102 r) rfl
  let h17 := pos h (eq1104 r) rfl
  let h18 := pos h (eq1105 r) rfl
  let h19 := pos h (eq1172 r) rfl
  let h20 := pos h (eq1173 r) rfl
  let h21 := pos h (eq1174 r) rfl
  let h22 := pos h (eq1176 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq1148 r) rfl
  let h25 := pos h (eq498 r) rfl
  fourTest r.q 7 8 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_8_9_up r 7 h4)
    (cut7_2_9_8p r h5)
    (cut7_9_z_up r 9 2 h6 h7)
    (cut8_7_z_9p r 7 h8)
    (cut8_2_z_up r 7 8 h9 h10)
    (cut8_9_z_up r 7 2 h11)
    (cut2_7_8_9p r h12 h13 h14)
    (cut2_8_z_7p r 8 h15 h16 h17 h18)
    (cut2_9_8_up r 2 h19 h20 h21 h22)
    (cut9_7_z_up r 2 9 h23)
    (cut9_8_z_up r 2 7 h24)
    (cut9_2_z_up r 2 8 h25)

theorem seed16127 (r : Model) : Yes (asgn r) (seeds 16127) :=
  moveClause r 16127 (sparseMask 0x187041304c404d604d804ea07fe08000806084a0856086d08aa08ac08b008b208ee08f6093409360938093c09660968096e0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1144 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1205 r) rfl
  let h8 := pos h (eq1062 r) rfl
  let h9 := pos h (eq620 r) rfl
  let h10 := pos h (eq621 r) rfl
  let h11 := pos h (eq1208 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq1110 r) rfl
  let h16 := pos h (eq1111 r) rfl
  let h17 := pos h (eq1113 r) rfl
  let h18 := pos h (eq1114 r) rfl
  let h19 := pos h (eq1179 r) rfl
  let h20 := pos h (eq1180 r) rfl
  let h21 := pos h (eq1181 r) rfl
  let h22 := pos h (eq1183 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq1148 r) rfl
  let h25 := pos h (eq630 r) rfl
  fourTest r.q 7 8 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_8_9_up r 7 h4)
    (cut7_3_9_8p r h5)
    (cut7_9_z_up r 9 3 h6 h7)
    (cut8_7_z_9p r 7 h8)
    (cut8_3_z_up r 7 8 h9 h10)
    (cut8_9_z_up r 7 3 h11)
    (cut3_7_8_9p r h12 h13 h14)
    (cut3_8_z_7p r 8 h15 h16 h17 h18)
    (cut3_9_8_up r 3 h19 h20 h21 h22)
    (cut9_7_z_up r 3 9 h23)
    (cut9_8_z_up r 3 7 h24)
    (cut9_3_z_up r 3 8 h25)

theorem seed16128 (r : Model) : Yes (asgn r) (seeds 16128) :=
  moveClause r 16128 (sparseMask 0x18b041304c204d604d807fe080008040848086d08aa08ac08b008b208ec09a009a209a409a809ca09cc09d00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1143 r) rfl
  let h5 := pos h (eq610 r) rfl
  let h6 := pos h (eq1254 r) rfl
  let h7 := pos h (eq1255 r) rfl
  let h8 := pos h (eq1061 r) rfl
  let h9 := pos h (eq620 r) rfl
  let h10 := pos h (eq621 r) rfl
  let h11 := pos h (eq1257 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1027 r) rfl
  let h15 := pos h (eq1110 r) rfl
  let h16 := pos h (eq1111 r) rfl
  let h17 := pos h (eq1113 r) rfl
  let h18 := pos h (eq1114 r) rfl
  let h19 := pos h (eq1233 r) rfl
  let h20 := pos h (eq1234 r) rfl
  let h21 := pos h (eq1235 r) rfl
  let h22 := pos h (eq1237 r) rfl
  fourTest r.q 7 8 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_8_10_up r 7 h4)
    (cut7_3_10_8p r h5)
    (cut7_10_z_up r 10 3 h6 h7)
    (cut8_7_z_10p r 7 h8)
    (cut8_3_z_up r 7 8 h9 h10)
    (cut8_10_z_up r 7 3 h11)
    (cut3_7_8_10p r h12 h13 h14)
    (cut3_8_z_7p r 8 h15 h16 h17 h18)
    (cut3_10_8_up r 3 h19 h20 h21 h22)
    (cut10_7_z_up r 3 10)
    (cut10_8_z_up r 3 7)
    (cut10_3_z_up r 3 8)

theorem seed16129 (r : Model) : Yes (asgn r) (seeds 16129) :=
  moveClause r 16129 (sparseMask 0x18706f30780078e0790079e083c084a0856086d08e008e208ee08f60901095c096009660968096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq1144 r) rfl
  let h5 := pos h (eq961 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1205 r) rfl
  let h8 := pos h (eq1062 r) rfl
  let h9 := pos h (eq968 r) rfl
  let h10 := pos h (eq969 r) rfl
  let h11 := pos h (eq1208 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq1137 r) rfl
  let h14 := pos h (eq1138 r) rfl
  let h15 := pos h (eq1199 r) rfl
  let h16 := pos h (eq1201 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1148 r) rfl
  let h19 := pos h (eq976 r) rfl
  fourTest r.q 7 8 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_8_9_up r 7 h4)
    (cut7_6_9_8p r h5)
    (cut7_9_z_up r 9 6 h6 h7)
    (cut8_7_z_9p r 7 h8)
    (cut8_6_z_up r 7 8 h9 h10)
    (cut8_9_z_up r 7 6 h11)
    (cut6_7_8_9p r h12)
    (cut6_8_z_7p r 8 h13 h14)
    (cut6_9_8_up r 6 h15 h16)
    (cut9_7_z_up r 6 9 h17)
    (cut9_8_z_up r 6 7 h18)
    (cut9_6_z_up r 6 8 h19)

theorem seed16130 (r : Model) : Yes (asgn r) (seeds 16130) :=
  moveClause r 16130 (sparseMask 0x18b06f3077e078e0790083a0848086d08e008e208ec097509c209c609ca09cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1143 r) rfl
  let h5 := pos h (eq960 r) rfl
  let h6 := pos h (eq1254 r) rfl
  let h7 := pos h (eq1255 r) rfl
  let h8 := pos h (eq1061 r) rfl
  let h9 := pos h (eq968 r) rfl
  let h10 := pos h (eq969 r) rfl
  let h11 := pos h (eq1257 r) rfl
  let h12 := pos h (eq1054 r) rfl
  let h13 := pos h (eq1137 r) rfl
  let h14 := pos h (eq1138 r) rfl
  let h15 := pos h (eq1250 r) rfl
  let h16 := pos h (eq1252 r) rfl
  fourTest r.q 7 8 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_8_10_up r 7 h4)
    (cut7_6_10_8p r h5)
    (cut7_10_z_up r 10 6 h6 h7)
    (cut8_7_z_10p r 7 h8)
    (cut8_6_z_up r 7 8 h9 h10)
    (cut8_10_z_up r 7 6 h11)
    (cut6_7_8_10p r h12)
    (cut6_8_z_7p r 8 h13 h14)
    (cut6_10_8_up r 6 h15 h16)
    (cut10_7_z_up r 6 10)
    (cut10_8_z_up r 6 7)
    (cut10_6_z_up r 6 8)

theorem seed16131 (r : Model) : Yes (asgn r) (seeds 16131) :=
  moveClause r 16131 (sparseMask 0x18b0848086d08ec08f60909096e098109ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq1143 r) rfl
  let h5 := pos h (eq1254 r) rfl
  let h6 := pos h (eq1061 r) rfl
  let h7 := pos h (eq1208 r) rfl
  let h8 := pos h (eq1148 r) rfl
  fourTest r.q 7 8 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_8_10_up r 7 h4)
    (cut7_9_10_8p r )
    (cut7_10_z_9p r 10 h5)
    (cut8_7_z_10p r 7 h6)
    (cut8_9_z_up r 7 8 h7)
    (cut8_10_z_9p r 7)
    (cut9_7_z_10p r 8)
    (cut9_8_z_up r 8 7 h8)
    (cut9_10_z_up r 8 9)
    (cut10_7_z_up r 9 10)
    (cut10_8_z_up r 9 7)
    (cut10_9_z_up r 9 8)

theorem seed16132 (r : Model) : Yes (asgn r) (seeds 16132) :=
  moveClause r 16132 (sparseMask 0x187084a086d08ee090f0966097d09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1080 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq1144 r) rfl
  let h5 := pos h (eq1204 r) rfl
  let h6 := pos h (eq1062 r) rfl
  let h7 := pos h (eq1257 r) rfl
  fourTest r.q 7 8 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_8_9_up r 7 h4)
    (cut7_10_9_8p r )
    (cut7_9_z_10p r 9 h5)
    (cut8_7_z_9p r 7 h6)
    (cut8_10_z_up r 7 8 h7)
    (cut8_9_z_10p r 7)
    (cut10_7_z_up r 8 9)
    (cut10_8_z_up r 8 7)
    (cut10_9_z_up r 8 10)
    (cut9_7_10_up r 9)
    (cut9_8_10_up r 7)
    (cut9_10_z_up r 10 8)

theorem seed16133 (r : Model) : Yes (asgn r) (seeds 16133) :=
  moveClause r 16133 (sparseMask 0x5b0183018e01aa01c007b407b807ca0848084a08560868086c0870087c08ec08ee08f6090009040905090c09120968096e0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq1205 r) rfl
  let h5 := pos h (eq200 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1068 r) rfl
  let h9 := pos h (eq225 r) rfl
  let h10 := pos h (eq1148 r) rfl
  let h11 := pos h (eq987 r) rfl
  let h12 := pos h (eq989 r) rfl
  let h13 := pos h (eq998 r) rfl
  let h14 := pos h (eq1153 r) rfl
  let h15 := pos h (eq1155 r) rfl
  let h16 := pos h (eq1159 r) rfl
  let h17 := pos h (eq1162 r) rfl
  let h18 := pos h (eq1077 r) rfl
  let h19 := pos h (eq1079 r) rfl
  let h20 := pos h (eq1081 r) rfl
  let h21 := pos h (eq1087 r) rfl
  let h22 := pos h (eq1061 r) rfl
  let h23 := pos h (eq1062 r) rfl
  let h24 := pos h (eq1208 r) rfl
  let h25 := pos h (eq214 r) rfl
  fourTest r.q 7 9 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_9_8_up r 7 h4)
    (cut7_0_8_9p r h5)
    (cut7_8_z_up r 8 0 h6 h7)
    (cut9_7_z_up r 7 8 h8)
    (cut9_0_z_up r 7 9 h9)
    (cut9_8_z_up r 7 0 h10)
    (cut0_7_9_8p r h11 h12 h13)
    (cut0_9_z_7p r 9 h14 h15 h16 h17)
    (cut0_8_9_up r 0 h18 h19 h20 h21)
    (cut8_7_z_up r 0 8 h22 h23)
    (cut8_9_z_up r 0 7 h24)
    (cut8_0_z_9p r 0 h25)

theorem seed16134 (r : Model) : Yes (asgn r) (seeds 16134) :=
  moveClause r 16134 (sparseMask 0x5b0186018b01c007b407b807be090009040905090c0912096609740978097c098009ca09cc0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1204 r) rfl
  let h5 := pos h (eq196 r) rfl
  let h6 := pos h (eq1254 r) rfl
  let h7 := pos h (eq1255 r) rfl
  let h8 := pos h (eq225 r) rfl
  let h9 := pos h (eq987 r) rfl
  let h10 := pos h (eq989 r) rfl
  let h11 := pos h (eq992 r) rfl
  let h12 := pos h (eq1153 r) rfl
  let h13 := pos h (eq1155 r) rfl
  let h14 := pos h (eq1159 r) rfl
  let h15 := pos h (eq1162 r) rfl
  let h16 := pos h (eq1211 r) rfl
  let h17 := pos h (eq1213 r) rfl
  let h18 := pos h (eq1215 r) rfl
  let h19 := pos h (eq1217 r) rfl
  fourTest r.q 7 9 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_9_10_up r 7 h4)
    (cut7_0_10_9p r h5)
    (cut7_10_z_up r 10 0 h6 h7)
    (cut9_7_z_10p r 7)
    (cut9_0_z_up r 7 9 h8)
    (cut9_10_z_up r 7 0)
    (cut0_7_9_10p r h9 h10 h11)
    (cut0_9_z_7p r 9 h12 h13 h14 h15)
    (cut0_10_9_up r 0 h16 h17 h18 h19)
    (cut10_7_z_up r 0 10)
    (cut10_9_z_up r 0 7)
    (cut10_0_z_up r 0 9)

theorem seed16135 (r : Model) : Yes (asgn r) (seeds 16135) :=
  moveClause r 16135 (sparseMask 0x18301f702ae02c202d407d607d807de0848084a085608860888088a088e08ec08ee08f609050918091a091e09200968096e0a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq1205 r) rfl
  let h5 := pos h (eq344 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1068 r) rfl
  let h9 := pos h (eq363 r) rfl
  let h10 := pos h (eq1148 r) rfl
  let h11 := pos h (eq1004 r) rfl
  let h12 := pos h (eq1005 r) rfl
  let h13 := pos h (eq1008 r) rfl
  let h14 := pos h (eq1165 r) rfl
  let h15 := pos h (eq1166 r) rfl
  let h16 := pos h (eq1168 r) rfl
  let h17 := pos h (eq1169 r) rfl
  let h18 := pos h (eq1092 r) rfl
  let h19 := pos h (eq1093 r) rfl
  let h20 := pos h (eq1094 r) rfl
  let h21 := pos h (eq1096 r) rfl
  let h22 := pos h (eq1061 r) rfl
  let h23 := pos h (eq1062 r) rfl
  let h24 := pos h (eq1208 r) rfl
  let h25 := pos h (eq354 r) rfl
  fourTest r.q 7 9 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_9_8_up r 7 h4)
    (cut7_1_8_9p r h5)
    (cut7_8_z_up r 8 1 h6 h7)
    (cut9_7_z_up r 7 8 h8)
    (cut9_1_z_up r 7 9 h9)
    (cut9_8_z_up r 7 1 h10)
    (cut1_7_9_8p r h11 h12 h13)
    (cut1_9_z_7p r 9 h14 h15 h16 h17)
    (cut1_8_9_up r 1 h18 h19 h20 h21)
    (cut8_7_z_up r 1 8 h22 h23)
    (cut8_9_z_up r 1 7 h24)
    (cut8_1_z_9p r 1 h25)

theorem seed16136 (r : Model) : Yes (asgn r) (seeds 16136) :=
  moveClause r 16136 (sparseMask 0x183041904c404d804ea07fe080008060848084a085608aa08ac08ae08b208ec08ee08f6090509340936093a093c0968096e0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1205 r) rfl
  let h5 := pos h (eq611 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1068 r) rfl
  let h9 := pos h (eq630 r) rfl
  let h10 := pos h (eq1148 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1028 r) rfl
  let h14 := pos h (eq1179 r) rfl
  let h15 := pos h (eq1180 r) rfl
  let h16 := pos h (eq1182 r) rfl
  let h17 := pos h (eq1183 r) rfl
  let h18 := pos h (eq1110 r) rfl
  let h19 := pos h (eq1111 r) rfl
  let h20 := pos h (eq1112 r) rfl
  let h21 := pos h (eq1114 r) rfl
  let h22 := pos h (eq1061 r) rfl
  let h23 := pos h (eq1062 r) rfl
  let h24 := pos h (eq1208 r) rfl
  let h25 := pos h (eq621 r) rfl
  fourTest r.q 7 9 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_9_8_up r 7 h4)
    (cut7_3_8_9p r h5)
    (cut7_8_z_up r 8 3 h6 h7)
    (cut9_7_z_up r 7 8 h8)
    (cut9_3_z_up r 7 9 h9)
    (cut9_8_z_up r 7 3 h10)
    (cut3_7_9_8p r h11 h12 h13)
    (cut3_9_z_7p r 9 h14 h15 h16 h17)
    (cut3_8_9_up r 3 h18 h19 h20 h21)
    (cut8_7_z_up r 3 8 h22 h23)
    (cut8_9_z_up r 3 7 h24)
    (cut8_3_z_9p r 3 h25)

theorem seed16137 (r : Model) : Yes (asgn r) (seeds 16137) :=
  moveClause r 16137 (sparseMask 0x18b041904c004ea07fe08000802090509340936093a093c096609a009a209a409a609ca09cc0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1204 r) rfl
  let h5 := pos h (eq609 r) rfl
  let h6 := pos h (eq1254 r) rfl
  let h7 := pos h (eq1255 r) rfl
  let h8 := pos h (eq630 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1025 r) rfl
  let h11 := pos h (eq1026 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1182 r) rfl
  let h15 := pos h (eq1183 r) rfl
  let h16 := pos h (eq1233 r) rfl
  let h17 := pos h (eq1234 r) rfl
  let h18 := pos h (eq1235 r) rfl
  let h19 := pos h (eq1236 r) rfl
  fourTest r.q 7 9 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_9_10_up r 7 h4)
    (cut7_3_10_9p r h5)
    (cut7_10_z_up r 10 3 h6 h7)
    (cut9_7_z_10p r 7)
    (cut9_3_z_up r 7 9 h8)
    (cut9_10_z_up r 7 3)
    (cut3_7_9_10p r h9 h10 h11)
    (cut3_9_z_7p r 9 h12 h13 h14 h15)
    (cut3_10_9_up r 3 h16 h17 h18 h19)
    (cut10_7_z_up r 3 10)
    (cut10_9_z_up r 3 7)
    (cut10_3_z_up r 3 9)

theorem seed16138 (r : Model) : Yes (asgn r) (seeds 16138) :=
  moveClause r 16138 (sparseMask 0x183052105c605da05ec08120814081a0848084a085608bc08be08c008c408ec08ee08f60905094209440948094a0968096e0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1205 r) rfl
  let h5 := pos h (eq740 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1068 r) rfl
  let h9 := pos h (eq759 r) rfl
  let h10 := pos h (eq1148 r) rfl
  let h11 := pos h (eq1034 r) rfl
  let h12 := pos h (eq1035 r) rfl
  let h13 := pos h (eq1038 r) rfl
  let h14 := pos h (eq1186 r) rfl
  let h15 := pos h (eq1187 r) rfl
  let h16 := pos h (eq1189 r) rfl
  let h17 := pos h (eq1190 r) rfl
  let h18 := pos h (eq1119 r) rfl
  let h19 := pos h (eq1120 r) rfl
  let h20 := pos h (eq1121 r) rfl
  let h21 := pos h (eq1123 r) rfl
  let h22 := pos h (eq1061 r) rfl
  let h23 := pos h (eq1062 r) rfl
  let h24 := pos h (eq1208 r) rfl
  let h25 := pos h (eq750 r) rfl
  fourTest r.q 7 9 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_9_8_up r 7 h4)
    (cut7_4_8_9p r h5)
    (cut7_8_z_up r 8 4 h6 h7)
    (cut9_7_z_up r 7 8 h8)
    (cut9_4_z_up r 7 9 h9)
    (cut9_8_z_up r 7 4 h10)
    (cut4_7_9_8p r h11 h12 h13)
    (cut4_9_z_7p r 9 h14 h15 h16 h17)
    (cut4_8_9_up r 4 h18 h19 h20 h21)
    (cut8_7_z_up r 4 8 h22 h23)
    (cut8_9_z_up r 4 7 h24)
    (cut8_4_z_9p r 4 h25)

theorem seed16139 (r : Model) : Yes (asgn r) (seeds 16139) :=
  moveClause r 16139 (sparseMask 0x18b052105c205ec0812081408160905094209440948094a096609ac09ae09b009b209ca09cc0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1204 r) rfl
  let h5 := pos h (eq738 r) rfl
  let h6 := pos h (eq1254 r) rfl
  let h7 := pos h (eq1255 r) rfl
  let h8 := pos h (eq759 r) rfl
  let h9 := pos h (eq1034 r) rfl
  let h10 := pos h (eq1035 r) rfl
  let h11 := pos h (eq1036 r) rfl
  let h12 := pos h (eq1186 r) rfl
  let h13 := pos h (eq1187 r) rfl
  let h14 := pos h (eq1189 r) rfl
  let h15 := pos h (eq1190 r) rfl
  let h16 := pos h (eq1239 r) rfl
  let h17 := pos h (eq1240 r) rfl
  let h18 := pos h (eq1241 r) rfl
  let h19 := pos h (eq1242 r) rfl
  fourTest r.q 7 9 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_9_10_up r 7 h4)
    (cut7_4_10_9p r h5)
    (cut7_10_z_up r 10 4 h6 h7)
    (cut9_7_z_10p r 7)
    (cut9_4_z_up r 7 9 h8)
    (cut9_10_z_up r 7 4)
    (cut4_7_9_10p r h9 h10 h11)
    (cut4_9_z_7p r 9 h12 h13 h14 h15)
    (cut4_10_9_up r 4 h16 h17 h18 h19)
    (cut10_7_z_up r 4 10)
    (cut10_9_z_up r 4 7)
    (cut10_4_z_up r 4 9)

theorem seed16140 (r : Model) : Yes (asgn r) (seeds 16140) :=
  moveClause r 16140 (sparseMask 0x183061b06ae06c006d00826082c0848084a0856086508ce08d008d408ec08ee08f609050950095409560968096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq1205 r) rfl
  let h5 := pos h (eq856 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1068 r) rfl
  let h9 := pos h (eq873 r) rfl
  let h10 := pos h (eq1148 r) rfl
  let h11 := pos h (eq1044 r) rfl
  let h12 := pos h (eq1047 r) rfl
  let h13 := pos h (eq1193 r) rfl
  let h14 := pos h (eq1195 r) rfl
  let h15 := pos h (eq1196 r) rfl
  let h16 := pos h (eq1128 r) rfl
  let h17 := pos h (eq1129 r) rfl
  let h18 := pos h (eq1131 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1208 r) rfl
  let h22 := pos h (eq865 r) rfl
  fourTest r.q 7 9 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_9_8_up r 7 h4)
    (cut7_5_8_9p r h5)
    (cut7_8_z_up r 8 5 h6 h7)
    (cut9_7_z_up r 7 8 h8)
    (cut9_5_z_up r 7 9 h9)
    (cut9_8_z_up r 7 5 h10)
    (cut5_7_9_8p r h11 h12)
    (cut5_9_z_7p r 9 h13 h14 h15)
    (cut5_8_9_up r 5 h16 h17 h18)
    (cut8_7_z_up r 5 8 h19 h20)
    (cut8_9_z_up r 5 7 h21)
    (cut8_5_z_9p r 5 h22)

theorem seed16141 (r : Model) : Yes (asgn r) (seeds 16141) :=
  moveClause r 16141 (sparseMask 0x18b061b06aa06d00826082809050950095409560966097109b809ba09bc09ca09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1204 r) rfl
  let h5 := pos h (eq854 r) rfl
  let h6 := pos h (eq1254 r) rfl
  let h7 := pos h (eq1255 r) rfl
  let h8 := pos h (eq873 r) rfl
  let h9 := pos h (eq1044 r) rfl
  let h10 := pos h (eq1045 r) rfl
  let h11 := pos h (eq1193 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq1245 r) rfl
  let h15 := pos h (eq1246 r) rfl
  let h16 := pos h (eq1247 r) rfl
  fourTest r.q 7 9 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_9_10_up r 7 h4)
    (cut7_5_10_9p r h5)
    (cut7_10_z_up r 10 5 h6 h7)
    (cut9_7_z_10p r 7)
    (cut9_5_z_up r 7 9 h8)
    (cut9_10_z_up r 7 5)
    (cut5_7_9_10p r h9 h10)
    (cut5_9_z_7p r 9 h11 h12 h13)
    (cut5_10_9_up r 5 h14 h15 h16)
    (cut10_7_z_up r 5 10)
    (cut10_9_z_up r 5 7)
    (cut10_5_z_up r 5 9)

theorem seed16142 (r : Model) : Yes (asgn r) (seeds 16142) :=
  moveClause r 16142 (sparseMask 0x18b087308f609050966096e097d09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq199 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1204 r) rfl
  let h5 := pos h (eq1255 r) rfl
  let h6 := pos h (eq1148 r) rfl
  let h7 := pos h (eq1208 r) rfl
  fourTest r.q 7 9 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_9_10_up r 7 h4)
    (cut7_8_10_9p r )
    (cut7_10_z_8p r 10 h5)
    (cut9_7_z_10p r 7)
    (cut9_8_z_up r 7 9 h6)
    (cut9_10_z_up r 7 8)
    (cut8_7_9_10p r )
    (cut8_9_z_up r 9 7 h7)
    (cut8_10_9_up r 8)
    (cut10_7_z_up r 8 10)
    (cut10_9_z_up r 8 7)
    (cut10_8_z_up r 8 9)

theorem seed16143 (r : Model) : Yes (asgn r) (seeds 16143) :=
  moveClause r 16143 (sparseMask 0x18308480856087908ec090509680981) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1156 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq1205 r) rfl
  let h5 := pos h (eq1143 r) rfl
  let h6 := pos h (eq1068 r) rfl
  let h7 := pos h (eq1061 r) rfl
  fourTest r.q 7 9 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_9_8_up r 7 h4)
    (cut7_10_8_9p r )
    (cut7_8_z_10p r 8 h5)
    (cut9_7_z_up r 7 8 h6)
    (cut9_10_z_up r 7 9)
    (cut9_8_z_10p r 7)
    (cut10_7_z_up r 9 8)
    (cut10_9_z_up r 9 7)
    (cut10_8_z_up r 9 10)
    (cut8_7_10_up r 8 h7)
    (cut8_9_10_up r 7)
    (cut8_10_z_9p r 10)

theorem seed16144 (r : Model) : Yes (asgn r) (seeds 16144) :=
  moveClause r 16144 (sparseMask 0x650183018a01a607b407b807c40848084a0868086c0870087608ec08ee0974097809790980098409cc09d00c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq1255 r) rfl
  let h5 := pos h (eq198 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq989 r) rfl
  let h10 := pos h (eq995 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1217 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq1077 r) rfl
  let h16 := pos h (eq1079 r) rfl
  let h17 := pos h (eq1081 r) rfl
  let h18 := pos h (eq1084 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1257 r) rfl
  let h22 := pos h (eq212 r) rfl
  fourTest r.q 7 10 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_10_8_up r 7 h4)
    (cut7_0_8_10p r h5)
    (cut7_8_z_up r 8 0 h6 h7)
    (cut10_7_z_up r 7 8)
    (cut10_0_z_up r 7 10)
    (cut10_8_z_up r 7 0)
    (cut0_7_10_8p r h8 h9 h10)
    (cut0_10_z_7p r 10 h11 h12 h13 h14)
    (cut0_8_10_up r 0 h15 h16 h17 h18)
    (cut8_7_z_up r 0 8 h19 h20)
    (cut8_10_z_up r 0 7 h21)
    (cut8_0_z_10p r 0 h22)

theorem seed16145 (r : Model) : Yes (asgn r) (seeds 16145) :=
  moveClause r 16145 (sparseMask 0x650186018707b407b807be0856090009040908090c096609680974097809790980098409ca0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1254 r) rfl
  let h5 := pos h (eq196 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1205 r) rfl
  let h8 := pos h (eq987 r) rfl
  let h9 := pos h (eq989 r) rfl
  let h10 := pos h (eq992 r) rfl
  let h11 := pos h (eq1211 r) rfl
  let h12 := pos h (eq1213 r) rfl
  let h13 := pos h (eq1217 r) rfl
  let h14 := pos h (eq1219 r) rfl
  let h15 := pos h (eq1153 r) rfl
  let h16 := pos h (eq1155 r) rfl
  let h17 := pos h (eq1157 r) rfl
  let h18 := pos h (eq1159 r) rfl
  let h19 := pos h (eq1068 r) rfl
  fourTest r.q 7 10 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_10_9_up r 7 h4)
    (cut7_0_9_10p r h5)
    (cut7_9_z_up r 9 0 h6 h7)
    (cut10_7_z_up r 7 9)
    (cut10_0_z_up r 7 10)
    (cut10_9_z_up r 7 0)
    (cut0_7_10_9p r h8 h9 h10)
    (cut0_10_z_7p r 10 h11 h12 h13 h14)
    (cut0_9_10_up r 0 h15 h16 h17 h18)
    (cut9_7_z_up r 0 9 h19)
    (cut9_10_z_up r 0 7)
    (cut9_0_z_10p r 0)

theorem seed16146 (r : Model) : Yes (asgn r) (seeds 16146) :=
  moveClause r 16146 (sparseMask 0x18301fd02ac02c007d607d807dc0848084a08860888088a088c08ec08ee09790988098a098e099009cc09d00a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq1255 r) rfl
  let h5 := pos h (eq343 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1004 r) rfl
  let h9 := pos h (eq1005 r) rfl
  let h10 := pos h (eq1007 r) rfl
  let h11 := pos h (eq1221 r) rfl
  let h12 := pos h (eq1222 r) rfl
  let h13 := pos h (eq1224 r) rfl
  let h14 := pos h (eq1225 r) rfl
  let h15 := pos h (eq1092 r) rfl
  let h16 := pos h (eq1093 r) rfl
  let h17 := pos h (eq1094 r) rfl
  let h18 := pos h (eq1095 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1257 r) rfl
  let h22 := pos h (eq353 r) rfl
  fourTest r.q 7 10 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_10_8_up r 7 h4)
    (cut7_1_8_10p r h5)
    (cut7_8_z_up r 8 1 h6 h7)
    (cut10_7_z_up r 7 8)
    (cut10_1_z_up r 7 10)
    (cut10_8_z_up r 7 1)
    (cut1_7_10_8p r h8 h9 h10)
    (cut1_10_z_7p r 10 h11 h12 h13 h14)
    (cut1_8_10_up r 1 h15 h16 h17 h18)
    (cut8_7_z_up r 1 8 h19 h20)
    (cut8_10_z_up r 1 7 h21)
    (cut8_1_z_10p r 1 h22)

theorem seed16147 (r : Model) : Yes (asgn r) (seeds 16147) :=
  moveClause r 16147 (sparseMask 0x183031103ba03ce07ea07ec07f00848084a0898089a089c089e08ec08ee097909940996099a099c09cc09d00aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq1255 r) rfl
  let h5 := pos h (eq478 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1015 r) rfl
  let h10 := pos h (eq1017 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1228 r) rfl
  let h13 := pos h (eq1230 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq1101 r) rfl
  let h16 := pos h (eq1102 r) rfl
  let h17 := pos h (eq1103 r) rfl
  let h18 := pos h (eq1104 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1257 r) rfl
  let h22 := pos h (eq488 r) rfl
  fourTest r.q 7 10 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_10_8_up r 7 h4)
    (cut7_2_8_10p r h5)
    (cut7_8_z_up r 8 2 h6 h7)
    (cut10_7_z_up r 7 8)
    (cut10_2_z_up r 7 10)
    (cut10_8_z_up r 7 2)
    (cut2_7_10_8p r h8 h9 h10)
    (cut2_10_z_7p r 10 h11 h12 h13 h14)
    (cut2_8_10_up r 2 h15 h16 h17 h18)
    (cut8_7_z_up r 2 8 h19 h20)
    (cut8_10_z_up r 2 7 h21)
    (cut8_2_z_10p r 2 h22)

theorem seed16148 (r : Model) : Yes (asgn r) (seeds 16148) :=
  moveClause r 16148 (sparseMask 0x187031103b807ea07ec07ee085609260928092a092c09660968097909940996099a099c09ca0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq1254 r) rfl
  let h5 := pos h (eq477 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1205 r) rfl
  let h8 := pos h (eq1014 r) rfl
  let h9 := pos h (eq1015 r) rfl
  let h10 := pos h (eq1016 r) rfl
  let h11 := pos h (eq1227 r) rfl
  let h12 := pos h (eq1228 r) rfl
  let h13 := pos h (eq1230 r) rfl
  let h14 := pos h (eq1231 r) rfl
  let h15 := pos h (eq1172 r) rfl
  let h16 := pos h (eq1173 r) rfl
  let h17 := pos h (eq1174 r) rfl
  let h18 := pos h (eq1175 r) rfl
  let h19 := pos h (eq1068 r) rfl
  fourTest r.q 7 10 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_10_9_up r 7 h4)
    (cut7_2_9_10p r h5)
    (cut7_9_z_up r 9 2 h6 h7)
    (cut10_7_z_up r 7 9)
    (cut10_2_z_up r 7 10)
    (cut10_9_z_up r 7 2)
    (cut2_7_10_9p r h8 h9 h10)
    (cut2_10_z_7p r 10 h11 h12 h13 h14)
    (cut2_9_10_up r 2 h15 h16 h17 h18)
    (cut9_7_z_up r 2 9 h19)
    (cut9_10_z_up r 2 7)
    (cut9_2_z_10p r 2)

theorem seed16149 (r : Model) : Yes (asgn r) (seeds 16149) :=
  moveClause r 16149 (sparseMask 0x183041f04c204d607fe080008040848084a08aa08ac08ae08b008ec08ee097909a009a209a609a809cc09d00b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1255 r) rfl
  let h5 := pos h (eq610 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1027 r) rfl
  let h11 := pos h (eq1233 r) rfl
  let h12 := pos h (eq1234 r) rfl
  let h13 := pos h (eq1236 r) rfl
  let h14 := pos h (eq1237 r) rfl
  let h15 := pos h (eq1110 r) rfl
  let h16 := pos h (eq1111 r) rfl
  let h17 := pos h (eq1112 r) rfl
  let h18 := pos h (eq1113 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1257 r) rfl
  let h22 := pos h (eq620 r) rfl
  fourTest r.q 7 10 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_10_8_up r 7 h4)
    (cut7_3_8_10p r h5)
    (cut7_8_z_up r 8 3 h6 h7)
    (cut10_7_z_up r 7 8)
    (cut10_3_z_up r 7 10)
    (cut10_8_z_up r 7 3)
    (cut3_7_10_8p r h8 h9 h10)
    (cut3_10_z_7p r 10 h11 h12 h13 h14)
    (cut3_8_10_up r 3 h15 h16 h17 h18)
    (cut8_7_z_up r 3 8 h19 h20)
    (cut8_10_z_up r 3 7 h21)
    (cut8_3_z_10p r 3 h22)

theorem seed16150 (r : Model) : Yes (asgn r) (seeds 16150) :=
  moveClause r 16150 (sparseMask 0x187041f04c007fe080008020856093409360938093a09660968097909a009a209a609a809ca0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1254 r) rfl
  let h5 := pos h (eq609 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1205 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1026 r) rfl
  let h11 := pos h (eq1233 r) rfl
  let h12 := pos h (eq1234 r) rfl
  let h13 := pos h (eq1236 r) rfl
  let h14 := pos h (eq1237 r) rfl
  let h15 := pos h (eq1179 r) rfl
  let h16 := pos h (eq1180 r) rfl
  let h17 := pos h (eq1181 r) rfl
  let h18 := pos h (eq1182 r) rfl
  let h19 := pos h (eq1068 r) rfl
  fourTest r.q 7 10 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_10_9_up r 7 h4)
    (cut7_3_9_10p r h5)
    (cut7_9_z_up r 9 3 h6 h7)
    (cut10_7_z_up r 7 9)
    (cut10_3_z_up r 7 10)
    (cut10_9_z_up r 7 3)
    (cut3_7_10_9p r h8 h9 h10)
    (cut3_10_z_7p r 10 h11 h12 h13 h14)
    (cut3_9_10_up r 3 h15 h16 h17 h18)
    (cut9_7_z_up r 3 9 h19)
    (cut9_10_z_up r 3 7)
    (cut9_3_z_10p r 3)

theorem seed16151 (r : Model) : Yes (asgn r) (seeds 16151) :=
  moveClause r 16151 (sparseMask 0x183052705c405d80812081408180848084a08bc08be08c008c208ec08ee097909ac09ae09b209b409cc09d00b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1255 r) rfl
  let h5 := pos h (eq739 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1037 r) rfl
  let h11 := pos h (eq1239 r) rfl
  let h12 := pos h (eq1240 r) rfl
  let h13 := pos h (eq1242 r) rfl
  let h14 := pos h (eq1243 r) rfl
  let h15 := pos h (eq1119 r) rfl
  let h16 := pos h (eq1120 r) rfl
  let h17 := pos h (eq1121 r) rfl
  let h18 := pos h (eq1122 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1257 r) rfl
  let h22 := pos h (eq749 r) rfl
  fourTest r.q 7 10 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_10_8_up r 7 h4)
    (cut7_4_8_10p r h5)
    (cut7_8_z_up r 8 4 h6 h7)
    (cut10_7_z_up r 7 8)
    (cut10_4_z_up r 7 10)
    (cut10_8_z_up r 7 4)
    (cut4_7_10_8p r h8 h9 h10)
    (cut4_10_z_7p r 10 h11 h12 h13 h14)
    (cut4_8_10_up r 4 h15 h16 h17 h18)
    (cut8_7_z_up r 4 8 h19 h20)
    (cut8_10_z_up r 4 7 h21)
    (cut8_4_z_10p r 4 h22)

theorem seed16152 (r : Model) : Yes (asgn r) (seeds 16152) :=
  moveClause r 16152 (sparseMask 0x187052705c20812081408160856094209440946094809660968097909ac09ae09b209b409ca0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1254 r) rfl
  let h5 := pos h (eq738 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1205 r) rfl
  let h8 := pos h (eq1034 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1239 r) rfl
  let h12 := pos h (eq1240 r) rfl
  let h13 := pos h (eq1242 r) rfl
  let h14 := pos h (eq1243 r) rfl
  let h15 := pos h (eq1186 r) rfl
  let h16 := pos h (eq1187 r) rfl
  let h17 := pos h (eq1188 r) rfl
  let h18 := pos h (eq1189 r) rfl
  let h19 := pos h (eq1068 r) rfl
  fourTest r.q 7 10 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_10_9_up r 7 h4)
    (cut7_4_9_10p r h5)
    (cut7_9_z_up r 9 4 h6 h7)
    (cut10_7_z_up r 7 9)
    (cut10_4_z_up r 7 10)
    (cut10_9_z_up r 7 4)
    (cut4_7_10_9p r h8 h9 h10)
    (cut4_10_z_7p r 10 h11 h12 h13 h14)
    (cut4_9_10_up r 4 h15 h16 h17 h18)
    (cut9_7_z_up r 4 9 h19)
    (cut9_10_z_up r 4 7)
    (cut9_4_z_10p r 4)

theorem seed16153 (r : Model) : Yes (asgn r) (seeds 16153) :=
  moveClause r 16153 (sparseMask 0x187062106aa08260828085608fd09500952095409660968097909b809bc09be09ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1254 r) rfl
  let h5 := pos h (eq854 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1205 r) rfl
  let h8 := pos h (eq1044 r) rfl
  let h9 := pos h (eq1045 r) rfl
  let h10 := pos h (eq1245 r) rfl
  let h11 := pos h (eq1247 r) rfl
  let h12 := pos h (eq1248 r) rfl
  let h13 := pos h (eq1193 r) rfl
  let h14 := pos h (eq1194 r) rfl
  let h15 := pos h (eq1195 r) rfl
  let h16 := pos h (eq1068 r) rfl
  fourTest r.q 7 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_10_9_up r 7 h4)
    (cut7_5_9_10p r h5)
    (cut7_9_z_up r 9 5 h6 h7)
    (cut10_7_z_up r 7 9)
    (cut10_5_z_up r 7 10)
    (cut10_9_z_up r 7 5)
    (cut5_7_10_9p r h8 h9)
    (cut5_10_z_7p r 10 h10 h11 h12)
    (cut5_9_10_up r 5 h13 h14 h15)
    (cut9_7_z_up r 5 9 h16)
    (cut9_10_z_up r 5 7)
    (cut9_5_z_10p r 5)

theorem seed16154 (r : Model) : Yes (asgn r) (seeds 16154) :=
  moveClause r 16154 (sparseMask 0x18306ff077e078e083a0848084a086908de08e008ec08ee097909c409c609cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq1255 r) rfl
  let h5 := pos h (eq960 r) rfl
  let h6 := pos h (eq1143 r) rfl
  let h7 := pos h (eq1144 r) rfl
  let h8 := pos h (eq1054 r) rfl
  let h9 := pos h (eq1251 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq1136 r) rfl
  let h12 := pos h (eq1137 r) rfl
  let h13 := pos h (eq1061 r) rfl
  let h14 := pos h (eq1062 r) rfl
  let h15 := pos h (eq1257 r) rfl
  let h16 := pos h (eq968 r) rfl
  fourTest r.q 7 10 6 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_10_8_up r 7 h4)
    (cut7_6_8_10p r h5)
    (cut7_8_z_up r 8 6 h6 h7)
    (cut10_7_z_up r 7 8)
    (cut10_6_z_up r 7 10)
    (cut10_8_z_up r 7 6)
    (cut6_7_10_8p r h8)
    (cut6_10_z_7p r 10 h9 h10)
    (cut6_8_10_up r 6 h11 h12)
    (cut8_7_z_up r 6 8 h13 h14)
    (cut8_10_z_up r 6 7 h15)
    (cut8_6_z_10p r 6 h16)

theorem seed16155 (r : Model) : Yes (asgn r) (seeds 16155) :=
  moveClause r 16155 (sparseMask 0x18706ff077c083808560901095c095e09660968097909c409c609ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq1254 r) rfl
  let h5 := pos h (eq959 r) rfl
  let h6 := pos h (eq1204 r) rfl
  let h7 := pos h (eq1205 r) rfl
  let h8 := pos h (eq1053 r) rfl
  let h9 := pos h (eq1251 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq1199 r) rfl
  let h12 := pos h (eq1200 r) rfl
  let h13 := pos h (eq1068 r) rfl
  fourTest r.q 7 10 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_10_9_up r 7 h4)
    (cut7_6_9_10p r h5)
    (cut7_9_z_up r 9 6 h6 h7)
    (cut10_7_z_up r 7 9)
    (cut10_6_z_up r 7 10)
    (cut10_9_z_up r 7 6)
    (cut6_7_10_9p r h8)
    (cut6_10_z_7p r 10 h9 h10)
    (cut6_9_10_up r 6 h11 h12)
    (cut9_7_z_up r 6 9 h13)
    (cut9_10_z_up r 6 7)
    (cut9_6_z_10p r 6)

theorem seed16156 (r : Model) : Yes (asgn r) (seeds 16156) :=
  moveClause r 16156 (sparseMask 0x1870856087909090968097909ca09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq197 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq1254 r) rfl
  let h5 := pos h (eq1205 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1068 r) rfl
  fourTest r.q 7 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut7_10_9_up r 7 h4)
    (cut7_8_9_10p r )
    (cut7_9_z_8p r 9 h5)
    (cut10_7_z_up r 7 9)
    (cut10_8_z_up r 7 10)
    (cut10_9_z_up r 7 8)
    (cut8_7_10_9p r )
    (cut8_10_z_up r 10 7 h6)
    (cut8_9_10_up r 8)
    (cut9_7_z_up r 8 9 h7)
    (cut9_10_z_up r 8 7)
    (cut9_8_z_10p r 8)

theorem seed16157 (r : Model) : Yes (asgn r) (seeds 16157) :=
  moveClause r 16157 (sparseMask 0x183084a087308ee090f097909cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq195 r) rfl
  let h1 := neg h (eq1214 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq1255 r) rfl
  let h5 := pos h (eq1144 r) rfl
  let h6 := pos h (eq1062 r) rfl
  fourTest r.q 7 10 9 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut7_10_8_up r 7 h4)
    (cut7_9_8_10p r )
    (cut7_8_z_9p r 8 h5)
    (cut10_7_z_up r 7 8)
    (cut10_9_z_up r 7 10)
    (cut10_8_z_up r 7 9)
    (cut9_7_10_up r 8)
    (cut9_10_z_up r 10 7)
    (cut9_8_10_up r 9)
    (cut8_7_9_up r 8 h6)
    (cut8_10_9_up r 7)
    (cut8_9_z_10p r 9)

theorem seed16158 (r : Model) : Yes (asgn r) (seeds 16158) :=
  moveClause r 16158 (sparseMask 0x360040004a0051005e006801a301aa01c001e201e801ee01fa020002c202d40868086c0870087c08860888088a088e08f609000904090809120918091a091c091e0920096e09e10a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq211 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq214 r) rfl
  let h5 := pos h (eq354 r) rfl
  let h6 := pos h (eq1208 r) rfl
  let h7 := pos h (eq1077 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1087 r) rfl
  let h11 := pos h (eq242 r) rfl
  let h12 := pos h (eq245 r) rfl
  let h13 := pos h (eq248 r) rfl
  let h14 := pos h (eq254 r) rfl
  let h15 := pos h (eq257 r) rfl
  let h16 := pos h (eq1153 r) rfl
  let h17 := pos h (eq1155 r) rfl
  let h18 := pos h (eq1157 r) rfl
  let h19 := pos h (eq1162 r) rfl
  let h20 := pos h (eq1092 r) rfl
  let h21 := pos h (eq1093 r) rfl
  let h22 := pos h (eq1094 r) rfl
  let h23 := pos h (eq1096 r) rfl
  let h24 := pos h (eq28 r) rfl
  let h25 := pos h (eq33 r) rfl
  let h26 := pos h (eq38 r) rfl
  let h27 := pos h (eq48 r) rfl
  let h28 := pos h (eq53 r) rfl
  let h29 := pos h (eq1165 r) rfl
  let h30 := pos h (eq1166 r) rfl
  let h31 := pos h (eq1167 r) rfl
  let h32 := pos h (eq1168 r) rfl
  let h33 := pos h (eq1169 r) rfl
  let h34 := pos h (eq1148 r) rfl
  let h35 := pos h (eq225 r) rfl
  let h36 := pos h (eq363 r) rfl
  fourTest r.q 8 0 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_9_up r 8 h4)
    (cut8_1_9_up r 0 h5)
    (cut8_9_z_up r 9 1 h6)
    (cut0_8_z_9p r 8 h7 h8 h9 h10)
    (cut0_1_8_up r 0 h11 h12 h13 h14 h15)
    (cut0_9_8_up r 1 h16 h17 h18 h19)
    (cut1_8_z_9p r 0 h20 h21 h22 h23)
    (cut1_0_z_8p r 0 h24 h25 h26 h27 h28)
    (cut1_9_z_up r 0 1 h29 h30 h31 h32 h33)
    (cut9_8_z_up r 1 9 h34)
    (cut9_0_z_up r 1 8 h35)
    (cut9_1_z_up r 1 0 h36)

theorem seed16159 (r : Model) : Yes (asgn r) (seeds 16159) :=
  moveClause r 16159 (sparseMask 0x360040004a0051005e006801a601a701e201e801ee01fa020002c00868086c0870087608860888088a088c09740978097c09840988098a098c098e099009d009e10a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq213 r) rfl
  let h1 := neg h (eq42 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq212 r) rfl
  let h5 := pos h (eq353 r) rfl
  let h6 := pos h (eq1257 r) rfl
  let h7 := pos h (eq1077 r) rfl
  let h8 := pos h (eq1079 r) rfl
  let h9 := pos h (eq1081 r) rfl
  let h10 := pos h (eq1084 r) rfl
  let h11 := pos h (eq242 r) rfl
  let h12 := pos h (eq245 r) rfl
  let h13 := pos h (eq248 r) rfl
  let h14 := pos h (eq254 r) rfl
  let h15 := pos h (eq257 r) rfl
  let h16 := pos h (eq1211 r) rfl
  let h17 := pos h (eq1213 r) rfl
  let h18 := pos h (eq1215 r) rfl
  let h19 := pos h (eq1219 r) rfl
  let h20 := pos h (eq1092 r) rfl
  let h21 := pos h (eq1093 r) rfl
  let h22 := pos h (eq1094 r) rfl
  let h23 := pos h (eq1095 r) rfl
  let h24 := pos h (eq28 r) rfl
  let h25 := pos h (eq33 r) rfl
  let h26 := pos h (eq38 r) rfl
  let h27 := pos h (eq48 r) rfl
  let h28 := pos h (eq53 r) rfl
  let h29 := pos h (eq1221 r) rfl
  let h30 := pos h (eq1222 r) rfl
  let h31 := pos h (eq1223 r) rfl
  let h32 := pos h (eq1224 r) rfl
  let h33 := pos h (eq1225 r) rfl
  fourTest r.q 8 0 1 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut8_0_10_up r 8 h4)
    (cut8_1_10_up r 0 h5)
    (cut8_10_z_up r 10 1 h6)
    (cut0_8_z_10p r 8 h7 h8 h9 h10)
    (cut0_1_8_up r 0 h11 h12 h13 h14 h15)
    (cut0_10_8_up r 1 h16 h17 h18 h19)
    (cut1_8_z_10p r 0 h20 h21 h22 h23)
    (cut1_0_z_8p r 0 h24 h25 h26 h27 h28)
    (cut1_10_z_up r 0 1 h29 h30 h31 h32 h33)
    (cut10_8_z_up r 1 10)
    (cut10_0_z_up r 1 8)
    (cut10_1_z_up r 1 0)

end ElevenFiveSAT
