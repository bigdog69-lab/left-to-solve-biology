import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed15680 (r : Model) : Yes (asgn r) (seeds 15680) :=
  moveClause r 15680 (sparseMask 0x1310401049004920494049604a804ac04ae04d604d806660668066a066c06940698069a06be06c006f3073e074207440768076c076e078e079008ac08ae08b008b208d008d208d408de08e008e20b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq585 r) rfl
  let h5 := pos h (eq586 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1130 r) rfl
  let h10 := pos h (eq1131 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1111 r) rfl
  let h19 := pos h (eq1112 r) rfl
  let h20 := pos h (eq1113 r) rfl
  let h21 := pos h (eq1114 r) rfl
  let h22 := pos h (eq928 r) rfl
  let h23 := pos h (eq930 r) rfl
  let h24 := pos h (eq931 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq865 r) rfl
  let h27 := pos h (eq620 r) rfl
  let h28 := pos h (eq621 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq969 r) rfl
  let h31 := pos h (eq843 r) rfl
  let h32 := pos h (eq845 r) rfl
  let h33 := pos h (eq846 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq599 r) rfl
  let h36 := pos h (eq600 r) rfl
  let h37 := pos h (eq1136 r) rfl
  let h38 := pos h (eq1137 r) rfl
  let h39 := pos h (eq1138 r) rfl
  fourTest r.q 5 3 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_3_6_up r 5 h4 h5 h6 h7)
    (cut5_8_6_up r 3 h8 h9 h10)
    (cut5_6_z_8p r 6 h11 h12 h13)
    (cut3_5_z_6p r 5 h14 h15 h16 h17)
    (cut3_8_5_up r 3 h18 h19 h20 h21)
    (cut3_6_5_8p r h22 h23 h24)
    (cut8_5_z_up r 3 6 h25 h26)
    (cut8_3_z_up r 3 5 h27 h28)
    (cut8_6_z_up r 3 8 h29 h30)
    (cut6_5_8_up r 6 h31 h32 h33)
    (cut6_3_8_up r 5 h34 h35 h36)
    (cut6_8_z_up r 8 3 h37 h38 h39)

theorem seed15681 (r : Model) : Yes (asgn r) (seeds 15681) :=
  moveClause r 15681 (sparseMask 0x1350401048e04920494049604c204c404d604d806640668066a066c06ac06ae06be06c007bb0800080408060826082a082c0848084a08ac08ae08b008b208ce08d208d408ec08ee0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq586 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq1128 r) rfl
  let h9 := pos h (eq1130 r) rfl
  let h10 := pos h (eq1131 r) rfl
  let h11 := pos h (eq1044 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1111 r) rfl
  let h19 := pos h (eq1112 r) rfl
  let h20 := pos h (eq1113 r) rfl
  let h21 := pos h (eq1114 r) rfl
  let h22 := pos h (eq1025 r) rfl
  let h23 := pos h (eq1027 r) rfl
  let h24 := pos h (eq1028 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq865 r) rfl
  let h27 := pos h (eq620 r) rfl
  let h28 := pos h (eq621 r) rfl
  let h29 := pos h (eq1061 r) rfl
  let h30 := pos h (eq1062 r) rfl
  let h31 := pos h (eq855 r) rfl
  let h32 := pos h (eq856 r) rfl
  let h33 := pos h (eq610 r) rfl
  let h34 := pos h (eq611 r) rfl
  let h35 := pos h (eq1143 r) rfl
  let h36 := pos h (eq1144 r) rfl
  fourTest r.q 5 3 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_3_7_up r 5 h4 h5 h6 h7)
    (cut5_8_7_up r 3 h8 h9 h10)
    (cut5_7_z_8p r 7 h11 h12 h13)
    (cut3_5_z_7p r 5 h14 h15 h16 h17)
    (cut3_8_5_up r 3 h18 h19 h20 h21)
    (cut3_7_5_8p r h22 h23 h24)
    (cut8_5_z_up r 3 7 h25 h26)
    (cut8_3_z_up r 3 5 h27 h28)
    (cut8_7_z_up r 3 8 h29 h30)
    (cut7_5_8_up r 7 h31 h32)
    (cut7_3_8_up r 5 h33 h34)
    (cut7_8_z_up r 8 3 h35 h36)

theorem seed15682 (r : Model) : Yes (asgn r) (seeds 15682) :=
  moveClause r 15682 (sparseMask 0x13d0401048e04900492049604d604d804ea066406660668066c06c006d008ac08ae08b008b208ce08d008d408f6090909360938093c095009520956096e0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq586 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq1128 r) rfl
  let h9 := pos h (eq1129 r) rfl
  let h10 := pos h (eq1131 r) rfl
  let h11 := pos h (eq1193 r) rfl
  let h12 := pos h (eq1194 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1111 r) rfl
  let h19 := pos h (eq1112 r) rfl
  let h20 := pos h (eq1113 r) rfl
  let h21 := pos h (eq1114 r) rfl
  let h22 := pos h (eq1180 r) rfl
  let h23 := pos h (eq1181 r) rfl
  let h24 := pos h (eq1183 r) rfl
  let h25 := pos h (eq865 r) rfl
  let h26 := pos h (eq620 r) rfl
  let h27 := pos h (eq621 r) rfl
  let h28 := pos h (eq1208 r) rfl
  let h29 := pos h (eq873 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq1148 r) rfl
  fourTest r.q 5 3 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_9_up r 5 h4 h5 h6 h7)
    (cut5_8_9_up r 3 h8 h9 h10)
    (cut5_9_z_8p r 9 h11 h12 h13)
    (cut3_5_z_9p r 5 h14 h15 h16 h17)
    (cut3_8_5_up r 3 h18 h19 h20 h21)
    (cut3_9_5_8p r h22 h23 h24)
    (cut8_5_z_9p r 3 h25)
    (cut8_3_z_up r 3 5 h26 h27)
    (cut8_9_z_up r 3 8 h28)
    (cut9_5_z_up r 8 9 h29)
    (cut9_3_z_up r 8 5 h30)
    (cut9_8_z_up r 8 3 h31)

theorem seed15683 (r : Model) : Yes (asgn r) (seeds 15683) :=
  moveClause r 15683 (sparseMask 0x1410401048e04900492049404d604d8066406660668066a06be08ac08ae08b008b208ce08d008d2097d09a209a409a809b809ba09be09d00b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq586 r) rfl
  let h7 := pos h (eq587 r) rfl
  let h8 := pos h (eq1128 r) rfl
  let h9 := pos h (eq1129 r) rfl
  let h10 := pos h (eq1130 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1246 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq822 r) rfl
  let h18 := pos h (eq1111 r) rfl
  let h19 := pos h (eq1112 r) rfl
  let h20 := pos h (eq1113 r) rfl
  let h21 := pos h (eq1114 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1237 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq620 r) rfl
  let h27 := pos h (eq621 r) rfl
  let h28 := pos h (eq1257 r) rfl
  fourTest r.q 5 3 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_10_up r 5 h4 h5 h6 h7)
    (cut5_8_10_up r 3 h8 h9 h10)
    (cut5_10_z_8p r 10 h11 h12 h13)
    (cut3_5_z_10p r 5 h14 h15 h16 h17)
    (cut3_8_5_up r 3 h18 h19 h20 h21)
    (cut3_10_5_8p r h22 h23 h24)
    (cut8_5_z_10p r 3 h25)
    (cut8_3_z_up r 3 5 h26 h27)
    (cut8_10_z_up r 3 8 h28)
    (cut10_5_z_up r 8 10)
    (cut10_3_z_up r 8 5)
    (cut10_8_z_up r 8 3)

theorem seed15684 (r : Model) : Yes (asgn r) (seeds 15684) :=
  moveClause r 15684 (sparseMask 0x1310401049004920494049604a804aa04ae04ea06660668066a066c06940696069a06d006f9073e074007440768076a076e079e09360938093a093c095209540956095c095e09600b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq585 r) rfl
  let h5 := pos h (eq586 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq1194 r) rfl
  let h9 := pos h (eq1195 r) rfl
  let h10 := pos h (eq1196 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1180 r) rfl
  let h19 := pos h (eq1181 r) rfl
  let h20 := pos h (eq1182 r) rfl
  let h21 := pos h (eq1183 r) rfl
  let h22 := pos h (eq928 r) rfl
  let h23 := pos h (eq929 r) rfl
  let h24 := pos h (eq931 r) rfl
  let h25 := pos h (eq873 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq976 r) rfl
  let h28 := pos h (eq843 r) rfl
  let h29 := pos h (eq844 r) rfl
  let h30 := pos h (eq846 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq600 r) rfl
  let h34 := pos h (eq1199 r) rfl
  let h35 := pos h (eq1200 r) rfl
  let h36 := pos h (eq1201 r) rfl
  fourTest r.q 5 3 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_3_6_up r 5 h4 h5 h6 h7)
    (cut5_9_6_up r 3 h8 h9 h10)
    (cut5_6_z_9p r 6 h11 h12 h13)
    (cut3_5_z_6p r 5 h14 h15 h16 h17)
    (cut3_9_5_up r 3 h18 h19 h20 h21)
    (cut3_6_5_9p r h22 h23 h24)
    (cut9_5_z_up r 3 6 h25)
    (cut9_3_z_up r 3 5 h26)
    (cut9_6_z_up r 3 9 h27)
    (cut6_5_9_up r 6 h28 h29 h30)
    (cut6_3_9_up r 5 h31 h32 h33)
    (cut6_9_z_up r 9 3 h34 h35 h36)

theorem seed15685 (r : Model) : Yes (asgn r) (seeds 15685) :=
  moveClause r 15685 (sparseMask 0x1350401048e04920494049604c004c404ea06640668066a066c06aa06ae06d007c108000802080608260828082c085609360938093a093c095009540956096609680b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq586 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq1193 r) rfl
  let h9 := pos h (eq1195 r) rfl
  let h10 := pos h (eq1196 r) rfl
  let h11 := pos h (eq1044 r) rfl
  let h12 := pos h (eq1045 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1180 r) rfl
  let h19 := pos h (eq1181 r) rfl
  let h20 := pos h (eq1182 r) rfl
  let h21 := pos h (eq1183 r) rfl
  let h22 := pos h (eq1025 r) rfl
  let h23 := pos h (eq1026 r) rfl
  let h24 := pos h (eq1028 r) rfl
  let h25 := pos h (eq873 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq1068 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq856 r) rfl
  let h30 := pos h (eq609 r) rfl
  let h31 := pos h (eq611 r) rfl
  let h32 := pos h (eq1204 r) rfl
  let h33 := pos h (eq1205 r) rfl
  fourTest r.q 5 3 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_3_7_up r 5 h4 h5 h6 h7)
    (cut5_9_7_up r 3 h8 h9 h10)
    (cut5_7_z_9p r 7 h11 h12 h13)
    (cut3_5_z_7p r 5 h14 h15 h16 h17)
    (cut3_9_5_up r 3 h18 h19 h20 h21)
    (cut3_7_5_9p r h22 h23 h24)
    (cut9_5_z_up r 3 7 h25)
    (cut9_3_z_up r 3 5 h26)
    (cut9_7_z_up r 3 9 h27)
    (cut7_5_9_up r 7 h28 h29)
    (cut7_3_9_up r 5 h30 h31)
    (cut7_9_z_up r 9 3 h32 h33)

theorem seed15686 (r : Model) : Yes (asgn r) (seeds 15686) :=
  moveClause r 15686 (sparseMask 0x1390401048e04900494049604d804ea06640666066a066c06c006d0087308ac08ae08b208ce08d008d408f609360938093a093c095009520956096e0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq1193 r) rfl
  let h9 := pos h (eq1194 r) rfl
  let h10 := pos h (eq1196 r) rfl
  let h11 := pos h (eq1128 r) rfl
  let h12 := pos h (eq1129 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1180 r) rfl
  let h19 := pos h (eq1181 r) rfl
  let h20 := pos h (eq1182 r) rfl
  let h21 := pos h (eq1183 r) rfl
  let h22 := pos h (eq1111 r) rfl
  let h23 := pos h (eq1112 r) rfl
  let h24 := pos h (eq1114 r) rfl
  let h25 := pos h (eq873 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq1148 r) rfl
  let h28 := pos h (eq865 r) rfl
  let h29 := pos h (eq621 r) rfl
  let h30 := pos h (eq1208 r) rfl
  fourTest r.q 5 3 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_3_8_up r 5 h4 h5 h6 h7)
    (cut5_9_8_up r 3 h8 h9 h10)
    (cut5_8_z_9p r 8 h11 h12 h13)
    (cut3_5_z_8p r 5 h14 h15 h16 h17)
    (cut3_9_5_up r 3 h18 h19 h20 h21)
    (cut3_8_5_9p r h22 h23 h24)
    (cut9_5_z_up r 3 8 h25)
    (cut9_3_z_up r 3 5 h26)
    (cut9_8_z_up r 3 9 h27)
    (cut8_5_9_up r 8 h28)
    (cut8_3_9_up r 5 h29)
    (cut8_9_z_up r 9 3 h30)

theorem seed15687 (r : Model) : Yes (asgn r) (seeds 15687) :=
  moveClause r 15687 (sparseMask 0x1410401048e04900492049404ea066406660668066a09360938093a093c095009520954098109a209a409a609b809ba09bc0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1418 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq586 r) rfl
  let h7 := pos h (eq587 r) rfl
  let h8 := pos h (eq1193 r) rfl
  let h9 := pos h (eq1194 r) rfl
  let h10 := pos h (eq1195 r) rfl
  let h11 := pos h (eq1245 r) rfl
  let h12 := pos h (eq1246 r) rfl
  let h13 := pos h (eq1247 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq822 r) rfl
  let h18 := pos h (eq1180 r) rfl
  let h19 := pos h (eq1181 r) rfl
  let h20 := pos h (eq1182 r) rfl
  let h21 := pos h (eq1183 r) rfl
  let h22 := pos h (eq1234 r) rfl
  let h23 := pos h (eq1235 r) rfl
  let h24 := pos h (eq1236 r) rfl
  let h25 := pos h (eq630 r) rfl
  fourTest r.q 5 3 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_3_10_up r 5 h4 h5 h6 h7)
    (cut5_9_10_up r 3 h8 h9 h10)
    (cut5_10_z_9p r 10 h11 h12 h13)
    (cut3_5_z_10p r 5 h14 h15 h16 h17)
    (cut3_9_5_up r 3 h18 h19 h20 h21)
    (cut3_10_5_9p r h22 h23 h24)
    (cut9_5_z_10p r 3)
    (cut9_3_z_up r 3 5 h25)
    (cut9_10_z_up r 3 9)
    (cut10_5_z_up r 9 10)
    (cut10_3_z_up r 9 5)
    (cut10_9_z_up r 9 3)

theorem seed15688 (r : Model) : Yes (asgn r) (seeds 15688) :=
  moveClause r 15688 (sparseMask 0x1310401049004920494049604a804aa04ac06660668066a066c06940696069806ff073e074007420768076a076c09a209a409a609a809ba09bc09be09c209c409c60b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq585 r) rfl
  let h5 := pos h (eq586 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq1246 r) rfl
  let h9 := pos h (eq1247 r) rfl
  let h10 := pos h (eq1248 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq951 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1234 r) rfl
  let h19 := pos h (eq1235 r) rfl
  let h20 := pos h (eq1236 r) rfl
  let h21 := pos h (eq1237 r) rfl
  let h22 := pos h (eq928 r) rfl
  let h23 := pos h (eq929 r) rfl
  let h24 := pos h (eq930 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq597 r) rfl
  let h29 := pos h (eq598 r) rfl
  let h30 := pos h (eq599 r) rfl
  let h31 := pos h (eq1250 r) rfl
  let h32 := pos h (eq1251 r) rfl
  let h33 := pos h (eq1252 r) rfl
  fourTest r.q 5 3 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_3_6_up r 5 h4 h5 h6 h7)
    (cut5_10_6_up r 3 h8 h9 h10)
    (cut5_6_z_10p r 6 h11 h12 h13)
    (cut3_5_z_6p r 5 h14 h15 h16 h17)
    (cut3_10_5_up r 3 h18 h19 h20 h21)
    (cut3_6_5_10p r h22 h23 h24)
    (cut10_5_z_up r 3 6)
    (cut10_3_z_up r 3 5)
    (cut10_6_z_up r 3 10)
    (cut6_5_10_up r 6 h25 h26 h27)
    (cut6_3_10_up r 5 h28 h29 h30)
    (cut6_10_z_up r 10 3 h31 h32 h33)

theorem seed15689 (r : Model) : Yes (asgn r) (seeds 15689) :=
  moveClause r 15689 (sparseMask 0x1350401048e04920494049604c004c206640668066a066c06aa06ac07c708000802080408260828082a09a209a409a609a809b809bc09be09ca09cc0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq586 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq1245 r) rfl
  let h9 := pos h (eq1247 r) rfl
  let h10 := pos h (eq1248 r) rfl
  let h11 := pos h (eq1044 r) rfl
  let h12 := pos h (eq1045 r) rfl
  let h13 := pos h (eq1046 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1234 r) rfl
  let h19 := pos h (eq1235 r) rfl
  let h20 := pos h (eq1236 r) rfl
  let h21 := pos h (eq1237 r) rfl
  let h22 := pos h (eq1025 r) rfl
  let h23 := pos h (eq1026 r) rfl
  let h24 := pos h (eq1027 r) rfl
  let h25 := pos h (eq854 r) rfl
  let h26 := pos h (eq855 r) rfl
  let h27 := pos h (eq609 r) rfl
  let h28 := pos h (eq610 r) rfl
  let h29 := pos h (eq1254 r) rfl
  let h30 := pos h (eq1255 r) rfl
  fourTest r.q 5 3 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_3_7_up r 5 h4 h5 h6 h7)
    (cut5_10_7_up r 3 h8 h9 h10)
    (cut5_7_z_10p r 7 h11 h12 h13)
    (cut3_5_z_7p r 5 h14 h15 h16 h17)
    (cut3_10_5_up r 3 h18 h19 h20 h21)
    (cut3_7_5_10p r h22 h23 h24)
    (cut10_5_z_up r 3 7)
    (cut10_3_z_up r 3 5)
    (cut10_7_z_up r 3 10)
    (cut7_5_10_up r 7 h25 h26)
    (cut7_3_10_up r 5 h27 h28)
    (cut7_10_z_up r 10 3 h29 h30)

theorem seed15690 (r : Model) : Yes (asgn r) (seeds 15690) :=
  moveClause r 15690 (sparseMask 0x1390401048e04900494049604d606640666066a066c06be087908ac08ae08b008ce08d008d209a209a409a609a809b809ba09be09d00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq587 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq1245 r) rfl
  let h9 := pos h (eq1246 r) rfl
  let h10 := pos h (eq1248 r) rfl
  let h11 := pos h (eq1128 r) rfl
  let h12 := pos h (eq1129 r) rfl
  let h13 := pos h (eq1130 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1234 r) rfl
  let h19 := pos h (eq1235 r) rfl
  let h20 := pos h (eq1236 r) rfl
  let h21 := pos h (eq1237 r) rfl
  let h22 := pos h (eq1111 r) rfl
  let h23 := pos h (eq1112 r) rfl
  let h24 := pos h (eq1113 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq620 r) rfl
  let h27 := pos h (eq1257 r) rfl
  fourTest r.q 5 3 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_3_8_up r 5 h4 h5 h6 h7)
    (cut5_10_8_up r 3 h8 h9 h10)
    (cut5_8_z_10p r 8 h11 h12 h13)
    (cut3_5_z_8p r 5 h14 h15 h16 h17)
    (cut3_10_5_up r 3 h18 h19 h20 h21)
    (cut3_8_5_10p r h22 h23 h24)
    (cut10_5_z_up r 3 8)
    (cut10_3_z_up r 3 5)
    (cut10_8_z_up r 3 10)
    (cut8_5_10_up r 8 h25)
    (cut8_3_10_up r 5 h26)
    (cut8_10_z_up r 10 3 h27)

theorem seed15691 (r : Model) : Yes (asgn r) (seeds 15691) :=
  moveClause r 15691 (sparseMask 0x13d0401048e049004920496066406660668066c090f09360938093a09500952095409a209a409a609a809b809ba09bc0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq514 r) rfl
  let h2 := neg h (eq1420 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq584 r) rfl
  let h5 := pos h (eq585 r) rfl
  let h6 := pos h (eq586 r) rfl
  let h7 := pos h (eq588 r) rfl
  let h8 := pos h (eq1245 r) rfl
  let h9 := pos h (eq1246 r) rfl
  let h10 := pos h (eq1247 r) rfl
  let h11 := pos h (eq1193 r) rfl
  let h12 := pos h (eq1194 r) rfl
  let h13 := pos h (eq1195 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq823 r) rfl
  let h18 := pos h (eq1234 r) rfl
  let h19 := pos h (eq1235 r) rfl
  let h20 := pos h (eq1236 r) rfl
  let h21 := pos h (eq1237 r) rfl
  let h22 := pos h (eq1180 r) rfl
  let h23 := pos h (eq1181 r) rfl
  let h24 := pos h (eq1182 r) rfl
  fourTest r.q 5 3 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_3_9_up r 5 h4 h5 h6 h7)
    (cut5_10_9_up r 3 h8 h9 h10)
    (cut5_9_z_10p r 9 h11 h12 h13)
    (cut3_5_z_9p r 5 h14 h15 h16 h17)
    (cut3_10_5_up r 3 h18 h19 h20 h21)
    (cut3_9_5_10p r h22 h23 h24)
    (cut10_5_z_up r 3 9)
    (cut10_3_z_up r 3 5)
    (cut10_9_z_up r 3 10)
    (cut9_5_10_up r 9)
    (cut9_3_10_up r 5)
    (cut9_10_z_up r 10 3)

theorem seed15692 (r : Model) : Yes (asgn r) (seeds 15692) :=
  moveClause r 15692 (sparseMask 0x106010a010e0112011601310138013c01400144016001640168016c050905120518051e0524052a059205940596059805aa05ac05ae05b006120618061e0624067e068006820684069406960698069a06ea06f006f606fc0702075407560758075a0768076a076c076e09fd0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq646 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq714 r) rfl
  let h5 := pos h (eq715 r) rfl
  let h6 := pos h (eq716 r) rfl
  let h7 := pos h (eq717 r) rfl
  let h8 := pos h (eq157 r) rfl
  let h9 := pos h (eq159 r) rfl
  let h10 := pos h (eq161 r) rfl
  let h11 := pos h (eq163 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq832 r) rfl
  let h17 := pos h (eq833 r) rfl
  let h18 := pos h (eq834 r) rfl
  let h19 := pos h (eq835 r) rfl
  let h20 := pos h (eq132 r) rfl
  let h21 := pos h (eq134 r) rfl
  let h22 := pos h (eq136 r) rfl
  let h23 := pos h (eq138 r) rfl
  let h24 := pos h (eq140 r) rfl
  let h25 := pos h (eq939 r) rfl
  let h26 := pos h (eq940 r) rfl
  let h27 := pos h (eq941 r) rfl
  let h28 := pos h (eq942 r) rfl
  let h29 := pos h (eq778 r) rfl
  let h30 := pos h (eq781 r) rfl
  let h31 := pos h (eq784 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq650 r) rfl
  let h34 := pos h (eq653 r) rfl
  let h35 := pos h (eq656 r) rfl
  let h36 := pos h (eq659 r) rfl
  let h37 := pos h (eq662 r) rfl
  let h38 := pos h (eq886 r) rfl
  let h39 := pos h (eq889 r) rfl
  let h40 := pos h (eq892 r) rfl
  let h41 := pos h (eq895 r) rfl
  let h42 := pos h (eq898 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq726 r) rfl
  let h48 := pos h (eq727 r) rfl
  let h49 := pos h (eq728 r) rfl
  let h50 := pos h (eq729 r) rfl
  let h51 := pos h (eq177 r) rfl
  let h52 := pos h (eq179 r) rfl
  let h53 := pos h (eq181 r) rfl
  let h54 := pos h (eq183 r) rfl
  fourTest r.q 5 4 0 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_4_6_up r 5 h4 h5 h6 h7)
    (cut5_0_6_up r 4 h8 h9 h10 h11)
    (cut5_6_z_up r 6 0 h12 h13 h14 h15)
    (cut4_5_z_6p r 5 h16 h17 h18 h19)
    (cut4_0_5_up r 4 h20 h21 h22 h23 h24)
    (cut4_6_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_6p r 4 h29 h30 h31 h32)
    (cut0_4_z_5p r 4 h33 h34 h35 h36 h37)
    (cut0_6_z_up r 4 0 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 0 6 h43 h44 h45 h46)
    (cut6_4_z_up r 0 5 h47 h48 h49 h50)
    (cut6_0_z_up r 0 4 h51 h52 h53 h54)

theorem seed15693 (r : Model) : Yes (asgn r) (seeds 15693) :=
  moveClause r 15693 (sparseMask 0x106010a010e0112011601340135013c014001440186018a018e050905120518051e0524052a059005940596059805c205c405c6060c0618061e0624067c06800682068406aa06ac06ae07b407b807be07c407ca081408160818081a08260828082a082c09fd0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq646 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq713 r) rfl
  let h5 := pos h (eq715 r) rfl
  let h6 := pos h (eq716 r) rfl
  let h7 := pos h (eq717 r) rfl
  let h8 := pos h (eq155 r) rfl
  let h9 := pos h (eq159 r) rfl
  let h10 := pos h (eq161 r) rfl
  let h11 := pos h (eq163 r) rfl
  let h12 := pos h (eq1044 r) rfl
  let h13 := pos h (eq1045 r) rfl
  let h14 := pos h (eq1046 r) rfl
  let h15 := pos h (eq1047 r) rfl
  let h16 := pos h (eq831 r) rfl
  let h17 := pos h (eq833 r) rfl
  let h18 := pos h (eq834 r) rfl
  let h19 := pos h (eq835 r) rfl
  let h20 := pos h (eq132 r) rfl
  let h21 := pos h (eq134 r) rfl
  let h22 := pos h (eq136 r) rfl
  let h23 := pos h (eq138 r) rfl
  let h24 := pos h (eq140 r) rfl
  let h25 := pos h (eq1035 r) rfl
  let h26 := pos h (eq1036 r) rfl
  let h27 := pos h (eq1037 r) rfl
  let h28 := pos h (eq1038 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq781 r) rfl
  let h31 := pos h (eq784 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq650 r) rfl
  let h34 := pos h (eq653 r) rfl
  let h35 := pos h (eq656 r) rfl
  let h36 := pos h (eq659 r) rfl
  let h37 := pos h (eq662 r) rfl
  let h38 := pos h (eq987 r) rfl
  let h39 := pos h (eq989 r) rfl
  let h40 := pos h (eq992 r) rfl
  let h41 := pos h (eq995 r) rfl
  let h42 := pos h (eq998 r) rfl
  let h43 := pos h (eq854 r) rfl
  let h44 := pos h (eq855 r) rfl
  let h45 := pos h (eq856 r) rfl
  let h46 := pos h (eq738 r) rfl
  let h47 := pos h (eq739 r) rfl
  let h48 := pos h (eq740 r) rfl
  let h49 := pos h (eq196 r) rfl
  let h50 := pos h (eq198 r) rfl
  let h51 := pos h (eq200 r) rfl
  fourTest r.q 5 4 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_4_7_up r 5 h4 h5 h6 h7)
    (cut5_0_7_up r 4 h8 h9 h10 h11)
    (cut5_7_z_up r 7 0 h12 h13 h14 h15)
    (cut4_5_z_7p r 5 h16 h17 h18 h19)
    (cut4_0_5_up r 4 h20 h21 h22 h23 h24)
    (cut4_7_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_7p r 4 h29 h30 h31 h32)
    (cut0_4_z_5p r 4 h33 h34 h35 h36 h37)
    (cut0_7_z_up r 4 0 h38 h39 h40 h41 h42)
    (cut7_5_z_up r 0 7 h43 h44 h45)
    (cut7_4_z_up r 0 5 h46 h47 h48)
    (cut7_0_z_up r 0 4 h49 h50 h51)

theorem seed15694 (r : Model) : Yes (asgn r) (seeds 15694) :=
  moveClause r 15694 (sparseMask 0x106010a010e011201160134013801390140014401a601aa050905120518051e0524052a059005920596059805d805da060c0612061e0624067c067e0682068406be06c00868086c08700876087c08be08c008c208c408ce08d008d208d409fd0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq646 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq713 r) rfl
  let h5 := pos h (eq714 r) rfl
  let h6 := pos h (eq716 r) rfl
  let h7 := pos h (eq717 r) rfl
  let h8 := pos h (eq155 r) rfl
  let h9 := pos h (eq157 r) rfl
  let h10 := pos h (eq161 r) rfl
  let h11 := pos h (eq163 r) rfl
  let h12 := pos h (eq1128 r) rfl
  let h13 := pos h (eq1129 r) rfl
  let h14 := pos h (eq1130 r) rfl
  let h15 := pos h (eq1131 r) rfl
  let h16 := pos h (eq831 r) rfl
  let h17 := pos h (eq832 r) rfl
  let h18 := pos h (eq834 r) rfl
  let h19 := pos h (eq835 r) rfl
  let h20 := pos h (eq132 r) rfl
  let h21 := pos h (eq134 r) rfl
  let h22 := pos h (eq136 r) rfl
  let h23 := pos h (eq138 r) rfl
  let h24 := pos h (eq140 r) rfl
  let h25 := pos h (eq1120 r) rfl
  let h26 := pos h (eq1121 r) rfl
  let h27 := pos h (eq1122 r) rfl
  let h28 := pos h (eq1123 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq778 r) rfl
  let h31 := pos h (eq784 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq650 r) rfl
  let h34 := pos h (eq653 r) rfl
  let h35 := pos h (eq656 r) rfl
  let h36 := pos h (eq659 r) rfl
  let h37 := pos h (eq662 r) rfl
  let h38 := pos h (eq1077 r) rfl
  let h39 := pos h (eq1079 r) rfl
  let h40 := pos h (eq1081 r) rfl
  let h41 := pos h (eq1084 r) rfl
  let h42 := pos h (eq1087 r) rfl
  let h43 := pos h (eq864 r) rfl
  let h44 := pos h (eq865 r) rfl
  let h45 := pos h (eq749 r) rfl
  let h46 := pos h (eq750 r) rfl
  let h47 := pos h (eq212 r) rfl
  let h48 := pos h (eq214 r) rfl
  fourTest r.q 5 4 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_4_8_up r 5 h4 h5 h6 h7)
    (cut5_0_8_up r 4 h8 h9 h10 h11)
    (cut5_8_z_up r 8 0 h12 h13 h14 h15)
    (cut4_5_z_8p r 5 h16 h17 h18 h19)
    (cut4_0_5_up r 4 h20 h21 h22 h23 h24)
    (cut4_8_5_up r 0 h25 h26 h27 h28)
    (cut0_5_z_8p r 4 h29 h30 h31 h32)
    (cut0_4_z_5p r 4 h33 h34 h35 h36 h37)
    (cut0_8_z_up r 4 0 h38 h39 h40 h41 h42)
    (cut8_5_z_up r 0 8 h43 h44)
    (cut8_4_z_up r 0 5 h45 h46)
    (cut8_0_z_up r 0 4 h47 h48)

theorem seed15695 (r : Model) : Yes (asgn r) (seeds 15695) :=
  moveClause r 15695 (sparseMask 0x131025e0260026202640266027a027c027e028002920294029602980509053e0540054205440546059205940596059805aa05ac05ae05b006360638063a063c067e068006820684069406960698069a07100712071407160718075407560758075a0768076a076c076e0a2b0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq646 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq714 r) rfl
  let h5 := pos h (eq715 r) rfl
  let h6 := pos h (eq716 r) rfl
  let h7 := pos h (eq717 r) rfl
  let h8 := pos h (eq318 r) rfl
  let h9 := pos h (eq319 r) rfl
  let h10 := pos h (eq320 r) rfl
  let h11 := pos h (eq321 r) rfl
  let h12 := pos h (eq949 r) rfl
  let h13 := pos h (eq950 r) rfl
  let h14 := pos h (eq951 r) rfl
  let h15 := pos h (eq952 r) rfl
  let h16 := pos h (eq832 r) rfl
  let h17 := pos h (eq833 r) rfl
  let h18 := pos h (eq834 r) rfl
  let h19 := pos h (eq835 r) rfl
  let h20 := pos h (eq304 r) rfl
  let h21 := pos h (eq305 r) rfl
  let h22 := pos h (eq306 r) rfl
  let h23 := pos h (eq307 r) rfl
  let h24 := pos h (eq308 r) rfl
  let h25 := pos h (eq939 r) rfl
  let h26 := pos h (eq940 r) rfl
  let h27 := pos h (eq941 r) rfl
  let h28 := pos h (eq942 r) rfl
  let h29 := pos h (eq796 r) rfl
  let h30 := pos h (eq797 r) rfl
  let h31 := pos h (eq798 r) rfl
  let h32 := pos h (eq799 r) rfl
  let h33 := pos h (eq672 r) rfl
  let h34 := pos h (eq673 r) rfl
  let h35 := pos h (eq674 r) rfl
  let h36 := pos h (eq675 r) rfl
  let h37 := pos h (eq676 r) rfl
  let h38 := pos h (eq905 r) rfl
  let h39 := pos h (eq906 r) rfl
  let h40 := pos h (eq907 r) rfl
  let h41 := pos h (eq908 r) rfl
  let h42 := pos h (eq909 r) rfl
  let h43 := pos h (eq843 r) rfl
  let h44 := pos h (eq844 r) rfl
  let h45 := pos h (eq845 r) rfl
  let h46 := pos h (eq846 r) rfl
  let h47 := pos h (eq726 r) rfl
  let h48 := pos h (eq727 r) rfl
  let h49 := pos h (eq728 r) rfl
  let h50 := pos h (eq729 r) rfl
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  fourTest r.q 5 4 1 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_4_6_up r 5 h4 h5 h6 h7)
    (cut5_1_6_up r 4 h8 h9 h10 h11)
    (cut5_6_z_up r 6 1 h12 h13 h14 h15)
    (cut4_5_z_6p r 5 h16 h17 h18 h19)
    (cut4_1_5_up r 4 h20 h21 h22 h23 h24)
    (cut4_6_5_up r 1 h25 h26 h27 h28)
    (cut1_5_z_6p r 4 h29 h30 h31 h32)
    (cut1_4_z_5p r 4 h33 h34 h35 h36 h37)
    (cut1_6_z_up r 4 1 h38 h39 h40 h41 h42)
    (cut6_5_z_up r 1 6 h43 h44 h45 h46)
    (cut6_4_z_up r 1 5 h47 h48 h49 h50)
    (cut6_1_z_up r 1 4 h51 h52 h53 h54)

theorem seed15696 (r : Model) : Yes (asgn r) (seeds 15696) :=
  moveClause r 15696 (sparseMask 0x1310509059205940596059805aa05ae05b005d805da067e06800682068406940698069a06be06c006f307540758075a0768076c076e078e079008be08c008c208c408d008d208d408de08e008e20b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq646 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq714 r) rfl
  let h5 := pos h (eq715 r) rfl
  let h6 := pos h (eq716 r) rfl
  let h7 := pos h (eq717 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1130 r) rfl
  let h10 := pos h (eq1131 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq833 r) rfl
  let h16 := pos h (eq834 r) rfl
  let h17 := pos h (eq835 r) rfl
  let h18 := pos h (eq1120 r) rfl
  let h19 := pos h (eq1121 r) rfl
  let h20 := pos h (eq1122 r) rfl
  let h21 := pos h (eq1123 r) rfl
  let h22 := pos h (eq939 r) rfl
  let h23 := pos h (eq941 r) rfl
  let h24 := pos h (eq942 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq865 r) rfl
  let h27 := pos h (eq749 r) rfl
  let h28 := pos h (eq750 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq969 r) rfl
  let h31 := pos h (eq843 r) rfl
  let h32 := pos h (eq845 r) rfl
  let h33 := pos h (eq846 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq728 r) rfl
  let h36 := pos h (eq729 r) rfl
  let h37 := pos h (eq1136 r) rfl
  let h38 := pos h (eq1137 r) rfl
  let h39 := pos h (eq1138 r) rfl
  fourTest r.q 5 4 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_4_6_up r 5 h4 h5 h6 h7)
    (cut5_8_6_up r 4 h8 h9 h10)
    (cut5_6_z_8p r 6 h11 h12 h13)
    (cut4_5_z_6p r 5 h14 h15 h16 h17)
    (cut4_8_5_up r 4 h18 h19 h20 h21)
    (cut4_6_5_8p r h22 h23 h24)
    (cut8_5_z_up r 4 6 h25 h26)
    (cut8_4_z_up r 4 5 h27 h28)
    (cut8_6_z_up r 4 8 h29 h30)
    (cut6_5_8_up r 6 h31 h32 h33)
    (cut6_4_8_up r 5 h34 h35 h36)
    (cut6_8_z_up r 8 4 h37 h38 h39)

theorem seed15697 (r : Model) : Yes (asgn r) (seeds 15697) :=
  moveClause r 15697 (sparseMask 0x1310509059205940596059805aa05ac05ae067e06800682068406940696069806ff0754075607580768076a076c09ae09b009b209b409ba09bc09be09c209c409c60b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq646 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq714 r) rfl
  let h5 := pos h (eq715 r) rfl
  let h6 := pos h (eq716 r) rfl
  let h7 := pos h (eq717 r) rfl
  let h8 := pos h (eq1246 r) rfl
  let h9 := pos h (eq1247 r) rfl
  let h10 := pos h (eq1248 r) rfl
  let h11 := pos h (eq949 r) rfl
  let h12 := pos h (eq950 r) rfl
  let h13 := pos h (eq951 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq833 r) rfl
  let h16 := pos h (eq834 r) rfl
  let h17 := pos h (eq835 r) rfl
  let h18 := pos h (eq1240 r) rfl
  let h19 := pos h (eq1241 r) rfl
  let h20 := pos h (eq1242 r) rfl
  let h21 := pos h (eq1243 r) rfl
  let h22 := pos h (eq939 r) rfl
  let h23 := pos h (eq940 r) rfl
  let h24 := pos h (eq941 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq726 r) rfl
  let h29 := pos h (eq727 r) rfl
  let h30 := pos h (eq728 r) rfl
  let h31 := pos h (eq1250 r) rfl
  let h32 := pos h (eq1251 r) rfl
  let h33 := pos h (eq1252 r) rfl
  fourTest r.q 5 4 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_4_6_up r 5 h4 h5 h6 h7)
    (cut5_10_6_up r 4 h8 h9 h10)
    (cut5_6_z_10p r 6 h11 h12 h13)
    (cut4_5_z_6p r 5 h14 h15 h16 h17)
    (cut4_10_5_up r 4 h18 h19 h20 h21)
    (cut4_6_5_10p r h22 h23 h24)
    (cut10_5_z_up r 4 6)
    (cut10_4_z_up r 4 5)
    (cut10_6_z_up r 4 10)
    (cut6_5_10_up r 6 h25 h26 h27)
    (cut6_4_10_up r 5 h28 h29 h30)
    (cut6_10_z_up r 10 4 h31 h32 h33)

theorem seed15698 (r : Model) : Yes (asgn r) (seeds 15698) :=
  moveClause r 15698 (sparseMask 0x3d0135013c01400144016001640168016c0186018a018e0618061e062406960698069a06aa06ac06ae06e706f006f606fc0702076a076c076e077c077e078007b407be07c407ca08260828082a082c0838083a083c0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq950 r) rfl
  let h5 := pos h (eq951 r) rfl
  let h6 := pos h (eq952 r) rfl
  let h7 := pos h (eq159 r) rfl
  let h8 := pos h (eq161 r) rfl
  let h9 := pos h (eq163 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq844 r) rfl
  let h15 := pos h (eq845 r) rfl
  let h16 := pos h (eq846 r) rfl
  let h17 := pos h (eq177 r) rfl
  let h18 := pos h (eq179 r) rfl
  let h19 := pos h (eq181 r) rfl
  let h20 := pos h (eq183 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1054 r) rfl
  let h23 := pos h (eq1055 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq987 r) rfl
  let h32 := pos h (eq992 r) rfl
  let h33 := pos h (eq995 r) rfl
  let h34 := pos h (eq998 r) rfl
  let h35 := pos h (eq854 r) rfl
  let h36 := pos h (eq855 r) rfl
  let h37 := pos h (eq856 r) rfl
  let h38 := pos h (eq959 r) rfl
  let h39 := pos h (eq960 r) rfl
  let h40 := pos h (eq961 r) rfl
  let h41 := pos h (eq196 r) rfl
  let h42 := pos h (eq198 r) rfl
  let h43 := pos h (eq200 r) rfl
  fourTest r.q 5 6 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_6_7_up r 5 h4 h5 h6)
    (cut5_0_7_6p r h7 h8 h9)
    (cut5_7_z_up r 7 0 h10 h11 h12 h13)
    (cut6_5_z_7p r 5 h14 h15 h16)
    (cut6_0_z_up r 5 6 h17 h18 h19 h20)
    (cut6_7_z_up r 5 0 h21 h22 h23)
    (cut0_5_6_7p r h24 h25 h26)
    (cut0_6_z_5p r 6 h27 h28 h29 h30)
    (cut0_7_6_up r 0 h31 h32 h33 h34)
    (cut7_5_z_up r 0 7 h35 h36 h37)
    (cut7_6_z_up r 0 5 h38 h39 h40)
    (cut7_0_z_up r 0 6 h41 h42 h43)

theorem seed15699 (r : Model) : Yes (asgn r) (seeds 15699) :=
  moveClause r 15699 (sparseMask 0x3d0138013901400144016001640168016c01a601aa0612061e062406940698069a06be06c006e706f006f606fc07020768076c076e078e0790086808700876087c08ce08d008d208d408de08e008e20c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq949 r) rfl
  let h5 := pos h (eq951 r) rfl
  let h6 := pos h (eq952 r) rfl
  let h7 := pos h (eq157 r) rfl
  let h8 := pos h (eq161 r) rfl
  let h9 := pos h (eq163 r) rfl
  let h10 := pos h (eq1128 r) rfl
  let h11 := pos h (eq1129 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq843 r) rfl
  let h15 := pos h (eq845 r) rfl
  let h16 := pos h (eq846 r) rfl
  let h17 := pos h (eq177 r) rfl
  let h18 := pos h (eq179 r) rfl
  let h19 := pos h (eq181 r) rfl
  let h20 := pos h (eq183 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1137 r) rfl
  let h23 := pos h (eq1138 r) rfl
  let h24 := pos h (eq778 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq1077 r) rfl
  let h32 := pos h (eq1081 r) rfl
  let h33 := pos h (eq1084 r) rfl
  let h34 := pos h (eq1087 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq968 r) rfl
  let h38 := pos h (eq969 r) rfl
  let h39 := pos h (eq212 r) rfl
  let h40 := pos h (eq214 r) rfl
  fourTest r.q 5 6 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_6_8_up r 5 h4 h5 h6)
    (cut5_0_8_6p r h7 h8 h9)
    (cut5_8_z_up r 8 0 h10 h11 h12 h13)
    (cut6_5_z_8p r 5 h14 h15 h16)
    (cut6_0_z_up r 5 6 h17 h18 h19 h20)
    (cut6_8_z_up r 5 0 h21 h22 h23)
    (cut0_5_6_8p r h24 h25 h26)
    (cut0_6_z_5p r 6 h27 h28 h29 h30)
    (cut0_8_6_up r 0 h31 h32 h33 h34)
    (cut8_5_z_up r 0 8 h35 h36)
    (cut8_6_z_up r 0 5 h37 h38)
    (cut8_0_z_up r 0 6 h39 h40)

theorem seed15700 (r : Model) : Yes (asgn r) (seeds 15700) :=
  moveClause r 15700 (sparseMask 0x13d01e5027a027c0280029202940296029802d406360638063c06940696069a06d006e707120714071607180768076a076e079e0918091c091e09200950095209540956095c095e09600a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq949 r) rfl
  let h5 := pos h (eq950 r) rfl
  let h6 := pos h (eq952 r) rfl
  let h7 := pos h (eq318 r) rfl
  let h8 := pos h (eq319 r) rfl
  let h9 := pos h (eq321 r) rfl
  let h10 := pos h (eq1193 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq843 r) rfl
  let h15 := pos h (eq844 r) rfl
  let h16 := pos h (eq846 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq331 r) rfl
  let h19 := pos h (eq332 r) rfl
  let h20 := pos h (eq333 r) rfl
  let h21 := pos h (eq1199 r) rfl
  let h22 := pos h (eq1200 r) rfl
  let h23 := pos h (eq1201 r) rfl
  let h24 := pos h (eq796 r) rfl
  let h25 := pos h (eq797 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq909 r) rfl
  let h31 := pos h (eq1165 r) rfl
  let h32 := pos h (eq1167 r) rfl
  let h33 := pos h (eq1168 r) rfl
  let h34 := pos h (eq1169 r) rfl
  let h35 := pos h (eq873 r) rfl
  let h36 := pos h (eq976 r) rfl
  let h37 := pos h (eq363 r) rfl
  fourTest r.q 5 6 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_6_9_up r 5 h4 h5 h6)
    (cut5_1_9_6p r h7 h8 h9)
    (cut5_9_z_up r 9 1 h10 h11 h12 h13)
    (cut6_5_z_9p r 5 h14 h15 h16)
    (cut6_1_z_up r 5 6 h17 h18 h19 h20)
    (cut6_9_z_up r 5 1 h21 h22 h23)
    (cut1_5_6_9p r h24 h25 h26)
    (cut1_6_z_5p r 6 h27 h28 h29 h30)
    (cut1_9_6_up r 1 h31 h32 h33 h34)
    (cut9_5_z_up r 1 9 h35)
    (cut9_6_z_up r 1 5 h36)
    (cut9_1_z_up r 1 6 h37)

theorem seed15701 (r : Model) : Yes (asgn r) (seeds 15701) :=
  moveClause r 15701 (sparseMask 0x14101e5027a027c027e029202940296029806360638063a06940696069806e707120714071607180768076a076c0988098c098e099009b809ba09bc09be09c209c409c60a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq949 r) rfl
  let h5 := pos h (eq950 r) rfl
  let h6 := pos h (eq951 r) rfl
  let h7 := pos h (eq318 r) rfl
  let h8 := pos h (eq319 r) rfl
  let h9 := pos h (eq320 r) rfl
  let h10 := pos h (eq1245 r) rfl
  let h11 := pos h (eq1246 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq843 r) rfl
  let h15 := pos h (eq844 r) rfl
  let h16 := pos h (eq845 r) rfl
  let h17 := pos h (eq330 r) rfl
  let h18 := pos h (eq331 r) rfl
  let h19 := pos h (eq332 r) rfl
  let h20 := pos h (eq333 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1251 r) rfl
  let h23 := pos h (eq1252 r) rfl
  let h24 := pos h (eq796 r) rfl
  let h25 := pos h (eq797 r) rfl
  let h26 := pos h (eq798 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq909 r) rfl
  let h31 := pos h (eq1221 r) rfl
  let h32 := pos h (eq1223 r) rfl
  let h33 := pos h (eq1224 r) rfl
  let h34 := pos h (eq1225 r) rfl
  fourTest r.q 5 6 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_6_10_up r 5 h4 h5 h6)
    (cut5_1_10_6p r h7 h8 h9)
    (cut5_10_z_up r 10 1 h10 h11 h12 h13)
    (cut6_5_z_10p r 5 h14 h15 h16)
    (cut6_1_z_up r 5 6 h17 h18 h19 h20)
    (cut6_10_z_up r 5 1 h21 h22 h23)
    (cut1_5_6_10p r h24 h25 h26)
    (cut1_6_z_5p r 6 h27 h28 h29 h30)
    (cut1_10_6_up r 1 h31 h32 h33 h34)
    (cut10_5_z_up r 1 10)
    (cut10_6_z_up r 1 5)
    (cut10_1_z_up r 1 6)

theorem seed15702 (r : Model) : Yes (asgn r) (seeds 15702) :=
  moveClause r 15702 (sparseMask 0x14102f90388038a038c03a003a203a403a6064e0650065206940696069806e70728072a072c072e0768076a076c09940998099a099c09b809ba09bc09be09c209c409c60ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq949 r) rfl
  let h5 := pos h (eq950 r) rfl
  let h6 := pos h (eq951 r) rfl
  let h7 := pos h (eq453 r) rfl
  let h8 := pos h (eq454 r) rfl
  let h9 := pos h (eq455 r) rfl
  let h10 := pos h (eq1245 r) rfl
  let h11 := pos h (eq1246 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq843 r) rfl
  let h15 := pos h (eq844 r) rfl
  let h16 := pos h (eq845 r) rfl
  let h17 := pos h (eq465 r) rfl
  let h18 := pos h (eq466 r) rfl
  let h19 := pos h (eq467 r) rfl
  let h20 := pos h (eq468 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1251 r) rfl
  let h23 := pos h (eq1252 r) rfl
  let h24 := pos h (eq808 r) rfl
  let h25 := pos h (eq809 r) rfl
  let h26 := pos h (eq810 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq918 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq920 r) rfl
  let h31 := pos h (eq1227 r) rfl
  let h32 := pos h (eq1229 r) rfl
  let h33 := pos h (eq1230 r) rfl
  let h34 := pos h (eq1231 r) rfl
  fourTest r.q 5 6 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_6_10_up r 5 h4 h5 h6)
    (cut5_2_10_6p r h7 h8 h9)
    (cut5_10_z_up r 10 2 h10 h11 h12 h13)
    (cut6_5_z_10p r 5 h14 h15 h16)
    (cut6_2_z_up r 5 6 h17 h18 h19 h20)
    (cut6_10_z_up r 5 2 h21 h22 h23)
    (cut2_5_6_10p r h24 h25 h26)
    (cut2_6_z_5p r 6 h27 h28 h29 h30)
    (cut2_10_6_up r 2 h31 h32 h33 h34)
    (cut10_5_z_up r 2 10)
    (cut10_6_z_up r 2 5)
    (cut10_2_z_up r 2 6)

theorem seed15703 (r : Model) : Yes (asgn r) (seeds 15703) :=
  moveClause r 15703 (sparseMask 0x135050f05940596059805aa05ac05ae05b005c205c405c606800682068406960698069a06aa06ac06ae06e7075407560758075a076a076c076e077c077e0780081208160818081a08260828082a082c0838083a083c0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq950 r) rfl
  let h5 := pos h (eq951 r) rfl
  let h6 := pos h (eq952 r) rfl
  let h7 := pos h (eq715 r) rfl
  let h8 := pos h (eq716 r) rfl
  let h9 := pos h (eq717 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq844 r) rfl
  let h15 := pos h (eq845 r) rfl
  let h16 := pos h (eq846 r) rfl
  let h17 := pos h (eq726 r) rfl
  let h18 := pos h (eq727 r) rfl
  let h19 := pos h (eq728 r) rfl
  let h20 := pos h (eq729 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1054 r) rfl
  let h23 := pos h (eq1055 r) rfl
  let h24 := pos h (eq833 r) rfl
  let h25 := pos h (eq834 r) rfl
  let h26 := pos h (eq835 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq942 r) rfl
  let h31 := pos h (eq1034 r) rfl
  let h32 := pos h (eq1036 r) rfl
  let h33 := pos h (eq1037 r) rfl
  let h34 := pos h (eq1038 r) rfl
  let h35 := pos h (eq854 r) rfl
  let h36 := pos h (eq855 r) rfl
  let h37 := pos h (eq856 r) rfl
  let h38 := pos h (eq959 r) rfl
  let h39 := pos h (eq960 r) rfl
  let h40 := pos h (eq961 r) rfl
  let h41 := pos h (eq738 r) rfl
  let h42 := pos h (eq739 r) rfl
  let h43 := pos h (eq740 r) rfl
  fourTest r.q 5 6 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_6_7_up r 5 h4 h5 h6)
    (cut5_4_7_6p r h7 h8 h9)
    (cut5_7_z_up r 7 4 h10 h11 h12 h13)
    (cut6_5_z_7p r 5 h14 h15 h16)
    (cut6_4_z_up r 5 6 h17 h18 h19 h20)
    (cut6_7_z_up r 5 4 h21 h22 h23)
    (cut4_5_6_7p r h24 h25 h26)
    (cut4_6_z_5p r 6 h27 h28 h29 h30)
    (cut4_7_6_up r 4 h31 h32 h33 h34)
    (cut7_5_z_up r 4 7 h35 h36 h37)
    (cut7_6_z_up r 4 5 h38 h39 h40)
    (cut7_4_z_up r 4 6 h41 h42 h43)

theorem seed15704 (r : Model) : Yes (asgn r) (seeds 15704) :=
  moveClause r 15704 (sparseMask 0x139050f05920596059805aa05ac05ae05b005d805da067e0682068406940698069a06be06c006e7075407560758075a0768076c076e078e079008bc08c008c208c408ce08d008d208d408de08e008e20b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq949 r) rfl
  let h5 := pos h (eq951 r) rfl
  let h6 := pos h (eq952 r) rfl
  let h7 := pos h (eq714 r) rfl
  let h8 := pos h (eq716 r) rfl
  let h9 := pos h (eq717 r) rfl
  let h10 := pos h (eq1128 r) rfl
  let h11 := pos h (eq1129 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq843 r) rfl
  let h15 := pos h (eq845 r) rfl
  let h16 := pos h (eq846 r) rfl
  let h17 := pos h (eq726 r) rfl
  let h18 := pos h (eq727 r) rfl
  let h19 := pos h (eq728 r) rfl
  let h20 := pos h (eq729 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1137 r) rfl
  let h23 := pos h (eq1138 r) rfl
  let h24 := pos h (eq832 r) rfl
  let h25 := pos h (eq834 r) rfl
  let h26 := pos h (eq835 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq942 r) rfl
  let h31 := pos h (eq1119 r) rfl
  let h32 := pos h (eq1121 r) rfl
  let h33 := pos h (eq1122 r) rfl
  let h34 := pos h (eq1123 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq968 r) rfl
  let h38 := pos h (eq969 r) rfl
  let h39 := pos h (eq749 r) rfl
  let h40 := pos h (eq750 r) rfl
  fourTest r.q 5 6 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_6_8_up r 5 h4 h5 h6)
    (cut5_4_8_6p r h7 h8 h9)
    (cut5_8_z_up r 8 4 h10 h11 h12 h13)
    (cut6_5_z_8p r 5 h14 h15 h16)
    (cut6_4_z_up r 5 6 h17 h18 h19 h20)
    (cut6_8_z_up r 5 4 h21 h22 h23)
    (cut4_5_6_8p r h24 h25 h26)
    (cut4_6_z_5p r 6 h27 h28 h29 h30)
    (cut4_8_6_up r 4 h31 h32 h33 h34)
    (cut8_5_z_up r 4 8 h35 h36)
    (cut8_6_z_up r 4 5 h37 h38)
    (cut8_4_z_up r 4 6 h39 h40)

theorem seed15705 (r : Model) : Yes (asgn r) (seeds 15705) :=
  moveClause r 15705 (sparseMask 0x13d050f05920594059805aa05ac05ae05b005ec067e0680068406940696069a06d006e7075407560758075a0768076a076e079e094209460948094a0950095209540956095c095e09600b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq949 r) rfl
  let h5 := pos h (eq950 r) rfl
  let h6 := pos h (eq952 r) rfl
  let h7 := pos h (eq714 r) rfl
  let h8 := pos h (eq715 r) rfl
  let h9 := pos h (eq717 r) rfl
  let h10 := pos h (eq1193 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq843 r) rfl
  let h15 := pos h (eq844 r) rfl
  let h16 := pos h (eq846 r) rfl
  let h17 := pos h (eq726 r) rfl
  let h18 := pos h (eq727 r) rfl
  let h19 := pos h (eq728 r) rfl
  let h20 := pos h (eq729 r) rfl
  let h21 := pos h (eq1199 r) rfl
  let h22 := pos h (eq1200 r) rfl
  let h23 := pos h (eq1201 r) rfl
  let h24 := pos h (eq832 r) rfl
  let h25 := pos h (eq833 r) rfl
  let h26 := pos h (eq835 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq942 r) rfl
  let h31 := pos h (eq1186 r) rfl
  let h32 := pos h (eq1188 r) rfl
  let h33 := pos h (eq1189 r) rfl
  let h34 := pos h (eq1190 r) rfl
  let h35 := pos h (eq873 r) rfl
  let h36 := pos h (eq976 r) rfl
  let h37 := pos h (eq759 r) rfl
  fourTest r.q 5 6 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_6_9_up r 5 h4 h5 h6)
    (cut5_4_9_6p r h7 h8 h9)
    (cut5_9_z_up r 9 4 h10 h11 h12 h13)
    (cut6_5_z_9p r 5 h14 h15 h16)
    (cut6_4_z_up r 5 6 h17 h18 h19 h20)
    (cut6_9_z_up r 5 4 h21 h22 h23)
    (cut4_5_6_9p r h24 h25 h26)
    (cut4_6_z_5p r 6 h27 h28 h29 h30)
    (cut4_9_6_up r 4 h31 h32 h33 h34)
    (cut9_5_z_up r 4 9 h35)
    (cut9_6_z_up r 4 5 h36)
    (cut9_4_z_up r 4 6 h37)

theorem seed15706 (r : Model) : Yes (asgn r) (seeds 15706) :=
  moveClause r 15706 (sparseMask 0x14106940696069806aa06ac06e70768076a076c077c077e078007b50828082a0838083a083c097909b809bc09be09c409c609ca09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq949 r) rfl
  let h5 := pos h (eq950 r) rfl
  let h6 := pos h (eq951 r) rfl
  let h7 := pos h (eq1045 r) rfl
  let h8 := pos h (eq1046 r) rfl
  let h9 := pos h (eq1245 r) rfl
  let h10 := pos h (eq1247 r) rfl
  let h11 := pos h (eq1248 r) rfl
  let h12 := pos h (eq843 r) rfl
  let h13 := pos h (eq844 r) rfl
  let h14 := pos h (eq845 r) rfl
  let h15 := pos h (eq1053 r) rfl
  let h16 := pos h (eq1054 r) rfl
  let h17 := pos h (eq1055 r) rfl
  let h18 := pos h (eq1251 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq854 r) rfl
  let h21 := pos h (eq855 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq961 r) rfl
  let h25 := pos h (eq1254 r) rfl
  let h26 := pos h (eq1255 r) rfl
  fourTest r.q 5 6 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_6_10_up r 5 h4 h5 h6)
    (cut5_7_10_6p r h7 h8)
    (cut5_10_z_7p r 10 h9 h10 h11)
    (cut6_5_z_10p r 5 h12 h13 h14)
    (cut6_7_z_up r 5 6 h15 h16 h17)
    (cut6_10_z_7p r 5 h18 h19)
    (cut7_5_z_10p r 6 h20 h21)
    (cut7_6_z_up r 6 5 h22 h23 h24)
    (cut7_10_z_up r 6 7 h25 h26)
    (cut10_5_z_up r 7 10)
    (cut10_6_z_up r 7 5)
    (cut10_7_z_up r 7 6)

theorem seed15707 (r : Model) : Yes (asgn r) (seeds 15707) :=
  moveClause r 15707 (sparseMask 0x14106940696069806be06e70768076a076c078e0790086908d008d208de08e008e2097d09b809ba09be09c209c609d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq949 r) rfl
  let h5 := pos h (eq950 r) rfl
  let h6 := pos h (eq951 r) rfl
  let h7 := pos h (eq1129 r) rfl
  let h8 := pos h (eq1130 r) rfl
  let h9 := pos h (eq1245 r) rfl
  let h10 := pos h (eq1246 r) rfl
  let h11 := pos h (eq1248 r) rfl
  let h12 := pos h (eq843 r) rfl
  let h13 := pos h (eq844 r) rfl
  let h14 := pos h (eq845 r) rfl
  let h15 := pos h (eq1136 r) rfl
  let h16 := pos h (eq1137 r) rfl
  let h17 := pos h (eq1138 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq864 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq1257 r) rfl
  fourTest r.q 5 6 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_6_10_up r 5 h4 h5 h6)
    (cut5_8_10_6p r h7 h8)
    (cut5_10_z_8p r 10 h9 h10 h11)
    (cut6_5_z_10p r 5 h12 h13 h14)
    (cut6_8_z_up r 5 6 h15 h16 h17)
    (cut6_10_z_8p r 5 h18 h19)
    (cut8_5_z_10p r 6 h20)
    (cut8_6_z_up r 6 5 h21 h22)
    (cut8_10_z_up r 6 8 h23)
    (cut10_5_z_up r 8 10)
    (cut10_6_z_up r 8 5)
    (cut10_8_z_up r 8 6)

theorem seed15708 (r : Model) : Yes (asgn r) (seeds 15708) :=
  moveClause r 15708 (sparseMask 0x13906940698069a06c006d006e70768076c076e0790079e087308ce08d008d408de08e208f6090109520956095c095e0960096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq949 r) rfl
  let h5 := pos h (eq951 r) rfl
  let h6 := pos h (eq952 r) rfl
  let h7 := pos h (eq1194 r) rfl
  let h8 := pos h (eq1196 r) rfl
  let h9 := pos h (eq1128 r) rfl
  let h10 := pos h (eq1129 r) rfl
  let h11 := pos h (eq1131 r) rfl
  let h12 := pos h (eq843 r) rfl
  let h13 := pos h (eq845 r) rfl
  let h14 := pos h (eq846 r) rfl
  let h15 := pos h (eq1199 r) rfl
  let h16 := pos h (eq1200 r) rfl
  let h17 := pos h (eq1201 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1138 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq976 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq865 r) rfl
  let h24 := pos h (eq969 r) rfl
  let h25 := pos h (eq1208 r) rfl
  fourTest r.q 5 6 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_6_8_up r 5 h4 h5 h6)
    (cut5_9_8_6p r h7 h8)
    (cut5_8_z_9p r 8 h9 h10 h11)
    (cut6_5_z_8p r 5 h12 h13 h14)
    (cut6_9_z_up r 5 6 h15 h16 h17)
    (cut6_8_z_9p r 5 h18 h19)
    (cut9_5_z_up r 6 8 h20)
    (cut9_6_z_up r 6 5 h21)
    (cut9_8_z_up r 6 9 h22)
    (cut8_5_9_up r 8 h23)
    (cut8_6_9_up r 5 h24)
    (cut8_9_z_up r 9 6 h25)

theorem seed15709 (r : Model) : Yes (asgn r) (seeds 15709) :=
  moveClause r 15709 (sparseMask 0x13906940698069a06be06e70768076c076e078e087908ce08d008d208de08e0097509ba09be09c209c409c609d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq949 r) rfl
  let h5 := pos h (eq951 r) rfl
  let h6 := pos h (eq952 r) rfl
  let h7 := pos h (eq1246 r) rfl
  let h8 := pos h (eq1248 r) rfl
  let h9 := pos h (eq1128 r) rfl
  let h10 := pos h (eq1129 r) rfl
  let h11 := pos h (eq1130 r) rfl
  let h12 := pos h (eq843 r) rfl
  let h13 := pos h (eq845 r) rfl
  let h14 := pos h (eq846 r) rfl
  let h15 := pos h (eq1250 r) rfl
  let h16 := pos h (eq1251 r) rfl
  let h17 := pos h (eq1252 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq864 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq1257 r) rfl
  fourTest r.q 5 6 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_6_8_up r 5 h4 h5 h6)
    (cut5_10_8_6p r h7 h8)
    (cut5_8_z_10p r 8 h9 h10 h11)
    (cut6_5_z_8p r 5 h12 h13 h14)
    (cut6_10_z_up r 5 6 h15 h16 h17)
    (cut6_8_z_10p r 5 h18 h19)
    (cut10_5_z_up r 6 8)
    (cut10_6_z_up r 6 5)
    (cut10_8_z_up r 6 10)
    (cut8_5_10_up r 8 h20)
    (cut8_6_10_up r 5 h21)
    (cut8_10_z_up r 10 6 h22)

theorem seed15710 (r : Model) : Yes (asgn r) (seeds 15710) :=
  moveClause r 15710 (sparseMask 0x13d06940696069a06e70768076a076e090f095009520954095c095e097509ba09bc09c209c409c6) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq949 r) rfl
  let h5 := pos h (eq950 r) rfl
  let h6 := pos h (eq952 r) rfl
  let h7 := pos h (eq1246 r) rfl
  let h8 := pos h (eq1247 r) rfl
  let h9 := pos h (eq1193 r) rfl
  let h10 := pos h (eq1194 r) rfl
  let h11 := pos h (eq1195 r) rfl
  let h12 := pos h (eq843 r) rfl
  let h13 := pos h (eq844 r) rfl
  let h14 := pos h (eq846 r) rfl
  let h15 := pos h (eq1250 r) rfl
  let h16 := pos h (eq1251 r) rfl
  let h17 := pos h (eq1252 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  fourTest r.q 5 6 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_6_9_up r 5 h4 h5 h6)
    (cut5_10_9_6p r h7 h8)
    (cut5_9_z_10p r 9 h9 h10 h11)
    (cut6_5_z_9p r 5 h12 h13 h14)
    (cut6_10_z_up r 5 6 h15 h16 h17)
    (cut6_9_z_10p r 5 h18 h19)
    (cut10_5_z_up r 6 9)
    (cut10_6_z_up r 6 5)
    (cut10_9_z_up r 6 10)
    (cut9_5_10_up r 9)
    (cut9_6_10_up r 5)
    (cut9_10_z_up r 10 6)

theorem seed15711 (r : Model) : Yes (asgn r) (seeds 15711) :=
  moveClause r 15711 (sparseMask 0x470131013c0140014401640168016c0186018a018e0618061e0624069406960698069a06aa06ac06ae06ea06f606fc07020768076a076c076e077c077e078007b107b807be07c407ca0828082a082c0838083a083c0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq1045 r) rfl
  let h5 := pos h (eq1046 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq159 r) rfl
  let h8 := pos h (eq161 r) rfl
  let h9 := pos h (eq163 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq854 r) rfl
  let h15 := pos h (eq855 r) rfl
  let h16 := pos h (eq856 r) rfl
  let h17 := pos h (eq196 r) rfl
  let h18 := pos h (eq198 r) rfl
  let h19 := pos h (eq200 r) rfl
  let h20 := pos h (eq959 r) rfl
  let h21 := pos h (eq960 r) rfl
  let h22 := pos h (eq961 r) rfl
  let h23 := pos h (eq781 r) rfl
  let h24 := pos h (eq784 r) rfl
  let h25 := pos h (eq787 r) rfl
  let h26 := pos h (eq989 r) rfl
  let h27 := pos h (eq992 r) rfl
  let h28 := pos h (eq995 r) rfl
  let h29 := pos h (eq998 r) rfl
  let h30 := pos h (eq886 r) rfl
  let h31 := pos h (eq892 r) rfl
  let h32 := pos h (eq895 r) rfl
  let h33 := pos h (eq898 r) rfl
  let h34 := pos h (eq843 r) rfl
  let h35 := pos h (eq844 r) rfl
  let h36 := pos h (eq845 r) rfl
  let h37 := pos h (eq846 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq179 r) rfl
  let h42 := pos h (eq181 r) rfl
  let h43 := pos h (eq183 r) rfl
  fourTest r.q 5 7 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_6_up r 5 h4 h5 h6)
    (cut5_0_6_7p r h7 h8 h9)
    (cut5_6_z_up r 6 0 h10 h11 h12 h13)
    (cut7_5_z_up r 5 6 h14 h15 h16)
    (cut7_0_z_up r 5 7 h17 h18 h19)
    (cut7_6_z_up r 5 0 h20 h21 h22)
    (cut0_5_7_6p r h23 h24 h25)
    (cut0_7_z_5p r 7 h26 h27 h28 h29)
    (cut0_6_7_up r 0 h30 h31 h32 h33)
    (cut6_5_z_up r 0 6 h34 h35 h36 h37)
    (cut6_7_z_up r 0 5 h38 h39 h40)
    (cut6_0_z_7p r 0 h41 h42 h43)

theorem seed15712 (r : Model) : Yes (asgn r) (seeds 15712) :=
  moveClause r 15712 (sparseMask 0x4701340139014001440186018a018e01a601aa060c061e062406ac06ae06be06c007b107b807be07c407ca0826082a082c0848084a0868086c0876087c08ce08d008d208d408ec08ee0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq1044 r) rfl
  let h5 := pos h (eq1046 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq155 r) rfl
  let h8 := pos h (eq161 r) rfl
  let h9 := pos h (eq163 r) rfl
  let h10 := pos h (eq1128 r) rfl
  let h11 := pos h (eq1129 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq855 r) rfl
  let h15 := pos h (eq856 r) rfl
  let h16 := pos h (eq196 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq200 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1144 r) rfl
  let h21 := pos h (eq775 r) rfl
  let h22 := pos h (eq784 r) rfl
  let h23 := pos h (eq787 r) rfl
  let h24 := pos h (eq989 r) rfl
  let h25 := pos h (eq992 r) rfl
  let h26 := pos h (eq995 r) rfl
  let h27 := pos h (eq998 r) rfl
  let h28 := pos h (eq1077 r) rfl
  let h29 := pos h (eq1079 r) rfl
  let h30 := pos h (eq1084 r) rfl
  let h31 := pos h (eq1087 r) rfl
  let h32 := pos h (eq864 r) rfl
  let h33 := pos h (eq865 r) rfl
  let h34 := pos h (eq1061 r) rfl
  let h35 := pos h (eq1062 r) rfl
  let h36 := pos h (eq212 r) rfl
  let h37 := pos h (eq214 r) rfl
  fourTest r.q 5 7 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_8_up r 5 h4 h5 h6)
    (cut5_0_8_7p r h7 h8 h9)
    (cut5_8_z_up r 8 0 h10 h11 h12 h13)
    (cut7_5_z_8p r 5 h14 h15)
    (cut7_0_z_up r 5 7 h16 h17 h18)
    (cut7_8_z_up r 5 0 h19 h20)
    (cut0_5_7_8p r h21 h22 h23)
    (cut0_7_z_5p r 7 h24 h25 h26 h27)
    (cut0_8_7_up r 0 h28 h29 h30 h31)
    (cut8_5_z_up r 0 8 h32 h33)
    (cut8_7_z_up r 0 5 h34 h35)
    (cut8_0_z_up r 0 7 h36 h37)

theorem seed15713 (r : Model) : Yes (asgn r) (seeds 15713) :=
  moveClause r 15713 (sparseMask 0x13101eb027c027e028002940296029802aa02ac02ae0638063a063c069406960698069a06aa06ac06ae07100714071607180768076a076c076e077c077e078007b107d807da07dc07de0828082a082c0838083a083c0a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq1045 r) rfl
  let h5 := pos h (eq1046 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq319 r) rfl
  let h8 := pos h (eq320 r) rfl
  let h9 := pos h (eq321 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq854 r) rfl
  let h15 := pos h (eq855 r) rfl
  let h16 := pos h (eq856 r) rfl
  let h17 := pos h (eq342 r) rfl
  let h18 := pos h (eq343 r) rfl
  let h19 := pos h (eq344 r) rfl
  let h20 := pos h (eq959 r) rfl
  let h21 := pos h (eq960 r) rfl
  let h22 := pos h (eq961 r) rfl
  let h23 := pos h (eq797 r) rfl
  let h24 := pos h (eq798 r) rfl
  let h25 := pos h (eq799 r) rfl
  let h26 := pos h (eq1005 r) rfl
  let h27 := pos h (eq1006 r) rfl
  let h28 := pos h (eq1007 r) rfl
  let h29 := pos h (eq1008 r) rfl
  let h30 := pos h (eq905 r) rfl
  let h31 := pos h (eq907 r) rfl
  let h32 := pos h (eq908 r) rfl
  let h33 := pos h (eq909 r) rfl
  let h34 := pos h (eq843 r) rfl
  let h35 := pos h (eq844 r) rfl
  let h36 := pos h (eq845 r) rfl
  let h37 := pos h (eq846 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq331 r) rfl
  let h42 := pos h (eq332 r) rfl
  let h43 := pos h (eq333 r) rfl
  fourTest r.q 5 7 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_6_up r 5 h4 h5 h6)
    (cut5_1_6_7p r h7 h8 h9)
    (cut5_6_z_up r 6 1 h10 h11 h12 h13)
    (cut7_5_z_up r 5 6 h14 h15 h16)
    (cut7_1_z_up r 5 7 h17 h18 h19)
    (cut7_6_z_up r 5 1 h20 h21 h22)
    (cut1_5_7_6p r h23 h24 h25)
    (cut1_7_z_5p r 7 h26 h27 h28 h29)
    (cut1_6_7_up r 1 h30 h31 h32 h33)
    (cut6_5_z_up r 1 6 h34 h35 h36 h37)
    (cut6_7_z_up r 1 5 h38 h39 h40)
    (cut6_1_z_7p r 1 h41 h42 h43)

theorem seed15714 (r : Model) : Yes (asgn r) (seeds 15714) :=
  moveClause r 15714 (sparseMask 0x13901eb0278027e028002aa02ac02ae02c002c20634063a063c06ac06ae06be06c007b107d807da07dc07de0826082a082c0848084a08860888088c088e08ce08d008d208d408ec08ee0a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq1044 r) rfl
  let h5 := pos h (eq1046 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq317 r) rfl
  let h8 := pos h (eq320 r) rfl
  let h9 := pos h (eq321 r) rfl
  let h10 := pos h (eq1128 r) rfl
  let h11 := pos h (eq1129 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq855 r) rfl
  let h15 := pos h (eq856 r) rfl
  let h16 := pos h (eq342 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq344 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1144 r) rfl
  let h21 := pos h (eq795 r) rfl
  let h22 := pos h (eq798 r) rfl
  let h23 := pos h (eq799 r) rfl
  let h24 := pos h (eq1005 r) rfl
  let h25 := pos h (eq1006 r) rfl
  let h26 := pos h (eq1007 r) rfl
  let h27 := pos h (eq1008 r) rfl
  let h28 := pos h (eq1092 r) rfl
  let h29 := pos h (eq1093 r) rfl
  let h30 := pos h (eq1095 r) rfl
  let h31 := pos h (eq1096 r) rfl
  let h32 := pos h (eq864 r) rfl
  let h33 := pos h (eq865 r) rfl
  let h34 := pos h (eq1061 r) rfl
  let h35 := pos h (eq1062 r) rfl
  let h36 := pos h (eq353 r) rfl
  let h37 := pos h (eq354 r) rfl
  fourTest r.q 5 7 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_8_up r 5 h4 h5 h6)
    (cut5_1_8_7p r h7 h8 h9)
    (cut5_8_z_up r 8 1 h10 h11 h12 h13)
    (cut7_5_z_8p r 5 h14 h15)
    (cut7_1_z_up r 5 7 h16 h17 h18)
    (cut7_8_z_up r 5 1 h19 h20)
    (cut1_5_7_8p r h21 h22 h23)
    (cut1_7_z_5p r 7 h24 h25 h26 h27)
    (cut1_8_7_up r 1 h28 h29 h30 h31)
    (cut8_5_z_up r 1 8 h32 h33)
    (cut8_7_z_up r 1 5 h34 h35)
    (cut8_1_z_up r 1 7 h36 h37)

theorem seed15715 (r : Model) : Yes (asgn r) (seeds 15715) :=
  moveClause r 15715 (sparseMask 0x13d01eb0278027c028002aa02ac02ae02d406340638063c06aa06ae06d007b107d807da07dc07de08260828082c08560918091a091e09200950095209540956096609680a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq1044 r) rfl
  let h5 := pos h (eq1045 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq317 r) rfl
  let h8 := pos h (eq319 r) rfl
  let h9 := pos h (eq321 r) rfl
  let h10 := pos h (eq1193 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq854 r) rfl
  let h15 := pos h (eq856 r) rfl
  let h16 := pos h (eq342 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq344 r) rfl
  let h19 := pos h (eq1204 r) rfl
  let h20 := pos h (eq1205 r) rfl
  let h21 := pos h (eq795 r) rfl
  let h22 := pos h (eq797 r) rfl
  let h23 := pos h (eq799 r) rfl
  let h24 := pos h (eq1005 r) rfl
  let h25 := pos h (eq1006 r) rfl
  let h26 := pos h (eq1007 r) rfl
  let h27 := pos h (eq1008 r) rfl
  let h28 := pos h (eq1165 r) rfl
  let h29 := pos h (eq1166 r) rfl
  let h30 := pos h (eq1168 r) rfl
  let h31 := pos h (eq1169 r) rfl
  let h32 := pos h (eq873 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq363 r) rfl
  fourTest r.q 5 7 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_9_up r 5 h4 h5 h6)
    (cut5_1_9_7p r h7 h8 h9)
    (cut5_9_z_up r 9 1 h10 h11 h12 h13)
    (cut7_5_z_9p r 5 h14 h15)
    (cut7_1_z_up r 5 7 h16 h17 h18)
    (cut7_9_z_up r 5 1 h19 h20)
    (cut1_5_7_9p r h21 h22 h23)
    (cut1_7_z_5p r 7 h24 h25 h26 h27)
    (cut1_9_7_up r 1 h28 h29 h30 h31)
    (cut9_5_z_up r 1 9 h32)
    (cut9_7_z_up r 1 5 h33)
    (cut9_1_z_up r 1 7 h34)

theorem seed15716 (r : Model) : Yes (asgn r) (seeds 15716) :=
  moveClause r 15716 (sparseMask 0x13102ff038a038c038e03a203a403a603b803ba03bc065006520654069406960698069a06aa06ac06ae0726072a072c072e0768076a076c076e077c077e078007b107ec07ee07f007f20828082a082c0838083a083c0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq1045 r) rfl
  let h5 := pos h (eq1046 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq454 r) rfl
  let h8 := pos h (eq455 r) rfl
  let h9 := pos h (eq456 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq854 r) rfl
  let h15 := pos h (eq855 r) rfl
  let h16 := pos h (eq856 r) rfl
  let h17 := pos h (eq477 r) rfl
  let h18 := pos h (eq478 r) rfl
  let h19 := pos h (eq479 r) rfl
  let h20 := pos h (eq959 r) rfl
  let h21 := pos h (eq960 r) rfl
  let h22 := pos h (eq961 r) rfl
  let h23 := pos h (eq809 r) rfl
  let h24 := pos h (eq810 r) rfl
  let h25 := pos h (eq811 r) rfl
  let h26 := pos h (eq1015 r) rfl
  let h27 := pos h (eq1016 r) rfl
  let h28 := pos h (eq1017 r) rfl
  let h29 := pos h (eq1018 r) rfl
  let h30 := pos h (eq916 r) rfl
  let h31 := pos h (eq918 r) rfl
  let h32 := pos h (eq919 r) rfl
  let h33 := pos h (eq920 r) rfl
  let h34 := pos h (eq843 r) rfl
  let h35 := pos h (eq844 r) rfl
  let h36 := pos h (eq845 r) rfl
  let h37 := pos h (eq846 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq466 r) rfl
  let h42 := pos h (eq467 r) rfl
  let h43 := pos h (eq468 r) rfl
  fourTest r.q 5 7 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_6_up r 5 h4 h5 h6)
    (cut5_2_6_7p r h7 h8 h9)
    (cut5_6_z_up r 6 2 h10 h11 h12 h13)
    (cut7_5_z_up r 5 6 h14 h15 h16)
    (cut7_2_z_up r 5 7 h17 h18 h19)
    (cut7_6_z_up r 5 2 h20 h21 h22)
    (cut2_5_7_6p r h23 h24 h25)
    (cut2_7_z_5p r 7 h26 h27 h28 h29)
    (cut2_6_7_up r 2 h30 h31 h32 h33)
    (cut6_5_z_up r 2 6 h34 h35 h36 h37)
    (cut6_7_z_up r 2 5 h38 h39 h40)
    (cut6_2_z_7p r 2 h41 h42 h43)

theorem seed15717 (r : Model) : Yes (asgn r) (seeds 15717) :=
  moveClause r 15717 (sparseMask 0x131040d04920494049604aa04ac04ae04c004c204c40668066a066c069406960698069a06aa06ac06ae073c0740074207440768076a076c076e077c077e078007b108000802080408060828082a082c0838083a083c0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1045 r) rfl
  let h5 := pos h (eq1046 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq586 r) rfl
  let h8 := pos h (eq587 r) rfl
  let h9 := pos h (eq588 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq854 r) rfl
  let h15 := pos h (eq855 r) rfl
  let h16 := pos h (eq856 r) rfl
  let h17 := pos h (eq609 r) rfl
  let h18 := pos h (eq610 r) rfl
  let h19 := pos h (eq611 r) rfl
  let h20 := pos h (eq959 r) rfl
  let h21 := pos h (eq960 r) rfl
  let h22 := pos h (eq961 r) rfl
  let h23 := pos h (eq821 r) rfl
  let h24 := pos h (eq822 r) rfl
  let h25 := pos h (eq823 r) rfl
  let h26 := pos h (eq1025 r) rfl
  let h27 := pos h (eq1026 r) rfl
  let h28 := pos h (eq1027 r) rfl
  let h29 := pos h (eq1028 r) rfl
  let h30 := pos h (eq927 r) rfl
  let h31 := pos h (eq929 r) rfl
  let h32 := pos h (eq930 r) rfl
  let h33 := pos h (eq931 r) rfl
  let h34 := pos h (eq843 r) rfl
  let h35 := pos h (eq844 r) rfl
  let h36 := pos h (eq845 r) rfl
  let h37 := pos h (eq846 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq598 r) rfl
  let h42 := pos h (eq599 r) rfl
  let h43 := pos h (eq600 r) rfl
  fourTest r.q 5 7 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_6_up r 5 h4 h5 h6)
    (cut5_3_6_7p r h7 h8 h9)
    (cut5_6_z_up r 6 3 h10 h11 h12 h13)
    (cut7_5_z_up r 5 6 h14 h15 h16)
    (cut7_3_z_up r 5 7 h17 h18 h19)
    (cut7_6_z_up r 5 3 h20 h21 h22)
    (cut3_5_7_6p r h23 h24 h25)
    (cut3_7_z_5p r 7 h26 h27 h28 h29)
    (cut3_6_7_up r 3 h30 h31 h32 h33)
    (cut6_5_z_up r 3 6 h34 h35 h36 h37)
    (cut6_7_z_up r 3 5 h38 h39 h40)
    (cut6_3_z_7p r 3 h41 h42 h43)

theorem seed15718 (r : Model) : Yes (asgn r) (seeds 15718) :=
  moveClause r 15718 (sparseMask 0x139040d048e0494049604c004c204c404d604d80664066a066c06ac06ae06be06c007b108000802080408060826082a082c0848084a08aa08ac08b008b208ce08d008d208d408ec08ee0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1044 r) rfl
  let h5 := pos h (eq1046 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq584 r) rfl
  let h8 := pos h (eq587 r) rfl
  let h9 := pos h (eq588 r) rfl
  let h10 := pos h (eq1128 r) rfl
  let h11 := pos h (eq1129 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq855 r) rfl
  let h15 := pos h (eq856 r) rfl
  let h16 := pos h (eq609 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1144 r) rfl
  let h21 := pos h (eq819 r) rfl
  let h22 := pos h (eq822 r) rfl
  let h23 := pos h (eq823 r) rfl
  let h24 := pos h (eq1025 r) rfl
  let h25 := pos h (eq1026 r) rfl
  let h26 := pos h (eq1027 r) rfl
  let h27 := pos h (eq1028 r) rfl
  let h28 := pos h (eq1110 r) rfl
  let h29 := pos h (eq1111 r) rfl
  let h30 := pos h (eq1113 r) rfl
  let h31 := pos h (eq1114 r) rfl
  let h32 := pos h (eq864 r) rfl
  let h33 := pos h (eq865 r) rfl
  let h34 := pos h (eq1061 r) rfl
  let h35 := pos h (eq1062 r) rfl
  let h36 := pos h (eq620 r) rfl
  let h37 := pos h (eq621 r) rfl
  fourTest r.q 5 7 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_8_up r 5 h4 h5 h6)
    (cut5_3_8_7p r h7 h8 h9)
    (cut5_8_z_up r 8 3 h10 h11 h12 h13)
    (cut7_5_z_8p r 5 h14 h15)
    (cut7_3_z_up r 5 7 h16 h17 h18)
    (cut7_8_z_up r 5 3 h19 h20)
    (cut3_5_7_8p r h21 h22 h23)
    (cut3_7_z_5p r 7 h24 h25 h26 h27)
    (cut3_8_7_up r 3 h28 h29 h30 h31)
    (cut8_5_z_up r 3 8 h32 h33)
    (cut8_7_z_up r 3 5 h34 h35)
    (cut8_3_z_up r 3 7 h36 h37)

theorem seed15719 (r : Model) : Yes (asgn r) (seeds 15719) :=
  moveClause r 15719 (sparseMask 0x13d040d048e0492049604c004c204c404ea06640668066c06aa06ae06d007b1080008020804080608260828082c085609340936093a093c0950095209540956096609680b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1044 r) rfl
  let h5 := pos h (eq1045 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq584 r) rfl
  let h8 := pos h (eq586 r) rfl
  let h9 := pos h (eq588 r) rfl
  let h10 := pos h (eq1193 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq854 r) rfl
  let h15 := pos h (eq856 r) rfl
  let h16 := pos h (eq609 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq1204 r) rfl
  let h20 := pos h (eq1205 r) rfl
  let h21 := pos h (eq819 r) rfl
  let h22 := pos h (eq821 r) rfl
  let h23 := pos h (eq823 r) rfl
  let h24 := pos h (eq1025 r) rfl
  let h25 := pos h (eq1026 r) rfl
  let h26 := pos h (eq1027 r) rfl
  let h27 := pos h (eq1028 r) rfl
  let h28 := pos h (eq1179 r) rfl
  let h29 := pos h (eq1180 r) rfl
  let h30 := pos h (eq1182 r) rfl
  let h31 := pos h (eq1183 r) rfl
  let h32 := pos h (eq873 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq630 r) rfl
  fourTest r.q 5 7 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_9_up r 5 h4 h5 h6)
    (cut5_3_9_7p r h7 h8 h9)
    (cut5_9_z_up r 9 3 h10 h11 h12 h13)
    (cut7_5_z_9p r 5 h14 h15)
    (cut7_3_z_up r 5 7 h16 h17 h18)
    (cut7_9_z_up r 5 3 h19 h20)
    (cut3_5_7_9p r h21 h22 h23)
    (cut3_7_z_5p r 7 h24 h25 h26 h27)
    (cut3_9_7_up r 3 h28 h29 h30 h31)
    (cut9_5_z_up r 3 9 h32)
    (cut9_7_z_up r 3 5 h33)
    (cut9_3_z_up r 3 7 h34)

theorem seed15720 (r : Model) : Yes (asgn r) (seeds 15720) :=
  moveClause r 15720 (sparseMask 0x139051505900596059805c205c405c605d805da067c0682068406ac06ae06be06c007b1081408160818081a0826082a082c0848084a08bc08be08c208c408ce08d008d208d408ec08ee0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1044 r) rfl
  let h5 := pos h (eq1046 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq713 r) rfl
  let h8 := pos h (eq716 r) rfl
  let h9 := pos h (eq717 r) rfl
  let h10 := pos h (eq1128 r) rfl
  let h11 := pos h (eq1129 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq855 r) rfl
  let h15 := pos h (eq856 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq740 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1144 r) rfl
  let h21 := pos h (eq831 r) rfl
  let h22 := pos h (eq834 r) rfl
  let h23 := pos h (eq835 r) rfl
  let h24 := pos h (eq1035 r) rfl
  let h25 := pos h (eq1036 r) rfl
  let h26 := pos h (eq1037 r) rfl
  let h27 := pos h (eq1038 r) rfl
  let h28 := pos h (eq1119 r) rfl
  let h29 := pos h (eq1120 r) rfl
  let h30 := pos h (eq1122 r) rfl
  let h31 := pos h (eq1123 r) rfl
  let h32 := pos h (eq864 r) rfl
  let h33 := pos h (eq865 r) rfl
  let h34 := pos h (eq1061 r) rfl
  let h35 := pos h (eq1062 r) rfl
  let h36 := pos h (eq749 r) rfl
  let h37 := pos h (eq750 r) rfl
  fourTest r.q 5 7 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_8_up r 5 h4 h5 h6)
    (cut5_4_8_7p r h7 h8 h9)
    (cut5_8_z_up r 8 4 h10 h11 h12 h13)
    (cut7_5_z_8p r 5 h14 h15)
    (cut7_4_z_up r 5 7 h16 h17 h18)
    (cut7_8_z_up r 5 4 h19 h20)
    (cut4_5_7_8p r h21 h22 h23)
    (cut4_7_z_5p r 7 h24 h25 h26 h27)
    (cut4_8_7_up r 4 h28 h29 h30 h31)
    (cut8_5_z_up r 4 8 h32 h33)
    (cut8_7_z_up r 4 5 h34 h35)
    (cut8_4_z_up r 4 7 h36 h37)

theorem seed15721 (r : Model) : Yes (asgn r) (seeds 15721) :=
  moveClause r 15721 (sparseMask 0x13d051505900594059805c205c405c605ec067c0680068406aa06ae06d007b1081408160818081a08260828082c0856094209440948094a0950095209540956096609680b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1044 r) rfl
  let h5 := pos h (eq1045 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq713 r) rfl
  let h8 := pos h (eq715 r) rfl
  let h9 := pos h (eq717 r) rfl
  let h10 := pos h (eq1193 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq854 r) rfl
  let h15 := pos h (eq856 r) rfl
  let h16 := pos h (eq738 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq740 r) rfl
  let h19 := pos h (eq1204 r) rfl
  let h20 := pos h (eq1205 r) rfl
  let h21 := pos h (eq831 r) rfl
  let h22 := pos h (eq833 r) rfl
  let h23 := pos h (eq835 r) rfl
  let h24 := pos h (eq1035 r) rfl
  let h25 := pos h (eq1036 r) rfl
  let h26 := pos h (eq1037 r) rfl
  let h27 := pos h (eq1038 r) rfl
  let h28 := pos h (eq1186 r) rfl
  let h29 := pos h (eq1187 r) rfl
  let h30 := pos h (eq1189 r) rfl
  let h31 := pos h (eq1190 r) rfl
  let h32 := pos h (eq873 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq759 r) rfl
  fourTest r.q 5 7 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_9_up r 5 h4 h5 h6)
    (cut5_4_9_7p r h7 h8 h9)
    (cut5_9_z_up r 9 4 h10 h11 h12 h13)
    (cut7_5_z_9p r 5 h14 h15)
    (cut7_4_z_up r 5 7 h16 h17 h18)
    (cut7_9_z_up r 5 4 h19 h20)
    (cut4_5_7_9p r h21 h22 h23)
    (cut4_7_z_5p r 7 h24 h25 h26 h27)
    (cut4_9_7_up r 4 h28 h29 h30 h31)
    (cut9_5_z_up r 4 9 h32)
    (cut9_7_z_up r 4 5 h33)
    (cut9_4_z_up r 4 7 h34)

theorem seed15722 (r : Model) : Yes (asgn r) (seeds 15722) :=
  moveClause r 15722 (sparseMask 0x1410696069806aa06ac06ed076a076c077c077e078007b108260828082a0838083a083c097509ba09bc09be09c409c609ca09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1044 r) rfl
  let h5 := pos h (eq1045 r) rfl
  let h6 := pos h (eq1046 r) rfl
  let h7 := pos h (eq950 r) rfl
  let h8 := pos h (eq951 r) rfl
  let h9 := pos h (eq1246 r) rfl
  let h10 := pos h (eq1247 r) rfl
  let h11 := pos h (eq1248 r) rfl
  let h12 := pos h (eq854 r) rfl
  let h13 := pos h (eq855 r) rfl
  let h14 := pos h (eq959 r) rfl
  let h15 := pos h (eq960 r) rfl
  let h16 := pos h (eq961 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq844 r) rfl
  let h20 := pos h (eq845 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1054 r) rfl
  let h23 := pos h (eq1055 r) rfl
  let h24 := pos h (eq1251 r) rfl
  let h25 := pos h (eq1252 r) rfl
  fourTest r.q 5 7 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_10_up r 5 h4 h5 h6)
    (cut5_6_10_7p r h7 h8)
    (cut5_10_z_6p r 10 h9 h10 h11)
    (cut7_5_z_10p r 5 h12 h13)
    (cut7_6_z_up r 5 7 h14 h15 h16)
    (cut7_10_z_up r 5 6 h17 h18)
    (cut6_5_7_10p r h19 h20)
    (cut6_7_z_up r 7 5 h21 h22 h23)
    (cut6_10_7_up r 6 h24 h25)
    (cut10_5_z_up r 6 10)
    (cut10_7_z_up r 6 5)
    (cut10_6_z_up r 6 7)

theorem seed15723 (r : Model) : Yes (asgn r) (seeds 15723) :=
  moveClause r 15723 (sparseMask 0x13d06aa06ae06c006d007b108260828082c0848084a0856086d08ce08d408ec08ee08f609090950095209560968096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq1044 r) rfl
  let h5 := pos h (eq1045 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1131 r) rfl
  let h9 := pos h (eq1193 r) rfl
  let h10 := pos h (eq1194 r) rfl
  let h11 := pos h (eq1196 r) rfl
  let h12 := pos h (eq854 r) rfl
  let h13 := pos h (eq856 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1144 r) rfl
  let h16 := pos h (eq1205 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  fourTest r.q 5 7 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_9_up r 5 h4 h5 h6)
    (cut5_8_9_7p r h7 h8)
    (cut5_9_z_8p r 9 h9 h10 h11)
    (cut7_5_z_9p r 5 h12 h13)
    (cut7_8_z_up r 5 7 h14 h15)
    (cut7_9_z_8p r 5 h16)
    (cut8_5_z_9p r 7 h17)
    (cut8_7_z_up r 7 5 h18 h19)
    (cut8_9_z_up r 7 8 h20)
    (cut9_5_z_up r 8 9 h21)
    (cut9_7_z_up r 8 5 h22)
    (cut9_8_z_up r 8 7 h23)

theorem seed15724 (r : Model) : Yes (asgn r) (seeds 15724) :=
  moveClause r 15724 (sparseMask 0x14106aa06ac06be07b108260828082a0848084a086d08ce08d208ec08ee097d09b809ba09be09cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1044 r) rfl
  let h5 := pos h (eq1045 r) rfl
  let h6 := pos h (eq1046 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1130 r) rfl
  let h9 := pos h (eq1245 r) rfl
  let h10 := pos h (eq1246 r) rfl
  let h11 := pos h (eq1248 r) rfl
  let h12 := pos h (eq854 r) rfl
  let h13 := pos h (eq855 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1144 r) rfl
  let h16 := pos h (eq1255 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fourTest r.q 5 7 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_10_up r 5 h4 h5 h6)
    (cut5_8_10_7p r h7 h8)
    (cut5_10_z_8p r 10 h9 h10 h11)
    (cut7_5_z_10p r 5 h12 h13)
    (cut7_8_z_up r 5 7 h14 h15)
    (cut7_10_z_8p r 5 h16)
    (cut8_5_z_10p r 7 h17)
    (cut8_7_z_up r 7 5 h18 h19)
    (cut8_10_z_up r 7 8 h20)
    (cut10_5_z_up r 8 10)
    (cut10_7_z_up r 8 5)
    (cut10_8_z_up r 8 7)

theorem seed15725 (r : Model) : Yes (asgn r) (seeds 15725) :=
  moveClause r 15725 (sparseMask 0x13906ac06ae06c006d007b10826082a082c084a0856087308ce08d008d408ee08f609050950095609660968096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq1044 r) rfl
  let h5 := pos h (eq1046 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq1193 r) rfl
  let h8 := pos h (eq1196 r) rfl
  let h9 := pos h (eq1128 r) rfl
  let h10 := pos h (eq1129 r) rfl
  let h11 := pos h (eq1131 r) rfl
  let h12 := pos h (eq855 r) rfl
  let h13 := pos h (eq856 r) rfl
  let h14 := pos h (eq1204 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1144 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1068 r) rfl
  let h19 := pos h (eq1148 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq1062 r) rfl
  let h22 := pos h (eq1208 r) rfl
  fourTest r.q 5 7 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_7_8_up r 5 h4 h5 h6)
    (cut5_9_8_7p r h7 h8)
    (cut5_8_z_9p r 8 h9 h10 h11)
    (cut7_5_z_8p r 5 h12 h13)
    (cut7_9_z_up r 5 7 h14 h15)
    (cut7_8_z_9p r 5 h16)
    (cut9_5_z_up r 7 8 h17)
    (cut9_7_z_up r 7 5 h18)
    (cut9_8_z_up r 7 9 h19)
    (cut8_5_9_up r 8 h20)
    (cut8_7_9_up r 5 h21)
    (cut8_9_z_up r 9 7 h22)

theorem seed15726 (r : Model) : Yes (asgn r) (seeds 15726) :=
  moveClause r 15726 (sparseMask 0x14106aa06ac07b108260828082a085609050950095409660968098109b809ba09bc09ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq1044 r) rfl
  let h5 := pos h (eq1045 r) rfl
  let h6 := pos h (eq1046 r) rfl
  let h7 := pos h (eq1193 r) rfl
  let h8 := pos h (eq1195 r) rfl
  let h9 := pos h (eq1245 r) rfl
  let h10 := pos h (eq1246 r) rfl
  let h11 := pos h (eq1247 r) rfl
  let h12 := pos h (eq854 r) rfl
  let h13 := pos h (eq855 r) rfl
  let h14 := pos h (eq1204 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1254 r) rfl
  let h17 := pos h (eq1068 r) rfl
  fourTest r.q 5 7 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_7_10_up r 5 h4 h5 h6)
    (cut5_9_10_7p r h7 h8)
    (cut5_10_z_9p r 10 h9 h10 h11)
    (cut7_5_z_10p r 5 h12 h13)
    (cut7_9_z_up r 5 7 h14 h15)
    (cut7_10_z_9p r 5 h16)
    (cut9_5_z_10p r 7)
    (cut9_7_z_up r 7 5 h17)
    (cut9_10_z_up r 7 9)
    (cut10_5_z_up r 9 10)
    (cut10_7_z_up r 9 5)
    (cut10_9_z_up r 9 7)

theorem seed15727 (r : Model) : Yes (asgn r) (seeds 15727) :=
  moveClause r 15727 (sparseMask 0x13106940696069806aa06ac06ae06ff0768076a076c077c077e07b10828082a082c0838083a097909bc09be09c409c609ca09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq1045 r) rfl
  let h5 := pos h (eq1046 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq1247 r) rfl
  let h8 := pos h (eq1248 r) rfl
  let h9 := pos h (eq949 r) rfl
  let h10 := pos h (eq950 r) rfl
  let h11 := pos h (eq951 r) rfl
  let h12 := pos h (eq854 r) rfl
  let h13 := pos h (eq855 r) rfl
  let h14 := pos h (eq856 r) rfl
  let h15 := pos h (eq1254 r) rfl
  let h16 := pos h (eq1255 r) rfl
  let h17 := pos h (eq959 r) rfl
  let h18 := pos h (eq960 r) rfl
  let h19 := pos h (eq843 r) rfl
  let h20 := pos h (eq844 r) rfl
  let h21 := pos h (eq845 r) rfl
  let h22 := pos h (eq1053 r) rfl
  let h23 := pos h (eq1054 r) rfl
  let h24 := pos h (eq1251 r) rfl
  let h25 := pos h (eq1252 r) rfl
  fourTest r.q 5 7 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_7_6_up r 5 h4 h5 h6)
    (cut5_10_6_7p r h7 h8)
    (cut5_6_z_10p r 6 h9 h10 h11)
    (cut7_5_z_up r 5 6 h12 h13 h14)
    (cut7_10_z_up r 5 7 h15 h16)
    (cut7_6_z_10p r 5 h17 h18)
    (cut10_5_z_up r 7 6)
    (cut10_7_z_up r 7 5)
    (cut10_6_z_up r 7 10)
    (cut6_5_10_up r 6 h19 h20 h21)
    (cut6_7_10_up r 5 h22 h23)
    (cut6_10_z_7p r 10 h24 h25)

theorem seed15728 (r : Model) : Yes (asgn r) (seeds 15728) :=
  moveClause r 15728 (sparseMask 0x13906ac06ae06be07b10826082a082c0848087908ce08d008d208ec097909b809be09ca09cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq1044 r) rfl
  let h5 := pos h (eq1046 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq1245 r) rfl
  let h8 := pos h (eq1248 r) rfl
  let h9 := pos h (eq1128 r) rfl
  let h10 := pos h (eq1129 r) rfl
  let h11 := pos h (eq1130 r) rfl
  let h12 := pos h (eq855 r) rfl
  let h13 := pos h (eq856 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1255 r) rfl
  let h16 := pos h (eq1143 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1257 r) rfl
  fourTest r.q 5 7 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_7_8_up r 5 h4 h5 h6)
    (cut5_10_8_7p r h7 h8)
    (cut5_8_z_10p r 8 h9 h10 h11)
    (cut7_5_z_8p r 5 h12 h13)
    (cut7_10_z_up r 5 7 h14 h15)
    (cut7_8_z_10p r 5 h16)
    (cut10_5_z_up r 7 8)
    (cut10_7_z_up r 7 5)
    (cut10_8_z_up r 7 10)
    (cut8_5_10_up r 8 h17)
    (cut8_7_10_up r 5 h18)
    (cut8_10_z_up r 10 7 h19)

theorem seed15729 (r : Model) : Yes (asgn r) (seeds 15729) :=
  moveClause r 15729 (sparseMask 0x13d06aa06ae07b108260828082c090f0950095209540966097909b809bc09ca09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq1044 r) rfl
  let h5 := pos h (eq1045 r) rfl
  let h6 := pos h (eq1047 r) rfl
  let h7 := pos h (eq1245 r) rfl
  let h8 := pos h (eq1247 r) rfl
  let h9 := pos h (eq1193 r) rfl
  let h10 := pos h (eq1194 r) rfl
  let h11 := pos h (eq1195 r) rfl
  let h12 := pos h (eq854 r) rfl
  let h13 := pos h (eq856 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1255 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fourTest r.q 5 7 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_7_9_up r 5 h4 h5 h6)
    (cut5_10_9_7p r h7 h8)
    (cut5_9_z_10p r 9 h9 h10 h11)
    (cut7_5_z_9p r 5 h12 h13)
    (cut7_10_z_up r 5 7 h14 h15)
    (cut7_9_z_10p r 5 h16)
    (cut10_5_z_up r 7 9)
    (cut10_7_z_up r 7 5)
    (cut10_9_z_up r 7 10)
    (cut9_5_10_up r 9)
    (cut9_7_10_up r 5)
    (cut9_10_z_up r 10 7)

theorem seed15730 (r : Model) : Yes (asgn r) (seeds 15730) :=
  moveClause r 15730 (sparseMask 0x51013101380140014401600168016c01a601aa0612061e0624069406960698069a06be06c006ea06f006fc07020768076a076c076e078e07900865086c08700876087c08d008d208d408de08e008e20bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq1129 r) rfl
  let h5 := pos h (eq1130 r) rfl
  let h6 := pos h (eq1131 r) rfl
  let h7 := pos h (eq157 r) rfl
  let h8 := pos h (eq161 r) rfl
  let h9 := pos h (eq163 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq865 r) rfl
  let h16 := pos h (eq212 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq969 r) rfl
  let h20 := pos h (eq778 r) rfl
  let h21 := pos h (eq784 r) rfl
  let h22 := pos h (eq787 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq886 r) rfl
  let h28 := pos h (eq889 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq843 r) rfl
  let h32 := pos h (eq844 r) rfl
  let h33 := pos h (eq845 r) rfl
  let h34 := pos h (eq846 r) rfl
  let h35 := pos h (eq1136 r) rfl
  let h36 := pos h (eq1137 r) rfl
  let h37 := pos h (eq1138 r) rfl
  let h38 := pos h (eq177 r) rfl
  let h39 := pos h (eq181 r) rfl
  let h40 := pos h (eq183 r) rfl
  fourTest r.q 5 8 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_8_6_up r 5 h4 h5 h6)
    (cut5_0_6_8p r h7 h8 h9)
    (cut5_6_z_up r 6 0 h10 h11 h12 h13)
    (cut8_5_z_up r 5 6 h14 h15)
    (cut8_0_z_up r 5 8 h16 h17)
    (cut8_6_z_up r 5 0 h18 h19)
    (cut0_5_8_6p r h20 h21 h22)
    (cut0_8_z_5p r 8 h23 h24 h25 h26)
    (cut0_6_8_up r 0 h27 h28 h29 h30)
    (cut6_5_z_up r 0 6 h31 h32 h33 h34)
    (cut6_8_z_up r 0 5 h35 h36 h37)
    (cut6_0_z_8p r 0 h38 h39 h40)

theorem seed15731 (r : Model) : Yes (asgn r) (seeds 15731) :=
  moveClause r 15731 (sparseMask 0x5101340138013d014401a601aa01c0060c0612062406c006d00865086c08700876087c08ce08d008d408f609000904090809120950095209540956096e0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1128 r) rfl
  let h5 := pos h (eq1129 r) rfl
  let h6 := pos h (eq1131 r) rfl
  let h7 := pos h (eq155 r) rfl
  let h8 := pos h (eq157 r) rfl
  let h9 := pos h (eq163 r) rfl
  let h10 := pos h (eq1193 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq212 r) rfl
  let h16 := pos h (eq214 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq775 r) rfl
  let h19 := pos h (eq778 r) rfl
  let h20 := pos h (eq787 r) rfl
  let h21 := pos h (eq1079 r) rfl
  let h22 := pos h (eq1081 r) rfl
  let h23 := pos h (eq1084 r) rfl
  let h24 := pos h (eq1087 r) rfl
  let h25 := pos h (eq1153 r) rfl
  let h26 := pos h (eq1155 r) rfl
  let h27 := pos h (eq1157 r) rfl
  let h28 := pos h (eq1162 r) rfl
  let h29 := pos h (eq873 r) rfl
  let h30 := pos h (eq1148 r) rfl
  let h31 := pos h (eq225 r) rfl
  fourTest r.q 5 8 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_8_9_up r 5 h4 h5 h6)
    (cut5_0_9_8p r h7 h8 h9)
    (cut5_9_z_up r 9 0 h10 h11 h12 h13)
    (cut8_5_z_9p r 5 h14)
    (cut8_0_z_up r 5 8 h15 h16)
    (cut8_9_z_up r 5 0 h17)
    (cut0_5_8_9p r h18 h19 h20)
    (cut0_8_z_5p r 8 h21 h22 h23 h24)
    (cut0_9_8_up r 0 h25 h26 h27 h28)
    (cut9_5_z_up r 0 9 h29)
    (cut9_8_z_up r 0 5 h30)
    (cut9_0_z_up r 0 8 h31)

theorem seed15732 (r : Model) : Yes (asgn r) (seeds 15732) :=
  moveClause r 15732 (sparseMask 0x13101f1027a027e028002920296029802c002c20636063a063c069406960698069a06be06c007100712071607180768076a076c076e078e079008650888088a088c088e08d008d208d408de08e008e20a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq1129 r) rfl
  let h5 := pos h (eq1130 r) rfl
  let h6 := pos h (eq1131 r) rfl
  let h7 := pos h (eq318 r) rfl
  let h8 := pos h (eq320 r) rfl
  let h9 := pos h (eq321 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq865 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq969 r) rfl
  let h20 := pos h (eq796 r) rfl
  let h21 := pos h (eq798 r) rfl
  let h22 := pos h (eq799 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq905 r) rfl
  let h28 := pos h (eq906 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq909 r) rfl
  let h31 := pos h (eq843 r) rfl
  let h32 := pos h (eq844 r) rfl
  let h33 := pos h (eq845 r) rfl
  let h34 := pos h (eq846 r) rfl
  let h35 := pos h (eq1136 r) rfl
  let h36 := pos h (eq1137 r) rfl
  let h37 := pos h (eq1138 r) rfl
  let h38 := pos h (eq330 r) rfl
  let h39 := pos h (eq332 r) rfl
  let h40 := pos h (eq333 r) rfl
  fourTest r.q 5 8 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_8_6_up r 5 h4 h5 h6)
    (cut5_1_6_8p r h7 h8 h9)
    (cut5_6_z_up r 6 1 h10 h11 h12 h13)
    (cut8_5_z_up r 5 6 h14 h15)
    (cut8_1_z_up r 5 8 h16 h17)
    (cut8_6_z_up r 5 1 h18 h19)
    (cut1_5_8_6p r h20 h21 h22)
    (cut1_8_z_5p r 8 h23 h24 h25 h26)
    (cut1_6_8_up r 1 h27 h28 h29 h30)
    (cut6_5_z_up r 1 6 h31 h32 h33 h34)
    (cut6_8_z_up r 1 5 h35 h36 h37)
    (cut6_1_z_8p r 1 h38 h39 h40)

theorem seed15733 (r : Model) : Yes (asgn r) (seeds 15733) :=
  moveClause r 15733 (sparseMask 0x14101f10278027a027e02c002c206340636063a06be08650888088a088c088e08ce08d008d20988098a098c099009b809ba09bc09be09d00a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq1128 r) rfl
  let h5 := pos h (eq1129 r) rfl
  let h6 := pos h (eq1130 r) rfl
  let h7 := pos h (eq317 r) rfl
  let h8 := pos h (eq318 r) rfl
  let h9 := pos h (eq320 r) rfl
  let h10 := pos h (eq1245 r) rfl
  let h11 := pos h (eq1246 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq354 r) rfl
  let h17 := pos h (eq1257 r) rfl
  let h18 := pos h (eq795 r) rfl
  let h19 := pos h (eq796 r) rfl
  let h20 := pos h (eq798 r) rfl
  let h21 := pos h (eq1093 r) rfl
  let h22 := pos h (eq1094 r) rfl
  let h23 := pos h (eq1095 r) rfl
  let h24 := pos h (eq1096 r) rfl
  let h25 := pos h (eq1221 r) rfl
  let h26 := pos h (eq1222 r) rfl
  let h27 := pos h (eq1223 r) rfl
  let h28 := pos h (eq1225 r) rfl
  fourTest r.q 5 8 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_8_10_up r 5 h4 h5 h6)
    (cut5_1_10_8p r h7 h8 h9)
    (cut5_10_z_up r 10 1 h10 h11 h12 h13)
    (cut8_5_z_10p r 5 h14)
    (cut8_1_z_up r 5 8 h15 h16)
    (cut8_10_z_up r 5 1 h17)
    (cut1_5_8_10p r h18 h19 h20)
    (cut1_8_z_5p r 8 h21 h22 h23 h24)
    (cut1_10_8_up r 1 h25 h26 h27 h28)
    (cut10_5_z_up r 1 10)
    (cut10_8_z_up r 1 5)
    (cut10_1_z_up r 1 8)

theorem seed15734 (r : Model) : Yes (asgn r) (seeds 15734) :=
  moveClause r 15734 (sparseMask 0x13103050388038c038e03a003a403a603ce03d0064e06520654069406960698069a06be06c007260728072c072e0768076a076c076e078e07900865089a089c089e08a008d008d208d408de08e008e20a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq1129 r) rfl
  let h5 := pos h (eq1130 r) rfl
  let h6 := pos h (eq1131 r) rfl
  let h7 := pos h (eq453 r) rfl
  let h8 := pos h (eq455 r) rfl
  let h9 := pos h (eq456 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq865 r) rfl
  let h16 := pos h (eq488 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq969 r) rfl
  let h20 := pos h (eq808 r) rfl
  let h21 := pos h (eq810 r) rfl
  let h22 := pos h (eq811 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq916 r) rfl
  let h28 := pos h (eq917 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq920 r) rfl
  let h31 := pos h (eq843 r) rfl
  let h32 := pos h (eq844 r) rfl
  let h33 := pos h (eq845 r) rfl
  let h34 := pos h (eq846 r) rfl
  let h35 := pos h (eq1136 r) rfl
  let h36 := pos h (eq1137 r) rfl
  let h37 := pos h (eq1138 r) rfl
  let h38 := pos h (eq465 r) rfl
  let h39 := pos h (eq467 r) rfl
  let h40 := pos h (eq468 r) rfl
  fourTest r.q 5 8 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_8_6_up r 5 h4 h5 h6)
    (cut5_2_6_8p r h7 h8 h9)
    (cut5_6_z_up r 6 2 h10 h11 h12 h13)
    (cut8_5_z_up r 5 6 h14 h15)
    (cut8_2_z_up r 5 8 h16 h17)
    (cut8_6_z_up r 5 2 h18 h19)
    (cut2_5_8_6p r h20 h21 h22)
    (cut2_8_z_5p r 8 h23 h24 h25 h26)
    (cut2_6_8_up r 2 h27 h28 h29 h30)
    (cut6_5_z_up r 2 6 h31 h32 h33 h34)
    (cut6_8_z_up r 2 5 h35 h36 h37)
    (cut6_2_z_8p r 2 h38 h39 h40)

theorem seed15735 (r : Model) : Yes (asgn r) (seeds 15735) :=
  moveClause r 15735 (sparseMask 0x131041304900494049604a804ac04ae04d604d80666066a066c069406960698069a06be06c0073c073e074207440768076a076c076e078e0790086508ac08ae08b008b208d008d208d408de08e008e20af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1129 r) rfl
  let h5 := pos h (eq1130 r) rfl
  let h6 := pos h (eq1131 r) rfl
  let h7 := pos h (eq585 r) rfl
  let h8 := pos h (eq587 r) rfl
  let h9 := pos h (eq588 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq865 r) rfl
  let h16 := pos h (eq620 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq969 r) rfl
  let h20 := pos h (eq820 r) rfl
  let h21 := pos h (eq822 r) rfl
  let h22 := pos h (eq823 r) rfl
  let h23 := pos h (eq1111 r) rfl
  let h24 := pos h (eq1112 r) rfl
  let h25 := pos h (eq1113 r) rfl
  let h26 := pos h (eq1114 r) rfl
  let h27 := pos h (eq927 r) rfl
  let h28 := pos h (eq928 r) rfl
  let h29 := pos h (eq930 r) rfl
  let h30 := pos h (eq931 r) rfl
  let h31 := pos h (eq843 r) rfl
  let h32 := pos h (eq844 r) rfl
  let h33 := pos h (eq845 r) rfl
  let h34 := pos h (eq846 r) rfl
  let h35 := pos h (eq1136 r) rfl
  let h36 := pos h (eq1137 r) rfl
  let h37 := pos h (eq1138 r) rfl
  let h38 := pos h (eq597 r) rfl
  let h39 := pos h (eq599 r) rfl
  let h40 := pos h (eq600 r) rfl
  fourTest r.q 5 8 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_8_6_up r 5 h4 h5 h6)
    (cut5_3_6_8p r h7 h8 h9)
    (cut5_6_z_up r 6 3 h10 h11 h12 h13)
    (cut8_5_z_up r 5 6 h14 h15)
    (cut8_3_z_up r 5 8 h16 h17)
    (cut8_6_z_up r 5 3 h18 h19)
    (cut3_5_8_6p r h20 h21 h22)
    (cut3_8_z_5p r 8 h23 h24 h25 h26)
    (cut3_6_8_up r 3 h27 h28 h29 h30)
    (cut6_5_z_up r 3 6 h31 h32 h33 h34)
    (cut6_8_z_up r 3 5 h35 h36 h37)
    (cut6_3_z_8p r 3 h38 h39 h40)

theorem seed15736 (r : Model) : Yes (asgn r) (seeds 15736) :=
  moveClause r 15736 (sparseMask 0x1410413048e0490049404d604d806640666066a06be086508ac08ae08b008b208ce08d008d209a009a209a409a809b809ba09bc09be09d00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq523 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1128 r) rfl
  let h5 := pos h (eq1129 r) rfl
  let h6 := pos h (eq1130 r) rfl
  let h7 := pos h (eq584 r) rfl
  let h8 := pos h (eq585 r) rfl
  let h9 := pos h (eq587 r) rfl
  let h10 := pos h (eq1245 r) rfl
  let h11 := pos h (eq1246 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq1257 r) rfl
  let h18 := pos h (eq819 r) rfl
  let h19 := pos h (eq820 r) rfl
  let h20 := pos h (eq822 r) rfl
  let h21 := pos h (eq1111 r) rfl
  let h22 := pos h (eq1112 r) rfl
  let h23 := pos h (eq1113 r) rfl
  let h24 := pos h (eq1114 r) rfl
  let h25 := pos h (eq1233 r) rfl
  let h26 := pos h (eq1234 r) rfl
  let h27 := pos h (eq1235 r) rfl
  let h28 := pos h (eq1237 r) rfl
  fourTest r.q 5 8 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_8_10_up r 5 h4 h5 h6)
    (cut5_3_10_8p r h7 h8 h9)
    (cut5_10_z_up r 10 3 h10 h11 h12 h13)
    (cut8_5_z_10p r 5 h14)
    (cut8_3_z_up r 5 8 h15 h16)
    (cut8_10_z_up r 5 3 h17)
    (cut3_5_8_10p r h18 h19 h20)
    (cut3_8_z_5p r 8 h21 h22 h23 h24)
    (cut3_10_8_up r 3 h25 h26 h27 h28)
    (cut10_5_z_up r 3 10)
    (cut10_8_z_up r 3 5)
    (cut10_3_z_up r 3 8)

theorem seed15737 (r : Model) : Yes (asgn r) (seeds 15737) :=
  moveClause r 15737 (sparseMask 0x135051b05900596059805c405c605d805da067c0682068406aa06ac06ae06be06c0081208140818081a08260828082a082c0848084a086508be08c008c208c408ce08d208d408ec08ee0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1128 r) rfl
  let h5 := pos h (eq1130 r) rfl
  let h6 := pos h (eq1131 r) rfl
  let h7 := pos h (eq713 r) rfl
  let h8 := pos h (eq716 r) rfl
  let h9 := pos h (eq717 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq865 r) rfl
  let h16 := pos h (eq749 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq831 r) rfl
  let h21 := pos h (eq834 r) rfl
  let h22 := pos h (eq835 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq1034 r) rfl
  let h28 := pos h (eq1035 r) rfl
  let h29 := pos h (eq1037 r) rfl
  let h30 := pos h (eq1038 r) rfl
  let h31 := pos h (eq854 r) rfl
  let h32 := pos h (eq855 r) rfl
  let h33 := pos h (eq856 r) rfl
  let h34 := pos h (eq1143 r) rfl
  let h35 := pos h (eq1144 r) rfl
  let h36 := pos h (eq739 r) rfl
  let h37 := pos h (eq740 r) rfl
  fourTest r.q 5 8 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_8_7_up r 5 h4 h5 h6)
    (cut5_4_7_8p r h7 h8 h9)
    (cut5_7_z_up r 7 4 h10 h11 h12 h13)
    (cut8_5_z_up r 5 7 h14 h15)
    (cut8_4_z_up r 5 8 h16 h17)
    (cut8_7_z_up r 5 4 h18 h19)
    (cut4_5_8_7p r h20 h21 h22)
    (cut4_8_z_5p r 8 h23 h24 h25 h26)
    (cut4_7_8_up r 4 h27 h28 h29 h30)
    (cut7_5_z_up r 4 7 h31 h32 h33)
    (cut7_8_z_up r 4 5 h34 h35)
    (cut7_4_z_8p r 4 h36 h37)

theorem seed15738 (r : Model) : Yes (asgn r) (seeds 15738) :=
  moveClause r 15738 (sparseMask 0x13d051b05900592059805d805da05ec067c067e068406c006d0086508be08c008c208c408ce08d008d408f6094209440946094a0950095209540956096e0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1128 r) rfl
  let h5 := pos h (eq1129 r) rfl
  let h6 := pos h (eq1131 r) rfl
  let h7 := pos h (eq713 r) rfl
  let h8 := pos h (eq714 r) rfl
  let h9 := pos h (eq717 r) rfl
  let h10 := pos h (eq1193 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq831 r) rfl
  let h19 := pos h (eq832 r) rfl
  let h20 := pos h (eq835 r) rfl
  let h21 := pos h (eq1120 r) rfl
  let h22 := pos h (eq1121 r) rfl
  let h23 := pos h (eq1122 r) rfl
  let h24 := pos h (eq1123 r) rfl
  let h25 := pos h (eq1186 r) rfl
  let h26 := pos h (eq1187 r) rfl
  let h27 := pos h (eq1188 r) rfl
  let h28 := pos h (eq1190 r) rfl
  let h29 := pos h (eq873 r) rfl
  let h30 := pos h (eq1148 r) rfl
  let h31 := pos h (eq759 r) rfl
  fourTest r.q 5 8 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_8_9_up r 5 h4 h5 h6)
    (cut5_4_9_8p r h7 h8 h9)
    (cut5_9_z_up r 9 4 h10 h11 h12 h13)
    (cut8_5_z_9p r 5 h14)
    (cut8_4_z_up r 5 8 h15 h16)
    (cut8_9_z_up r 5 4 h17)
    (cut4_5_8_9p r h18 h19 h20)
    (cut4_8_z_5p r 8 h21 h22 h23 h24)
    (cut4_9_8_up r 4 h25 h26 h27 h28)
    (cut9_5_z_up r 4 9 h29)
    (cut9_8_z_up r 4 5 h30)
    (cut9_4_z_up r 4 8 h31)

theorem seed15739 (r : Model) : Yes (asgn r) (seeds 15739) :=
  moveClause r 15739 (sparseMask 0x141051b05900592059605d805da067c067e068206be086508be08c008c208c408ce08d008d209ac09ae09b009b409b809ba09bc09be09d00b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1128 r) rfl
  let h5 := pos h (eq1129 r) rfl
  let h6 := pos h (eq1130 r) rfl
  let h7 := pos h (eq713 r) rfl
  let h8 := pos h (eq714 r) rfl
  let h9 := pos h (eq716 r) rfl
  let h10 := pos h (eq1245 r) rfl
  let h11 := pos h (eq1246 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq749 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq1257 r) rfl
  let h18 := pos h (eq831 r) rfl
  let h19 := pos h (eq832 r) rfl
  let h20 := pos h (eq834 r) rfl
  let h21 := pos h (eq1120 r) rfl
  let h22 := pos h (eq1121 r) rfl
  let h23 := pos h (eq1122 r) rfl
  let h24 := pos h (eq1123 r) rfl
  let h25 := pos h (eq1239 r) rfl
  let h26 := pos h (eq1240 r) rfl
  let h27 := pos h (eq1241 r) rfl
  let h28 := pos h (eq1243 r) rfl
  fourTest r.q 5 8 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_8_10_up r 5 h4 h5 h6)
    (cut5_4_10_8p r h7 h8 h9)
    (cut5_10_z_up r 10 4 h10 h11 h12 h13)
    (cut8_5_z_10p r 5 h14)
    (cut8_4_z_up r 5 8 h15 h16)
    (cut8_10_z_up r 5 4 h17)
    (cut4_5_8_10p r h18 h19 h20)
    (cut4_8_z_5p r 8 h21 h22 h23 h24)
    (cut4_10_8_up r 4 h25 h26 h27 h28)
    (cut10_5_z_up r 4 10)
    (cut10_8_z_up r 4 5)
    (cut10_4_z_up r 4 8)

theorem seed15740 (r : Model) : Yes (asgn r) (seeds 15740) :=
  moveClause r 15740 (sparseMask 0x13d0694069a06c006d006f30768076e078e0790079e086508ce08d008d408de08e008e208f60901095209540956095c0960096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq1128 r) rfl
  let h5 := pos h (eq1129 r) rfl
  let h6 := pos h (eq1131 r) rfl
  let h7 := pos h (eq949 r) rfl
  let h8 := pos h (eq952 r) rfl
  let h9 := pos h (eq1194 r) rfl
  let h10 := pos h (eq1195 r) rfl
  let h11 := pos h (eq1196 r) rfl
  let h12 := pos h (eq865 r) rfl
  let h13 := pos h (eq968 r) rfl
  let h14 := pos h (eq969 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq843 r) rfl
  let h17 := pos h (eq846 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1199 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1148 r) rfl
  let h25 := pos h (eq976 r) rfl
  fourTest r.q 5 8 6 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_8_9_up r 5 h4 h5 h6)
    (cut5_6_9_8p r h7 h8)
    (cut5_9_z_6p r 9 h9 h10 h11)
    (cut8_5_z_9p r 5 h12)
    (cut8_6_z_up r 5 8 h13 h14)
    (cut8_9_z_up r 5 6 h15)
    (cut6_5_8_9p r h16 h17)
    (cut6_8_z_up r 8 5 h18 h19 h20)
    (cut6_9_8_up r 6 h21 h22)
    (cut9_5_z_up r 6 9 h23)
    (cut9_8_z_up r 6 5 h24)
    (cut9_6_z_up r 6 8 h25)

theorem seed15741 (r : Model) : Yes (asgn r) (seeds 15741) :=
  moveClause r 15741 (sparseMask 0x13106960698069a06ac06ae06be06c006ed076a076c076e077e0780078e079007bb082a082c083a083c0848084a086508d008d208d408e008e208ec08ee) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq1129 r) rfl
  let h5 := pos h (eq1130 r) rfl
  let h6 := pos h (eq1131 r) rfl
  let h7 := pos h (eq1046 r) rfl
  let h8 := pos h (eq1047 r) rfl
  let h9 := pos h (eq950 r) rfl
  let h10 := pos h (eq951 r) rfl
  let h11 := pos h (eq952 r) rfl
  let h12 := pos h (eq864 r) rfl
  let h13 := pos h (eq865 r) rfl
  let h14 := pos h (eq1061 r) rfl
  let h15 := pos h (eq1062 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq855 r) rfl
  let h19 := pos h (eq856 r) rfl
  let h20 := pos h (eq1143 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq960 r) rfl
  let h23 := pos h (eq961 r) rfl
  let h24 := pos h (eq844 r) rfl
  let h25 := pos h (eq845 r) rfl
  let h26 := pos h (eq846 r) rfl
  let h27 := pos h (eq1137 r) rfl
  let h28 := pos h (eq1138 r) rfl
  let h29 := pos h (eq1054 r) rfl
  let h30 := pos h (eq1055 r) rfl
  fourTest r.q 5 8 7 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_8_6_up r 5 h4 h5 h6)
    (cut5_7_6_8p r h7 h8)
    (cut5_6_z_7p r 6 h9 h10 h11)
    (cut8_5_z_up r 5 6 h12 h13)
    (cut8_7_z_up r 5 8 h14 h15)
    (cut8_6_z_up r 5 7 h16 h17)
    (cut7_5_8_up r 6 h18 h19)
    (cut7_8_z_up r 8 5 h20 h21)
    (cut7_6_8_up r 7 h22 h23)
    (cut6_5_7_up r 6 h24 h25 h26)
    (cut6_8_7_up r 5 h27 h28)
    (cut6_7_z_8p r 7 h29 h30)

theorem seed15742 (r : Model) : Yes (asgn r) (seeds 15742) :=
  moveClause r 15742 (sparseMask 0x14106be086508ce08d008d208f6090909500952096e098109b809ba09bc) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq1128 r) rfl
  let h5 := pos h (eq1129 r) rfl
  let h6 := pos h (eq1130 r) rfl
  let h7 := pos h (eq1193 r) rfl
  let h8 := pos h (eq1194 r) rfl
  let h9 := pos h (eq1245 r) rfl
  let h10 := pos h (eq1246 r) rfl
  let h11 := pos h (eq1247 r) rfl
  let h12 := pos h (eq864 r) rfl
  let h13 := pos h (eq1208 r) rfl
  let h14 := pos h (eq1148 r) rfl
  fourTest r.q 5 8 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_8_10_up r 5 h4 h5 h6)
    (cut5_9_10_8p r h7 h8)
    (cut5_10_z_9p r 10 h9 h10 h11)
    (cut8_5_z_10p r 5 h12)
    (cut8_9_z_up r 5 8 h13)
    (cut8_10_z_9p r 5)
    (cut9_5_z_10p r 8)
    (cut9_8_z_up r 8 5 h14)
    (cut9_10_z_up r 8 9)
    (cut10_5_z_up r 9 10)
    (cut10_8_z_up r 9 5)
    (cut10_9_z_up r 9 8)

theorem seed15743 (r : Model) : Yes (asgn r) (seeds 15743) :=
  moveClause r 15743 (sparseMask 0x13d06c0086508ce08d008d4090f095009520954097d09b809ba09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq1128 r) rfl
  let h5 := pos h (eq1129 r) rfl
  let h6 := pos h (eq1131 r) rfl
  let h7 := pos h (eq1245 r) rfl
  let h8 := pos h (eq1246 r) rfl
  let h9 := pos h (eq1193 r) rfl
  let h10 := pos h (eq1194 r) rfl
  let h11 := pos h (eq1195 r) rfl
  let h12 := pos h (eq865 r) rfl
  let h13 := pos h (eq1257 r) rfl
  fourTest r.q 5 8 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_8_9_up r 5 h4 h5 h6)
    (cut5_10_9_8p r h7 h8)
    (cut5_9_z_10p r 9 h9 h10 h11)
    (cut8_5_z_9p r 5 h12)
    (cut8_10_z_up r 5 8 h13)
    (cut8_9_z_10p r 5)
    (cut10_5_z_up r 8 9)
    (cut10_8_z_up r 8 5)
    (cut10_9_z_up r 8 10)
    (cut9_5_10_up r 9)
    (cut9_8_10_up r 5)
    (cut9_10_z_up r 10 8)

theorem seed15744 (r : Model) : Yes (asgn r) (seeds 15744) :=
  moveClause r 15744 (sparseMask 0x5b01310138013c014401600164016c01c0061206180624069406960698069a06d006ea06f006f607020768076a076c076e079e08fd09040908090c0912095209540956095c095e09600bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq1194 r) rfl
  let h5 := pos h (eq1195 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq157 r) rfl
  let h8 := pos h (eq159 r) rfl
  let h9 := pos h (eq163 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq778 r) rfl
  let h18 := pos h (eq781 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq1155 r) rfl
  let h21 := pos h (eq1157 r) rfl
  let h22 := pos h (eq1159 r) rfl
  let h23 := pos h (eq1162 r) rfl
  let h24 := pos h (eq886 r) rfl
  let h25 := pos h (eq889 r) rfl
  let h26 := pos h (eq892 r) rfl
  let h27 := pos h (eq898 r) rfl
  let h28 := pos h (eq843 r) rfl
  let h29 := pos h (eq844 r) rfl
  let h30 := pos h (eq845 r) rfl
  let h31 := pos h (eq846 r) rfl
  let h32 := pos h (eq1199 r) rfl
  let h33 := pos h (eq1200 r) rfl
  let h34 := pos h (eq1201 r) rfl
  let h35 := pos h (eq177 r) rfl
  let h36 := pos h (eq179 r) rfl
  let h37 := pos h (eq183 r) rfl
  fourTest r.q 5 9 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_6_up r 5 h4 h5 h6)
    (cut5_0_6_9p r h7 h8 h9)
    (cut5_6_z_up r 6 0 h10 h11 h12 h13)
    (cut9_5_z_up r 5 6 h14)
    (cut9_0_z_up r 5 9 h15)
    (cut9_6_z_up r 5 0 h16)
    (cut0_5_9_6p r h17 h18 h19)
    (cut0_9_z_5p r 9 h20 h21 h22 h23)
    (cut0_6_9_up r 0 h24 h25 h26 h27)
    (cut6_5_z_up r 0 6 h28 h29 h30 h31)
    (cut6_9_z_up r 0 5 h32 h33 h34)
    (cut6_0_z_9p r 0 h35 h36 h37)

theorem seed15745 (r : Model) : Yes (asgn r) (seeds 15745) :=
  moveClause r 15745 (sparseMask 0x5b013401380139014401aa01c0060c0612062406be06c006d00868086c0870087c08ce08d008d208d408f608fd09040908090c0912095009520956096e0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq155 r) rfl
  let h8 := pos h (eq157 r) rfl
  let h9 := pos h (eq163 r) rfl
  let h10 := pos h (eq1128 r) rfl
  let h11 := pos h (eq1129 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq225 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq775 r) rfl
  let h18 := pos h (eq778 r) rfl
  let h19 := pos h (eq787 r) rfl
  let h20 := pos h (eq1155 r) rfl
  let h21 := pos h (eq1157 r) rfl
  let h22 := pos h (eq1159 r) rfl
  let h23 := pos h (eq1162 r) rfl
  let h24 := pos h (eq1077 r) rfl
  let h25 := pos h (eq1079 r) rfl
  let h26 := pos h (eq1081 r) rfl
  let h27 := pos h (eq1087 r) rfl
  let h28 := pos h (eq864 r) rfl
  let h29 := pos h (eq865 r) rfl
  let h30 := pos h (eq1208 r) rfl
  let h31 := pos h (eq214 r) rfl
  fourTest r.q 5 9 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_8_up r 5 h4 h5 h6)
    (cut5_0_8_9p r h7 h8 h9)
    (cut5_8_z_up r 8 0 h10 h11 h12 h13)
    (cut9_5_z_up r 5 8 h14)
    (cut9_0_z_up r 5 9 h15)
    (cut9_8_z_up r 5 0 h16)
    (cut0_5_9_8p r h17 h18 h19)
    (cut0_9_z_5p r 9 h20 h21 h22 h23)
    (cut0_8_9_up r 0 h24 h25 h26 h27)
    (cut8_5_z_up r 0 8 h28 h29)
    (cut8_9_z_up r 0 5 h30)
    (cut8_0_z_9p r 0 h31)

theorem seed15746 (r : Model) : Yes (asgn r) (seeds 15746) :=
  moveClause r 15746 (sparseMask 0x5b01340138013c014101c0060c0612061808fd09040908090c091209500952095409740978097c098009b809ba09bc09be0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1195 r) rfl
  let h7 := pos h (eq155 r) rfl
  let h8 := pos h (eq157 r) rfl
  let h9 := pos h (eq159 r) rfl
  let h10 := pos h (eq1245 r) rfl
  let h11 := pos h (eq1246 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq225 r) rfl
  let h15 := pos h (eq775 r) rfl
  let h16 := pos h (eq778 r) rfl
  let h17 := pos h (eq781 r) rfl
  let h18 := pos h (eq1155 r) rfl
  let h19 := pos h (eq1157 r) rfl
  let h20 := pos h (eq1159 r) rfl
  let h21 := pos h (eq1162 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  fourTest r.q 5 9 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_10_up r 5 h4 h5 h6)
    (cut5_0_10_9p r h7 h8 h9)
    (cut5_10_z_up r 10 0 h10 h11 h12 h13)
    (cut9_5_z_10p r 5)
    (cut9_0_z_up r 5 9 h14)
    (cut9_10_z_up r 5 0)
    (cut0_5_9_10p r h15 h16 h17)
    (cut0_9_z_5p r 9 h18 h19 h20 h21)
    (cut0_10_9_up r 0 h22 h23 h24 h25)
    (cut10_5_z_up r 0 10)
    (cut10_9_z_up r 0 5)
    (cut10_0_z_up r 0 9)

theorem seed15747 (r : Model) : Yes (asgn r) (seeds 15747) :=
  moveClause r 15747 (sparseMask 0x13101f7027a027c028002920294029802d406360638063c069406960698069a06d007100712071407180768076a076c076e079e08fd091a091c091e0920095209540956095c095e09600a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq1194 r) rfl
  let h5 := pos h (eq1195 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq318 r) rfl
  let h8 := pos h (eq319 r) rfl
  let h9 := pos h (eq321 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq363 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq796 r) rfl
  let h18 := pos h (eq797 r) rfl
  let h19 := pos h (eq799 r) rfl
  let h20 := pos h (eq1166 r) rfl
  let h21 := pos h (eq1167 r) rfl
  let h22 := pos h (eq1168 r) rfl
  let h23 := pos h (eq1169 r) rfl
  let h24 := pos h (eq905 r) rfl
  let h25 := pos h (eq906 r) rfl
  let h26 := pos h (eq907 r) rfl
  let h27 := pos h (eq909 r) rfl
  let h28 := pos h (eq843 r) rfl
  let h29 := pos h (eq844 r) rfl
  let h30 := pos h (eq845 r) rfl
  let h31 := pos h (eq846 r) rfl
  let h32 := pos h (eq1199 r) rfl
  let h33 := pos h (eq1200 r) rfl
  let h34 := pos h (eq1201 r) rfl
  let h35 := pos h (eq330 r) rfl
  let h36 := pos h (eq331 r) rfl
  let h37 := pos h (eq333 r) rfl
  fourTest r.q 5 9 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_6_up r 5 h4 h5 h6)
    (cut5_1_6_9p r h7 h8 h9)
    (cut5_6_z_up r 6 1 h10 h11 h12 h13)
    (cut9_5_z_up r 5 6 h14)
    (cut9_1_z_up r 5 9 h15)
    (cut9_6_z_up r 5 1 h16)
    (cut1_5_9_6p r h17 h18 h19)
    (cut1_9_z_5p r 9 h20 h21 h22 h23)
    (cut1_6_9_up r 1 h24 h25 h26 h27)
    (cut6_5_z_up r 1 6 h28 h29 h30 h31)
    (cut6_9_z_up r 1 5 h32 h33 h34)
    (cut6_1_z_9p r 1 h35 h36 h37)

theorem seed15748 (r : Model) : Yes (asgn r) (seeds 15748) :=
  moveClause r 15748 (sparseMask 0x131030b0388038a038e03a003a203a603e2064e06500654069406960698069a06d007260728072a072e0768076a076c076e079e08fd0928092a092c092e095209540956095c095e09600a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq1194 r) rfl
  let h5 := pos h (eq1195 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq453 r) rfl
  let h8 := pos h (eq454 r) rfl
  let h9 := pos h (eq456 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq808 r) rfl
  let h18 := pos h (eq809 r) rfl
  let h19 := pos h (eq811 r) rfl
  let h20 := pos h (eq1173 r) rfl
  let h21 := pos h (eq1174 r) rfl
  let h22 := pos h (eq1175 r) rfl
  let h23 := pos h (eq1176 r) rfl
  let h24 := pos h (eq916 r) rfl
  let h25 := pos h (eq917 r) rfl
  let h26 := pos h (eq918 r) rfl
  let h27 := pos h (eq920 r) rfl
  let h28 := pos h (eq843 r) rfl
  let h29 := pos h (eq844 r) rfl
  let h30 := pos h (eq845 r) rfl
  let h31 := pos h (eq846 r) rfl
  let h32 := pos h (eq1199 r) rfl
  let h33 := pos h (eq1200 r) rfl
  let h34 := pos h (eq1201 r) rfl
  let h35 := pos h (eq465 r) rfl
  let h36 := pos h (eq466 r) rfl
  let h37 := pos h (eq468 r) rfl
  fourTest r.q 5 9 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_6_up r 5 h4 h5 h6)
    (cut5_2_6_9p r h7 h8 h9)
    (cut5_6_z_up r 6 2 h10 h11 h12 h13)
    (cut9_5_z_up r 5 6 h14)
    (cut9_2_z_up r 5 9 h15)
    (cut9_6_z_up r 5 2 h16)
    (cut2_5_9_6p r h17 h18 h19)
    (cut2_9_z_5p r 9 h20 h21 h22 h23)
    (cut2_6_9_up r 2 h24 h25 h26 h27)
    (cut6_5_z_up r 2 6 h28 h29 h30 h31)
    (cut6_9_z_up r 2 5 h32 h33 h34)
    (cut6_2_z_9p r 2 h35 h36 h37)

theorem seed15749 (r : Model) : Yes (asgn r) (seeds 15749) :=
  moveClause r 15749 (sparseMask 0x135030b0386038a038e03b803bc03e2064c0650065406aa06ac06ae06d007ea07ec07ee07f208260828082a082c085608fd0928092a092c092e095009540956096609680aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1195 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq452 r) rfl
  let h8 := pos h (eq454 r) rfl
  let h9 := pos h (eq456 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq498 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq807 r) rfl
  let h18 := pos h (eq809 r) rfl
  let h19 := pos h (eq811 r) rfl
  let h20 := pos h (eq1173 r) rfl
  let h21 := pos h (eq1174 r) rfl
  let h22 := pos h (eq1175 r) rfl
  let h23 := pos h (eq1176 r) rfl
  let h24 := pos h (eq1014 r) rfl
  let h25 := pos h (eq1015 r) rfl
  let h26 := pos h (eq1016 r) rfl
  let h27 := pos h (eq1018 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq856 r) rfl
  let h31 := pos h (eq1204 r) rfl
  let h32 := pos h (eq1205 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq479 r) rfl
  fourTest r.q 5 9 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_7_up r 5 h4 h5 h6)
    (cut5_2_7_9p r h7 h8 h9)
    (cut5_7_z_up r 7 2 h10 h11 h12 h13)
    (cut9_5_z_up r 5 7 h14)
    (cut9_2_z_up r 5 9 h15)
    (cut9_7_z_up r 5 2 h16)
    (cut2_5_9_7p r h17 h18 h19)
    (cut2_9_z_5p r 9 h20 h21 h22 h23)
    (cut2_7_9_up r 2 h24 h25 h26 h27)
    (cut7_5_z_up r 2 7 h28 h29 h30)
    (cut7_9_z_up r 2 5 h31 h32)
    (cut7_2_z_9p r 2 h33 h34)

theorem seed15750 (r : Model) : Yes (asgn r) (seeds 15750) :=
  moveClause r 15750 (sparseMask 0x141030b03860388038a03e2064c064e065008fd0928092a092c092e095009520954099409960998099a09b809ba09bc09be0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1195 r) rfl
  let h7 := pos h (eq452 r) rfl
  let h8 := pos h (eq453 r) rfl
  let h9 := pos h (eq454 r) rfl
  let h10 := pos h (eq1245 r) rfl
  let h11 := pos h (eq1246 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq807 r) rfl
  let h16 := pos h (eq808 r) rfl
  let h17 := pos h (eq809 r) rfl
  let h18 := pos h (eq1173 r) rfl
  let h19 := pos h (eq1174 r) rfl
  let h20 := pos h (eq1175 r) rfl
  let h21 := pos h (eq1176 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  fourTest r.q 5 9 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_10_up r 5 h4 h5 h6)
    (cut5_2_10_9p r h7 h8 h9)
    (cut5_10_z_up r 10 2 h10 h11 h12 h13)
    (cut9_5_z_10p r 5)
    (cut9_2_z_up r 5 9 h14)
    (cut9_10_z_up r 5 2)
    (cut2_5_9_10p r h15 h16 h17)
    (cut2_9_z_5p r 9 h18 h19 h20 h21)
    (cut2_10_9_up r 2 h22 h23 h24 h25)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut10_2_z_up r 2 9)

theorem seed15751 (r : Model) : Yes (asgn r) (seeds 15751) :=
  moveClause r 15751 (sparseMask 0x131041904900492049604a804aa04ae04ea06660668066c069406960698069a06d0073c073e074007440768076a076c076e079e08fd09360938093a093c095209540956095c095e09600af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1194 r) rfl
  let h5 := pos h (eq1195 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq585 r) rfl
  let h8 := pos h (eq586 r) rfl
  let h9 := pos h (eq588 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq820 r) rfl
  let h18 := pos h (eq821 r) rfl
  let h19 := pos h (eq823 r) rfl
  let h20 := pos h (eq1180 r) rfl
  let h21 := pos h (eq1181 r) rfl
  let h22 := pos h (eq1182 r) rfl
  let h23 := pos h (eq1183 r) rfl
  let h24 := pos h (eq927 r) rfl
  let h25 := pos h (eq928 r) rfl
  let h26 := pos h (eq929 r) rfl
  let h27 := pos h (eq931 r) rfl
  let h28 := pos h (eq843 r) rfl
  let h29 := pos h (eq844 r) rfl
  let h30 := pos h (eq845 r) rfl
  let h31 := pos h (eq846 r) rfl
  let h32 := pos h (eq1199 r) rfl
  let h33 := pos h (eq1200 r) rfl
  let h34 := pos h (eq1201 r) rfl
  let h35 := pos h (eq597 r) rfl
  let h36 := pos h (eq598 r) rfl
  let h37 := pos h (eq600 r) rfl
  fourTest r.q 5 9 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_6_up r 5 h4 h5 h6)
    (cut5_3_6_9p r h7 h8 h9)
    (cut5_6_z_up r 6 3 h10 h11 h12 h13)
    (cut9_5_z_up r 5 6 h14)
    (cut9_3_z_up r 5 9 h15)
    (cut9_6_z_up r 5 3 h16)
    (cut3_5_9_6p r h17 h18 h19)
    (cut3_9_z_5p r 9 h20 h21 h22 h23)
    (cut3_6_9_up r 3 h24 h25 h26 h27)
    (cut6_5_z_up r 3 6 h28 h29 h30 h31)
    (cut6_9_z_up r 3 5 h32 h33 h34)
    (cut6_3_z_9p r 3 h35 h36 h37)

theorem seed15752 (r : Model) : Yes (asgn r) (seeds 15752) :=
  moveClause r 15752 (sparseMask 0x1350419048e0492049604c004c404ea06640668066c06aa06ac06ae06d007fe08000802080608260828082a082c085608fd09360938093a093c095009540956096609680b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1195 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq584 r) rfl
  let h8 := pos h (eq586 r) rfl
  let h9 := pos h (eq588 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq819 r) rfl
  let h18 := pos h (eq821 r) rfl
  let h19 := pos h (eq823 r) rfl
  let h20 := pos h (eq1180 r) rfl
  let h21 := pos h (eq1181 r) rfl
  let h22 := pos h (eq1182 r) rfl
  let h23 := pos h (eq1183 r) rfl
  let h24 := pos h (eq1024 r) rfl
  let h25 := pos h (eq1025 r) rfl
  let h26 := pos h (eq1026 r) rfl
  let h27 := pos h (eq1028 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq856 r) rfl
  let h31 := pos h (eq1204 r) rfl
  let h32 := pos h (eq1205 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq611 r) rfl
  fourTest r.q 5 9 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_7_up r 5 h4 h5 h6)
    (cut5_3_7_9p r h7 h8 h9)
    (cut5_7_z_up r 7 3 h10 h11 h12 h13)
    (cut9_5_z_up r 5 7 h14)
    (cut9_3_z_up r 5 9 h15)
    (cut9_7_z_up r 5 3 h16)
    (cut3_5_9_7p r h17 h18 h19)
    (cut3_9_z_5p r 9 h20 h21 h22 h23)
    (cut3_7_9_up r 3 h24 h25 h26 h27)
    (cut7_5_z_up r 3 7 h28 h29 h30)
    (cut7_9_z_up r 3 5 h31 h32)
    (cut7_3_z_9p r 3 h33 h34)

theorem seed15753 (r : Model) : Yes (asgn r) (seeds 15753) :=
  moveClause r 15753 (sparseMask 0x1410419048e0490049204ea06640666066808fd09360938093a093c09500952095409a009a209a409a609b809ba09bc09be0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq526 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1195 r) rfl
  let h7 := pos h (eq584 r) rfl
  let h8 := pos h (eq585 r) rfl
  let h9 := pos h (eq586 r) rfl
  let h10 := pos h (eq1245 r) rfl
  let h11 := pos h (eq1246 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq630 r) rfl
  let h15 := pos h (eq819 r) rfl
  let h16 := pos h (eq820 r) rfl
  let h17 := pos h (eq821 r) rfl
  let h18 := pos h (eq1180 r) rfl
  let h19 := pos h (eq1181 r) rfl
  let h20 := pos h (eq1182 r) rfl
  let h21 := pos h (eq1183 r) rfl
  let h22 := pos h (eq1233 r) rfl
  let h23 := pos h (eq1234 r) rfl
  let h24 := pos h (eq1235 r) rfl
  let h25 := pos h (eq1236 r) rfl
  fourTest r.q 5 9 3 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_10_up r 5 h4 h5 h6)
    (cut5_3_10_9p r h7 h8 h9)
    (cut5_10_z_up r 10 3 h10 h11 h12 h13)
    (cut9_5_z_10p r 5)
    (cut9_3_z_up r 5 9 h14)
    (cut9_10_z_up r 5 3)
    (cut3_5_9_10p r h15 h16 h17)
    (cut3_9_z_5p r 9 h18 h19 h20 h21)
    (cut3_10_9_up r 3 h22 h23 h24 h25)
    (cut10_5_z_up r 3 10)
    (cut10_9_z_up r 3 5)
    (cut10_3_z_up r 3 9)

theorem seed15754 (r : Model) : Yes (asgn r) (seeds 15754) :=
  moveClause r 15754 (sparseMask 0x131052105920594059805aa05ac05b005ec067e06800684069406960698069a06d0075207540756075a0768076a076c076e079e08fd094409460948094a095209540956095c095e09600b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq1194 r) rfl
  let h5 := pos h (eq1195 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq714 r) rfl
  let h8 := pos h (eq715 r) rfl
  let h9 := pos h (eq717 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq832 r) rfl
  let h18 := pos h (eq833 r) rfl
  let h19 := pos h (eq835 r) rfl
  let h20 := pos h (eq1187 r) rfl
  let h21 := pos h (eq1188 r) rfl
  let h22 := pos h (eq1189 r) rfl
  let h23 := pos h (eq1190 r) rfl
  let h24 := pos h (eq938 r) rfl
  let h25 := pos h (eq939 r) rfl
  let h26 := pos h (eq940 r) rfl
  let h27 := pos h (eq942 r) rfl
  let h28 := pos h (eq843 r) rfl
  let h29 := pos h (eq844 r) rfl
  let h30 := pos h (eq845 r) rfl
  let h31 := pos h (eq846 r) rfl
  let h32 := pos h (eq1199 r) rfl
  let h33 := pos h (eq1200 r) rfl
  let h34 := pos h (eq1201 r) rfl
  let h35 := pos h (eq726 r) rfl
  let h36 := pos h (eq727 r) rfl
  let h37 := pos h (eq729 r) rfl
  fourTest r.q 5 9 4 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_6_up r 5 h4 h5 h6)
    (cut5_4_6_9p r h7 h8 h9)
    (cut5_6_z_up r 6 4 h10 h11 h12 h13)
    (cut9_5_z_up r 5 6 h14)
    (cut9_4_z_up r 5 9 h15)
    (cut9_6_z_up r 5 4 h16)
    (cut4_5_9_6p r h17 h18 h19)
    (cut4_9_z_5p r 9 h20 h21 h22 h23)
    (cut4_6_9_up r 4 h24 h25 h26 h27)
    (cut6_5_z_up r 4 6 h28 h29 h30 h31)
    (cut6_9_z_up r 4 5 h32 h33 h34)
    (cut6_4_z_9p r 4 h35 h36 h37)

theorem seed15755 (r : Model) : Yes (asgn r) (seeds 15755) :=
  moveClause r 15755 (sparseMask 0x135052105900594059805c205c605ec067c0680068406aa06ac06ae06d0081208140816081a08260828082a082c085608fd094409460948094a095009540956096609680b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1195 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq713 r) rfl
  let h8 := pos h (eq715 r) rfl
  let h9 := pos h (eq717 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq831 r) rfl
  let h18 := pos h (eq833 r) rfl
  let h19 := pos h (eq835 r) rfl
  let h20 := pos h (eq1187 r) rfl
  let h21 := pos h (eq1188 r) rfl
  let h22 := pos h (eq1189 r) rfl
  let h23 := pos h (eq1190 r) rfl
  let h24 := pos h (eq1034 r) rfl
  let h25 := pos h (eq1035 r) rfl
  let h26 := pos h (eq1036 r) rfl
  let h27 := pos h (eq1038 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq856 r) rfl
  let h31 := pos h (eq1204 r) rfl
  let h32 := pos h (eq1205 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq740 r) rfl
  fourTest r.q 5 9 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_7_up r 5 h4 h5 h6)
    (cut5_4_7_9p r h7 h8 h9)
    (cut5_7_z_up r 7 4 h10 h11 h12 h13)
    (cut9_5_z_up r 5 7 h14)
    (cut9_4_z_up r 5 9 h15)
    (cut9_7_z_up r 5 4 h16)
    (cut4_5_9_7p r h17 h18 h19)
    (cut4_9_z_5p r 9 h20 h21 h22 h23)
    (cut4_7_9_up r 4 h24 h25 h26 h27)
    (cut7_5_z_up r 4 7 h28 h29 h30)
    (cut7_9_z_up r 4 5 h31 h32)
    (cut7_4_z_9p r 4 h33 h34)

theorem seed15756 (r : Model) : Yes (asgn r) (seeds 15756) :=
  moveClause r 15756 (sparseMask 0x139052105900592059805da05ec067c067e068406be06c006d008bc08be08c008c408ce08d008d208d408f608fd094409460948094a095009520956096e0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq713 r) rfl
  let h8 := pos h (eq714 r) rfl
  let h9 := pos h (eq717 r) rfl
  let h10 := pos h (eq1128 r) rfl
  let h11 := pos h (eq1129 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq831 r) rfl
  let h18 := pos h (eq832 r) rfl
  let h19 := pos h (eq835 r) rfl
  let h20 := pos h (eq1187 r) rfl
  let h21 := pos h (eq1188 r) rfl
  let h22 := pos h (eq1189 r) rfl
  let h23 := pos h (eq1190 r) rfl
  let h24 := pos h (eq1119 r) rfl
  let h25 := pos h (eq1120 r) rfl
  let h26 := pos h (eq1121 r) rfl
  let h27 := pos h (eq1123 r) rfl
  let h28 := pos h (eq864 r) rfl
  let h29 := pos h (eq865 r) rfl
  let h30 := pos h (eq1208 r) rfl
  let h31 := pos h (eq750 r) rfl
  fourTest r.q 5 9 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_8_up r 5 h4 h5 h6)
    (cut5_4_8_9p r h7 h8 h9)
    (cut5_8_z_up r 8 4 h10 h11 h12 h13)
    (cut9_5_z_up r 5 8 h14)
    (cut9_4_z_up r 5 9 h15)
    (cut9_8_z_up r 5 4 h16)
    (cut4_5_9_8p r h17 h18 h19)
    (cut4_9_z_5p r 9 h20 h21 h22 h23)
    (cut4_8_9_up r 4 h24 h25 h26 h27)
    (cut8_5_z_up r 4 8 h28 h29)
    (cut8_9_z_up r 4 5 h30)
    (cut8_4_z_9p r 4 h31)

theorem seed15757 (r : Model) : Yes (asgn r) (seeds 15757) :=
  moveClause r 15757 (sparseMask 0x141052105900592059405ec067c067e068008fd094409460948094a09500952095409ac09ae09b009b209b809ba09bc09be0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1195 r) rfl
  let h7 := pos h (eq713 r) rfl
  let h8 := pos h (eq714 r) rfl
  let h9 := pos h (eq715 r) rfl
  let h10 := pos h (eq1245 r) rfl
  let h11 := pos h (eq1246 r) rfl
  let h12 := pos h (eq1247 r) rfl
  let h13 := pos h (eq1248 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq831 r) rfl
  let h16 := pos h (eq832 r) rfl
  let h17 := pos h (eq833 r) rfl
  let h18 := pos h (eq1187 r) rfl
  let h19 := pos h (eq1188 r) rfl
  let h20 := pos h (eq1189 r) rfl
  let h21 := pos h (eq1190 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  fourTest r.q 5 9 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_10_up r 5 h4 h5 h6)
    (cut5_4_10_9p r h7 h8 h9)
    (cut5_10_z_up r 10 4 h10 h11 h12 h13)
    (cut9_5_z_10p r 5)
    (cut9_4_z_up r 5 9 h14)
    (cut9_10_z_up r 5 4)
    (cut4_5_9_10p r h15 h16 h17)
    (cut4_9_z_5p r 9 h18 h19 h20 h21)
    (cut4_10_9_up r 4 h22 h23 h24 h25)
    (cut10_5_z_up r 4 10)
    (cut10_9_z_up r 4 5)
    (cut10_4_z_up r 4 9)

theorem seed15758 (r : Model) : Yes (asgn r) (seeds 15758) :=
  moveClause r 15758 (sparseMask 0x1410694069606f90768076a079e08fd095009520954095c095e0960097509ba09bc09be09c209c4) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1195 r) rfl
  let h7 := pos h (eq949 r) rfl
  let h8 := pos h (eq950 r) rfl
  let h9 := pos h (eq1246 r) rfl
  let h10 := pos h (eq1247 r) rfl
  let h11 := pos h (eq1248 r) rfl
  let h12 := pos h (eq976 r) rfl
  let h13 := pos h (eq843 r) rfl
  let h14 := pos h (eq844 r) rfl
  let h15 := pos h (eq1199 r) rfl
  let h16 := pos h (eq1200 r) rfl
  let h17 := pos h (eq1201 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  fourTest r.q 5 9 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_10_up r 5 h4 h5 h6)
    (cut5_6_10_9p r h7 h8)
    (cut5_10_z_6p r 10 h9 h10 h11)
    (cut9_5_z_10p r 5)
    (cut9_6_z_up r 5 9 h12)
    (cut9_10_z_up r 5 6)
    (cut6_5_9_10p r h13 h14)
    (cut6_9_z_up r 9 5 h15 h16 h17)
    (cut6_10_9_up r 6 h18 h19)
    (cut10_5_z_up r 6 10)
    (cut10_9_z_up r 6 5)
    (cut10_6_z_up r 6 9)

theorem seed15759 (r : Model) : Yes (asgn r) (seeds 15759) :=
  moveClause r 15759 (sparseMask 0x13106960698069a06aa06ae06d006ed076a076c076e077c0780079e07c10828082c0838083c085608fd095209540956095e096009660968) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq1194 r) rfl
  let h5 := pos h (eq1195 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq1045 r) rfl
  let h8 := pos h (eq1047 r) rfl
  let h9 := pos h (eq950 r) rfl
  let h10 := pos h (eq951 r) rfl
  let h11 := pos h (eq952 r) rfl
  let h12 := pos h (eq873 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq854 r) rfl
  let h16 := pos h (eq856 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1205 r) rfl
  let h19 := pos h (eq959 r) rfl
  let h20 := pos h (eq961 r) rfl
  let h21 := pos h (eq844 r) rfl
  let h22 := pos h (eq845 r) rfl
  let h23 := pos h (eq846 r) rfl
  let h24 := pos h (eq1200 r) rfl
  let h25 := pos h (eq1201 r) rfl
  let h26 := pos h (eq1053 r) rfl
  let h27 := pos h (eq1055 r) rfl
  fourTest r.q 5 9 7 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_9_6_up r 5 h4 h5 h6)
    (cut5_7_6_9p r h7 h8)
    (cut5_6_z_7p r 6 h9 h10 h11)
    (cut9_5_z_up r 5 6 h12)
    (cut9_7_z_up r 5 9 h13)
    (cut9_6_z_up r 5 7 h14)
    (cut7_5_9_up r 6 h15 h16)
    (cut7_9_z_up r 9 5 h17 h18)
    (cut7_6_9_up r 7 h19 h20)
    (cut6_5_7_up r 6 h21 h22 h23)
    (cut6_9_7_up r 5 h24 h25)
    (cut6_7_z_9p r 7 h26 h27)

theorem seed15760 (r : Model) : Yes (asgn r) (seeds 15760) :=
  moveClause r 15760 (sparseMask 0x13906ae06be06c006d007c10826082c084a0856086d08ce08d208d408ee08f608fd09500952095609660968096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq1044 r) rfl
  let h8 := pos h (eq1047 r) rfl
  let h9 := pos h (eq1128 r) rfl
  let h10 := pos h (eq1130 r) rfl
  let h11 := pos h (eq1131 r) rfl
  let h12 := pos h (eq873 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq856 r) rfl
  let h16 := pos h (eq1204 r) rfl
  let h17 := pos h (eq1205 r) rfl
  let h18 := pos h (eq1144 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq1208 r) rfl
  let h22 := pos h (eq1062 r) rfl
  fourTest r.q 5 9 7 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_8_up r 5 h4 h5 h6)
    (cut5_7_8_9p r h7 h8)
    (cut5_8_z_7p r 8 h9 h10 h11)
    (cut9_5_z_up r 5 8 h12)
    (cut9_7_z_up r 5 9 h13)
    (cut9_8_z_up r 5 7 h14)
    (cut7_5_9_8p r h15)
    (cut7_9_z_up r 9 5 h16 h17)
    (cut7_8_9_up r 7 h18)
    (cut8_5_z_up r 7 8 h19 h20)
    (cut8_9_z_up r 7 5 h21)
    (cut8_7_z_9p r 7 h22)

theorem seed15761 (r : Model) : Yes (asgn r) (seeds 15761) :=
  moveClause r 15761 (sparseMask 0x13506ac06ae06c006d007bb0826082a082c084a0856087308ce08d408ee08f608fd0950095409560968096e) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1195 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1131 r) rfl
  let h9 := pos h (eq1044 r) rfl
  let h10 := pos h (eq1046 r) rfl
  let h11 := pos h (eq1047 r) rfl
  let h12 := pos h (eq873 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1068 r) rfl
  let h15 := pos h (eq865 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1062 r) rfl
  let h18 := pos h (eq855 r) rfl
  let h19 := pos h (eq856 r) rfl
  let h20 := pos h (eq1205 r) rfl
  let h21 := pos h (eq1144 r) rfl
  fourTest r.q 5 9 8 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_9_7_up r 5 h4 h5 h6)
    (cut5_8_7_9p r h7 h8)
    (cut5_7_z_8p r 7 h9 h10 h11)
    (cut9_5_z_up r 5 7 h12)
    (cut9_8_z_up r 5 9 h13)
    (cut9_7_z_up r 5 8 h14)
    (cut8_5_9_up r 7 h15)
    (cut8_9_z_up r 9 5 h16)
    (cut8_7_9_up r 8 h17)
    (cut7_5_8_up r 7 h18 h19)
    (cut7_9_8_up r 5 h20)
    (cut7_8_z_9p r 8 h21)

theorem seed15762 (r : Model) : Yes (asgn r) (seeds 15762) :=
  moveClause r 15762 (sparseMask 0x141087308ce08d008f608fd095009520954096e097d09b809ba09be) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1195 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1245 r) rfl
  let h10 := pos h (eq1246 r) rfl
  let h11 := pos h (eq1248 r) rfl
  let h12 := pos h (eq1148 r) rfl
  let h13 := pos h (eq1208 r) rfl
  fourTest r.q 5 9 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_9_10_up r 5 h4 h5 h6)
    (cut5_8_10_9p r h7 h8)
    (cut5_10_z_8p r 10 h9 h10 h11)
    (cut9_5_z_10p r 5)
    (cut9_8_z_up r 5 9 h12)
    (cut9_10_z_up r 5 8)
    (cut8_5_9_10p r )
    (cut8_9_z_up r 9 5 h13)
    (cut8_10_9_up r 8)
    (cut10_5_z_up r 8 10)
    (cut10_9_z_up r 8 5)
    (cut10_8_z_up r 8 9)

theorem seed15763 (r : Model) : Yes (asgn r) (seeds 15763) :=
  moveClause r 15763 (sparseMask 0x13106940696069806d006ff0768076a076c08fd095209540956095c095e098109ba09bc09c209c4) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq1194 r) rfl
  let h5 := pos h (eq1195 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq1246 r) rfl
  let h8 := pos h (eq1247 r) rfl
  let h9 := pos h (eq949 r) rfl
  let h10 := pos h (eq950 r) rfl
  let h11 := pos h (eq951 r) rfl
  let h12 := pos h (eq873 r) rfl
  let h13 := pos h (eq843 r) rfl
  let h14 := pos h (eq844 r) rfl
  let h15 := pos h (eq845 r) rfl
  let h16 := pos h (eq1199 r) rfl
  let h17 := pos h (eq1200 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  fourTest r.q 5 9 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_9_6_up r 5 h4 h5 h6)
    (cut5_10_6_9p r h7 h8)
    (cut5_6_z_10p r 6 h9 h10 h11)
    (cut9_5_z_up r 5 6 h12)
    (cut9_10_z_up r 5 9)
    (cut9_6_z_10p r 5)
    (cut10_5_z_up r 9 6)
    (cut10_9_z_up r 9 5)
    (cut10_6_z_up r 9 10)
    (cut6_5_10_up r 6 h13 h14 h15)
    (cut6_9_10_up r 5 h16 h17)
    (cut6_10_z_9p r 10 h18 h19)

theorem seed15764 (r : Model) : Yes (asgn r) (seeds 15764) :=
  moveClause r 15764 (sparseMask 0x13506aa06ac06d007c708260828082a08fd0950095409560966098109b809bc09ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1195 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq1245 r) rfl
  let h8 := pos h (eq1247 r) rfl
  let h9 := pos h (eq1044 r) rfl
  let h10 := pos h (eq1045 r) rfl
  let h11 := pos h (eq1046 r) rfl
  let h12 := pos h (eq873 r) rfl
  let h13 := pos h (eq854 r) rfl
  let h14 := pos h (eq855 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fourTest r.q 5 9 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_9_7_up r 5 h4 h5 h6)
    (cut5_10_7_9p r h7 h8)
    (cut5_7_z_10p r 7 h9 h10 h11)
    (cut9_5_z_up r 5 7 h12)
    (cut9_10_z_up r 5 9)
    (cut9_7_z_10p r 5)
    (cut10_5_z_up r 9 7)
    (cut10_9_z_up r 9 5)
    (cut10_7_z_up r 9 10)
    (cut7_5_10_up r 7 h13 h14)
    (cut7_9_10_up r 5 h15)
    (cut7_10_z_9p r 10 h16)

theorem seed15765 (r : Model) : Yes (asgn r) (seeds 15765) :=
  moveClause r 15765 (sparseMask 0x13906be06d0087908ce08d008d208fd095009520956098109b809ba) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq1193 r) rfl
  let h5 := pos h (eq1194 r) rfl
  let h6 := pos h (eq1196 r) rfl
  let h7 := pos h (eq1245 r) rfl
  let h8 := pos h (eq1246 r) rfl
  let h9 := pos h (eq1128 r) rfl
  let h10 := pos h (eq1129 r) rfl
  let h11 := pos h (eq1130 r) rfl
  let h12 := pos h (eq873 r) rfl
  let h13 := pos h (eq864 r) rfl
  fourTest r.q 5 9 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_9_8_up r 5 h4 h5 h6)
    (cut5_10_8_9p r h7 h8)
    (cut5_8_z_10p r 8 h9 h10 h11)
    (cut9_5_z_up r 5 8 h12)
    (cut9_10_z_up r 5 9)
    (cut9_8_z_10p r 5)
    (cut10_5_z_up r 9 8)
    (cut10_9_z_up r 9 5)
    (cut10_8_z_up r 9 10)
    (cut8_5_10_up r 8 h13)
    (cut8_9_10_up r 5)
    (cut8_10_z_9p r 10)

theorem seed15766 (r : Model) : Yes (asgn r) (seeds 15766) :=
  moveClause r 15766 (sparseMask 0x6501340138013c013d060c0612061806d0090009040908090c095009520954095609710978097c0980098409b809ba09bc0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1245 r) rfl
  let h5 := pos h (eq1246 r) rfl
  let h6 := pos h (eq1247 r) rfl
  let h7 := pos h (eq155 r) rfl
  let h8 := pos h (eq157 r) rfl
  let h9 := pos h (eq159 r) rfl
  let h10 := pos h (eq1193 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq775 r) rfl
  let h15 := pos h (eq778 r) rfl
  let h16 := pos h (eq781 r) rfl
  let h17 := pos h (eq1213 r) rfl
  let h18 := pos h (eq1215 r) rfl
  let h19 := pos h (eq1217 r) rfl
  let h20 := pos h (eq1219 r) rfl
  let h21 := pos h (eq1153 r) rfl
  let h22 := pos h (eq1155 r) rfl
  let h23 := pos h (eq1157 r) rfl
  let h24 := pos h (eq1159 r) rfl
  let h25 := pos h (eq873 r) rfl
  fourTest r.q 5 10 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_9_up r 5 h4 h5 h6)
    (cut5_0_9_10p r h7 h8 h9)
    (cut5_9_z_up r 9 0 h10 h11 h12 h13)
    (cut10_5_z_up r 5 9)
    (cut10_0_z_up r 5 10)
    (cut10_9_z_up r 5 0)
    (cut0_5_10_9p r h14 h15 h16)
    (cut0_10_z_5p r 10 h17 h18 h19 h20)
    (cut0_9_10_up r 0 h21 h22 h23 h24)
    (cut9_5_z_up r 0 9 h25)
    (cut9_10_z_up r 0 5)
    (cut9_0_z_10p r 0)

theorem seed15767 (r : Model) : Yes (asgn r) (seeds 15767) :=
  moveClause r 15767 (sparseMask 0x13101fd027a027c027e02920294029606360638063a069406960698069a07100712071407160768076a076c076e0971098a098c098e099009ba09bc09be09c209c409c60a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq1246 r) rfl
  let h5 := pos h (eq1247 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq318 r) rfl
  let h8 := pos h (eq319 r) rfl
  let h9 := pos h (eq320 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq796 r) rfl
  let h15 := pos h (eq797 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq1222 r) rfl
  let h18 := pos h (eq1223 r) rfl
  let h19 := pos h (eq1224 r) rfl
  let h20 := pos h (eq1225 r) rfl
  let h21 := pos h (eq905 r) rfl
  let h22 := pos h (eq906 r) rfl
  let h23 := pos h (eq907 r) rfl
  let h24 := pos h (eq908 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq846 r) rfl
  let h29 := pos h (eq1250 r) rfl
  let h30 := pos h (eq1251 r) rfl
  let h31 := pos h (eq1252 r) rfl
  let h32 := pos h (eq330 r) rfl
  let h33 := pos h (eq331 r) rfl
  let h34 := pos h (eq332 r) rfl
  fourTest r.q 5 10 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_6_up r 5 h4 h5 h6)
    (cut5_1_6_10p r h7 h8 h9)
    (cut5_6_z_up r 6 1 h10 h11 h12 h13)
    (cut10_5_z_up r 5 6)
    (cut10_1_z_up r 5 10)
    (cut10_6_z_up r 5 1)
    (cut1_5_10_6p r h14 h15 h16)
    (cut1_10_z_5p r 10 h17 h18 h19 h20)
    (cut1_6_10_up r 1 h21 h22 h23 h24)
    (cut6_5_z_up r 1 6 h25 h26 h27 h28)
    (cut6_10_z_up r 1 5 h29 h30 h31)
    (cut6_1_z_10p r 1 h32 h33 h34)

theorem seed15768 (r : Model) : Yes (asgn r) (seeds 15768) :=
  moveClause r 15768 (sparseMask 0x13501fd0278027c027e02aa02ac06340638063a06aa06ac06ae07d607d807da07dc08260828082a082c0971098a098c098e099009b809bc09be09ca09cc0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq1245 r) rfl
  let h5 := pos h (eq1247 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq317 r) rfl
  let h8 := pos h (eq319 r) rfl
  let h9 := pos h (eq320 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq795 r) rfl
  let h15 := pos h (eq797 r) rfl
  let h16 := pos h (eq798 r) rfl
  let h17 := pos h (eq1222 r) rfl
  let h18 := pos h (eq1223 r) rfl
  let h19 := pos h (eq1224 r) rfl
  let h20 := pos h (eq1225 r) rfl
  let h21 := pos h (eq1004 r) rfl
  let h22 := pos h (eq1005 r) rfl
  let h23 := pos h (eq1006 r) rfl
  let h24 := pos h (eq1007 r) rfl
  let h25 := pos h (eq854 r) rfl
  let h26 := pos h (eq855 r) rfl
  let h27 := pos h (eq856 r) rfl
  let h28 := pos h (eq1254 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq342 r) rfl
  let h31 := pos h (eq343 r) rfl
  fourTest r.q 5 10 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_7_up r 5 h4 h5 h6)
    (cut5_1_7_10p r h7 h8 h9)
    (cut5_7_z_up r 7 1 h10 h11 h12 h13)
    (cut10_5_z_up r 5 7)
    (cut10_1_z_up r 5 10)
    (cut10_7_z_up r 5 1)
    (cut1_5_10_7p r h14 h15 h16)
    (cut1_10_z_5p r 10 h17 h18 h19 h20)
    (cut1_7_10_up r 1 h21 h22 h23 h24)
    (cut7_5_z_up r 1 7 h25 h26 h27)
    (cut7_10_z_up r 1 5 h28 h29)
    (cut7_1_z_10p r 1 h30 h31)

theorem seed15769 (r : Model) : Yes (asgn r) (seeds 15769) :=
  moveClause r 15769 (sparseMask 0x13103110388038a038c03a003a203a4064e06500652069406960698069a07260728072a072c0768076a076c076e097109960998099a099c09ba09bc09be09c209c409c60a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq1246 r) rfl
  let h5 := pos h (eq1247 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq453 r) rfl
  let h8 := pos h (eq454 r) rfl
  let h9 := pos h (eq455 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq808 r) rfl
  let h15 := pos h (eq809 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq1228 r) rfl
  let h18 := pos h (eq1229 r) rfl
  let h19 := pos h (eq1230 r) rfl
  let h20 := pos h (eq1231 r) rfl
  let h21 := pos h (eq916 r) rfl
  let h22 := pos h (eq917 r) rfl
  let h23 := pos h (eq918 r) rfl
  let h24 := pos h (eq919 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq846 r) rfl
  let h29 := pos h (eq1250 r) rfl
  let h30 := pos h (eq1251 r) rfl
  let h31 := pos h (eq1252 r) rfl
  let h32 := pos h (eq465 r) rfl
  let h33 := pos h (eq466 r) rfl
  let h34 := pos h (eq467 r) rfl
  fourTest r.q 5 10 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_6_up r 5 h4 h5 h6)
    (cut5_2_6_10p r h7 h8 h9)
    (cut5_6_z_up r 6 2 h10 h11 h12 h13)
    (cut10_5_z_up r 5 6)
    (cut10_2_z_up r 5 10)
    (cut10_6_z_up r 5 2)
    (cut2_5_10_6p r h14 h15 h16)
    (cut2_10_z_5p r 10 h17 h18 h19 h20)
    (cut2_6_10_up r 2 h21 h22 h23 h24)
    (cut6_5_z_up r 2 6 h25 h26 h27 h28)
    (cut6_10_z_up r 2 5 h29 h30 h31)
    (cut6_2_z_10p r 2 h32 h33 h34)

theorem seed15770 (r : Model) : Yes (asgn r) (seeds 15770) :=
  moveClause r 15770 (sparseMask 0x139031103860388038c03ce064c064e065206be06c00898089a089c089e08ce08d008d208d4097109960998099a099c09b809ba09be09d00aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq1245 r) rfl
  let h5 := pos h (eq1246 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq452 r) rfl
  let h8 := pos h (eq453 r) rfl
  let h9 := pos h (eq455 r) rfl
  let h10 := pos h (eq1128 r) rfl
  let h11 := pos h (eq1129 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq807 r) rfl
  let h15 := pos h (eq808 r) rfl
  let h16 := pos h (eq810 r) rfl
  let h17 := pos h (eq1228 r) rfl
  let h18 := pos h (eq1229 r) rfl
  let h19 := pos h (eq1230 r) rfl
  let h20 := pos h (eq1231 r) rfl
  let h21 := pos h (eq1101 r) rfl
  let h22 := pos h (eq1102 r) rfl
  let h23 := pos h (eq1103 r) rfl
  let h24 := pos h (eq1104 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq865 r) rfl
  let h27 := pos h (eq1257 r) rfl
  let h28 := pos h (eq488 r) rfl
  fourTest r.q 5 10 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_8_up r 5 h4 h5 h6)
    (cut5_2_8_10p r h7 h8 h9)
    (cut5_8_z_up r 8 2 h10 h11 h12 h13)
    (cut10_5_z_up r 5 8)
    (cut10_2_z_up r 5 10)
    (cut10_8_z_up r 5 2)
    (cut2_5_10_8p r h14 h15 h16)
    (cut2_10_z_5p r 10 h17 h18 h19 h20)
    (cut2_8_10_up r 2 h21 h22 h23 h24)
    (cut8_5_z_up r 2 8 h25 h26)
    (cut8_10_z_up r 2 5 h27)
    (cut8_2_z_10p r 2 h28)

theorem seed15771 (r : Model) : Yes (asgn r) (seeds 15771) :=
  moveClause r 15771 (sparseMask 0x131041f04900492049404a804aa04ac06660668066a069406960698069a073c073e074007420768076a076c076e097109a209a409a609a809ba09bc09be09c209c409c60af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq1246 r) rfl
  let h5 := pos h (eq1247 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq585 r) rfl
  let h8 := pos h (eq586 r) rfl
  let h9 := pos h (eq587 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq1234 r) rfl
  let h18 := pos h (eq1235 r) rfl
  let h19 := pos h (eq1236 r) rfl
  let h20 := pos h (eq1237 r) rfl
  let h21 := pos h (eq927 r) rfl
  let h22 := pos h (eq928 r) rfl
  let h23 := pos h (eq929 r) rfl
  let h24 := pos h (eq930 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq846 r) rfl
  let h29 := pos h (eq1250 r) rfl
  let h30 := pos h (eq1251 r) rfl
  let h31 := pos h (eq1252 r) rfl
  let h32 := pos h (eq597 r) rfl
  let h33 := pos h (eq598 r) rfl
  let h34 := pos h (eq599 r) rfl
  fourTest r.q 5 10 3 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_6_up r 5 h4 h5 h6)
    (cut5_3_6_10p r h7 h8 h9)
    (cut5_6_z_up r 6 3 h10 h11 h12 h13)
    (cut10_5_z_up r 5 6)
    (cut10_3_z_up r 5 10)
    (cut10_6_z_up r 5 3)
    (cut3_5_10_6p r h14 h15 h16)
    (cut3_10_z_5p r 10 h17 h18 h19 h20)
    (cut3_6_10_up r 3 h21 h22 h23 h24)
    (cut6_5_z_up r 3 6 h25 h26 h27 h28)
    (cut6_10_z_up r 3 5 h29 h30 h31)
    (cut6_3_z_10p r 3 h32 h33 h34)

theorem seed15772 (r : Model) : Yes (asgn r) (seeds 15772) :=
  moveClause r 15772 (sparseMask 0x135041f048e0492049404c004c206640668066a06aa06ac06ae07fe08000802080408260828082a082c097109a209a409a609a809b809bc09be09ca09cc0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq1245 r) rfl
  let h5 := pos h (eq1247 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq584 r) rfl
  let h8 := pos h (eq586 r) rfl
  let h9 := pos h (eq587 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq1234 r) rfl
  let h18 := pos h (eq1235 r) rfl
  let h19 := pos h (eq1236 r) rfl
  let h20 := pos h (eq1237 r) rfl
  let h21 := pos h (eq1024 r) rfl
  let h22 := pos h (eq1025 r) rfl
  let h23 := pos h (eq1026 r) rfl
  let h24 := pos h (eq1027 r) rfl
  let h25 := pos h (eq854 r) rfl
  let h26 := pos h (eq855 r) rfl
  let h27 := pos h (eq856 r) rfl
  let h28 := pos h (eq1254 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq609 r) rfl
  let h31 := pos h (eq610 r) rfl
  fourTest r.q 5 10 3 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_7_up r 5 h4 h5 h6)
    (cut5_3_7_10p r h7 h8 h9)
    (cut5_7_z_up r 7 3 h10 h11 h12 h13)
    (cut10_5_z_up r 5 7)
    (cut10_3_z_up r 5 10)
    (cut10_7_z_up r 5 3)
    (cut3_5_10_7p r h14 h15 h16)
    (cut3_10_z_5p r 10 h17 h18 h19 h20)
    (cut3_7_10_up r 3 h21 h22 h23 h24)
    (cut7_5_z_up r 3 7 h25 h26 h27)
    (cut7_10_z_up r 3 5 h28 h29)
    (cut7_3_z_10p r 3 h30 h31)

theorem seed15773 (r : Model) : Yes (asgn r) (seeds 15773) :=
  moveClause r 15773 (sparseMask 0x139041f048e0490049404d606640666066a06be06c008aa08ac08ae08b008ce08d008d208d4097109a209a409a609a809b809ba09be09d00b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq1245 r) rfl
  let h5 := pos h (eq1246 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq584 r) rfl
  let h8 := pos h (eq585 r) rfl
  let h9 := pos h (eq587 r) rfl
  let h10 := pos h (eq1128 r) rfl
  let h11 := pos h (eq1129 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq1234 r) rfl
  let h18 := pos h (eq1235 r) rfl
  let h19 := pos h (eq1236 r) rfl
  let h20 := pos h (eq1237 r) rfl
  let h21 := pos h (eq1110 r) rfl
  let h22 := pos h (eq1111 r) rfl
  let h23 := pos h (eq1112 r) rfl
  let h24 := pos h (eq1113 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq865 r) rfl
  let h27 := pos h (eq1257 r) rfl
  let h28 := pos h (eq620 r) rfl
  fourTest r.q 5 10 3 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_8_up r 5 h4 h5 h6)
    (cut5_3_8_10p r h7 h8 h9)
    (cut5_8_z_up r 8 3 h10 h11 h12 h13)
    (cut10_5_z_up r 5 8)
    (cut10_3_z_up r 5 10)
    (cut10_8_z_up r 5 3)
    (cut3_5_10_8p r h14 h15 h16)
    (cut3_10_z_5p r 10 h17 h18 h19 h20)
    (cut3_8_10_up r 3 h21 h22 h23 h24)
    (cut8_5_z_up r 3 8 h25 h26)
    (cut8_10_z_up r 3 5 h27)
    (cut8_3_z_10p r 3 h28)

theorem seed15774 (r : Model) : Yes (asgn r) (seeds 15774) :=
  moveClause r 15774 (sparseMask 0x13d041f048e0490049206640666066806d0093409360938093a0950095209540956097109a209a409a609a809b809ba09bc0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq529 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq1245 r) rfl
  let h5 := pos h (eq1246 r) rfl
  let h6 := pos h (eq1247 r) rfl
  let h7 := pos h (eq584 r) rfl
  let h8 := pos h (eq585 r) rfl
  let h9 := pos h (eq586 r) rfl
  let h10 := pos h (eq1193 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq819 r) rfl
  let h15 := pos h (eq820 r) rfl
  let h16 := pos h (eq821 r) rfl
  let h17 := pos h (eq1234 r) rfl
  let h18 := pos h (eq1235 r) rfl
  let h19 := pos h (eq1236 r) rfl
  let h20 := pos h (eq1237 r) rfl
  let h21 := pos h (eq1179 r) rfl
  let h22 := pos h (eq1180 r) rfl
  let h23 := pos h (eq1181 r) rfl
  let h24 := pos h (eq1182 r) rfl
  let h25 := pos h (eq873 r) rfl
  fourTest r.q 5 10 3 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_9_up r 5 h4 h5 h6)
    (cut5_3_9_10p r h7 h8 h9)
    (cut5_9_z_up r 9 3 h10 h11 h12 h13)
    (cut10_5_z_up r 5 9)
    (cut10_3_z_up r 5 10)
    (cut10_9_z_up r 5 3)
    (cut3_5_10_9p r h14 h15 h16)
    (cut3_10_z_5p r 10 h17 h18 h19 h20)
    (cut3_9_10_up r 3 h21 h22 h23 h24)
    (cut9_5_z_up r 3 9 h25)
    (cut9_10_z_up r 3 5)
    (cut9_3_z_10p r 3)

theorem seed15775 (r : Model) : Yes (asgn r) (seeds 15775) :=
  moveClause r 15775 (sparseMask 0x131052705920594059605aa05ac05ae067e06800682069406960698069a07520754075607580768076a076c076e097109ae09b009b209b409ba09bc09be09c209c409c60b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq1246 r) rfl
  let h5 := pos h (eq1247 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq714 r) rfl
  let h8 := pos h (eq715 r) rfl
  let h9 := pos h (eq716 r) rfl
  let h10 := pos h (eq949 r) rfl
  let h11 := pos h (eq950 r) rfl
  let h12 := pos h (eq951 r) rfl
  let h13 := pos h (eq952 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq833 r) rfl
  let h16 := pos h (eq834 r) rfl
  let h17 := pos h (eq1240 r) rfl
  let h18 := pos h (eq1241 r) rfl
  let h19 := pos h (eq1242 r) rfl
  let h20 := pos h (eq1243 r) rfl
  let h21 := pos h (eq938 r) rfl
  let h22 := pos h (eq939 r) rfl
  let h23 := pos h (eq940 r) rfl
  let h24 := pos h (eq941 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq846 r) rfl
  let h29 := pos h (eq1250 r) rfl
  let h30 := pos h (eq1251 r) rfl
  let h31 := pos h (eq1252 r) rfl
  let h32 := pos h (eq726 r) rfl
  let h33 := pos h (eq727 r) rfl
  let h34 := pos h (eq728 r) rfl
  fourTest r.q 5 10 4 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_6_up r 5 h4 h5 h6)
    (cut5_4_6_10p r h7 h8 h9)
    (cut5_6_z_up r 6 4 h10 h11 h12 h13)
    (cut10_5_z_up r 5 6)
    (cut10_4_z_up r 5 10)
    (cut10_6_z_up r 5 4)
    (cut4_5_10_6p r h14 h15 h16)
    (cut4_10_z_5p r 10 h17 h18 h19 h20)
    (cut4_6_10_up r 4 h21 h22 h23 h24)
    (cut6_5_z_up r 4 6 h25 h26 h27 h28)
    (cut6_10_z_up r 4 5 h29 h30 h31)
    (cut6_4_z_10p r 4 h32 h33 h34)

theorem seed15776 (r : Model) : Yes (asgn r) (seeds 15776) :=
  moveClause r 15776 (sparseMask 0x135052705900594059605c205c4067c0680068206aa06ac06ae081208140816081808260828082a082c097109ae09b009b209b409b809bc09be09ca09cc0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1245 r) rfl
  let h5 := pos h (eq1247 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq713 r) rfl
  let h8 := pos h (eq715 r) rfl
  let h9 := pos h (eq716 r) rfl
  let h10 := pos h (eq1044 r) rfl
  let h11 := pos h (eq1045 r) rfl
  let h12 := pos h (eq1046 r) rfl
  let h13 := pos h (eq1047 r) rfl
  let h14 := pos h (eq831 r) rfl
  let h15 := pos h (eq833 r) rfl
  let h16 := pos h (eq834 r) rfl
  let h17 := pos h (eq1240 r) rfl
  let h18 := pos h (eq1241 r) rfl
  let h19 := pos h (eq1242 r) rfl
  let h20 := pos h (eq1243 r) rfl
  let h21 := pos h (eq1034 r) rfl
  let h22 := pos h (eq1035 r) rfl
  let h23 := pos h (eq1036 r) rfl
  let h24 := pos h (eq1037 r) rfl
  let h25 := pos h (eq854 r) rfl
  let h26 := pos h (eq855 r) rfl
  let h27 := pos h (eq856 r) rfl
  let h28 := pos h (eq1254 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq738 r) rfl
  let h31 := pos h (eq739 r) rfl
  fourTest r.q 5 10 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_7_up r 5 h4 h5 h6)
    (cut5_4_7_10p r h7 h8 h9)
    (cut5_7_z_up r 7 4 h10 h11 h12 h13)
    (cut10_5_z_up r 5 7)
    (cut10_4_z_up r 5 10)
    (cut10_7_z_up r 5 4)
    (cut4_5_10_7p r h14 h15 h16)
    (cut4_10_z_5p r 10 h17 h18 h19 h20)
    (cut4_7_10_up r 4 h21 h22 h23 h24)
    (cut7_5_z_up r 4 7 h25 h26 h27)
    (cut7_10_z_up r 4 5 h28 h29)
    (cut7_4_z_10p r 4 h30 h31)

theorem seed15777 (r : Model) : Yes (asgn r) (seeds 15777) :=
  moveClause r 15777 (sparseMask 0x139052705900592059605d8067c067e068206be06c008bc08be08c008c208ce08d008d208d4097109ae09b009b209b409b809ba09be09d00b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1245 r) rfl
  let h5 := pos h (eq1246 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq713 r) rfl
  let h8 := pos h (eq714 r) rfl
  let h9 := pos h (eq716 r) rfl
  let h10 := pos h (eq1128 r) rfl
  let h11 := pos h (eq1129 r) rfl
  let h12 := pos h (eq1130 r) rfl
  let h13 := pos h (eq1131 r) rfl
  let h14 := pos h (eq831 r) rfl
  let h15 := pos h (eq832 r) rfl
  let h16 := pos h (eq834 r) rfl
  let h17 := pos h (eq1240 r) rfl
  let h18 := pos h (eq1241 r) rfl
  let h19 := pos h (eq1242 r) rfl
  let h20 := pos h (eq1243 r) rfl
  let h21 := pos h (eq1119 r) rfl
  let h22 := pos h (eq1120 r) rfl
  let h23 := pos h (eq1121 r) rfl
  let h24 := pos h (eq1122 r) rfl
  let h25 := pos h (eq864 r) rfl
  let h26 := pos h (eq865 r) rfl
  let h27 := pos h (eq1257 r) rfl
  let h28 := pos h (eq749 r) rfl
  fourTest r.q 5 10 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_8_up r 5 h4 h5 h6)
    (cut5_4_8_10p r h7 h8 h9)
    (cut5_8_z_up r 8 4 h10 h11 h12 h13)
    (cut10_5_z_up r 5 8)
    (cut10_4_z_up r 5 10)
    (cut10_8_z_up r 5 4)
    (cut4_5_10_8p r h14 h15 h16)
    (cut4_10_z_5p r 10 h17 h18 h19 h20)
    (cut4_8_10_up r 4 h21 h22 h23 h24)
    (cut8_5_z_up r 4 8 h25 h26)
    (cut8_10_z_up r 4 5 h27)
    (cut8_4_z_10p r 4 h28)

theorem seed15778 (r : Model) : Yes (asgn r) (seeds 15778) :=
  moveClause r 15778 (sparseMask 0x13d0527059005920594067c067e068006d009420944094609480950095209540956097109ae09b009b209b409b809ba09bc0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1245 r) rfl
  let h5 := pos h (eq1246 r) rfl
  let h6 := pos h (eq1247 r) rfl
  let h7 := pos h (eq713 r) rfl
  let h8 := pos h (eq714 r) rfl
  let h9 := pos h (eq715 r) rfl
  let h10 := pos h (eq1193 r) rfl
  let h11 := pos h (eq1194 r) rfl
  let h12 := pos h (eq1195 r) rfl
  let h13 := pos h (eq1196 r) rfl
  let h14 := pos h (eq831 r) rfl
  let h15 := pos h (eq832 r) rfl
  let h16 := pos h (eq833 r) rfl
  let h17 := pos h (eq1240 r) rfl
  let h18 := pos h (eq1241 r) rfl
  let h19 := pos h (eq1242 r) rfl
  let h20 := pos h (eq1243 r) rfl
  let h21 := pos h (eq1186 r) rfl
  let h22 := pos h (eq1187 r) rfl
  let h23 := pos h (eq1188 r) rfl
  let h24 := pos h (eq1189 r) rfl
  let h25 := pos h (eq873 r) rfl
  fourTest r.q 5 10 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_9_up r 5 h4 h5 h6)
    (cut5_4_9_10p r h7 h8 h9)
    (cut5_9_z_up r 9 4 h10 h11 h12 h13)
    (cut10_5_z_up r 5 9)
    (cut10_4_z_up r 5 10)
    (cut10_9_z_up r 5 4)
    (cut4_5_10_9p r h14 h15 h16)
    (cut4_10_z_5p r 10 h17 h18 h19 h20)
    (cut4_9_10_up r 4 h21 h22 h23 h24)
    (cut9_5_z_up r 4 9 h25)
    (cut9_10_z_up r 4 5)
    (cut9_4_z_10p r 4)

theorem seed15779 (r : Model) : Yes (asgn r) (seeds 15779) :=
  moveClause r 15779 (sparseMask 0x1390694069806be06c006ff0768076c078e086908d008d208d408de08e0097109b809ba09be09c209c409c609d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq1245 r) rfl
  let h5 := pos h (eq1246 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq949 r) rfl
  let h8 := pos h (eq951 r) rfl
  let h9 := pos h (eq1129 r) rfl
  let h10 := pos h (eq1130 r) rfl
  let h11 := pos h (eq1131 r) rfl
  let h12 := pos h (eq843 r) rfl
  let h13 := pos h (eq845 r) rfl
  let h14 := pos h (eq1250 r) rfl
  let h15 := pos h (eq1251 r) rfl
  let h16 := pos h (eq1252 r) rfl
  let h17 := pos h (eq1136 r) rfl
  let h18 := pos h (eq1137 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq1257 r) rfl
  let h22 := pos h (eq968 r) rfl
  fourTest r.q 5 10 6 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_8_up r 5 h4 h5 h6)
    (cut5_6_8_10p r h7 h8)
    (cut5_8_z_6p r 8 h9 h10 h11)
    (cut10_5_z_up r 5 8)
    (cut10_6_z_up r 5 10)
    (cut10_8_z_up r 5 6)
    (cut6_5_10_8p r h12 h13)
    (cut6_10_z_up r 10 5 h14 h15 h16)
    (cut6_8_10_up r 6 h17 h18)
    (cut8_5_z_up r 6 8 h19 h20)
    (cut8_10_z_up r 6 5 h21)
    (cut8_6_z_10p r 6 h22)

theorem seed15780 (r : Model) : Yes (asgn r) (seeds 15780) :=
  moveClause r 15780 (sparseMask 0x13106960698069a06aa06ac06ed076a076c076e077c077e07c70828082a0838083a097109ba09bc09be09c409c609ca09cc) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq1246 r) rfl
  let h5 := pos h (eq1247 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq1045 r) rfl
  let h8 := pos h (eq1046 r) rfl
  let h9 := pos h (eq950 r) rfl
  let h10 := pos h (eq951 r) rfl
  let h11 := pos h (eq952 r) rfl
  let h12 := pos h (eq854 r) rfl
  let h13 := pos h (eq855 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1255 r) rfl
  let h16 := pos h (eq959 r) rfl
  let h17 := pos h (eq960 r) rfl
  let h18 := pos h (eq844 r) rfl
  let h19 := pos h (eq845 r) rfl
  let h20 := pos h (eq846 r) rfl
  let h21 := pos h (eq1251 r) rfl
  let h22 := pos h (eq1252 r) rfl
  let h23 := pos h (eq1053 r) rfl
  let h24 := pos h (eq1054 r) rfl
  fourTest r.q 5 10 7 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_10_6_up r 5 h4 h5 h6)
    (cut5_7_6_10p r h7 h8)
    (cut5_6_z_7p r 6 h9 h10 h11)
    (cut10_5_z_up r 5 6)
    (cut10_7_z_up r 5 10)
    (cut10_6_z_up r 5 7)
    (cut7_5_10_up r 6 h12 h13)
    (cut7_10_z_up r 10 5 h14 h15)
    (cut7_6_10_up r 7 h16 h17)
    (cut6_5_7_up r 6 h18 h19 h20)
    (cut6_10_7_up r 5 h21 h22)
    (cut6_7_z_10p r 7 h23 h24)

theorem seed15781 (r : Model) : Yes (asgn r) (seeds 15781) :=
  moveClause r 15781 (sparseMask 0x13506ac06ae06be07bb0826082a082c0848087908ce08d208ec097109b809bc09be09cc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq1245 r) rfl
  let h5 := pos h (eq1247 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1130 r) rfl
  let h9 := pos h (eq1044 r) rfl
  let h10 := pos h (eq1046 r) rfl
  let h11 := pos h (eq1047 r) rfl
  let h12 := pos h (eq864 r) rfl
  let h13 := pos h (eq1257 r) rfl
  let h14 := pos h (eq1061 r) rfl
  let h15 := pos h (eq855 r) rfl
  let h16 := pos h (eq856 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq1143 r) rfl
  fourTest r.q 5 10 8 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_10_7_up r 5 h4 h5 h6)
    (cut5_8_7_10p r h7 h8)
    (cut5_7_z_8p r 7 h9 h10 h11)
    (cut10_5_z_up r 5 7)
    (cut10_8_z_up r 5 10)
    (cut10_7_z_up r 5 8)
    (cut8_5_10_up r 7 h12)
    (cut8_10_z_up r 10 5 h13)
    (cut8_7_10_up r 8 h14)
    (cut7_5_8_up r 7 h15 h16)
    (cut7_10_8_up r 5 h17)
    (cut7_8_z_10p r 8 h18)

theorem seed15782 (r : Model) : Yes (asgn r) (seeds 15782) :=
  moveClause r 15782 (sparseMask 0x13d06d0087908ce08d00909095009520956097109b809ba09bc09d0) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq1245 r) rfl
  let h5 := pos h (eq1246 r) rfl
  let h6 := pos h (eq1247 r) rfl
  let h7 := pos h (eq1128 r) rfl
  let h8 := pos h (eq1129 r) rfl
  let h9 := pos h (eq1193 r) rfl
  let h10 := pos h (eq1194 r) rfl
  let h11 := pos h (eq1196 r) rfl
  let h12 := pos h (eq1257 r) rfl
  let h13 := pos h (eq873 r) rfl
  fourTest r.q 5 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut5_10_9_up r 5 h4 h5 h6)
    (cut5_8_9_10p r h7 h8)
    (cut5_9_z_8p r 9 h9 h10 h11)
    (cut10_5_z_up r 5 9)
    (cut10_8_z_up r 5 10)
    (cut10_9_z_up r 5 8)
    (cut8_5_10_9p r )
    (cut8_10_z_up r 10 5 h12)
    (cut8_9_10_up r 8)
    (cut9_5_z_up r 8 9 h13)
    (cut9_10_z_up r 8 5)
    (cut9_8_z_10p r 8)

theorem seed15783 (r : Model) : Yes (asgn r) (seeds 15783) :=
  moveClause r 15783 (sparseMask 0x13106940696069a06f90768076a076e090f09520954095c095e097109ba09bc09be09c209c4) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq1246 r) rfl
  let h5 := pos h (eq1247 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq1194 r) rfl
  let h8 := pos h (eq1195 r) rfl
  let h9 := pos h (eq949 r) rfl
  let h10 := pos h (eq950 r) rfl
  let h11 := pos h (eq952 r) rfl
  let h12 := pos h (eq843 r) rfl
  let h13 := pos h (eq844 r) rfl
  let h14 := pos h (eq846 r) rfl
  let h15 := pos h (eq1250 r) rfl
  let h16 := pos h (eq1251 r) rfl
  let h17 := pos h (eq1199 r) rfl
  let h18 := pos h (eq1200 r) rfl
  fourTest r.q 5 10 9 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_10_6_up r 5 h4 h5 h6)
    (cut5_9_6_10p r h7 h8)
    (cut5_6_z_9p r 6 h9 h10 h11)
    (cut10_5_z_up r 5 6)
    (cut10_9_z_up r 5 10)
    (cut10_6_z_up r 5 9)
    (cut9_5_10_up r 6)
    (cut9_10_z_up r 10 5)
    (cut9_6_10_up r 9)
    (cut6_5_9_up r 6 h12 h13 h14)
    (cut6_10_9_up r 5 h15 h16)
    (cut6_9_z_10p r 9 h17 h18)

theorem seed15784 (r : Model) : Yes (asgn r) (seeds 15784) :=
  moveClause r 15784 (sparseMask 0x13506aa06ae07c108260828082c090f095009540966097109b809bc09be09ca) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq1245 r) rfl
  let h5 := pos h (eq1247 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq1193 r) rfl
  let h8 := pos h (eq1195 r) rfl
  let h9 := pos h (eq1044 r) rfl
  let h10 := pos h (eq1045 r) rfl
  let h11 := pos h (eq1047 r) rfl
  let h12 := pos h (eq854 r) rfl
  let h13 := pos h (eq856 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1204 r) rfl
  fourTest r.q 5 10 9 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_10_7_up r 5 h4 h5 h6)
    (cut5_9_7_10p r h7 h8)
    (cut5_7_z_9p r 7 h9 h10 h11)
    (cut10_5_z_up r 5 7)
    (cut10_9_z_up r 5 10)
    (cut10_7_z_up r 5 9)
    (cut9_5_10_up r 7)
    (cut9_10_z_up r 10 5)
    (cut9_7_10_up r 9)
    (cut7_5_9_up r 7 h12 h13)
    (cut7_10_9_up r 5 h14)
    (cut7_9_z_10p r 9 h15)

theorem seed15785 (r : Model) : Yes (asgn r) (seeds 15785) :=
  moveClause r 15785 (sparseMask 0x13906c0087308ce08d008d4090f09500952097109b809ba09be) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq1245 r) rfl
  let h5 := pos h (eq1246 r) rfl
  let h6 := pos h (eq1248 r) rfl
  let h7 := pos h (eq1193 r) rfl
  let h8 := pos h (eq1194 r) rfl
  let h9 := pos h (eq1128 r) rfl
  let h10 := pos h (eq1129 r) rfl
  let h11 := pos h (eq1131 r) rfl
  let h12 := pos h (eq865 r) rfl
  fourTest r.q 5 10 9 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut5_10_8_up r 5 h4 h5 h6)
    (cut5_9_8_10p r h7 h8)
    (cut5_8_z_9p r 8 h9 h10 h11)
    (cut10_5_z_up r 5 8)
    (cut10_9_z_up r 5 10)
    (cut10_8_z_up r 5 9)
    (cut9_5_10_up r 8)
    (cut9_10_z_up r 10 5)
    (cut9_8_10_up r 9)
    (cut8_5_9_up r 8 h12)
    (cut8_10_9_up r 5)
    (cut8_9_z_10p r 9)

theorem seed15786 (r : Model) : Yes (asgn r) (seeds 15786) :=
  moveClause r 15786 (sparseMask 0x36003d004a0054005e0068015d01640168016c0186018a018e01e201ee01f401fa020002940296029802aa02ac02ae06ea06f606fc07020710071407160718077c077e078007b407be07c407ca07d607d807da07dc07de0838083a083c09e10a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq179 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq331 r) rfl
  let h8 := pos h (eq332 r) rfl
  let h9 := pos h (eq333 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq892 r) rfl
  let h15 := pos h (eq895 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq248 r) rfl
  let h19 := pos h (eq251 r) rfl
  let h20 := pos h (eq254 r) rfl
  let h21 := pos h (eq257 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq992 r) rfl
  let h24 := pos h (eq995 r) rfl
  let h25 := pos h (eq998 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq907 r) rfl
  let h28 := pos h (eq908 r) rfl
  let h29 := pos h (eq909 r) rfl
  let h30 := pos h (eq28 r) rfl
  let h31 := pos h (eq38 r) rfl
  let h32 := pos h (eq43 r) rfl
  let h33 := pos h (eq48 r) rfl
  let h34 := pos h (eq53 r) rfl
  let h35 := pos h (eq1004 r) rfl
  let h36 := pos h (eq1005 r) rfl
  let h37 := pos h (eq1006 r) rfl
  let h38 := pos h (eq1007 r) rfl
  let h39 := pos h (eq1008 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq196 r) rfl
  let h44 := pos h (eq198 r) rfl
  let h45 := pos h (eq200 r) rfl
  let h46 := pos h (eq342 r) rfl
  let h47 := pos h (eq343 r) rfl
  let h48 := pos h (eq344 r) rfl
  fourTest r.q 6 0 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_7_up r 6 h4 h5 h6)
    (cut6_1_7_up r 0 h7 h8 h9)
    (cut6_7_z_up r 7 1 h10 h11 h12)
    (cut0_6_z_7p r 6 h13 h14 h15 h16)
    (cut0_1_6_up r 0 h17 h18 h19 h20 h21)
    (cut0_7_6_up r 1 h22 h23 h24 h25)
    (cut1_6_z_7p r 0 h26 h27 h28 h29)
    (cut1_0_z_6p r 0 h30 h31 h32 h33 h34)
    (cut1_7_z_up r 0 1 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 1 7 h40 h41 h42)
    (cut7_0_z_up r 1 6 h43 h44 h45)
    (cut7_1_z_up r 1 0 h46 h47 h48)

theorem seed15787 (r : Model) : Yes (asgn r) (seeds 15787) :=
  moveClause r 15787 (sparseMask 0x36003d004a0054005e0068016001610168016c01a601aa01e201ee01f401fa020002920296029802c002c206ea06f006fc07020710071207160718078e0790086808700876087c08860888088a088c088e08de08e008e209e10a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq330 r) rfl
  let h8 := pos h (eq332 r) rfl
  let h9 := pos h (eq333 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq889 r) rfl
  let h15 := pos h (eq895 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq242 r) rfl
  let h18 := pos h (eq248 r) rfl
  let h19 := pos h (eq251 r) rfl
  let h20 := pos h (eq254 r) rfl
  let h21 := pos h (eq257 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1081 r) rfl
  let h24 := pos h (eq1084 r) rfl
  let h25 := pos h (eq1087 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq908 r) rfl
  let h29 := pos h (eq909 r) rfl
  let h30 := pos h (eq28 r) rfl
  let h31 := pos h (eq38 r) rfl
  let h32 := pos h (eq43 r) rfl
  let h33 := pos h (eq48 r) rfl
  let h34 := pos h (eq53 r) rfl
  let h35 := pos h (eq1092 r) rfl
  let h36 := pos h (eq1093 r) rfl
  let h37 := pos h (eq1094 r) rfl
  let h38 := pos h (eq1095 r) rfl
  let h39 := pos h (eq1096 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq212 r) rfl
  let h43 := pos h (eq214 r) rfl
  let h44 := pos h (eq353 r) rfl
  let h45 := pos h (eq354 r) rfl
  fourTest r.q 6 0 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_8_up r 6 h4 h5 h6)
    (cut6_1_8_up r 0 h7 h8 h9)
    (cut6_8_z_up r 8 1 h10 h11 h12)
    (cut0_6_z_8p r 6 h13 h14 h15 h16)
    (cut0_1_6_up r 0 h17 h18 h19 h20 h21)
    (cut0_8_6_up r 1 h22 h23 h24 h25)
    (cut1_6_z_8p r 0 h26 h27 h28 h29)
    (cut1_0_z_6p r 0 h30 h31 h32 h33 h34)
    (cut1_8_z_up r 0 1 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 1 8 h40 h41)
    (cut8_0_z_up r 1 6 h42 h43)
    (cut8_1_z_up r 1 0 h44 h45)

theorem seed15788 (r : Model) : Yes (asgn r) (seeds 15788) :=
  moveClause r 15788 (sparseMask 0x3d008e0096009a009e00a2015d01640168016c0186018a018e02f603020308030e031403a203a403a603b803ba03bc06ea06f606fc07020726072a072c072e077c077e078007b407be07c407ca07ea07ec07ee07f007f20838083a083c0a5d0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq179 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq466 r) rfl
  let h8 := pos h (eq467 r) rfl
  let h9 := pos h (eq468 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq892 r) rfl
  let h15 := pos h (eq895 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq386 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq992 r) rfl
  let h24 := pos h (eq995 r) rfl
  let h25 := pos h (eq998 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq918 r) rfl
  let h28 := pos h (eq919 r) rfl
  let h29 := pos h (eq920 r) rfl
  let h30 := pos h (eq72 r) rfl
  let h31 := pos h (eq76 r) rfl
  let h32 := pos h (eq78 r) rfl
  let h33 := pos h (eq80 r) rfl
  let h34 := pos h (eq82 r) rfl
  let h35 := pos h (eq1014 r) rfl
  let h36 := pos h (eq1015 r) rfl
  let h37 := pos h (eq1016 r) rfl
  let h38 := pos h (eq1017 r) rfl
  let h39 := pos h (eq1018 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq196 r) rfl
  let h44 := pos h (eq198 r) rfl
  let h45 := pos h (eq200 r) rfl
  let h46 := pos h (eq477 r) rfl
  let h47 := pos h (eq478 r) rfl
  let h48 := pos h (eq479 r) rfl
  fourTest r.q 6 0 2 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_7_up r 6 h4 h5 h6)
    (cut6_2_7_up r 0 h7 h8 h9)
    (cut6_7_z_up r 7 2 h10 h11 h12)
    (cut0_6_z_7p r 6 h13 h14 h15 h16)
    (cut0_2_6_up r 0 h17 h18 h19 h20 h21)
    (cut0_7_6_up r 2 h22 h23 h24 h25)
    (cut2_6_z_7p r 0 h26 h27 h28 h29)
    (cut2_0_z_6p r 0 h30 h31 h32 h33 h34)
    (cut2_7_z_up r 0 2 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 2 7 h40 h41 h42)
    (cut7_0_z_up r 2 6 h43 h44 h45)
    (cut7_2_z_up r 2 0 h46 h47 h48)

theorem seed15789 (r : Model) : Yes (asgn r) (seeds 15789) :=
  moveClause r 15789 (sparseMask 0x3d008e0096009a009e00a2016001610168016c01a601aa02f603020308030e031403a003a403a603ce03d006ea06f006fc070207260728072c072e078e0790086808700876087c0898089a089c089e08a008de08e008e20a5d0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq465 r) rfl
  let h8 := pos h (eq467 r) rfl
  let h9 := pos h (eq468 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq889 r) rfl
  let h15 := pos h (eq895 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq386 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1081 r) rfl
  let h24 := pos h (eq1084 r) rfl
  let h25 := pos h (eq1087 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq919 r) rfl
  let h29 := pos h (eq920 r) rfl
  let h30 := pos h (eq72 r) rfl
  let h31 := pos h (eq76 r) rfl
  let h32 := pos h (eq78 r) rfl
  let h33 := pos h (eq80 r) rfl
  let h34 := pos h (eq82 r) rfl
  let h35 := pos h (eq1101 r) rfl
  let h36 := pos h (eq1102 r) rfl
  let h37 := pos h (eq1103 r) rfl
  let h38 := pos h (eq1104 r) rfl
  let h39 := pos h (eq1105 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq212 r) rfl
  let h43 := pos h (eq214 r) rfl
  let h44 := pos h (eq488 r) rfl
  let h45 := pos h (eq489 r) rfl
  fourTest r.q 6 0 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_8_up r 6 h4 h5 h6)
    (cut6_2_8_up r 0 h7 h8 h9)
    (cut6_8_z_up r 8 2 h10 h11 h12)
    (cut0_6_z_8p r 6 h13 h14 h15 h16)
    (cut0_2_6_up r 0 h17 h18 h19 h20 h21)
    (cut0_8_6_up r 2 h22 h23 h24 h25)
    (cut2_6_z_8p r 0 h26 h27 h28 h29)
    (cut2_0_z_6p r 0 h30 h31 h32 h33 h34)
    (cut2_8_z_up r 0 2 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 2 8 h40 h41)
    (cut8_0_z_up r 2 6 h42 h43)
    (cut8_2_z_up r 2 0 h44 h45)

theorem seed15790 (r : Model) : Yes (asgn r) (seeds 15790) :=
  moveClause r 15790 (sparseMask 0x3d008e0096009a009e00a2016001640165016c01c002f603020308030e031403a003a203a603e206ea06f006f6070207260728072a072e079e09000908090c091209260928092a092c092e095c095e09600a5d0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq179 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq465 r) rfl
  let h8 := pos h (eq466 r) rfl
  let h9 := pos h (eq468 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq889 r) rfl
  let h15 := pos h (eq892 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq386 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1157 r) rfl
  let h24 := pos h (eq1159 r) rfl
  let h25 := pos h (eq1162 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq918 r) rfl
  let h29 := pos h (eq920 r) rfl
  let h30 := pos h (eq72 r) rfl
  let h31 := pos h (eq76 r) rfl
  let h32 := pos h (eq78 r) rfl
  let h33 := pos h (eq80 r) rfl
  let h34 := pos h (eq82 r) rfl
  let h35 := pos h (eq1172 r) rfl
  let h36 := pos h (eq1173 r) rfl
  let h37 := pos h (eq1174 r) rfl
  let h38 := pos h (eq1175 r) rfl
  let h39 := pos h (eq1176 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq225 r) rfl
  let h42 := pos h (eq498 r) rfl
  fourTest r.q 6 0 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_9_up r 6 h4 h5 h6)
    (cut6_2_9_up r 0 h7 h8 h9)
    (cut6_9_z_up r 9 2 h10 h11 h12)
    (cut0_6_z_9p r 6 h13 h14 h15 h16)
    (cut0_2_6_up r 0 h17 h18 h19 h20 h21)
    (cut0_9_6_up r 2 h22 h23 h24 h25)
    (cut2_6_z_9p r 0 h26 h27 h28 h29)
    (cut2_0_z_6p r 0 h30 h31 h32 h33 h34)
    (cut2_9_z_up r 0 2 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 2 9 h40)
    (cut9_0_z_up r 2 6 h41)
    (cut9_2_z_up r 2 0 h42)

theorem seed15791 (r : Model) : Yes (asgn r) (seeds 15791) :=
  moveClause r 15791 (sparseMask 0x3d008e0096009a009e00a2016001640168016902f603020308030e031403a003a203a406ea06f006f606fc07260728072a072c0974097c09800984099409960998099a099c09c209c409c60a5d0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq179 r) rfl
  let h6 := pos h (eq181 r) rfl
  let h7 := pos h (eq465 r) rfl
  let h8 := pos h (eq466 r) rfl
  let h9 := pos h (eq467 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq889 r) rfl
  let h15 := pos h (eq892 r) rfl
  let h16 := pos h (eq895 r) rfl
  let h17 := pos h (eq380 r) rfl
  let h18 := pos h (eq386 r) rfl
  let h19 := pos h (eq389 r) rfl
  let h20 := pos h (eq392 r) rfl
  let h21 := pos h (eq395 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1217 r) rfl
  let h25 := pos h (eq1219 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq918 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq72 r) rfl
  let h31 := pos h (eq76 r) rfl
  let h32 := pos h (eq78 r) rfl
  let h33 := pos h (eq80 r) rfl
  let h34 := pos h (eq82 r) rfl
  let h35 := pos h (eq1227 r) rfl
  let h36 := pos h (eq1228 r) rfl
  let h37 := pos h (eq1229 r) rfl
  let h38 := pos h (eq1230 r) rfl
  let h39 := pos h (eq1231 r) rfl
  fourTest r.q 6 0 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_10_up r 6 h4 h5 h6)
    (cut6_2_10_up r 0 h7 h8 h9)
    (cut6_10_z_up r 10 2 h10 h11 h12)
    (cut0_6_z_10p r 6 h13 h14 h15 h16)
    (cut0_2_6_up r 0 h17 h18 h19 h20 h21)
    (cut0_10_6_up r 2 h22 h23 h24 h25)
    (cut2_6_z_10p r 0 h26 h27 h28 h29)
    (cut2_0_z_6p r 0 h30 h31 h32 h33 h34)
    (cut2_10_z_up r 0 2 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 2 10)
    (cut10_0_z_up r 2 6)
    (cut10_2_z_up r 2 0)

theorem seed15792 (r : Model) : Yes (asgn r) (seeds 15792) :=
  moveClause r 15792 (sparseMask 0x3d00c800d000d400d800dc015d01640168016c0186018a018e040404100416041c042204aa04ac04ae04c004c204c406ea06f606fc0702073c074007420744077c077e078007b407be07c407ca07fe08000802080408060838083a083c0ac10b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq179 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq598 r) rfl
  let h8 := pos h (eq599 r) rfl
  let h9 := pos h (eq600 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq892 r) rfl
  let h15 := pos h (eq895 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq992 r) rfl
  let h24 := pos h (eq995 r) rfl
  let h25 := pos h (eq998 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq929 r) rfl
  let h28 := pos h (eq930 r) rfl
  let h29 := pos h (eq931 r) rfl
  let h30 := pos h (eq101 r) rfl
  let h31 := pos h (eq105 r) rfl
  let h32 := pos h (eq107 r) rfl
  let h33 := pos h (eq109 r) rfl
  let h34 := pos h (eq111 r) rfl
  let h35 := pos h (eq1024 r) rfl
  let h36 := pos h (eq1025 r) rfl
  let h37 := pos h (eq1026 r) rfl
  let h38 := pos h (eq1027 r) rfl
  let h39 := pos h (eq1028 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq196 r) rfl
  let h44 := pos h (eq198 r) rfl
  let h45 := pos h (eq200 r) rfl
  let h46 := pos h (eq609 r) rfl
  let h47 := pos h (eq610 r) rfl
  let h48 := pos h (eq611 r) rfl
  fourTest r.q 6 0 3 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_7_up r 6 h4 h5 h6)
    (cut6_3_7_up r 0 h7 h8 h9)
    (cut6_7_z_up r 7 3 h10 h11 h12)
    (cut0_6_z_7p r 6 h13 h14 h15 h16)
    (cut0_3_6_up r 0 h17 h18 h19 h20 h21)
    (cut0_7_6_up r 3 h22 h23 h24 h25)
    (cut3_6_z_7p r 0 h26 h27 h28 h29)
    (cut3_0_z_6p r 0 h30 h31 h32 h33 h34)
    (cut3_7_z_up r 0 3 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 3 7 h40 h41 h42)
    (cut7_0_z_up r 3 6 h43 h44 h45)
    (cut7_3_z_up r 3 0 h46 h47 h48)

theorem seed15793 (r : Model) : Yes (asgn r) (seeds 15793) :=
  moveClause r 15793 (sparseMask 0x3d00c800d000d400d800dc016001610168016c01a601aa040404100416041c042204a804ac04ae04d604d806ea06f006fc0702073c073e07420744078e0790086808700876087c08aa08ac08ae08b008b208de08e008e20ac10b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq597 r) rfl
  let h8 := pos h (eq599 r) rfl
  let h9 := pos h (eq600 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq889 r) rfl
  let h15 := pos h (eq895 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1081 r) rfl
  let h24 := pos h (eq1084 r) rfl
  let h25 := pos h (eq1087 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq930 r) rfl
  let h29 := pos h (eq931 r) rfl
  let h30 := pos h (eq101 r) rfl
  let h31 := pos h (eq105 r) rfl
  let h32 := pos h (eq107 r) rfl
  let h33 := pos h (eq109 r) rfl
  let h34 := pos h (eq111 r) rfl
  let h35 := pos h (eq1110 r) rfl
  let h36 := pos h (eq1111 r) rfl
  let h37 := pos h (eq1112 r) rfl
  let h38 := pos h (eq1113 r) rfl
  let h39 := pos h (eq1114 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq212 r) rfl
  let h43 := pos h (eq214 r) rfl
  let h44 := pos h (eq620 r) rfl
  let h45 := pos h (eq621 r) rfl
  fourTest r.q 6 0 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_8_up r 6 h4 h5 h6)
    (cut6_3_8_up r 0 h7 h8 h9)
    (cut6_8_z_up r 8 3 h10 h11 h12)
    (cut0_6_z_8p r 6 h13 h14 h15 h16)
    (cut0_3_6_up r 0 h17 h18 h19 h20 h21)
    (cut0_8_6_up r 3 h22 h23 h24 h25)
    (cut3_6_z_8p r 0 h26 h27 h28 h29)
    (cut3_0_z_6p r 0 h30 h31 h32 h33 h34)
    (cut3_8_z_up r 0 3 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 3 8 h40 h41)
    (cut8_0_z_up r 3 6 h42 h43)
    (cut8_3_z_up r 3 0 h44 h45)

theorem seed15794 (r : Model) : Yes (asgn r) (seeds 15794) :=
  moveClause r 15794 (sparseMask 0x3d00c800d000d400d800dc016001640165016c01c0040404100416041c042204a804aa04ae04ea06ea06f006f60702073c073e07400744079e09000908090c0912093409360938093a093c095c095e09600ac10b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq179 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq597 r) rfl
  let h8 := pos h (eq598 r) rfl
  let h9 := pos h (eq600 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq889 r) rfl
  let h15 := pos h (eq892 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1157 r) rfl
  let h24 := pos h (eq1159 r) rfl
  let h25 := pos h (eq1162 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq931 r) rfl
  let h30 := pos h (eq101 r) rfl
  let h31 := pos h (eq105 r) rfl
  let h32 := pos h (eq107 r) rfl
  let h33 := pos h (eq109 r) rfl
  let h34 := pos h (eq111 r) rfl
  let h35 := pos h (eq1179 r) rfl
  let h36 := pos h (eq1180 r) rfl
  let h37 := pos h (eq1181 r) rfl
  let h38 := pos h (eq1182 r) rfl
  let h39 := pos h (eq1183 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq225 r) rfl
  let h42 := pos h (eq630 r) rfl
  fourTest r.q 6 0 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_9_up r 6 h4 h5 h6)
    (cut6_3_9_up r 0 h7 h8 h9)
    (cut6_9_z_up r 9 3 h10 h11 h12)
    (cut0_6_z_9p r 6 h13 h14 h15 h16)
    (cut0_3_6_up r 0 h17 h18 h19 h20 h21)
    (cut0_9_6_up r 3 h22 h23 h24 h25)
    (cut3_6_z_9p r 0 h26 h27 h28 h29)
    (cut3_0_z_6p r 0 h30 h31 h32 h33 h34)
    (cut3_9_z_up r 0 3 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 3 9 h40)
    (cut9_0_z_up r 3 6 h41)
    (cut9_3_z_up r 3 0 h42)

theorem seed15795 (r : Model) : Yes (asgn r) (seeds 15795) :=
  moveClause r 15795 (sparseMask 0x3d00c800d000d400d800dc0160016401680169040404100416041c042204a804aa04ac06ea06f006f606fc073c073e074007420974097c0980098409a009a209a409a609a809c209c409c60ac10b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq179 r) rfl
  let h6 := pos h (eq181 r) rfl
  let h7 := pos h (eq597 r) rfl
  let h8 := pos h (eq598 r) rfl
  let h9 := pos h (eq599 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq889 r) rfl
  let h15 := pos h (eq892 r) rfl
  let h16 := pos h (eq895 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq530 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1217 r) rfl
  let h25 := pos h (eq1219 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq930 r) rfl
  let h30 := pos h (eq101 r) rfl
  let h31 := pos h (eq105 r) rfl
  let h32 := pos h (eq107 r) rfl
  let h33 := pos h (eq109 r) rfl
  let h34 := pos h (eq111 r) rfl
  let h35 := pos h (eq1233 r) rfl
  let h36 := pos h (eq1234 r) rfl
  let h37 := pos h (eq1235 r) rfl
  let h38 := pos h (eq1236 r) rfl
  let h39 := pos h (eq1237 r) rfl
  fourTest r.q 6 0 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_10_up r 6 h4 h5 h6)
    (cut6_3_10_up r 0 h7 h8 h9)
    (cut6_10_z_up r 10 3 h10 h11 h12)
    (cut0_6_z_10p r 6 h13 h14 h15 h16)
    (cut0_3_6_up r 0 h17 h18 h19 h20 h21)
    (cut0_10_6_up r 3 h22 h23 h24 h25)
    (cut3_6_z_10p r 0 h26 h27 h28 h29)
    (cut3_0_z_6p r 0 h30 h31 h32 h33 h34)
    (cut3_10_z_up r 0 3 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 3 10)
    (cut10_0_z_up r 3 6)
    (cut10_3_z_up r 3 0)

theorem seed15796 (r : Model) : Yes (asgn r) (seeds 15796) :=
  moveClause r 15796 (sparseMask 0x3d0102010a010e01120116015d01640168016c0186018a018e050c0518051e0524052a05ac05ae05b005c205c405c606ea06f606fc0702075207560758075a077c077e078007b407be07c407ca0812081408160818081a0838083a083c0b230b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq179 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq727 r) rfl
  let h8 := pos h (eq728 r) rfl
  let h9 := pos h (eq729 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq892 r) rfl
  let h15 := pos h (eq895 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq992 r) rfl
  let h24 := pos h (eq995 r) rfl
  let h25 := pos h (eq998 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq940 r) rfl
  let h28 := pos h (eq941 r) rfl
  let h29 := pos h (eq942 r) rfl
  let h30 := pos h (eq130 r) rfl
  let h31 := pos h (eq134 r) rfl
  let h32 := pos h (eq136 r) rfl
  let h33 := pos h (eq138 r) rfl
  let h34 := pos h (eq140 r) rfl
  let h35 := pos h (eq1034 r) rfl
  let h36 := pos h (eq1035 r) rfl
  let h37 := pos h (eq1036 r) rfl
  let h38 := pos h (eq1037 r) rfl
  let h39 := pos h (eq1038 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq196 r) rfl
  let h44 := pos h (eq198 r) rfl
  let h45 := pos h (eq200 r) rfl
  let h46 := pos h (eq738 r) rfl
  let h47 := pos h (eq739 r) rfl
  let h48 := pos h (eq740 r) rfl
  fourTest r.q 6 0 4 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_7_up r 6 h4 h5 h6)
    (cut6_4_7_up r 0 h7 h8 h9)
    (cut6_7_z_up r 7 4 h10 h11 h12)
    (cut0_6_z_7p r 6 h13 h14 h15 h16)
    (cut0_4_6_up r 0 h17 h18 h19 h20 h21)
    (cut0_7_6_up r 4 h22 h23 h24 h25)
    (cut4_6_z_7p r 0 h26 h27 h28 h29)
    (cut4_0_z_6p r 0 h30 h31 h32 h33 h34)
    (cut4_7_z_up r 0 4 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 4 7 h40 h41 h42)
    (cut7_0_z_up r 4 6 h43 h44 h45)
    (cut7_4_z_up r 4 0 h46 h47 h48)

theorem seed15797 (r : Model) : Yes (asgn r) (seeds 15797) :=
  moveClause r 15797 (sparseMask 0x3d0102010a010e01120116016001610168016c01a601aa050c0518051e0524052a05aa05ae05b005d805da06ea06f006fc0702075207540758075a078e0790086808700876087c08bc08be08c008c208c408de08e008e20b230b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq726 r) rfl
  let h8 := pos h (eq728 r) rfl
  let h9 := pos h (eq729 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq889 r) rfl
  let h15 := pos h (eq895 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1081 r) rfl
  let h24 := pos h (eq1084 r) rfl
  let h25 := pos h (eq1087 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq941 r) rfl
  let h29 := pos h (eq942 r) rfl
  let h30 := pos h (eq130 r) rfl
  let h31 := pos h (eq134 r) rfl
  let h32 := pos h (eq136 r) rfl
  let h33 := pos h (eq138 r) rfl
  let h34 := pos h (eq140 r) rfl
  let h35 := pos h (eq1119 r) rfl
  let h36 := pos h (eq1120 r) rfl
  let h37 := pos h (eq1121 r) rfl
  let h38 := pos h (eq1122 r) rfl
  let h39 := pos h (eq1123 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq212 r) rfl
  let h43 := pos h (eq214 r) rfl
  let h44 := pos h (eq749 r) rfl
  let h45 := pos h (eq750 r) rfl
  fourTest r.q 6 0 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_8_up r 6 h4 h5 h6)
    (cut6_4_8_up r 0 h7 h8 h9)
    (cut6_8_z_up r 8 4 h10 h11 h12)
    (cut0_6_z_8p r 6 h13 h14 h15 h16)
    (cut0_4_6_up r 0 h17 h18 h19 h20 h21)
    (cut0_8_6_up r 4 h22 h23 h24 h25)
    (cut4_6_z_8p r 0 h26 h27 h28 h29)
    (cut4_0_z_6p r 0 h30 h31 h32 h33 h34)
    (cut4_8_z_up r 0 4 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 4 8 h40 h41)
    (cut8_0_z_up r 4 6 h42 h43)
    (cut8_4_z_up r 4 0 h44 h45)

theorem seed15798 (r : Model) : Yes (asgn r) (seeds 15798) :=
  moveClause r 15798 (sparseMask 0x3d0102010a010e01120116016001640165016c01c0050c0518051e0524052a05aa05ac05b005ec06ea06f006f60702075207540756075a079e09000908090c09120942094409460948094a095c095e09600b230b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq179 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq726 r) rfl
  let h8 := pos h (eq727 r) rfl
  let h9 := pos h (eq729 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq889 r) rfl
  let h15 := pos h (eq892 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1157 r) rfl
  let h24 := pos h (eq1159 r) rfl
  let h25 := pos h (eq1162 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq942 r) rfl
  let h30 := pos h (eq130 r) rfl
  let h31 := pos h (eq134 r) rfl
  let h32 := pos h (eq136 r) rfl
  let h33 := pos h (eq138 r) rfl
  let h34 := pos h (eq140 r) rfl
  let h35 := pos h (eq1186 r) rfl
  let h36 := pos h (eq1187 r) rfl
  let h37 := pos h (eq1188 r) rfl
  let h38 := pos h (eq1189 r) rfl
  let h39 := pos h (eq1190 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq225 r) rfl
  let h42 := pos h (eq759 r) rfl
  fourTest r.q 6 0 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_9_up r 6 h4 h5 h6)
    (cut6_4_9_up r 0 h7 h8 h9)
    (cut6_9_z_up r 9 4 h10 h11 h12)
    (cut0_6_z_9p r 6 h13 h14 h15 h16)
    (cut0_4_6_up r 0 h17 h18 h19 h20 h21)
    (cut0_9_6_up r 4 h22 h23 h24 h25)
    (cut4_6_z_9p r 0 h26 h27 h28 h29)
    (cut4_0_z_6p r 0 h30 h31 h32 h33 h34)
    (cut4_9_z_up r 0 4 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 4 9 h40)
    (cut9_0_z_up r 4 6 h41)
    (cut9_4_z_up r 4 0 h42)

theorem seed15799 (r : Model) : Yes (asgn r) (seeds 15799) :=
  moveClause r 15799 (sparseMask 0x3d0102010a010e011201160160016401680169050c0518051e0524052a05aa05ac05ae06ea06f006f606fc07520754075607580974097c0980098409ac09ae09b009b209b409c209c409c60b230b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1427 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq179 r) rfl
  let h6 := pos h (eq181 r) rfl
  let h7 := pos h (eq726 r) rfl
  let h8 := pos h (eq727 r) rfl
  let h9 := pos h (eq728 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq889 r) rfl
  let h15 := pos h (eq892 r) rfl
  let h16 := pos h (eq895 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1217 r) rfl
  let h25 := pos h (eq1219 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq130 r) rfl
  let h31 := pos h (eq134 r) rfl
  let h32 := pos h (eq136 r) rfl
  let h33 := pos h (eq138 r) rfl
  let h34 := pos h (eq140 r) rfl
  let h35 := pos h (eq1239 r) rfl
  let h36 := pos h (eq1240 r) rfl
  let h37 := pos h (eq1241 r) rfl
  let h38 := pos h (eq1242 r) rfl
  let h39 := pos h (eq1243 r) rfl
  fourTest r.q 6 0 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_10_up r 6 h4 h5 h6)
    (cut6_4_10_up r 0 h7 h8 h9)
    (cut6_10_z_up r 10 4 h10 h11 h12)
    (cut0_6_z_10p r 6 h13 h14 h15 h16)
    (cut0_4_6_up r 0 h17 h18 h19 h20 h21)
    (cut0_10_6_up r 4 h22 h23 h24 h25)
    (cut4_6_z_10p r 0 h26 h27 h28 h29)
    (cut4_0_z_6p r 0 h30 h31 h32 h33 h34)
    (cut4_10_z_up r 0 4 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 4 10)
    (cut10_0_z_up r 4 6)
    (cut10_4_z_up r 4 0)

theorem seed15800 (r : Model) : Yes (asgn r) (seeds 15800) :=
  moveClause r 15800 (sparseMask 0x3d0138013c01400144015d01640168016c0186018a018e06120618061e062406960698069a06aa06ac06ae06ea06f606fc0702076a076c076e077c077e078007b107be07c407ca08260828082a082c0838083a083c0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq179 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq844 r) rfl
  let h8 := pos h (eq845 r) rfl
  let h9 := pos h (eq846 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq892 r) rfl
  let h15 := pos h (eq895 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq778 r) rfl
  let h18 := pos h (eq781 r) rfl
  let h19 := pos h (eq784 r) rfl
  let h20 := pos h (eq787 r) rfl
  let h21 := pos h (eq992 r) rfl
  let h22 := pos h (eq995 r) rfl
  let h23 := pos h (eq998 r) rfl
  let h24 := pos h (eq950 r) rfl
  let h25 := pos h (eq951 r) rfl
  let h26 := pos h (eq952 r) rfl
  let h27 := pos h (eq157 r) rfl
  let h28 := pos h (eq159 r) rfl
  let h29 := pos h (eq161 r) rfl
  let h30 := pos h (eq163 r) rfl
  let h31 := pos h (eq1044 r) rfl
  let h32 := pos h (eq1045 r) rfl
  let h33 := pos h (eq1046 r) rfl
  let h34 := pos h (eq1047 r) rfl
  let h35 := pos h (eq959 r) rfl
  let h36 := pos h (eq960 r) rfl
  let h37 := pos h (eq961 r) rfl
  let h38 := pos h (eq196 r) rfl
  let h39 := pos h (eq198 r) rfl
  let h40 := pos h (eq200 r) rfl
  let h41 := pos h (eq854 r) rfl
  let h42 := pos h (eq855 r) rfl
  let h43 := pos h (eq856 r) rfl
  fourTest r.q 6 0 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_7_up r 6 h4 h5 h6)
    (cut6_5_7_up r 0 h7 h8 h9)
    (cut6_7_z_up r 7 5 h10 h11 h12)
    (cut0_6_z_7p r 6 h13 h14 h15 h16)
    (cut0_5_6_up r 0 h17 h18 h19 h20)
    (cut0_7_6_5p r h21 h22 h23)
    (cut5_6_z_7p r 0 h24 h25 h26)
    (cut5_0_z_6p r 0 h27 h28 h29 h30)
    (cut5_7_z_up r 0 5 h31 h32 h33 h34)
    (cut7_6_z_up r 5 7 h35 h36 h37)
    (cut7_0_z_up r 5 6 h38 h39 h40)
    (cut7_5_z_up r 5 0 h41 h42 h43)

theorem seed15801 (r : Model) : Yes (asgn r) (seeds 15801) :=
  moveClause r 15801 (sparseMask 0x3d0138013c01400144016001610168016c01a601aa06120618061e062406940698069a06be06c006ea06f006fc07020768076c076e078e0790086508700876087c08ce08d008d208d408de08e008e20b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq843 r) rfl
  let h8 := pos h (eq845 r) rfl
  let h9 := pos h (eq846 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq889 r) rfl
  let h15 := pos h (eq895 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq778 r) rfl
  let h18 := pos h (eq781 r) rfl
  let h19 := pos h (eq784 r) rfl
  let h20 := pos h (eq787 r) rfl
  let h21 := pos h (eq1081 r) rfl
  let h22 := pos h (eq1084 r) rfl
  let h23 := pos h (eq1087 r) rfl
  let h24 := pos h (eq949 r) rfl
  let h25 := pos h (eq951 r) rfl
  let h26 := pos h (eq952 r) rfl
  let h27 := pos h (eq157 r) rfl
  let h28 := pos h (eq159 r) rfl
  let h29 := pos h (eq161 r) rfl
  let h30 := pos h (eq163 r) rfl
  let h31 := pos h (eq1128 r) rfl
  let h32 := pos h (eq1129 r) rfl
  let h33 := pos h (eq1130 r) rfl
  let h34 := pos h (eq1131 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq212 r) rfl
  let h38 := pos h (eq214 r) rfl
  let h39 := pos h (eq864 r) rfl
  let h40 := pos h (eq865 r) rfl
  fourTest r.q 6 0 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_8_up r 6 h4 h5 h6)
    (cut6_5_8_up r 0 h7 h8 h9)
    (cut6_8_z_up r 8 5 h10 h11 h12)
    (cut0_6_z_8p r 6 h13 h14 h15 h16)
    (cut0_5_6_up r 0 h17 h18 h19 h20)
    (cut0_8_6_5p r h21 h22 h23)
    (cut5_6_z_8p r 0 h24 h25 h26)
    (cut5_0_z_6p r 0 h27 h28 h29 h30)
    (cut5_8_z_up r 0 5 h31 h32 h33 h34)
    (cut8_6_z_up r 5 8 h35 h36)
    (cut8_0_z_up r 5 6 h37 h38)
    (cut8_5_z_up r 5 0 h39 h40)

theorem seed15802 (r : Model) : Yes (asgn r) (seeds 15802) :=
  moveClause r 15802 (sparseMask 0x3d0138013c01400144016001640165016c01c006120618061e062406940696069a06d006ea06f006f607020768076a076e079e08fd0908090c09120950095209540956095c095e09600b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq179 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq843 r) rfl
  let h8 := pos h (eq844 r) rfl
  let h9 := pos h (eq846 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq889 r) rfl
  let h15 := pos h (eq892 r) rfl
  let h16 := pos h (eq898 r) rfl
  let h17 := pos h (eq778 r) rfl
  let h18 := pos h (eq781 r) rfl
  let h19 := pos h (eq784 r) rfl
  let h20 := pos h (eq787 r) rfl
  let h21 := pos h (eq1157 r) rfl
  let h22 := pos h (eq1159 r) rfl
  let h23 := pos h (eq1162 r) rfl
  let h24 := pos h (eq949 r) rfl
  let h25 := pos h (eq950 r) rfl
  let h26 := pos h (eq952 r) rfl
  let h27 := pos h (eq157 r) rfl
  let h28 := pos h (eq159 r) rfl
  let h29 := pos h (eq161 r) rfl
  let h30 := pos h (eq163 r) rfl
  let h31 := pos h (eq1193 r) rfl
  let h32 := pos h (eq1194 r) rfl
  let h33 := pos h (eq1195 r) rfl
  let h34 := pos h (eq1196 r) rfl
  let h35 := pos h (eq976 r) rfl
  let h36 := pos h (eq225 r) rfl
  let h37 := pos h (eq873 r) rfl
  fourTest r.q 6 0 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_9_up r 6 h4 h5 h6)
    (cut6_5_9_up r 0 h7 h8 h9)
    (cut6_9_z_up r 9 5 h10 h11 h12)
    (cut0_6_z_9p r 6 h13 h14 h15 h16)
    (cut0_5_6_up r 0 h17 h18 h19 h20)
    (cut0_9_6_5p r h21 h22 h23)
    (cut5_6_z_9p r 0 h24 h25 h26)
    (cut5_0_z_6p r 0 h27 h28 h29 h30)
    (cut5_9_z_up r 0 5 h31 h32 h33 h34)
    (cut9_6_z_up r 5 9 h35)
    (cut9_0_z_up r 5 6 h36)
    (cut9_5_z_up r 5 0 h37)

theorem seed15803 (r : Model) : Yes (asgn r) (seeds 15803) :=
  moveClause r 15803 (sparseMask 0x3d0138013c01400144016001640168016906120618061e062406940696069806ea06f006f606fc0768076a076c0971097c0980098409b809ba09bc09be09c209c409c60b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq179 r) rfl
  let h6 := pos h (eq181 r) rfl
  let h7 := pos h (eq843 r) rfl
  let h8 := pos h (eq844 r) rfl
  let h9 := pos h (eq845 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq886 r) rfl
  let h14 := pos h (eq889 r) rfl
  let h15 := pos h (eq892 r) rfl
  let h16 := pos h (eq895 r) rfl
  let h17 := pos h (eq778 r) rfl
  let h18 := pos h (eq781 r) rfl
  let h19 := pos h (eq784 r) rfl
  let h20 := pos h (eq787 r) rfl
  let h21 := pos h (eq1215 r) rfl
  let h22 := pos h (eq1217 r) rfl
  let h23 := pos h (eq1219 r) rfl
  let h24 := pos h (eq949 r) rfl
  let h25 := pos h (eq950 r) rfl
  let h26 := pos h (eq951 r) rfl
  let h27 := pos h (eq157 r) rfl
  let h28 := pos h (eq159 r) rfl
  let h29 := pos h (eq161 r) rfl
  let h30 := pos h (eq163 r) rfl
  let h31 := pos h (eq1245 r) rfl
  let h32 := pos h (eq1246 r) rfl
  let h33 := pos h (eq1247 r) rfl
  let h34 := pos h (eq1248 r) rfl
  fourTest r.q 6 0 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_10_up r 6 h4 h5 h6)
    (cut6_5_10_up r 0 h7 h8 h9)
    (cut6_10_z_up r 10 5 h10 h11 h12)
    (cut0_6_z_10p r 6 h13 h14 h15 h16)
    (cut0_5_6_up r 0 h17 h18 h19 h20)
    (cut0_10_6_5p r h21 h22 h23)
    (cut5_6_z_10p r 0 h24 h25 h26)
    (cut5_0_z_6p r 0 h27 h28 h29 h30)
    (cut5_10_z_up r 0 5 h31 h32 h33 h34)
    (cut10_6_z_up r 5 10)
    (cut10_0_z_up r 5 6)
    (cut10_5_z_up r 5 0)

theorem seed15804 (r : Model) : Yes (asgn r) (seeds 15804) :=
  moveClause r 15804 (sparseMask 0x3d016001610168016c0186018a018e01a601aa06ea06f006fc0702077e0780078e079007b407be07c407ca083a083c0848084a0868086d0876087c08e008e208ec08ee0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq1054 r) rfl
  let h8 := pos h (eq1055 r) rfl
  let h9 := pos h (eq1137 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq889 r) rfl
  let h13 := pos h (eq895 r) rfl
  let h14 := pos h (eq898 r) rfl
  let h15 := pos h (eq987 r) rfl
  let h16 := pos h (eq992 r) rfl
  let h17 := pos h (eq995 r) rfl
  let h18 := pos h (eq998 r) rfl
  let h19 := pos h (eq1077 r) rfl
  let h20 := pos h (eq1084 r) rfl
  let h21 := pos h (eq1087 r) rfl
  let h22 := pos h (eq960 r) rfl
  let h23 := pos h (eq961 r) rfl
  let h24 := pos h (eq196 r) rfl
  let h25 := pos h (eq198 r) rfl
  let h26 := pos h (eq200 r) rfl
  let h27 := pos h (eq1143 r) rfl
  let h28 := pos h (eq1144 r) rfl
  let h29 := pos h (eq968 r) rfl
  let h30 := pos h (eq969 r) rfl
  let h31 := pos h (eq212 r) rfl
  let h32 := pos h (eq214 r) rfl
  let h33 := pos h (eq1061 r) rfl
  let h34 := pos h (eq1062 r) rfl
  fourTest r.q 6 0 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_8_up r 6 h4 h5 h6)
    (cut6_7_8_up r 0 h7 h8)
    (cut6_8_z_7p r 8 h9 h10)
    (cut0_6_z_8p r 6 h11 h12 h13 h14)
    (cut0_7_6_up r 0 h15 h16 h17 h18)
    (cut0_8_6_7p r h19 h20 h21)
    (cut7_6_z_8p r 0 h22 h23)
    (cut7_0_z_up r 0 6 h24 h25 h26)
    (cut7_8_z_up r 0 7 h27 h28)
    (cut8_6_z_up r 7 8 h29 h30)
    (cut8_0_z_up r 7 6 h31 h32)
    (cut8_7_z_up r 7 0 h33 h34)

theorem seed15805 (r : Model) : Yes (asgn r) (seeds 15805) :=
  moveClause r 15805 (sparseMask 0x3d016001640165016c0186018a018e01c006ea06f006f60702077c0780079e07b407be07c407ca0838083c085609000905090c0912095e0960096609680c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq179 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq1053 r) rfl
  let h8 := pos h (eq1055 r) rfl
  let h9 := pos h (eq1200 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq889 r) rfl
  let h13 := pos h (eq892 r) rfl
  let h14 := pos h (eq898 r) rfl
  let h15 := pos h (eq987 r) rfl
  let h16 := pos h (eq992 r) rfl
  let h17 := pos h (eq995 r) rfl
  let h18 := pos h (eq998 r) rfl
  let h19 := pos h (eq1153 r) rfl
  let h20 := pos h (eq1159 r) rfl
  let h21 := pos h (eq1162 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq961 r) rfl
  let h24 := pos h (eq196 r) rfl
  let h25 := pos h (eq198 r) rfl
  let h26 := pos h (eq200 r) rfl
  let h27 := pos h (eq1204 r) rfl
  let h28 := pos h (eq1205 r) rfl
  let h29 := pos h (eq976 r) rfl
  let h30 := pos h (eq225 r) rfl
  let h31 := pos h (eq1068 r) rfl
  fourTest r.q 6 0 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_9_up r 6 h4 h5 h6)
    (cut6_7_9_up r 0 h7 h8)
    (cut6_9_z_7p r 9 h9 h10)
    (cut0_6_z_9p r 6 h11 h12 h13 h14)
    (cut0_7_6_up r 0 h15 h16 h17 h18)
    (cut0_9_6_7p r h19 h20 h21)
    (cut7_6_z_9p r 0 h22 h23)
    (cut7_0_z_up r 0 6 h24 h25 h26)
    (cut7_9_z_up r 0 7 h27 h28)
    (cut9_6_z_up r 7 9 h29)
    (cut9_0_z_up r 7 6 h30)
    (cut9_7_z_up r 7 0 h31)

theorem seed15806 (r : Model) : Yes (asgn r) (seeds 15806) :=
  moveClause r 15806 (sparseMask 0x3d01600164016801690186018a018e06ea06f006f606fc077c077e07b407be07c407ca0838083a097409790980098409c409c609ca09cc0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq179 r) rfl
  let h6 := pos h (eq181 r) rfl
  let h7 := pos h (eq1053 r) rfl
  let h8 := pos h (eq1054 r) rfl
  let h9 := pos h (eq1251 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq889 r) rfl
  let h13 := pos h (eq892 r) rfl
  let h14 := pos h (eq895 r) rfl
  let h15 := pos h (eq987 r) rfl
  let h16 := pos h (eq992 r) rfl
  let h17 := pos h (eq995 r) rfl
  let h18 := pos h (eq998 r) rfl
  let h19 := pos h (eq1211 r) rfl
  let h20 := pos h (eq1217 r) rfl
  let h21 := pos h (eq1219 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq196 r) rfl
  let h25 := pos h (eq198 r) rfl
  let h26 := pos h (eq200 r) rfl
  let h27 := pos h (eq1254 r) rfl
  let h28 := pos h (eq1255 r) rfl
  fourTest r.q 6 0 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_10_up r 6 h4 h5 h6)
    (cut6_7_10_up r 0 h7 h8)
    (cut6_10_z_7p r 10 h9 h10)
    (cut0_6_z_10p r 6 h11 h12 h13 h14)
    (cut0_7_6_up r 0 h15 h16 h17 h18)
    (cut0_10_6_7p r h19 h20 h21)
    (cut7_6_z_10p r 0 h22 h23)
    (cut7_0_z_up r 0 6 h24 h25 h26)
    (cut7_10_z_up r 0 7 h27 h28)
    (cut10_6_z_up r 7 10)
    (cut10_0_z_up r 7 6)
    (cut10_7_z_up r 7 0)

theorem seed15807 (r : Model) : Yes (asgn r) (seeds 15807) :=
  moveClause r 15807 (sparseMask 0x3d015d01640168016c018a018e01a601aa06ea06f606fc0702077e0780078e079007b407bb07c407ca083a083c0848084a086808700876087c08e008e208ec08ee0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq179 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq1137 r) rfl
  let h8 := pos h (eq1138 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq892 r) rfl
  let h13 := pos h (eq895 r) rfl
  let h14 := pos h (eq898 r) rfl
  let h15 := pos h (eq1077 r) rfl
  let h16 := pos h (eq1081 r) rfl
  let h17 := pos h (eq1084 r) rfl
  let h18 := pos h (eq1087 r) rfl
  let h19 := pos h (eq987 r) rfl
  let h20 := pos h (eq995 r) rfl
  let h21 := pos h (eq998 r) rfl
  let h22 := pos h (eq968 r) rfl
  let h23 := pos h (eq969 r) rfl
  let h24 := pos h (eq212 r) rfl
  let h25 := pos h (eq214 r) rfl
  let h26 := pos h (eq1061 r) rfl
  let h27 := pos h (eq1062 r) rfl
  let h28 := pos h (eq960 r) rfl
  let h29 := pos h (eq961 r) rfl
  let h30 := pos h (eq198 r) rfl
  let h31 := pos h (eq200 r) rfl
  let h32 := pos h (eq1143 r) rfl
  let h33 := pos h (eq1144 r) rfl
  fourTest r.q 6 0 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_0_7_up r 6 h4 h5 h6)
    (cut6_8_7_up r 0 h7 h8)
    (cut6_7_z_8p r 7 h9 h10)
    (cut0_6_z_7p r 6 h11 h12 h13 h14)
    (cut0_8_6_up r 0 h15 h16 h17 h18)
    (cut0_7_6_8p r h19 h20 h21)
    (cut8_6_z_up r 0 7 h22 h23)
    (cut8_0_z_up r 0 6 h24 h25)
    (cut8_7_z_up r 0 8 h26 h27)
    (cut7_6_8_up r 7 h28 h29)
    (cut7_0_8_up r 6 h30 h31)
    (cut7_8_z_up r 8 0 h32 h33)

theorem seed15808 (r : Model) : Yes (asgn r) (seeds 15808) :=
  moveClause r 15808 (sparseMask 0x3d016001640165016c01a601aa01c006ea06f006f607020790079e086808700876087c08de08e208f60900090809090912095c0960096e0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq179 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1138 r) rfl
  let h9 := pos h (eq1199 r) rfl
  let h10 := pos h (eq1201 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq889 r) rfl
  let h13 := pos h (eq892 r) rfl
  let h14 := pos h (eq898 r) rfl
  let h15 := pos h (eq1077 r) rfl
  let h16 := pos h (eq1081 r) rfl
  let h17 := pos h (eq1084 r) rfl
  let h18 := pos h (eq1087 r) rfl
  let h19 := pos h (eq1153 r) rfl
  let h20 := pos h (eq1157 r) rfl
  let h21 := pos h (eq1162 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq212 r) rfl
  let h24 := pos h (eq214 r) rfl
  let h25 := pos h (eq1208 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq225 r) rfl
  let h28 := pos h (eq1148 r) rfl
  fourTest r.q 6 0 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_9_up r 6 h4 h5 h6)
    (cut6_8_9_up r 0 h7 h8)
    (cut6_9_z_8p r 9 h9 h10)
    (cut0_6_z_9p r 6 h11 h12 h13 h14)
    (cut0_8_6_up r 0 h15 h16 h17 h18)
    (cut0_9_6_8p r h19 h20 h21)
    (cut8_6_z_9p r 0 h22)
    (cut8_0_z_up r 0 6 h23 h24)
    (cut8_9_z_up r 0 8 h25)
    (cut9_6_z_up r 8 9 h26)
    (cut9_0_z_up r 8 6 h27)
    (cut9_8_z_up r 8 0 h28)

theorem seed15809 (r : Model) : Yes (asgn r) (seeds 15809) :=
  moveClause r 15809 (sparseMask 0x3d016001640168016901a601aa06ea06f006f606fc078e086808700876087c08de08e00974097c097d098409c209c609d00c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq179 r) rfl
  let h6 := pos h (eq181 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1137 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq889 r) rfl
  let h13 := pos h (eq892 r) rfl
  let h14 := pos h (eq895 r) rfl
  let h15 := pos h (eq1077 r) rfl
  let h16 := pos h (eq1081 r) rfl
  let h17 := pos h (eq1084 r) rfl
  let h18 := pos h (eq1087 r) rfl
  let h19 := pos h (eq1211 r) rfl
  let h20 := pos h (eq1215 r) rfl
  let h21 := pos h (eq1219 r) rfl
  let h22 := pos h (eq968 r) rfl
  let h23 := pos h (eq212 r) rfl
  let h24 := pos h (eq214 r) rfl
  let h25 := pos h (eq1257 r) rfl
  fourTest r.q 6 0 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_10_up r 6 h4 h5 h6)
    (cut6_8_10_up r 0 h7 h8)
    (cut6_10_z_8p r 10 h9 h10)
    (cut0_6_z_10p r 6 h11 h12 h13 h14)
    (cut0_8_6_up r 0 h15 h16 h17 h18)
    (cut0_10_6_8p r h19 h20 h21)
    (cut8_6_z_10p r 0 h22)
    (cut8_0_z_up r 0 6 h23 h24)
    (cut8_10_z_up r 0 8 h25)
    (cut10_6_z_up r 8 10)
    (cut10_0_z_up r 8 6)
    (cut10_8_z_up r 8 0)

theorem seed15810 (r : Model) : Yes (asgn r) (seeds 15810) :=
  moveClause r 15810 (sparseMask 0x3d015d01640168016c0186018e01c006ea06f606fc0702077c0780079e07b407be07c107ca0838083c085609000908090c0912095e0960096609680c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq179 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq1200 r) rfl
  let h8 := pos h (eq1201 r) rfl
  let h9 := pos h (eq1053 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq892 r) rfl
  let h13 := pos h (eq895 r) rfl
  let h14 := pos h (eq898 r) rfl
  let h15 := pos h (eq1153 r) rfl
  let h16 := pos h (eq1157 r) rfl
  let h17 := pos h (eq1159 r) rfl
  let h18 := pos h (eq1162 r) rfl
  let h19 := pos h (eq987 r) rfl
  let h20 := pos h (eq992 r) rfl
  let h21 := pos h (eq998 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq225 r) rfl
  let h24 := pos h (eq1068 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq961 r) rfl
  let h27 := pos h (eq196 r) rfl
  let h28 := pos h (eq200 r) rfl
  let h29 := pos h (eq1204 r) rfl
  let h30 := pos h (eq1205 r) rfl
  fourTest r.q 6 0 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_0_7_up r 6 h4 h5 h6)
    (cut6_9_7_up r 0 h7 h8)
    (cut6_7_z_9p r 7 h9 h10)
    (cut0_6_z_7p r 6 h11 h12 h13 h14)
    (cut0_9_6_up r 0 h15 h16 h17 h18)
    (cut0_7_6_9p r h19 h20 h21)
    (cut9_6_z_up r 0 7 h22)
    (cut9_0_z_up r 0 6 h23)
    (cut9_7_z_up r 0 9 h24)
    (cut7_6_9_up r 7 h25 h26)
    (cut7_0_9_up r 6 h27 h28)
    (cut7_9_z_up r 9 0 h29 h30)

theorem seed15811 (r : Model) : Yes (asgn r) (seeds 15811) :=
  moveClause r 15811 (sparseMask 0x3d016001610168016c01aa01c006ea06f006fc07020790079e086808700873087c08de08e208f609000908090c0912095c0960096e0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq1199 r) rfl
  let h8 := pos h (eq1201 r) rfl
  let h9 := pos h (eq1136 r) rfl
  let h10 := pos h (eq1138 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq889 r) rfl
  let h13 := pos h (eq895 r) rfl
  let h14 := pos h (eq898 r) rfl
  let h15 := pos h (eq1153 r) rfl
  let h16 := pos h (eq1157 r) rfl
  let h17 := pos h (eq1159 r) rfl
  let h18 := pos h (eq1162 r) rfl
  let h19 := pos h (eq1077 r) rfl
  let h20 := pos h (eq1081 r) rfl
  let h21 := pos h (eq1087 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq225 r) rfl
  let h24 := pos h (eq1148 r) rfl
  let h25 := pos h (eq969 r) rfl
  let h26 := pos h (eq214 r) rfl
  let h27 := pos h (eq1208 r) rfl
  fourTest r.q 6 0 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_0_8_up r 6 h4 h5 h6)
    (cut6_9_8_up r 0 h7 h8)
    (cut6_8_z_9p r 8 h9 h10)
    (cut0_6_z_8p r 6 h11 h12 h13 h14)
    (cut0_9_6_up r 0 h15 h16 h17 h18)
    (cut0_8_6_9p r h19 h20 h21)
    (cut9_6_z_up r 0 8 h22)
    (cut9_0_z_up r 0 6 h23)
    (cut9_8_z_up r 0 9 h24)
    (cut8_6_9_up r 8 h25)
    (cut8_0_9_up r 6 h26)
    (cut8_9_z_up r 9 0 h27)

theorem seed15812 (r : Model) : Yes (asgn r) (seeds 15812) :=
  moveClause r 15812 (sparseMask 0x3d016001640168016901c006ea06f006f606fc09000908090c0912095c095e0974097c0980098109c209c40c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq179 r) rfl
  let h6 := pos h (eq181 r) rfl
  let h7 := pos h (eq1199 r) rfl
  let h8 := pos h (eq1200 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1251 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq889 r) rfl
  let h13 := pos h (eq892 r) rfl
  let h14 := pos h (eq895 r) rfl
  let h15 := pos h (eq1153 r) rfl
  let h16 := pos h (eq1157 r) rfl
  let h17 := pos h (eq1159 r) rfl
  let h18 := pos h (eq1162 r) rfl
  let h19 := pos h (eq1211 r) rfl
  let h20 := pos h (eq1215 r) rfl
  let h21 := pos h (eq1217 r) rfl
  let h22 := pos h (eq225 r) rfl
  fourTest r.q 6 0 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_0_10_up r 6 h4 h5 h6)
    (cut6_9_10_up r 0 h7 h8)
    (cut6_10_z_9p r 10 h9 h10)
    (cut0_6_z_10p r 6 h11 h12 h13 h14)
    (cut0_9_6_up r 0 h15 h16 h17 h18)
    (cut0_10_6_9p r h19 h20 h21)
    (cut9_6_z_10p r 0)
    (cut9_0_z_up r 0 6 h22)
    (cut9_10_z_up r 0 9)
    (cut10_6_z_up r 9 10)
    (cut10_0_z_up r 9 6)
    (cut10_9_z_up r 9 0)

theorem seed15813 (r : Model) : Yes (asgn r) (seeds 15813) :=
  moveClause r 15813 (sparseMask 0x3d015d01640168016c0186018a06ea06f606fc0702077c077e07b407be07c407c70838083a0974097c0980098409c409c609ca09cc0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq179 r) rfl
  let h5 := pos h (eq181 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq1251 r) rfl
  let h8 := pos h (eq1252 r) rfl
  let h9 := pos h (eq1053 r) rfl
  let h10 := pos h (eq1054 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq892 r) rfl
  let h13 := pos h (eq895 r) rfl
  let h14 := pos h (eq898 r) rfl
  let h15 := pos h (eq1211 r) rfl
  let h16 := pos h (eq1215 r) rfl
  let h17 := pos h (eq1217 r) rfl
  let h18 := pos h (eq1219 r) rfl
  let h19 := pos h (eq987 r) rfl
  let h20 := pos h (eq992 r) rfl
  let h21 := pos h (eq995 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq196 r) rfl
  let h25 := pos h (eq198 r) rfl
  let h26 := pos h (eq1254 r) rfl
  let h27 := pos h (eq1255 r) rfl
  fourTest r.q 6 0 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_0_7_up r 6 h4 h5 h6)
    (cut6_10_7_up r 0 h7 h8)
    (cut6_7_z_10p r 7 h9 h10)
    (cut0_6_z_7p r 6 h11 h12 h13 h14)
    (cut0_10_6_up r 0 h15 h16 h17 h18)
    (cut0_7_6_10p r h19 h20 h21)
    (cut10_6_z_up r 0 7)
    (cut10_0_z_up r 0 6)
    (cut10_7_z_up r 0 10)
    (cut7_6_10_up r 7 h22 h23)
    (cut7_0_10_up r 6 h24 h25)
    (cut7_10_z_up r 10 0 h26 h27)

theorem seed15814 (r : Model) : Yes (asgn r) (seeds 15814) :=
  moveClause r 15814 (sparseMask 0x3d016001640165016c06ea06f006f6070209000908090c090f095c095e0974097c0980098409c209c40ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq32 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq177 r) rfl
  let h5 := pos h (eq179 r) rfl
  let h6 := pos h (eq183 r) rfl
  let h7 := pos h (eq1250 r) rfl
  let h8 := pos h (eq1251 r) rfl
  let h9 := pos h (eq1199 r) rfl
  let h10 := pos h (eq1200 r) rfl
  let h11 := pos h (eq886 r) rfl
  let h12 := pos h (eq889 r) rfl
  let h13 := pos h (eq892 r) rfl
  let h14 := pos h (eq898 r) rfl
  let h15 := pos h (eq1211 r) rfl
  let h16 := pos h (eq1215 r) rfl
  let h17 := pos h (eq1217 r) rfl
  let h18 := pos h (eq1219 r) rfl
  let h19 := pos h (eq1153 r) rfl
  let h20 := pos h (eq1157 r) rfl
  let h21 := pos h (eq1159 r) rfl
  fourTest r.q 6 0 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_0_9_up r 6 h4 h5 h6)
    (cut6_10_9_up r 0 h7 h8)
    (cut6_9_z_10p r 9 h9 h10)
    (cut0_6_z_9p r 6 h11 h12 h13 h14)
    (cut0_10_6_up r 0 h15 h16 h17 h18)
    (cut0_9_6_10p r h19 h20 h21)
    (cut10_6_z_up r 0 9)
    (cut10_0_z_up r 0 6)
    (cut10_9_z_up r 0 10)
    (cut9_6_10_up r 9)
    (cut9_0_10_up r 6)
    (cut9_10_z_up r 10 0)

theorem seed15815 (r : Model) : Yes (asgn r) (seeds 15815) :=
  moveClause r 15815 (sparseMask 0x36004a0054005e0068015d01640168016c0186018a018e01e201e501ee01f401fa020002940296029802aa02ac02ae06ea06f606fc07020710071407160718077c077e078007b407b807be07c407ca07d607da07dc07de0838083a083c0a4f0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq331 r) rfl
  let h5 := pos h (eq332 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq179 r) rfl
  let h8 := pos h (eq181 r) rfl
  let h9 := pos h (eq183 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq28 r) rfl
  let h18 := pos h (eq38 r) rfl
  let h19 := pos h (eq43 r) rfl
  let h20 := pos h (eq48 r) rfl
  let h21 := pos h (eq53 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1006 r) rfl
  let h24 := pos h (eq1007 r) rfl
  let h25 := pos h (eq1008 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq892 r) rfl
  let h28 := pos h (eq895 r) rfl
  let h29 := pos h (eq898 r) rfl
  let h30 := pos h (eq242 r) rfl
  let h31 := pos h (eq248 r) rfl
  let h32 := pos h (eq251 r) rfl
  let h33 := pos h (eq254 r) rfl
  let h34 := pos h (eq257 r) rfl
  let h35 := pos h (eq987 r) rfl
  let h36 := pos h (eq989 r) rfl
  let h37 := pos h (eq992 r) rfl
  let h38 := pos h (eq995 r) rfl
  let h39 := pos h (eq998 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq342 r) rfl
  let h44 := pos h (eq343 r) rfl
  let h45 := pos h (eq344 r) rfl
  let h46 := pos h (eq196 r) rfl
  let h47 := pos h (eq198 r) rfl
  let h48 := pos h (eq200 r) rfl
  fourTest r.q 6 1 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_7_up r 6 h4 h5 h6)
    (cut6_0_7_up r 1 h7 h8 h9)
    (cut6_7_z_up r 7 0 h10 h11 h12)
    (cut1_6_z_7p r 6 h13 h14 h15 h16)
    (cut1_0_6_up r 1 h17 h18 h19 h20 h21)
    (cut1_7_6_up r 0 h22 h23 h24 h25)
    (cut0_6_z_7p r 1 h26 h27 h28 h29)
    (cut0_1_z_6p r 1 h30 h31 h32 h33 h34)
    (cut0_7_z_up r 1 0 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 0 7 h40 h41 h42)
    (cut7_1_z_up r 0 6 h43 h44 h45)
    (cut7_0_z_up r 0 1 h46 h47 h48)

theorem seed15816 (r : Model) : Yes (asgn r) (seeds 15816) :=
  moveClause r 15816 (sparseMask 0x36004a0054005e0068016001610168016c01a601aa01e201e501ee01f401fa020002920296029802c002c206ea06f006fc07020710071207160718078e07900868086c08700876087c0886088a088c088e08de08e008e20a4f0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq332 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq177 r) rfl
  let h8 := pos h (eq181 r) rfl
  let h9 := pos h (eq183 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq28 r) rfl
  let h18 := pos h (eq38 r) rfl
  let h19 := pos h (eq43 r) rfl
  let h20 := pos h (eq48 r) rfl
  let h21 := pos h (eq53 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1094 r) rfl
  let h24 := pos h (eq1095 r) rfl
  let h25 := pos h (eq1096 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq895 r) rfl
  let h29 := pos h (eq898 r) rfl
  let h30 := pos h (eq242 r) rfl
  let h31 := pos h (eq248 r) rfl
  let h32 := pos h (eq251 r) rfl
  let h33 := pos h (eq254 r) rfl
  let h34 := pos h (eq257 r) rfl
  let h35 := pos h (eq1077 r) rfl
  let h36 := pos h (eq1079 r) rfl
  let h37 := pos h (eq1081 r) rfl
  let h38 := pos h (eq1084 r) rfl
  let h39 := pos h (eq1087 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq353 r) rfl
  let h43 := pos h (eq354 r) rfl
  let h44 := pos h (eq212 r) rfl
  let h45 := pos h (eq214 r) rfl
  fourTest r.q 6 1 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_8_up r 6 h4 h5 h6)
    (cut6_0_8_up r 1 h7 h8 h9)
    (cut6_8_z_up r 8 0 h10 h11 h12)
    (cut1_6_z_8p r 6 h13 h14 h15 h16)
    (cut1_0_6_up r 1 h17 h18 h19 h20 h21)
    (cut1_8_6_up r 0 h22 h23 h24 h25)
    (cut0_6_z_8p r 1 h26 h27 h28 h29)
    (cut0_1_z_6p r 1 h30 h31 h32 h33 h34)
    (cut0_8_z_up r 1 0 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 0 8 h40 h41)
    (cut8_1_z_up r 0 6 h42 h43)
    (cut8_0_z_up r 0 1 h44 h45)

theorem seed15817 (r : Model) : Yes (asgn r) (seeds 15817) :=
  moveClause r 15817 (sparseMask 0x15d01e50218021c021e0220022202940296029802aa02ac02ae0326032a032c032e033003a203a403a603b803ba03bc07100714071607180726072a072c072e077c077e078007d607da07dc07de07ea07ec07ee07f007f20838083a083c09e30aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq331 r) rfl
  let h5 := pos h (eq332 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq466 r) rfl
  let h8 := pos h (eq467 r) rfl
  let h9 := pos h (eq468 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq406 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1006 r) rfl
  let h24 := pos h (eq1007 r) rfl
  let h25 := pos h (eq1008 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq918 r) rfl
  let h28 := pos h (eq919 r) rfl
  let h29 := pos h (eq920 r) rfl
  let h30 := pos h (eq269 r) rfl
  let h31 := pos h (eq271 r) rfl
  let h32 := pos h (eq272 r) rfl
  let h33 := pos h (eq273 r) rfl
  let h34 := pos h (eq274 r) rfl
  let h35 := pos h (eq1014 r) rfl
  let h36 := pos h (eq1015 r) rfl
  let h37 := pos h (eq1016 r) rfl
  let h38 := pos h (eq1017 r) rfl
  let h39 := pos h (eq1018 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq342 r) rfl
  let h44 := pos h (eq343 r) rfl
  let h45 := pos h (eq344 r) rfl
  let h46 := pos h (eq477 r) rfl
  let h47 := pos h (eq478 r) rfl
  let h48 := pos h (eq479 r) rfl
  fourTest r.q 6 1 2 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_7_up r 6 h4 h5 h6)
    (cut6_2_7_up r 1 h7 h8 h9)
    (cut6_7_z_up r 7 2 h10 h11 h12)
    (cut1_6_z_7p r 6 h13 h14 h15 h16)
    (cut1_2_6_up r 1 h17 h18 h19 h20 h21)
    (cut1_7_6_up r 2 h22 h23 h24 h25)
    (cut2_6_z_7p r 1 h26 h27 h28 h29)
    (cut2_1_z_6p r 1 h30 h31 h32 h33 h34)
    (cut2_7_z_up r 1 2 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 2 7 h40 h41 h42)
    (cut7_1_z_up r 2 6 h43 h44 h45)
    (cut7_2_z_up r 2 1 h46 h47 h48)

theorem seed15818 (r : Model) : Yes (asgn r) (seeds 15818) :=
  moveClause r 15818 (sparseMask 0x16101e50218021c021e0220022202920296029802c002c20326032a032c032e033003a003a403a603ce03d0071007120716071807260728072c072e078e07900886088a088c088e0898089a089c089e08a008de08e008e209e30aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq332 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq465 r) rfl
  let h8 := pos h (eq467 r) rfl
  let h9 := pos h (eq468 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq406 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1094 r) rfl
  let h24 := pos h (eq1095 r) rfl
  let h25 := pos h (eq1096 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq919 r) rfl
  let h29 := pos h (eq920 r) rfl
  let h30 := pos h (eq269 r) rfl
  let h31 := pos h (eq271 r) rfl
  let h32 := pos h (eq272 r) rfl
  let h33 := pos h (eq273 r) rfl
  let h34 := pos h (eq274 r) rfl
  let h35 := pos h (eq1101 r) rfl
  let h36 := pos h (eq1102 r) rfl
  let h37 := pos h (eq1103 r) rfl
  let h38 := pos h (eq1104 r) rfl
  let h39 := pos h (eq1105 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq353 r) rfl
  let h43 := pos h (eq354 r) rfl
  let h44 := pos h (eq488 r) rfl
  let h45 := pos h (eq489 r) rfl
  fourTest r.q 6 1 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_8_up r 6 h4 h5 h6)
    (cut6_2_8_up r 1 h7 h8 h9)
    (cut6_8_z_up r 8 2 h10 h11 h12)
    (cut1_6_z_8p r 6 h13 h14 h15 h16)
    (cut1_2_6_up r 1 h17 h18 h19 h20 h21)
    (cut1_8_6_up r 2 h22 h23 h24 h25)
    (cut2_6_z_8p r 1 h26 h27 h28 h29)
    (cut2_1_z_6p r 1 h30 h31 h32 h33 h34)
    (cut2_8_z_up r 1 2 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 2 8 h40 h41)
    (cut8_1_z_up r 2 6 h42 h43)
    (cut8_2_z_up r 2 1 h44 h45)

theorem seed15819 (r : Model) : Yes (asgn r) (seeds 15819) :=
  moveClause r 15819 (sparseMask 0x16501e50218021c021e0220022202920294029802d40326032a032c032e033003a003a203a603e2071007120714071807260728072a072e079e0918091c091e092009260928092a092c092e095c095e096009e30aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq331 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq465 r) rfl
  let h8 := pos h (eq466 r) rfl
  let h9 := pos h (eq468 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq406 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1167 r) rfl
  let h24 := pos h (eq1168 r) rfl
  let h25 := pos h (eq1169 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq918 r) rfl
  let h29 := pos h (eq920 r) rfl
  let h30 := pos h (eq269 r) rfl
  let h31 := pos h (eq271 r) rfl
  let h32 := pos h (eq272 r) rfl
  let h33 := pos h (eq273 r) rfl
  let h34 := pos h (eq274 r) rfl
  let h35 := pos h (eq1172 r) rfl
  let h36 := pos h (eq1173 r) rfl
  let h37 := pos h (eq1174 r) rfl
  let h38 := pos h (eq1175 r) rfl
  let h39 := pos h (eq1176 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq363 r) rfl
  let h42 := pos h (eq498 r) rfl
  fourTest r.q 6 1 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_9_up r 6 h4 h5 h6)
    (cut6_2_9_up r 1 h7 h8 h9)
    (cut6_9_z_up r 9 2 h10 h11 h12)
    (cut1_6_z_9p r 6 h13 h14 h15 h16)
    (cut1_2_6_up r 1 h17 h18 h19 h20 h21)
    (cut1_9_6_up r 2 h22 h23 h24 h25)
    (cut2_6_z_9p r 1 h26 h27 h28 h29)
    (cut2_1_z_6p r 1 h30 h31 h32 h33 h34)
    (cut2_9_z_up r 1 2 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 2 9 h40)
    (cut9_1_z_up r 2 6 h41)
    (cut9_2_z_up r 2 1 h42)

theorem seed15820 (r : Model) : Yes (asgn r) (seeds 15820) :=
  moveClause r 15820 (sparseMask 0x16901e50218021c021e022002220292029402960326032a032c032e033003a003a203a4071007120714071607260728072a072c0988098c098e0990099409960998099a099c09c209c409c609e30ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq331 r) rfl
  let h6 := pos h (eq332 r) rfl
  let h7 := pos h (eq465 r) rfl
  let h8 := pos h (eq466 r) rfl
  let h9 := pos h (eq467 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq908 r) rfl
  let h17 := pos h (eq404 r) rfl
  let h18 := pos h (eq406 r) rfl
  let h19 := pos h (eq407 r) rfl
  let h20 := pos h (eq408 r) rfl
  let h21 := pos h (eq409 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1224 r) rfl
  let h25 := pos h (eq1225 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq918 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq269 r) rfl
  let h31 := pos h (eq271 r) rfl
  let h32 := pos h (eq272 r) rfl
  let h33 := pos h (eq273 r) rfl
  let h34 := pos h (eq274 r) rfl
  let h35 := pos h (eq1227 r) rfl
  let h36 := pos h (eq1228 r) rfl
  let h37 := pos h (eq1229 r) rfl
  let h38 := pos h (eq1230 r) rfl
  let h39 := pos h (eq1231 r) rfl
  fourTest r.q 6 1 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_10_up r 6 h4 h5 h6)
    (cut6_2_10_up r 1 h7 h8 h9)
    (cut6_10_z_up r 10 2 h10 h11 h12)
    (cut1_6_z_10p r 6 h13 h14 h15 h16)
    (cut1_2_6_up r 1 h17 h18 h19 h20 h21)
    (cut1_10_6_up r 2 h22 h23 h24 h25)
    (cut2_6_z_10p r 1 h26 h27 h28 h29)
    (cut2_1_z_6p r 1 h30 h31 h32 h33 h34)
    (cut2_10_z_up r 1 2 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 2 10)
    (cut10_1_z_up r 2 6)
    (cut10_2_z_up r 2 1)

theorem seed15821 (r : Model) : Yes (asgn r) (seeds 15821) :=
  moveClause r 15821 (sparseMask 0x15d01e5023a023e02400242024402940296029802aa02ac02ae04340438043a043c043e04aa04ac04ae04c004c204c40710071407160718073c074007420744077c077e078007d607da07dc07de07fe08000802080408060838083a083c09f90b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq331 r) rfl
  let h5 := pos h (eq332 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq598 r) rfl
  let h8 := pos h (eq599 r) rfl
  let h9 := pos h (eq600 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1006 r) rfl
  let h24 := pos h (eq1007 r) rfl
  let h25 := pos h (eq1008 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq929 r) rfl
  let h28 := pos h (eq930 r) rfl
  let h29 := pos h (eq931 r) rfl
  let h30 := pos h (eq286 r) rfl
  let h31 := pos h (eq288 r) rfl
  let h32 := pos h (eq289 r) rfl
  let h33 := pos h (eq290 r) rfl
  let h34 := pos h (eq291 r) rfl
  let h35 := pos h (eq1024 r) rfl
  let h36 := pos h (eq1025 r) rfl
  let h37 := pos h (eq1026 r) rfl
  let h38 := pos h (eq1027 r) rfl
  let h39 := pos h (eq1028 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq342 r) rfl
  let h44 := pos h (eq343 r) rfl
  let h45 := pos h (eq344 r) rfl
  let h46 := pos h (eq609 r) rfl
  let h47 := pos h (eq610 r) rfl
  let h48 := pos h (eq611 r) rfl
  fourTest r.q 6 1 3 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_7_up r 6 h4 h5 h6)
    (cut6_3_7_up r 1 h7 h8 h9)
    (cut6_7_z_up r 7 3 h10 h11 h12)
    (cut1_6_z_7p r 6 h13 h14 h15 h16)
    (cut1_3_6_up r 1 h17 h18 h19 h20 h21)
    (cut1_7_6_up r 3 h22 h23 h24 h25)
    (cut3_6_z_7p r 1 h26 h27 h28 h29)
    (cut3_1_z_6p r 1 h30 h31 h32 h33 h34)
    (cut3_7_z_up r 1 3 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 3 7 h40 h41 h42)
    (cut7_1_z_up r 3 6 h43 h44 h45)
    (cut7_3_z_up r 3 1 h46 h47 h48)

theorem seed15822 (r : Model) : Yes (asgn r) (seeds 15822) :=
  moveClause r 15822 (sparseMask 0x16101e5023a023e02400242024402920296029802c002c204340438043a043c043e04a804ac04ae04d604d80710071207160718073c073e07420744078e07900886088a088c088e08aa08ac08ae08b008b208de08e008e209f90b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq332 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq597 r) rfl
  let h8 := pos h (eq599 r) rfl
  let h9 := pos h (eq600 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1094 r) rfl
  let h24 := pos h (eq1095 r) rfl
  let h25 := pos h (eq1096 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq930 r) rfl
  let h29 := pos h (eq931 r) rfl
  let h30 := pos h (eq286 r) rfl
  let h31 := pos h (eq288 r) rfl
  let h32 := pos h (eq289 r) rfl
  let h33 := pos h (eq290 r) rfl
  let h34 := pos h (eq291 r) rfl
  let h35 := pos h (eq1110 r) rfl
  let h36 := pos h (eq1111 r) rfl
  let h37 := pos h (eq1112 r) rfl
  let h38 := pos h (eq1113 r) rfl
  let h39 := pos h (eq1114 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq353 r) rfl
  let h43 := pos h (eq354 r) rfl
  let h44 := pos h (eq620 r) rfl
  let h45 := pos h (eq621 r) rfl
  fourTest r.q 6 1 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_8_up r 6 h4 h5 h6)
    (cut6_3_8_up r 1 h7 h8 h9)
    (cut6_8_z_up r 8 3 h10 h11 h12)
    (cut1_6_z_8p r 6 h13 h14 h15 h16)
    (cut1_3_6_up r 1 h17 h18 h19 h20 h21)
    (cut1_8_6_up r 3 h22 h23 h24 h25)
    (cut3_6_z_8p r 1 h26 h27 h28 h29)
    (cut3_1_z_6p r 1 h30 h31 h32 h33 h34)
    (cut3_8_z_up r 1 3 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 3 8 h40 h41)
    (cut8_1_z_up r 3 6 h42 h43)
    (cut8_3_z_up r 3 1 h44 h45)

theorem seed15823 (r : Model) : Yes (asgn r) (seeds 15823) :=
  moveClause r 15823 (sparseMask 0x16501e5023a023e02400242024402920294029802d404340438043a043c043e04a804aa04ae04ea0710071207140718073c073e07400744079e0918091c091e0920093409360938093a093c095c095e096009f90b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq331 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq597 r) rfl
  let h8 := pos h (eq598 r) rfl
  let h9 := pos h (eq600 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1167 r) rfl
  let h24 := pos h (eq1168 r) rfl
  let h25 := pos h (eq1169 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq931 r) rfl
  let h30 := pos h (eq286 r) rfl
  let h31 := pos h (eq288 r) rfl
  let h32 := pos h (eq289 r) rfl
  let h33 := pos h (eq290 r) rfl
  let h34 := pos h (eq291 r) rfl
  let h35 := pos h (eq1179 r) rfl
  let h36 := pos h (eq1180 r) rfl
  let h37 := pos h (eq1181 r) rfl
  let h38 := pos h (eq1182 r) rfl
  let h39 := pos h (eq1183 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq363 r) rfl
  let h42 := pos h (eq630 r) rfl
  fourTest r.q 6 1 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_9_up r 6 h4 h5 h6)
    (cut6_3_9_up r 1 h7 h8 h9)
    (cut6_9_z_up r 9 3 h10 h11 h12)
    (cut1_6_z_9p r 6 h13 h14 h15 h16)
    (cut1_3_6_up r 1 h17 h18 h19 h20 h21)
    (cut1_9_6_up r 3 h22 h23 h24 h25)
    (cut3_6_z_9p r 1 h26 h27 h28 h29)
    (cut3_1_z_6p r 1 h30 h31 h32 h33 h34)
    (cut3_9_z_up r 1 3 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 3 9 h40)
    (cut9_1_z_up r 3 6 h41)
    (cut9_3_z_up r 3 1 h42)

theorem seed15824 (r : Model) : Yes (asgn r) (seeds 15824) :=
  moveClause r 15824 (sparseMask 0x16901e5023a023e02400242024402920294029604340438043a043c043e04a804aa04ac0710071207140716073c073e074007420988098c098e099009a009a209a409a609a809c209c409c609f90b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq331 r) rfl
  let h6 := pos h (eq332 r) rfl
  let h7 := pos h (eq597 r) rfl
  let h8 := pos h (eq598 r) rfl
  let h9 := pos h (eq599 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq908 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq544 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1224 r) rfl
  let h25 := pos h (eq1225 r) rfl
  let h26 := pos h (eq927 r) rfl
  let h27 := pos h (eq928 r) rfl
  let h28 := pos h (eq929 r) rfl
  let h29 := pos h (eq930 r) rfl
  let h30 := pos h (eq286 r) rfl
  let h31 := pos h (eq288 r) rfl
  let h32 := pos h (eq289 r) rfl
  let h33 := pos h (eq290 r) rfl
  let h34 := pos h (eq291 r) rfl
  let h35 := pos h (eq1233 r) rfl
  let h36 := pos h (eq1234 r) rfl
  let h37 := pos h (eq1235 r) rfl
  let h38 := pos h (eq1236 r) rfl
  let h39 := pos h (eq1237 r) rfl
  fourTest r.q 6 1 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_10_up r 6 h4 h5 h6)
    (cut6_3_10_up r 1 h7 h8 h9)
    (cut6_10_z_up r 10 3 h10 h11 h12)
    (cut1_6_z_10p r 6 h13 h14 h15 h16)
    (cut1_3_6_up r 1 h17 h18 h19 h20 h21)
    (cut1_10_6_up r 3 h22 h23 h24 h25)
    (cut3_6_z_10p r 1 h26 h27 h28 h29)
    (cut3_1_z_6p r 1 h30 h31 h32 h33 h34)
    (cut3_10_z_up r 1 3 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 3 10)
    (cut10_1_z_up r 3 6)
    (cut10_3_z_up r 3 1)

theorem seed15825 (r : Model) : Yes (asgn r) (seeds 15825) :=
  moveClause r 15825 (sparseMask 0x15d01e5025c026002620264026602940296029802aa02ac02ae053c054005420544054605ac05ae05b005c205c405c60710071407160718075207560758075a077c077e078007d607da07dc07de0812081408160818081a0838083a083c0a0d0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq331 r) rfl
  let h5 := pos h (eq332 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq727 r) rfl
  let h8 := pos h (eq728 r) rfl
  let h9 := pos h (eq729 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1006 r) rfl
  let h24 := pos h (eq1007 r) rfl
  let h25 := pos h (eq1008 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq940 r) rfl
  let h28 := pos h (eq941 r) rfl
  let h29 := pos h (eq942 r) rfl
  let h30 := pos h (eq303 r) rfl
  let h31 := pos h (eq305 r) rfl
  let h32 := pos h (eq306 r) rfl
  let h33 := pos h (eq307 r) rfl
  let h34 := pos h (eq308 r) rfl
  let h35 := pos h (eq1034 r) rfl
  let h36 := pos h (eq1035 r) rfl
  let h37 := pos h (eq1036 r) rfl
  let h38 := pos h (eq1037 r) rfl
  let h39 := pos h (eq1038 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq342 r) rfl
  let h44 := pos h (eq343 r) rfl
  let h45 := pos h (eq344 r) rfl
  let h46 := pos h (eq738 r) rfl
  let h47 := pos h (eq739 r) rfl
  let h48 := pos h (eq740 r) rfl
  fourTest r.q 6 1 4 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_7_up r 6 h4 h5 h6)
    (cut6_4_7_up r 1 h7 h8 h9)
    (cut6_7_z_up r 7 4 h10 h11 h12)
    (cut1_6_z_7p r 6 h13 h14 h15 h16)
    (cut1_4_6_up r 1 h17 h18 h19 h20 h21)
    (cut1_7_6_up r 4 h22 h23 h24 h25)
    (cut4_6_z_7p r 1 h26 h27 h28 h29)
    (cut4_1_z_6p r 1 h30 h31 h32 h33 h34)
    (cut4_7_z_up r 1 4 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 4 7 h40 h41 h42)
    (cut7_1_z_up r 4 6 h43 h44 h45)
    (cut7_4_z_up r 4 1 h46 h47 h48)

theorem seed15826 (r : Model) : Yes (asgn r) (seeds 15826) :=
  moveClause r 15826 (sparseMask 0x16101e5025c026002620264026602920296029802c002c2053c054005420544054605aa05ae05b005d805da0710071207160718075207540758075a078e07900886088a088c088e08bc08be08c008c208c408de08e008e20a0d0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq332 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq726 r) rfl
  let h8 := pos h (eq728 r) rfl
  let h9 := pos h (eq729 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1094 r) rfl
  let h24 := pos h (eq1095 r) rfl
  let h25 := pos h (eq1096 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq941 r) rfl
  let h29 := pos h (eq942 r) rfl
  let h30 := pos h (eq303 r) rfl
  let h31 := pos h (eq305 r) rfl
  let h32 := pos h (eq306 r) rfl
  let h33 := pos h (eq307 r) rfl
  let h34 := pos h (eq308 r) rfl
  let h35 := pos h (eq1119 r) rfl
  let h36 := pos h (eq1120 r) rfl
  let h37 := pos h (eq1121 r) rfl
  let h38 := pos h (eq1122 r) rfl
  let h39 := pos h (eq1123 r) rfl
  let h40 := pos h (eq968 r) rfl
  let h41 := pos h (eq969 r) rfl
  let h42 := pos h (eq353 r) rfl
  let h43 := pos h (eq354 r) rfl
  let h44 := pos h (eq749 r) rfl
  let h45 := pos h (eq750 r) rfl
  fourTest r.q 6 1 4 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_8_up r 6 h4 h5 h6)
    (cut6_4_8_up r 1 h7 h8 h9)
    (cut6_8_z_up r 8 4 h10 h11 h12)
    (cut1_6_z_8p r 6 h13 h14 h15 h16)
    (cut1_4_6_up r 1 h17 h18 h19 h20 h21)
    (cut1_8_6_up r 4 h22 h23 h24 h25)
    (cut4_6_z_8p r 1 h26 h27 h28 h29)
    (cut4_1_z_6p r 1 h30 h31 h32 h33 h34)
    (cut4_8_z_up r 1 4 h35 h36 h37 h38 h39)
    (cut8_6_z_up r 4 8 h40 h41)
    (cut8_1_z_up r 4 6 h42 h43)
    (cut8_4_z_up r 4 1 h44 h45)

theorem seed15827 (r : Model) : Yes (asgn r) (seeds 15827) :=
  moveClause r 15827 (sparseMask 0x16501e5025c026002620264026602920294029802d4053c054005420544054605aa05ac05b005ec0710071207140718075207540756075a079e0918091c091e09200942094409460948094a095c095e09600a0d0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq331 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq726 r) rfl
  let h8 := pos h (eq727 r) rfl
  let h9 := pos h (eq729 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1167 r) rfl
  let h24 := pos h (eq1168 r) rfl
  let h25 := pos h (eq1169 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq942 r) rfl
  let h30 := pos h (eq303 r) rfl
  let h31 := pos h (eq305 r) rfl
  let h32 := pos h (eq306 r) rfl
  let h33 := pos h (eq307 r) rfl
  let h34 := pos h (eq308 r) rfl
  let h35 := pos h (eq1186 r) rfl
  let h36 := pos h (eq1187 r) rfl
  let h37 := pos h (eq1188 r) rfl
  let h38 := pos h (eq1189 r) rfl
  let h39 := pos h (eq1190 r) rfl
  let h40 := pos h (eq976 r) rfl
  let h41 := pos h (eq363 r) rfl
  let h42 := pos h (eq759 r) rfl
  fourTest r.q 6 1 4 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_9_up r 6 h4 h5 h6)
    (cut6_4_9_up r 1 h7 h8 h9)
    (cut6_9_z_up r 9 4 h10 h11 h12)
    (cut1_6_z_9p r 6 h13 h14 h15 h16)
    (cut1_4_6_up r 1 h17 h18 h19 h20 h21)
    (cut1_9_6_up r 4 h22 h23 h24 h25)
    (cut4_6_z_9p r 1 h26 h27 h28 h29)
    (cut4_1_z_6p r 1 h30 h31 h32 h33 h34)
    (cut4_9_z_up r 1 4 h35 h36 h37 h38 h39)
    (cut9_6_z_up r 4 9 h40)
    (cut9_1_z_up r 4 6 h41)
    (cut9_4_z_up r 4 1 h42)

theorem seed15828 (r : Model) : Yes (asgn r) (seeds 15828) :=
  moveClause r 15828 (sparseMask 0x16901e5025c0260026202640266029202940296053c054005420544054605aa05ac05ae071007120714071607520754075607580988098c098e099009ac09ae09b009b209b409c209c409c60a0d0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq331 r) rfl
  let h6 := pos h (eq332 r) rfl
  let h7 := pos h (eq726 r) rfl
  let h8 := pos h (eq727 r) rfl
  let h9 := pos h (eq728 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq908 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1224 r) rfl
  let h25 := pos h (eq1225 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq303 r) rfl
  let h31 := pos h (eq305 r) rfl
  let h32 := pos h (eq306 r) rfl
  let h33 := pos h (eq307 r) rfl
  let h34 := pos h (eq308 r) rfl
  let h35 := pos h (eq1239 r) rfl
  let h36 := pos h (eq1240 r) rfl
  let h37 := pos h (eq1241 r) rfl
  let h38 := pos h (eq1242 r) rfl
  let h39 := pos h (eq1243 r) rfl
  fourTest r.q 6 1 4 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_10_up r 6 h4 h5 h6)
    (cut6_4_10_up r 1 h7 h8 h9)
    (cut6_10_z_up r 10 4 h10 h11 h12)
    (cut1_6_z_10p r 6 h13 h14 h15 h16)
    (cut1_4_6_up r 1 h17 h18 h19 h20 h21)
    (cut1_10_6_up r 4 h22 h23 h24 h25)
    (cut4_6_z_10p r 1 h26 h27 h28 h29)
    (cut4_1_z_6p r 1 h30 h31 h32 h33 h34)
    (cut4_10_z_up r 1 4 h35 h36 h37 h38 h39)
    (cut10_6_z_up r 4 10)
    (cut10_1_z_up r 4 6)
    (cut10_4_z_up r 4 1)

theorem seed15829 (r : Model) : Yes (asgn r) (seeds 15829) :=
  moveClause r 15829 (sparseMask 0x15d01e5027a027c027e028002940296029802aa02ac02ae06360638063a063c06960698069a06aa06ac06ae0710071407160718076a076c076e077c077e078007b107da07dc07de08260828082a082c0838083a083c0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq331 r) rfl
  let h5 := pos h (eq332 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq844 r) rfl
  let h8 := pos h (eq845 r) rfl
  let h9 := pos h (eq846 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq907 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq796 r) rfl
  let h18 := pos h (eq797 r) rfl
  let h19 := pos h (eq798 r) rfl
  let h20 := pos h (eq799 r) rfl
  let h21 := pos h (eq1006 r) rfl
  let h22 := pos h (eq1007 r) rfl
  let h23 := pos h (eq1008 r) rfl
  let h24 := pos h (eq950 r) rfl
  let h25 := pos h (eq951 r) rfl
  let h26 := pos h (eq952 r) rfl
  let h27 := pos h (eq318 r) rfl
  let h28 := pos h (eq319 r) rfl
  let h29 := pos h (eq320 r) rfl
  let h30 := pos h (eq321 r) rfl
  let h31 := pos h (eq1044 r) rfl
  let h32 := pos h (eq1045 r) rfl
  let h33 := pos h (eq1046 r) rfl
  let h34 := pos h (eq1047 r) rfl
  let h35 := pos h (eq959 r) rfl
  let h36 := pos h (eq960 r) rfl
  let h37 := pos h (eq961 r) rfl
  let h38 := pos h (eq342 r) rfl
  let h39 := pos h (eq343 r) rfl
  let h40 := pos h (eq344 r) rfl
  let h41 := pos h (eq854 r) rfl
  let h42 := pos h (eq855 r) rfl
  let h43 := pos h (eq856 r) rfl
  fourTest r.q 6 1 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_7_up r 6 h4 h5 h6)
    (cut6_5_7_up r 1 h7 h8 h9)
    (cut6_7_z_up r 7 5 h10 h11 h12)
    (cut1_6_z_7p r 6 h13 h14 h15 h16)
    (cut1_5_6_up r 1 h17 h18 h19 h20)
    (cut1_7_6_5p r h21 h22 h23)
    (cut5_6_z_7p r 1 h24 h25 h26)
    (cut5_1_z_6p r 1 h27 h28 h29 h30)
    (cut5_7_z_up r 1 5 h31 h32 h33 h34)
    (cut7_6_z_up r 5 7 h35 h36 h37)
    (cut7_1_z_up r 5 6 h38 h39 h40)
    (cut7_5_z_up r 5 1 h41 h42 h43)

theorem seed15830 (r : Model) : Yes (asgn r) (seeds 15830) :=
  moveClause r 15830 (sparseMask 0x16101e5027a027c027e028002920296029802c002c206360638063a063c06940698069a06be06c007100712071607180768076c076e078e07900865088a088c088e08ce08d008d208d408de08e008e20a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq332 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq843 r) rfl
  let h8 := pos h (eq845 r) rfl
  let h9 := pos h (eq846 r) rfl
  let h10 := pos h (eq1136 r) rfl
  let h11 := pos h (eq1137 r) rfl
  let h12 := pos h (eq1138 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq908 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq796 r) rfl
  let h18 := pos h (eq797 r) rfl
  let h19 := pos h (eq798 r) rfl
  let h20 := pos h (eq799 r) rfl
  let h21 := pos h (eq1094 r) rfl
  let h22 := pos h (eq1095 r) rfl
  let h23 := pos h (eq1096 r) rfl
  let h24 := pos h (eq949 r) rfl
  let h25 := pos h (eq951 r) rfl
  let h26 := pos h (eq952 r) rfl
  let h27 := pos h (eq318 r) rfl
  let h28 := pos h (eq319 r) rfl
  let h29 := pos h (eq320 r) rfl
  let h30 := pos h (eq321 r) rfl
  let h31 := pos h (eq1128 r) rfl
  let h32 := pos h (eq1129 r) rfl
  let h33 := pos h (eq1130 r) rfl
  let h34 := pos h (eq1131 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq353 r) rfl
  let h38 := pos h (eq354 r) rfl
  let h39 := pos h (eq864 r) rfl
  let h40 := pos h (eq865 r) rfl
  fourTest r.q 6 1 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_8_up r 6 h4 h5 h6)
    (cut6_5_8_up r 1 h7 h8 h9)
    (cut6_8_z_up r 8 5 h10 h11 h12)
    (cut1_6_z_8p r 6 h13 h14 h15 h16)
    (cut1_5_6_up r 1 h17 h18 h19 h20)
    (cut1_8_6_5p r h21 h22 h23)
    (cut5_6_z_8p r 1 h24 h25 h26)
    (cut5_1_z_6p r 1 h27 h28 h29 h30)
    (cut5_8_z_up r 1 5 h31 h32 h33 h34)
    (cut8_6_z_up r 5 8 h35 h36)
    (cut8_1_z_up r 5 6 h37 h38)
    (cut8_5_z_up r 5 1 h39 h40)

theorem seed15831 (r : Model) : Yes (asgn r) (seeds 15831) :=
  moveClause r 15831 (sparseMask 0x16501e5027a027c027e028002920294029802d406360638063a063c06940696069a06d007100712071407180768076a076e079e08fd091c091e09200950095209540956095c095e09600a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq331 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq843 r) rfl
  let h8 := pos h (eq844 r) rfl
  let h9 := pos h (eq846 r) rfl
  let h10 := pos h (eq1199 r) rfl
  let h11 := pos h (eq1200 r) rfl
  let h12 := pos h (eq1201 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq909 r) rfl
  let h17 := pos h (eq796 r) rfl
  let h18 := pos h (eq797 r) rfl
  let h19 := pos h (eq798 r) rfl
  let h20 := pos h (eq799 r) rfl
  let h21 := pos h (eq1167 r) rfl
  let h22 := pos h (eq1168 r) rfl
  let h23 := pos h (eq1169 r) rfl
  let h24 := pos h (eq949 r) rfl
  let h25 := pos h (eq950 r) rfl
  let h26 := pos h (eq952 r) rfl
  let h27 := pos h (eq318 r) rfl
  let h28 := pos h (eq319 r) rfl
  let h29 := pos h (eq320 r) rfl
  let h30 := pos h (eq321 r) rfl
  let h31 := pos h (eq1193 r) rfl
  let h32 := pos h (eq1194 r) rfl
  let h33 := pos h (eq1195 r) rfl
  let h34 := pos h (eq1196 r) rfl
  let h35 := pos h (eq976 r) rfl
  let h36 := pos h (eq363 r) rfl
  let h37 := pos h (eq873 r) rfl
  fourTest r.q 6 1 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_9_up r 6 h4 h5 h6)
    (cut6_5_9_up r 1 h7 h8 h9)
    (cut6_9_z_up r 9 5 h10 h11 h12)
    (cut1_6_z_9p r 6 h13 h14 h15 h16)
    (cut1_5_6_up r 1 h17 h18 h19 h20)
    (cut1_9_6_5p r h21 h22 h23)
    (cut5_6_z_9p r 1 h24 h25 h26)
    (cut5_1_z_6p r 1 h27 h28 h29 h30)
    (cut5_9_z_up r 1 5 h31 h32 h33 h34)
    (cut9_6_z_up r 5 9 h35)
    (cut9_1_z_up r 5 6 h36)
    (cut9_5_z_up r 5 1 h37)

theorem seed15832 (r : Model) : Yes (asgn r) (seeds 15832) :=
  moveClause r 15832 (sparseMask 0x16901e5027a027c027e028002920294029606360638063a063c06940696069807100712071407160768076a076c0971098c098e099009b809ba09bc09be09c209c409c60a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq331 r) rfl
  let h6 := pos h (eq332 r) rfl
  let h7 := pos h (eq843 r) rfl
  let h8 := pos h (eq844 r) rfl
  let h9 := pos h (eq845 r) rfl
  let h10 := pos h (eq1250 r) rfl
  let h11 := pos h (eq1251 r) rfl
  let h12 := pos h (eq1252 r) rfl
  let h13 := pos h (eq905 r) rfl
  let h14 := pos h (eq906 r) rfl
  let h15 := pos h (eq907 r) rfl
  let h16 := pos h (eq908 r) rfl
  let h17 := pos h (eq796 r) rfl
  let h18 := pos h (eq797 r) rfl
  let h19 := pos h (eq798 r) rfl
  let h20 := pos h (eq799 r) rfl
  let h21 := pos h (eq1223 r) rfl
  let h22 := pos h (eq1224 r) rfl
  let h23 := pos h (eq1225 r) rfl
  let h24 := pos h (eq949 r) rfl
  let h25 := pos h (eq950 r) rfl
  let h26 := pos h (eq951 r) rfl
  let h27 := pos h (eq318 r) rfl
  let h28 := pos h (eq319 r) rfl
  let h29 := pos h (eq320 r) rfl
  let h30 := pos h (eq321 r) rfl
  let h31 := pos h (eq1245 r) rfl
  let h32 := pos h (eq1246 r) rfl
  let h33 := pos h (eq1247 r) rfl
  let h34 := pos h (eq1248 r) rfl
  fourTest r.q 6 1 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_10_up r 6 h4 h5 h6)
    (cut6_5_10_up r 1 h7 h8 h9)
    (cut6_10_z_up r 10 5 h10 h11 h12)
    (cut1_6_z_10p r 6 h13 h14 h15 h16)
    (cut1_5_6_up r 1 h17 h18 h19 h20)
    (cut1_10_6_5p r h21 h22 h23)
    (cut5_6_z_10p r 1 h24 h25 h26)
    (cut5_1_z_6p r 1 h27 h28 h29 h30)
    (cut5_10_z_up r 1 5 h31 h32 h33 h34)
    (cut10_6_z_up r 5 10)
    (cut10_1_z_up r 5 6)
    (cut10_5_z_up r 5 1)

theorem seed15833 (r : Model) : Yes (asgn r) (seeds 15833) :=
  moveClause r 15833 (sparseMask 0x16901e502920294029602aa02ac02ae0710071207140716077c077e07d607da07dc07de0838083a09790988098e099009c409c609ca09cc0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq331 r) rfl
  let h6 := pos h (eq332 r) rfl
  let h7 := pos h (eq1053 r) rfl
  let h8 := pos h (eq1054 r) rfl
  let h9 := pos h (eq1251 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq905 r) rfl
  let h12 := pos h (eq906 r) rfl
  let h13 := pos h (eq907 r) rfl
  let h14 := pos h (eq908 r) rfl
  let h15 := pos h (eq1004 r) rfl
  let h16 := pos h (eq1006 r) rfl
  let h17 := pos h (eq1007 r) rfl
  let h18 := pos h (eq1008 r) rfl
  let h19 := pos h (eq1221 r) rfl
  let h20 := pos h (eq1224 r) rfl
  let h21 := pos h (eq1225 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq342 r) rfl
  let h25 := pos h (eq343 r) rfl
  let h26 := pos h (eq344 r) rfl
  let h27 := pos h (eq1254 r) rfl
  let h28 := pos h (eq1255 r) rfl
  fourTest r.q 6 1 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_10_up r 6 h4 h5 h6)
    (cut6_7_10_up r 1 h7 h8)
    (cut6_10_z_7p r 10 h9 h10)
    (cut1_6_z_10p r 6 h11 h12 h13 h14)
    (cut1_7_6_up r 1 h15 h16 h17 h18)
    (cut1_10_6_7p r h19 h20 h21)
    (cut7_6_z_10p r 1 h22 h23)
    (cut7_1_z_up r 1 6 h24 h25 h26)
    (cut7_10_z_up r 1 7 h27 h28)
    (cut10_6_z_up r 7 10)
    (cut10_1_z_up r 7 6)
    (cut10_7_z_up r 7 1)

theorem seed15834 (r : Model) : Yes (asgn r) (seeds 15834) :=
  moveClause r 15834 (sparseMask 0x15d01e502940296029802ac02ae02c002c20710071407160718077e0780078e079007bb07d607dc07de083a083c0848084a0886088a088c088e08e008e208ec08ee0a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq331 r) rfl
  let h5 := pos h (eq332 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq1137 r) rfl
  let h8 := pos h (eq1138 r) rfl
  let h9 := pos h (eq1054 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq905 r) rfl
  let h12 := pos h (eq907 r) rfl
  let h13 := pos h (eq908 r) rfl
  let h14 := pos h (eq909 r) rfl
  let h15 := pos h (eq1092 r) rfl
  let h16 := pos h (eq1094 r) rfl
  let h17 := pos h (eq1095 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq1004 r) rfl
  let h20 := pos h (eq1007 r) rfl
  let h21 := pos h (eq1008 r) rfl
  let h22 := pos h (eq968 r) rfl
  let h23 := pos h (eq969 r) rfl
  let h24 := pos h (eq353 r) rfl
  let h25 := pos h (eq354 r) rfl
  let h26 := pos h (eq1061 r) rfl
  let h27 := pos h (eq1062 r) rfl
  let h28 := pos h (eq960 r) rfl
  let h29 := pos h (eq961 r) rfl
  let h30 := pos h (eq343 r) rfl
  let h31 := pos h (eq344 r) rfl
  let h32 := pos h (eq1143 r) rfl
  let h33 := pos h (eq1144 r) rfl
  fourTest r.q 6 1 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_1_7_up r 6 h4 h5 h6)
    (cut6_8_7_up r 1 h7 h8)
    (cut6_7_z_8p r 7 h9 h10)
    (cut1_6_z_7p r 6 h11 h12 h13 h14)
    (cut1_8_6_up r 1 h15 h16 h17 h18)
    (cut1_7_6_8p r h19 h20 h21)
    (cut8_6_z_up r 1 7 h22 h23)
    (cut8_1_z_up r 1 6 h24 h25)
    (cut8_7_z_up r 1 8 h26 h27)
    (cut7_6_8_up r 7 h28 h29)
    (cut7_1_8_up r 6 h30 h31)
    (cut7_8_z_up r 8 1 h32 h33)

theorem seed15835 (r : Model) : Yes (asgn r) (seeds 15835) :=
  moveClause r 15835 (sparseMask 0x16901e502920294029602c002c20710071207140716078e0886088a088c088e08de08e0097d0988098c099009c209c609d00a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq331 r) rfl
  let h6 := pos h (eq332 r) rfl
  let h7 := pos h (eq1136 r) rfl
  let h8 := pos h (eq1137 r) rfl
  let h9 := pos h (eq1250 r) rfl
  let h10 := pos h (eq1252 r) rfl
  let h11 := pos h (eq905 r) rfl
  let h12 := pos h (eq906 r) rfl
  let h13 := pos h (eq907 r) rfl
  let h14 := pos h (eq908 r) rfl
  let h15 := pos h (eq1092 r) rfl
  let h16 := pos h (eq1094 r) rfl
  let h17 := pos h (eq1095 r) rfl
  let h18 := pos h (eq1096 r) rfl
  let h19 := pos h (eq1221 r) rfl
  let h20 := pos h (eq1223 r) rfl
  let h21 := pos h (eq1225 r) rfl
  let h22 := pos h (eq968 r) rfl
  let h23 := pos h (eq353 r) rfl
  let h24 := pos h (eq354 r) rfl
  let h25 := pos h (eq1257 r) rfl
  fourTest r.q 6 1 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_1_10_up r 6 h4 h5 h6)
    (cut6_8_10_up r 1 h7 h8)
    (cut6_10_z_8p r 10 h9 h10)
    (cut1_6_z_10p r 6 h11 h12 h13 h14)
    (cut1_8_6_up r 1 h15 h16 h17 h18)
    (cut1_10_6_8p r h19 h20 h21)
    (cut8_6_z_10p r 1 h22)
    (cut8_1_z_up r 1 6 h23 h24)
    (cut8_10_z_up r 1 8 h25)
    (cut10_6_z_up r 8 10)
    (cut10_1_z_up r 8 6)
    (cut10_8_z_up r 8 1)

theorem seed15836 (r : Model) : Yes (asgn r) (seeds 15836) :=
  moveClause r 15836 (sparseMask 0x15d01e502940296029802aa02ae02d40710071407160718077c0780079e07c107d607da07de0838083c08560918091c091e0920095e0960096609680a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq331 r) rfl
  let h5 := pos h (eq332 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq1200 r) rfl
  let h8 := pos h (eq1201 r) rfl
  let h9 := pos h (eq1053 r) rfl
  let h10 := pos h (eq1055 r) rfl
  let h11 := pos h (eq905 r) rfl
  let h12 := pos h (eq907 r) rfl
  let h13 := pos h (eq908 r) rfl
  let h14 := pos h (eq909 r) rfl
  let h15 := pos h (eq1165 r) rfl
  let h16 := pos h (eq1167 r) rfl
  let h17 := pos h (eq1168 r) rfl
  let h18 := pos h (eq1169 r) rfl
  let h19 := pos h (eq1004 r) rfl
  let h20 := pos h (eq1006 r) rfl
  let h21 := pos h (eq1008 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq363 r) rfl
  let h24 := pos h (eq1068 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq961 r) rfl
  let h27 := pos h (eq342 r) rfl
  let h28 := pos h (eq344 r) rfl
  let h29 := pos h (eq1204 r) rfl
  let h30 := pos h (eq1205 r) rfl
  fourTest r.q 6 1 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_1_7_up r 6 h4 h5 h6)
    (cut6_9_7_up r 1 h7 h8)
    (cut6_7_z_9p r 7 h9 h10)
    (cut1_6_z_7p r 6 h11 h12 h13 h14)
    (cut1_9_6_up r 1 h15 h16 h17 h18)
    (cut1_7_6_9p r h19 h20 h21)
    (cut9_6_z_up r 1 7 h22)
    (cut9_1_z_up r 1 6 h23)
    (cut9_7_z_up r 1 9 h24)
    (cut7_6_9_up r 7 h25 h26)
    (cut7_1_9_up r 6 h27 h28)
    (cut7_9_z_up r 9 1 h29 h30)

theorem seed15837 (r : Model) : Yes (asgn r) (seeds 15837) :=
  moveClause r 15837 (sparseMask 0x15d01e502940296029802aa02ac0710071407160718077c077e07c707d607da07dc0838083a0988098c098e099009c409c609ca09cc0a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq331 r) rfl
  let h5 := pos h (eq332 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq1251 r) rfl
  let h8 := pos h (eq1252 r) rfl
  let h9 := pos h (eq1053 r) rfl
  let h10 := pos h (eq1054 r) rfl
  let h11 := pos h (eq905 r) rfl
  let h12 := pos h (eq907 r) rfl
  let h13 := pos h (eq908 r) rfl
  let h14 := pos h (eq909 r) rfl
  let h15 := pos h (eq1221 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq1004 r) rfl
  let h20 := pos h (eq1006 r) rfl
  let h21 := pos h (eq1007 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq960 r) rfl
  let h24 := pos h (eq342 r) rfl
  let h25 := pos h (eq343 r) rfl
  let h26 := pos h (eq1254 r) rfl
  let h27 := pos h (eq1255 r) rfl
  fourTest r.q 6 1 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_1_7_up r 6 h4 h5 h6)
    (cut6_10_7_up r 1 h7 h8)
    (cut6_7_z_10p r 7 h9 h10)
    (cut1_6_z_7p r 6 h11 h12 h13 h14)
    (cut1_10_6_up r 1 h15 h16 h17 h18)
    (cut1_7_6_10p r h19 h20 h21)
    (cut10_6_z_up r 1 7)
    (cut10_1_z_up r 1 6)
    (cut10_7_z_up r 1 10)
    (cut7_6_10_up r 7 h22 h23)
    (cut7_1_10_up r 6 h24 h25)
    (cut7_10_z_up r 10 1 h26 h27)

theorem seed15838 (r : Model) : Yes (asgn r) (seeds 15838) :=
  moveClause r 15838 (sparseMask 0x16501e50292029402980710071207140718090f0918091c091e095c095e0988098c098e099009c209c40a4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq244 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq330 r) rfl
  let h5 := pos h (eq331 r) rfl
  let h6 := pos h (eq333 r) rfl
  let h7 := pos h (eq1250 r) rfl
  let h8 := pos h (eq1251 r) rfl
  let h9 := pos h (eq1199 r) rfl
  let h10 := pos h (eq1200 r) rfl
  let h11 := pos h (eq905 r) rfl
  let h12 := pos h (eq906 r) rfl
  let h13 := pos h (eq907 r) rfl
  let h14 := pos h (eq909 r) rfl
  let h15 := pos h (eq1221 r) rfl
  let h16 := pos h (eq1223 r) rfl
  let h17 := pos h (eq1224 r) rfl
  let h18 := pos h (eq1225 r) rfl
  let h19 := pos h (eq1165 r) rfl
  let h20 := pos h (eq1167 r) rfl
  let h21 := pos h (eq1168 r) rfl
  fourTest r.q 6 1 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut6_1_9_up r 6 h4 h5 h6)
    (cut6_10_9_up r 1 h7 h8)
    (cut6_9_z_10p r 9 h9 h10)
    (cut1_6_z_9p r 6 h11 h12 h13 h14)
    (cut1_10_6_up r 1 h15 h16 h17 h18)
    (cut1_9_6_10p r h19 h20 h21)
    (cut10_6_z_up r 1 9)
    (cut10_1_z_up r 1 6)
    (cut10_9_z_up r 1 10)
    (cut9_6_10_up r 9)
    (cut9_1_10_up r 6)
    (cut9_10_z_up r 10 1)

theorem seed15839 (r : Model) : Yes (asgn r) (seeds 15839) :=
  moveClause r 15839 (sparseMask 0x8e0096009a009e00a2015d01640168016c0186018a018e02f602f903020308030e031403a203a403a603b803ba03bc06ea06f606fc07020726072a072c072e077c077e078007b407b807be07c407ca07ea07ee07f007f20838083a083c09d10c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq382 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq466 r) rfl
  let h5 := pos h (eq467 r) rfl
  let h6 := pos h (eq468 r) rfl
  let h7 := pos h (eq179 r) rfl
  let h8 := pos h (eq181 r) rfl
  let h9 := pos h (eq183 r) rfl
  let h10 := pos h (eq1053 r) rfl
  let h11 := pos h (eq1054 r) rfl
  let h12 := pos h (eq1055 r) rfl
  let h13 := pos h (eq916 r) rfl
  let h14 := pos h (eq918 r) rfl
  let h15 := pos h (eq919 r) rfl
  let h16 := pos h (eq920 r) rfl
  let h17 := pos h (eq72 r) rfl
  let h18 := pos h (eq76 r) rfl
  let h19 := pos h (eq78 r) rfl
  let h20 := pos h (eq80 r) rfl
  let h21 := pos h (eq82 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1016 r) rfl
  let h24 := pos h (eq1017 r) rfl
  let h25 := pos h (eq1018 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq892 r) rfl
  let h28 := pos h (eq895 r) rfl
  let h29 := pos h (eq898 r) rfl
  let h30 := pos h (eq380 r) rfl
  let h31 := pos h (eq386 r) rfl
  let h32 := pos h (eq389 r) rfl
  let h33 := pos h (eq392 r) rfl
  let h34 := pos h (eq395 r) rfl
  let h35 := pos h (eq987 r) rfl
  let h36 := pos h (eq989 r) rfl
  let h37 := pos h (eq992 r) rfl
  let h38 := pos h (eq995 r) rfl
  let h39 := pos h (eq998 r) rfl
  let h40 := pos h (eq959 r) rfl
  let h41 := pos h (eq960 r) rfl
  let h42 := pos h (eq961 r) rfl
  let h43 := pos h (eq477 r) rfl
  let h44 := pos h (eq478 r) rfl
  let h45 := pos h (eq479 r) rfl
  let h46 := pos h (eq196 r) rfl
  let h47 := pos h (eq198 r) rfl
  let h48 := pos h (eq200 r) rfl
  fourTest r.q 6 2 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut6_2_7_up r 6 h4 h5 h6)
    (cut6_0_7_up r 2 h7 h8 h9)
    (cut6_7_z_up r 7 0 h10 h11 h12)
    (cut2_6_z_7p r 6 h13 h14 h15 h16)
    (cut2_0_6_up r 2 h17 h18 h19 h20 h21)
    (cut2_7_6_up r 0 h22 h23 h24 h25)
    (cut0_6_z_7p r 2 h26 h27 h28 h29)
    (cut0_2_z_6p r 2 h30 h31 h32 h33 h34)
    (cut0_7_z_up r 2 0 h35 h36 h37 h38 h39)
    (cut7_6_z_up r 0 7 h40 h41 h42)
    (cut7_2_z_up r 0 6 h43 h44 h45)
    (cut7_0_z_up r 0 2 h46 h47 h48)

end ElevenFiveSAT
