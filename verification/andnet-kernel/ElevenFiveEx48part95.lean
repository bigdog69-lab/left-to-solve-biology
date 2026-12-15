import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed15200 (r : Model) : Yes (asgn r) (seeds 15200) :=
  moveClause r 15200 (sparseMask 0xd9048e0490049404d6061506640666066a06be06c008aa08ac08ae08b008ce08d008d208d4097109a209a409a609a809b809ba09be09d00b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1112 r) rfl
  let h7 := pos h (eq1113 r) rfl
  let h8 := pos h (eq819 r) rfl
  let h9 := pos h (eq820 r) rfl
  let h10 := pos h (eq822 r) rfl
  let h11 := pos h (eq1234 r) rfl
  let h12 := pos h (eq1235 r) rfl
  let h13 := pos h (eq1236 r) rfl
  let h14 := pos h (eq1237 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq1257 r) rfl
  let h19 := pos h (eq584 r) rfl
  let h20 := pos h (eq585 r) rfl
  let h21 := pos h (eq587 r) rfl
  let h22 := pos h (eq1128 r) rfl
  let h23 := pos h (eq1129 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1248 r) rfl
  fourTest r.q 3 8 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_10_up r 3 h4 h5 h6 h7)
    (cut3_5_10_8p r h8 h9 h10)
    (cut3_10_z_5p r 10 h11 h12 h13 h14)
    (cut8_3_z_10p r 3 h15)
    (cut8_5_z_up r 3 8 h16 h17)
    (cut8_10_z_up r 3 5 h18)
    (cut5_3_8_10p r h19 h20 h21)
    (cut5_8_z_up r 8 3 h22 h23 h24 h25)
    (cut5_10_8_up r 5 h26 h27 h28)
    (cut10_3_z_up r 5 10)
    (cut10_8_z_up r 5 3)
    (cut10_5_z_up r 5 8)

theorem seed15201 (r : Model) : Yes (asgn r) (seeds 15201) :=
  moveClause r 15201 (sparseMask 0xc5049004920494049604a804ac04ae04d604d8060906660668066a066c06940698069a06be06c006f3073e074207440768076c076e078e079008ac08ae08b008b208d008d208d408de08e008e20b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq1111 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq928 r) rfl
  let h9 := pos h (eq930 r) rfl
  let h10 := pos h (eq931 r) rfl
  let h11 := pos h (eq820 r) rfl
  let h12 := pos h (eq821 r) rfl
  let h13 := pos h (eq822 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq597 r) rfl
  let h22 := pos h (eq599 r) rfl
  let h23 := pos h (eq600 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq843 r) rfl
  let h28 := pos h (eq845 r) rfl
  let h29 := pos h (eq846 r) rfl
  let h30 := pos h (eq585 r) rfl
  let h31 := pos h (eq586 r) rfl
  let h32 := pos h (eq587 r) rfl
  let h33 := pos h (eq588 r) rfl
  let h34 := pos h (eq1129 r) rfl
  let h35 := pos h (eq1130 r) rfl
  let h36 := pos h (eq1131 r) rfl
  let h37 := pos h (eq949 r) rfl
  let h38 := pos h (eq951 r) rfl
  let h39 := pos h (eq952 r) rfl
  fourTest r.q 3 8 6 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_8_5_up r 3 h4 h5 h6 h7)
    (cut3_6_5_8p r h8 h9 h10)
    (cut3_5_z_6p r 5 h11 h12 h13 h14)
    (cut8_3_z_up r 3 5 h15 h16)
    (cut8_6_z_up r 3 8 h17 h18)
    (cut8_5_z_up r 3 6 h19 h20)
    (cut6_3_8_up r 5 h21 h22 h23)
    (cut6_8_z_up r 8 3 h24 h25 h26)
    (cut6_5_8_up r 6 h27 h28 h29)
    (cut5_3_6_up r 5 h30 h31 h32 h33)
    (cut5_8_6_up r 3 h34 h35 h36)
    (cut5_6_z_8p r 6 h37 h38 h39)

theorem seed15202 (r : Model) : Yes (asgn r) (seeds 15202) :=
  moveClause r 15202 (sparseMask 0xcd04ac04ae04c004c204c404d604d806f3073c07420744077e0780078e079007b507fe080208040806083a083c0848084a08aa08ac08b008b208de08e008e208ec08ee0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq927 r) rfl
  let h9 := pos h (eq930 r) rfl
  let h10 := pos h (eq931 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1026 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq599 r) rfl
  let h22 := pos h (eq600 r) rfl
  let h23 := pos h (eq1136 r) rfl
  let h24 := pos h (eq1137 r) rfl
  let h25 := pos h (eq1138 r) rfl
  let h26 := pos h (eq1054 r) rfl
  let h27 := pos h (eq1055 r) rfl
  let h28 := pos h (eq609 r) rfl
  let h29 := pos h (eq610 r) rfl
  let h30 := pos h (eq611 r) rfl
  let h31 := pos h (eq1143 r) rfl
  let h32 := pos h (eq1144 r) rfl
  let h33 := pos h (eq960 r) rfl
  let h34 := pos h (eq961 r) rfl
  fourTest r.q 3 8 6 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_7_up r 3 h4 h5 h6 h7)
    (cut3_6_7_8p r h8 h9 h10)
    (cut3_7_z_6p r 7 h11 h12 h13 h14)
    (cut8_3_z_up r 3 7 h15 h16)
    (cut8_6_z_up r 3 8 h17 h18)
    (cut8_7_z_up r 3 6 h19 h20)
    (cut6_3_8_7p r h21 h22)
    (cut6_8_z_up r 8 3 h23 h24 h25)
    (cut6_7_8_up r 6 h26 h27)
    (cut7_3_z_up r 6 7 h28 h29 h30)
    (cut7_8_z_up r 6 3 h31 h32)
    (cut7_6_z_8p r 6 h33 h34)

theorem seed15203 (r : Model) : Yes (asgn r) (seeds 15203) :=
  moveClause r 15203 (sparseMask 0xc5048e04920494049604c204c404d604d8060f06640668066a066c06ac06ae06be06c007bb0800080408060826082a082c0848084a08ac08ae08b008b208ce08d208d408ec08ee0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq1111 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq1025 r) rfl
  let h9 := pos h (eq1027 r) rfl
  let h10 := pos h (eq1028 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq821 r) rfl
  let h13 := pos h (eq822 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq610 r) rfl
  let h22 := pos h (eq611 r) rfl
  let h23 := pos h (eq1143 r) rfl
  let h24 := pos h (eq1144 r) rfl
  let h25 := pos h (eq855 r) rfl
  let h26 := pos h (eq856 r) rfl
  let h27 := pos h (eq584 r) rfl
  let h28 := pos h (eq586 r) rfl
  let h29 := pos h (eq587 r) rfl
  let h30 := pos h (eq588 r) rfl
  let h31 := pos h (eq1128 r) rfl
  let h32 := pos h (eq1130 r) rfl
  let h33 := pos h (eq1131 r) rfl
  let h34 := pos h (eq1044 r) rfl
  let h35 := pos h (eq1046 r) rfl
  let h36 := pos h (eq1047 r) rfl
  fourTest r.q 3 8 7 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_8_5_up r 3 h4 h5 h6 h7)
    (cut3_7_5_8p r h8 h9 h10)
    (cut3_5_z_7p r 5 h11 h12 h13 h14)
    (cut8_3_z_up r 3 5 h15 h16)
    (cut8_7_z_up r 3 8 h17 h18)
    (cut8_5_z_up r 3 7 h19 h20)
    (cut7_3_8_up r 5 h21 h22)
    (cut7_8_z_up r 8 3 h23 h24)
    (cut7_5_8_up r 7 h25 h26)
    (cut5_3_7_up r 5 h27 h28 h29 h30)
    (cut5_8_7_up r 3 h31 h32 h33)
    (cut5_7_z_8p r 7 h34 h35 h36)

theorem seed15204 (r : Model) : Yes (asgn r) (seeds 15204) :=
  moveClause r 15204 (sparseMask 0xc904aa04ac04ae04c204c404d604d806ed073c074007420744077e0780078e079007bb07fe08040806083a083c0848084a08aa08ae08b008b208e008e208ec08ee0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1027 r) rfl
  let h10 := pos h (eq1028 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq929 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq969 r) rfl
  let h21 := pos h (eq610 r) rfl
  let h22 := pos h (eq611 r) rfl
  let h23 := pos h (eq1143 r) rfl
  let h24 := pos h (eq1144 r) rfl
  let h25 := pos h (eq960 r) rfl
  let h26 := pos h (eq961 r) rfl
  let h27 := pos h (eq598 r) rfl
  let h28 := pos h (eq599 r) rfl
  let h29 := pos h (eq600 r) rfl
  let h30 := pos h (eq1137 r) rfl
  let h31 := pos h (eq1138 r) rfl
  let h32 := pos h (eq1054 r) rfl
  let h33 := pos h (eq1055 r) rfl
  fourTest r.q 3 8 7 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_8_6_up r 3 h4 h5 h6 h7)
    (cut3_7_6_8p r h8 h9 h10)
    (cut3_6_z_7p r 6 h11 h12 h13 h14)
    (cut8_3_z_up r 3 6 h15 h16)
    (cut8_7_z_up r 3 8 h17 h18)
    (cut8_6_z_up r 3 7 h19 h20)
    (cut7_3_8_up r 6 h21 h22)
    (cut7_8_z_up r 8 3 h23 h24)
    (cut7_6_8_up r 7 h25 h26)
    (cut6_3_7_up r 6 h27 h28 h29)
    (cut6_8_7_up r 3 h30 h31)
    (cut6_7_z_8p r 7 h32 h33)

theorem seed15205 (r : Model) : Yes (asgn r) (seeds 15205) :=
  moveClause r 15205 (sparseMask 0xd904c204d607bb07fe080008040848084a08aa08ac08ae08b008ec08ee097909a009a209a609a809cc09d00b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1112 r) rfl
  let h7 := pos h (eq1113 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1027 r) rfl
  let h11 := pos h (eq1233 r) rfl
  let h12 := pos h (eq1234 r) rfl
  let h13 := pos h (eq1236 r) rfl
  let h14 := pos h (eq1237 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1062 r) rfl
  let h18 := pos h (eq1257 r) rfl
  let h19 := pos h (eq610 r) rfl
  let h20 := pos h (eq1143 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1255 r) rfl
  fourTest r.q 3 8 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_10_up r 3 h4 h5 h6 h7)
    (cut3_7_10_8p r h8 h9 h10)
    (cut3_10_z_7p r 10 h11 h12 h13 h14)
    (cut8_3_z_10p r 3 h15)
    (cut8_7_z_up r 3 8 h16 h17)
    (cut8_10_z_up r 3 7 h18)
    (cut7_3_8_10p r h19)
    (cut7_8_z_up r 8 3 h20 h21)
    (cut7_10_8_up r 7 h22)
    (cut10_3_z_up r 7 10)
    (cut10_8_z_up r 7 3)
    (cut10_7_z_up r 7 8)

theorem seed15206 (r : Model) : Yes (asgn r) (seeds 15206) :=
  moveClause r 15206 (sparseMask 0xc5048e04900492049604d604d804ea061b066406660668066c06c006d008ac08ae08b008b208ce08d008d408f6090909360938093c095009520956096e0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq1111 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq1180 r) rfl
  let h9 := pos h (eq1181 r) rfl
  let h10 := pos h (eq1183 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq820 r) rfl
  let h13 := pos h (eq821 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1148 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq584 r) rfl
  let h23 := pos h (eq585 r) rfl
  let h24 := pos h (eq586 r) rfl
  let h25 := pos h (eq588 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1131 r) rfl
  let h29 := pos h (eq1193 r) rfl
  let h30 := pos h (eq1194 r) rfl
  let h31 := pos h (eq1196 r) rfl
  fourTest r.q 3 8 9 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_8_5_up r 3 h4 h5 h6 h7)
    (cut3_9_5_8p r h8 h9 h10)
    (cut3_5_z_9p r 5 h11 h12 h13 h14)
    (cut8_3_z_up r 3 5 h15 h16)
    (cut8_9_z_up r 3 8 h17)
    (cut8_5_z_9p r 3 h18)
    (cut9_3_z_up r 8 5 h19)
    (cut9_8_z_up r 8 3 h20)
    (cut9_5_z_up r 8 9 h21)
    (cut5_3_9_up r 5 h22 h23 h24 h25)
    (cut5_8_9_up r 3 h26 h27 h28)
    (cut5_9_z_8p r 9 h29 h30 h31)

theorem seed15207 (r : Model) : Yes (asgn r) (seeds 15207) :=
  moveClause r 15207 (sparseMask 0xc904a804aa04ae04d604d804ea06f9073c073e074007440790079e08aa08ae08b008b208de08e208f6090909340938093c095c0960096e0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq1179 r) rfl
  let h9 := pos h (eq1181 r) rfl
  let h10 := pos h (eq1183 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq929 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1148 r) rfl
  let h21 := pos h (eq976 r) rfl
  let h22 := pos h (eq597 r) rfl
  let h23 := pos h (eq598 r) rfl
  let h24 := pos h (eq600 r) rfl
  let h25 := pos h (eq1136 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq1199 r) rfl
  let h28 := pos h (eq1201 r) rfl
  fourTest r.q 3 8 9 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_8_6_up r 3 h4 h5 h6 h7)
    (cut3_9_6_8p r h8 h9 h10)
    (cut3_6_z_9p r 6 h11 h12 h13 h14)
    (cut8_3_z_up r 3 6 h15 h16)
    (cut8_9_z_up r 3 8 h17)
    (cut8_6_z_9p r 3 h18)
    (cut9_3_z_up r 8 6 h19)
    (cut9_8_z_up r 8 3 h20)
    (cut9_6_z_up r 8 9 h21)
    (cut6_3_9_up r 6 h22 h23 h24)
    (cut6_8_9_up r 3 h25 h26)
    (cut6_9_z_8p r 9 h27 h28)

theorem seed15208 (r : Model) : Yes (asgn r) (seeds 15208) :=
  moveClause r 15208 (sparseMask 0xcd04c004c404d604d804ea07c107fe080008020806084a085608aa08ac08b008b208ee08f6090909340936093c0968096e0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq1179 r) rfl
  let h9 := pos h (eq1180 r) rfl
  let h10 := pos h (eq1183 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1026 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1148 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq609 r) rfl
  let h23 := pos h (eq611 r) rfl
  let h24 := pos h (eq1144 r) rfl
  let h25 := pos h (eq1205 r) rfl
  fourTest r.q 3 8 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_8_7_up r 3 h4 h5 h6 h7)
    (cut3_9_7_8p r h8 h9 h10)
    (cut3_7_z_9p r 7 h11 h12 h13 h14)
    (cut8_3_z_up r 3 7 h15 h16)
    (cut8_9_z_up r 3 8 h17)
    (cut8_7_z_9p r 3 h18)
    (cut9_3_z_up r 8 7 h19)
    (cut9_8_z_up r 8 3 h20)
    (cut9_7_z_up r 8 9 h21)
    (cut7_3_9_up r 7 h22 h23)
    (cut7_8_9_up r 3 h24)
    (cut7_9_z_8p r 9 h25)

theorem seed15209 (r : Model) : Yes (asgn r) (seeds 15209) :=
  moveClause r 15209 (sparseMask 0xd904d608aa08ac08ae08b008f60909093409360938096e098109a009a209a409a60b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1112 r) rfl
  let h7 := pos h (eq1113 r) rfl
  let h8 := pos h (eq1179 r) rfl
  let h9 := pos h (eq1180 r) rfl
  let h10 := pos h (eq1181 r) rfl
  let h11 := pos h (eq1233 r) rfl
  let h12 := pos h (eq1234 r) rfl
  let h13 := pos h (eq1235 r) rfl
  let h14 := pos h (eq1236 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1148 r) rfl
  fourTest r.q 3 8 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_10_up r 3 h4 h5 h6 h7)
    (cut3_9_10_8p r h8 h9 h10)
    (cut3_10_z_9p r 10 h11 h12 h13 h14)
    (cut8_3_z_10p r 3 h15)
    (cut8_9_z_up r 3 8 h16)
    (cut8_10_z_9p r 3)
    (cut9_3_z_10p r 8)
    (cut9_8_z_up r 8 3 h17)
    (cut9_10_z_up r 8 9)
    (cut10_3_z_up r 9 10)
    (cut10_8_z_up r 9 3)
    (cut10_9_z_up r 9 8)

theorem seed15210 (r : Model) : Yes (asgn r) (seeds 15210) :=
  moveClause r 15210 (sparseMask 0xc5048e04900492049404d604d80621066406660668066a06be08ac08ae08b008b208ce08d008d2097d09a209a409a809b809ba09be09d00b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq1111 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq1234 r) rfl
  let h9 := pos h (eq1235 r) rfl
  let h10 := pos h (eq1237 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq820 r) rfl
  let h13 := pos h (eq821 r) rfl
  let h14 := pos h (eq822 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq1257 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq584 r) rfl
  let h20 := pos h (eq585 r) rfl
  let h21 := pos h (eq586 r) rfl
  let h22 := pos h (eq587 r) rfl
  let h23 := pos h (eq1128 r) rfl
  let h24 := pos h (eq1129 r) rfl
  let h25 := pos h (eq1130 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1248 r) rfl
  fourTest r.q 3 8 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_8_5_up r 3 h4 h5 h6 h7)
    (cut3_10_5_8p r h8 h9 h10)
    (cut3_5_z_10p r 5 h11 h12 h13 h14)
    (cut8_3_z_up r 3 5 h15 h16)
    (cut8_10_z_up r 3 8 h17)
    (cut8_5_z_10p r 3 h18)
    (cut10_3_z_up r 8 5)
    (cut10_8_z_up r 8 3)
    (cut10_5_z_up r 8 10)
    (cut5_3_10_up r 5 h19 h20 h21 h22)
    (cut5_8_10_up r 3 h23 h24 h25)
    (cut5_10_z_8p r 10 h26 h27 h28)

theorem seed15211 (r : Model) : Yes (asgn r) (seeds 15211) :=
  moveClause r 15211 (sparseMask 0xc904a804aa04ac04d604d806ff073c073e07400742078e08aa08ae08b008b208de08e0097d09a009a409a809c209c609d00b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq1233 r) rfl
  let h9 := pos h (eq1235 r) rfl
  let h10 := pos h (eq1237 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq929 r) rfl
  let h14 := pos h (eq930 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq1257 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq597 r) rfl
  let h20 := pos h (eq598 r) rfl
  let h21 := pos h (eq599 r) rfl
  let h22 := pos h (eq1136 r) rfl
  let h23 := pos h (eq1137 r) rfl
  let h24 := pos h (eq1250 r) rfl
  let h25 := pos h (eq1252 r) rfl
  fourTest r.q 3 8 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_8_6_up r 3 h4 h5 h6 h7)
    (cut3_10_6_8p r h8 h9 h10)
    (cut3_6_z_10p r 6 h11 h12 h13 h14)
    (cut8_3_z_up r 3 6 h15 h16)
    (cut8_10_z_up r 3 8 h17)
    (cut8_6_z_10p r 3 h18)
    (cut10_3_z_up r 8 6)
    (cut10_8_z_up r 8 3)
    (cut10_6_z_up r 8 10)
    (cut6_3_10_up r 6 h19 h20 h21)
    (cut6_8_10_up r 3 h22 h23)
    (cut6_10_z_8p r 10 h24 h25)

theorem seed15212 (r : Model) : Yes (asgn r) (seeds 15212) :=
  moveClause r 15212 (sparseMask 0xcd04c004c204d604d807c707fe080008020804084808aa08ac08b008b208ec097d09a009a209a809cc09d00b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq1233 r) rfl
  let h9 := pos h (eq1234 r) rfl
  let h10 := pos h (eq1237 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1026 r) rfl
  let h14 := pos h (eq1027 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq1257 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq609 r) rfl
  let h20 := pos h (eq610 r) rfl
  let h21 := pos h (eq1143 r) rfl
  let h22 := pos h (eq1255 r) rfl
  fourTest r.q 3 8 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_8_7_up r 3 h4 h5 h6 h7)
    (cut3_10_7_8p r h8 h9 h10)
    (cut3_7_z_10p r 7 h11 h12 h13 h14)
    (cut8_3_z_up r 3 7 h15 h16)
    (cut8_10_z_up r 3 8 h17)
    (cut8_7_z_10p r 3 h18)
    (cut10_3_z_up r 8 7)
    (cut10_8_z_up r 8 3)
    (cut10_7_z_up r 8 10)
    (cut7_3_10_up r 7 h19 h20)
    (cut7_8_10_up r 3 h21)
    (cut7_10_z_8p r 10 h22)

theorem seed15213 (r : Model) : Yes (asgn r) (seeds 15213) :=
  moveClause r 15213 (sparseMask 0xd504d808aa08ac08ae08b2090f093409360938093a097d09a009a209a409d00b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1112 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq1233 r) rfl
  let h9 := pos h (eq1234 r) rfl
  let h10 := pos h (eq1235 r) rfl
  let h11 := pos h (eq1179 r) rfl
  let h12 := pos h (eq1180 r) rfl
  let h13 := pos h (eq1181 r) rfl
  let h14 := pos h (eq1182 r) rfl
  let h15 := pos h (eq621 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fourTest r.q 3 8 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_8_9_up r 3 h4 h5 h6 h7)
    (cut3_10_9_8p r h8 h9 h10)
    (cut3_9_z_10p r 9 h11 h12 h13 h14)
    (cut8_3_z_9p r 3 h15)
    (cut8_10_z_up r 3 8 h16)
    (cut8_9_z_10p r 3)
    (cut10_3_z_up r 8 9)
    (cut10_8_z_up r 8 3)
    (cut10_9_z_up r 8 10)
    (cut9_3_10_up r 9)
    (cut9_8_10_up r 3)
    (cut9_10_z_up r 10 8)

theorem seed15214 (r : Model) : Yes (asgn r) (seeds 15214) :=
  moveClause r 15214 (sparseMask 0x5b00c500cc00d000d400dc01340138013c014401c0040a041004160422048e049004920494049604ea060c061206180624066406660668066a066c06d0090009040908090c091209360938093a093c09500952095409560b110b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq1180 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq103 r) rfl
  let h9 := pos h (eq105 r) rfl
  let h10 := pos h (eq107 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq518 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq524 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq1153 r) rfl
  let h25 := pos h (eq1155 r) rfl
  let h26 := pos h (eq1157 r) rfl
  let h27 := pos h (eq1159 r) rfl
  let h28 := pos h (eq1162 r) rfl
  let h29 := pos h (eq775 r) rfl
  let h30 := pos h (eq778 r) rfl
  let h31 := pos h (eq781 r) rfl
  let h32 := pos h (eq787 r) rfl
  let h33 := pos h (eq584 r) rfl
  let h34 := pos h (eq585 r) rfl
  let h35 := pos h (eq586 r) rfl
  let h36 := pos h (eq587 r) rfl
  let h37 := pos h (eq588 r) rfl
  let h38 := pos h (eq1193 r) rfl
  let h39 := pos h (eq1194 r) rfl
  let h40 := pos h (eq1195 r) rfl
  let h41 := pos h (eq1196 r) rfl
  let h42 := pos h (eq155 r) rfl
  let h43 := pos h (eq157 r) rfl
  let h44 := pos h (eq159 r) rfl
  let h45 := pos h (eq163 r) rfl
  fourTest r.q 3 9 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_5_up r 3 h4 h5 h6 h7)
    (cut3_0_5_9p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 0 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 5 h17)
    (cut9_0_z_up r 3 9 h18)
    (cut9_5_z_up r 3 0 h19)
    (cut0_3_9_5p r h20 h21 h22 h23)
    (cut0_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut0_5_9_up r 0 h29 h30 h31 h32)
    (cut5_3_z_up r 0 5 h33 h34 h35 h36 h37)
    (cut5_9_z_up r 0 3 h38 h39 h40 h41)
    (cut5_0_z_9p r 0 h42 h43 h44 h45)

theorem seed15215 (r : Model) : Yes (asgn r) (seeds 15215) :=
  moveClause r 15215 (sparseMask 0x5b00c800c900d000d400dc01600164016c01c0040404100416042204a804aa04ac04ae04ea06ea06f006f60702073c073e074007420744079e090009040908090c091209340938093a093c095c095e09600b110bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq105 r) rfl
  let h10 := pos h (eq107 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq515 r) rfl
  let h21 := pos h (eq521 r) rfl
  let h22 := pos h (eq524 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq1153 r) rfl
  let h25 := pos h (eq1155 r) rfl
  let h26 := pos h (eq1157 r) rfl
  let h27 := pos h (eq1159 r) rfl
  let h28 := pos h (eq1162 r) rfl
  let h29 := pos h (eq886 r) rfl
  let h30 := pos h (eq889 r) rfl
  let h31 := pos h (eq892 r) rfl
  let h32 := pos h (eq898 r) rfl
  let h33 := pos h (eq597 r) rfl
  let h34 := pos h (eq598 r) rfl
  let h35 := pos h (eq599 r) rfl
  let h36 := pos h (eq600 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq177 r) rfl
  let h41 := pos h (eq179 r) rfl
  let h42 := pos h (eq183 r) rfl
  fourTest r.q 3 9 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_6_up r 3 h4 h5 h6 h7)
    (cut3_0_6_9p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 6 h17)
    (cut9_0_z_up r 3 9 h18)
    (cut9_6_z_up r 3 0 h19)
    (cut0_3_9_6p r h20 h21 h22 h23)
    (cut0_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut0_6_9_up r 0 h29 h30 h31 h32)
    (cut6_3_z_up r 0 6 h33 h34 h35 h36)
    (cut6_9_z_up r 0 3 h37 h38 h39)
    (cut6_0_z_9p r 0 h40 h41 h42)

theorem seed15216 (r : Model) : Yes (asgn r) (seeds 15216) :=
  moveClause r 15216 (sparseMask 0x5b00c800cc00cd00d400dc0186018e01c00404040a0416042204c004c204c404ea07b407b807be07ca07fe08000802080408060856090009040908090c091209340936093a093c096609680b110c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq103 r) rfl
  let h10 := pos h (eq107 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq515 r) rfl
  let h21 := pos h (eq518 r) rfl
  let h22 := pos h (eq524 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq1153 r) rfl
  let h25 := pos h (eq1155 r) rfl
  let h26 := pos h (eq1157 r) rfl
  let h27 := pos h (eq1159 r) rfl
  let h28 := pos h (eq1162 r) rfl
  let h29 := pos h (eq987 r) rfl
  let h30 := pos h (eq989 r) rfl
  let h31 := pos h (eq992 r) rfl
  let h32 := pos h (eq998 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq196 r) rfl
  let h39 := pos h (eq200 r) rfl
  fourTest r.q 3 9 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_7_up r 3 h4 h5 h6 h7)
    (cut3_0_7_9p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 7 h17)
    (cut9_0_z_up r 3 9 h18)
    (cut9_7_z_up r 3 0 h19)
    (cut0_3_9_7p r h20 h21 h22 h23)
    (cut0_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut0_7_9_up r 0 h29 h30 h31 h32)
    (cut7_3_z_up r 0 7 h33 h34 h35)
    (cut7_9_z_up r 0 3 h36 h37)
    (cut7_0_z_9p r 0 h38 h39)

theorem seed15217 (r : Model) : Yes (asgn r) (seeds 15217) :=
  moveClause r 15217 (sparseMask 0x5b00c800cc00d000d100dc01aa01c00404040a0410042204d604d804ea0868086c0870087c08aa08ac08ae08b008b208f6090009040908090c0912093409360938093c096e0b110c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq47 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq103 r) rfl
  let h10 := pos h (eq105 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq1148 r) rfl
  let h20 := pos h (eq515 r) rfl
  let h21 := pos h (eq518 r) rfl
  let h22 := pos h (eq521 r) rfl
  let h23 := pos h (eq530 r) rfl
  let h24 := pos h (eq1153 r) rfl
  let h25 := pos h (eq1155 r) rfl
  let h26 := pos h (eq1157 r) rfl
  let h27 := pos h (eq1159 r) rfl
  let h28 := pos h (eq1162 r) rfl
  let h29 := pos h (eq1077 r) rfl
  let h30 := pos h (eq1079 r) rfl
  let h31 := pos h (eq1081 r) rfl
  let h32 := pos h (eq1087 r) rfl
  let h33 := pos h (eq620 r) rfl
  let h34 := pos h (eq621 r) rfl
  let h35 := pos h (eq1208 r) rfl
  let h36 := pos h (eq214 r) rfl
  fourTest r.q 3 9 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_8_up r 3 h4 h5 h6 h7)
    (cut3_0_8_9p r h8 h9 h10 h11)
    (cut3_8_z_up r 8 0 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 8 h17)
    (cut9_0_z_up r 3 9 h18)
    (cut9_8_z_up r 3 0 h19)
    (cut0_3_9_8p r h20 h21 h22 h23)
    (cut0_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut0_8_9_up r 0 h29 h30 h31 h32)
    (cut8_3_z_up r 0 8 h33 h34)
    (cut8_9_z_up r 0 3 h35)
    (cut8_0_z_9p r 0 h36)

theorem seed15218 (r : Model) : Yes (asgn r) (seeds 15218) :=
  moveClause r 15218 (sparseMask 0xc501f7023c023e024002440278027a027c028002d404360438043a043e048e049004920494049604ea063406360638063c066406660668066a066c06d00918091a091c091e092009360938093a093c09500952095409560a1d0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq1180 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq287 r) rfl
  let h9 := pos h (eq288 r) rfl
  let h10 := pos h (eq289 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq540 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq542 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq1165 r) rfl
  let h25 := pos h (eq1166 r) rfl
  let h26 := pos h (eq1167 r) rfl
  let h27 := pos h (eq1168 r) rfl
  let h28 := pos h (eq1169 r) rfl
  let h29 := pos h (eq795 r) rfl
  let h30 := pos h (eq796 r) rfl
  let h31 := pos h (eq797 r) rfl
  let h32 := pos h (eq799 r) rfl
  let h33 := pos h (eq584 r) rfl
  let h34 := pos h (eq585 r) rfl
  let h35 := pos h (eq586 r) rfl
  let h36 := pos h (eq587 r) rfl
  let h37 := pos h (eq588 r) rfl
  let h38 := pos h (eq1193 r) rfl
  let h39 := pos h (eq1194 r) rfl
  let h40 := pos h (eq1195 r) rfl
  let h41 := pos h (eq1196 r) rfl
  let h42 := pos h (eq317 r) rfl
  let h43 := pos h (eq318 r) rfl
  let h44 := pos h (eq319 r) rfl
  let h45 := pos h (eq321 r) rfl
  fourTest r.q 3 9 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_5_up r 3 h4 h5 h6 h7)
    (cut3_1_5_9p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 1 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 5 h17)
    (cut9_1_z_up r 3 9 h18)
    (cut9_5_z_up r 3 1 h19)
    (cut1_3_9_5p r h20 h21 h22 h23)
    (cut1_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut1_5_9_up r 1 h29 h30 h31 h32)
    (cut5_3_z_up r 1 5 h33 h34 h35 h36 h37)
    (cut5_9_z_up r 1 3 h38 h39 h40 h41)
    (cut5_1_z_9p r 1 h42 h43 h44 h45)

theorem seed15219 (r : Model) : Yes (asgn r) (seeds 15219) :=
  moveClause r 15219 (sparseMask 0xc901f7023a023e0240024402920294029802d404340438043a043e04a804aa04ac04ae04ea0710071207140718073c073e074007420744079e0918091a091c091e092009340938093a093c095c095e09600a2b0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq286 r) rfl
  let h9 := pos h (eq288 r) rfl
  let h10 := pos h (eq289 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq539 r) rfl
  let h21 := pos h (eq541 r) rfl
  let h22 := pos h (eq542 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq1165 r) rfl
  let h25 := pos h (eq1166 r) rfl
  let h26 := pos h (eq1167 r) rfl
  let h27 := pos h (eq1168 r) rfl
  let h28 := pos h (eq1169 r) rfl
  let h29 := pos h (eq905 r) rfl
  let h30 := pos h (eq906 r) rfl
  let h31 := pos h (eq907 r) rfl
  let h32 := pos h (eq909 r) rfl
  let h33 := pos h (eq597 r) rfl
  let h34 := pos h (eq598 r) rfl
  let h35 := pos h (eq599 r) rfl
  let h36 := pos h (eq600 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq330 r) rfl
  let h41 := pos h (eq331 r) rfl
  let h42 := pos h (eq333 r) rfl
  fourTest r.q 3 9 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_6_up r 3 h4 h5 h6 h7)
    (cut3_1_6_9p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 1 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 6 h17)
    (cut9_1_z_up r 3 9 h18)
    (cut9_6_z_up r 3 1 h19)
    (cut1_3_9_6p r h20 h21 h22 h23)
    (cut1_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut1_6_9_up r 1 h29 h30 h31 h32)
    (cut6_3_z_up r 1 6 h33 h34 h35 h36)
    (cut6_9_z_up r 1 3 h37 h38 h39)
    (cut6_1_z_9p r 1 h40 h41 h42)

theorem seed15220 (r : Model) : Yes (asgn r) (seeds 15220) :=
  moveClause r 15220 (sparseMask 0xcd01f7023a023c0240024402aa02ae02d404340436043a043e04c004c204c404ea07d607d807da07de07fe080008020804080608560918091a091c091e092009340936093a093c096609680a370b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq286 r) rfl
  let h9 := pos h (eq287 r) rfl
  let h10 := pos h (eq289 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq539 r) rfl
  let h21 := pos h (eq540 r) rfl
  let h22 := pos h (eq542 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq1165 r) rfl
  let h25 := pos h (eq1166 r) rfl
  let h26 := pos h (eq1167 r) rfl
  let h27 := pos h (eq1168 r) rfl
  let h28 := pos h (eq1169 r) rfl
  let h29 := pos h (eq1004 r) rfl
  let h30 := pos h (eq1005 r) rfl
  let h31 := pos h (eq1006 r) rfl
  let h32 := pos h (eq1008 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq342 r) rfl
  let h39 := pos h (eq344 r) rfl
  fourTest r.q 3 9 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_7_up r 3 h4 h5 h6 h7)
    (cut3_1_7_9p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 1 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 7 h17)
    (cut9_1_z_up r 3 9 h18)
    (cut9_7_z_up r 3 1 h19)
    (cut1_3_9_7p r h20 h21 h22 h23)
    (cut1_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut1_7_9_up r 1 h29 h30 h31 h32)
    (cut7_3_z_up r 1 7 h33 h34 h35)
    (cut7_9_z_up r 1 3 h36 h37)
    (cut7_1_z_9p r 1 h38 h39)

theorem seed15221 (r : Model) : Yes (asgn r) (seeds 15221) :=
  moveClause r 15221 (sparseMask 0xd101f7023a023c023e024402c202d4043404360438043e04d604d804ea08860888088a088e08aa08ac08ae08b008b208f60918091a091c091e0920093409360938093c096e0a410b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq253 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq286 r) rfl
  let h9 := pos h (eq287 r) rfl
  let h10 := pos h (eq288 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq1148 r) rfl
  let h20 := pos h (eq539 r) rfl
  let h21 := pos h (eq540 r) rfl
  let h22 := pos h (eq541 r) rfl
  let h23 := pos h (eq544 r) rfl
  let h24 := pos h (eq1165 r) rfl
  let h25 := pos h (eq1166 r) rfl
  let h26 := pos h (eq1167 r) rfl
  let h27 := pos h (eq1168 r) rfl
  let h28 := pos h (eq1169 r) rfl
  let h29 := pos h (eq1092 r) rfl
  let h30 := pos h (eq1093 r) rfl
  let h31 := pos h (eq1094 r) rfl
  let h32 := pos h (eq1096 r) rfl
  let h33 := pos h (eq620 r) rfl
  let h34 := pos h (eq621 r) rfl
  let h35 := pos h (eq1208 r) rfl
  let h36 := pos h (eq354 r) rfl
  fourTest r.q 3 9 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_8_up r 3 h4 h5 h6 h7)
    (cut3_1_8_9p r h8 h9 h10 h11)
    (cut3_8_z_up r 8 1 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 8 h17)
    (cut9_1_z_up r 3 9 h18)
    (cut9_8_z_up r 3 1 h19)
    (cut1_3_9_8p r h20 h21 h22 h23)
    (cut1_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut1_8_9_up r 1 h29 h30 h31 h32)
    (cut8_3_z_up r 1 8 h33 h34)
    (cut8_9_z_up r 1 3 h35)
    (cut8_1_z_9p r 1 h36)

theorem seed15222 (r : Model) : Yes (asgn r) (seeds 15222) :=
  moveClause r 15222 (sparseMask 0xc5030b034a034c034e035203860388038a038e03e2045204540456045a048e049004920494049604ea064c064e06500654066406660668066a066c06d009260928092a092c092e09360938093a093c09500952095409560a8b0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq1180 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq422 r) rfl
  let h9 := pos h (eq423 r) rfl
  let h10 := pos h (eq424 r) rfl
  let h11 := pos h (eq426 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq554 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq556 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq1172 r) rfl
  let h25 := pos h (eq1173 r) rfl
  let h26 := pos h (eq1174 r) rfl
  let h27 := pos h (eq1175 r) rfl
  let h28 := pos h (eq1176 r) rfl
  let h29 := pos h (eq807 r) rfl
  let h30 := pos h (eq808 r) rfl
  let h31 := pos h (eq809 r) rfl
  let h32 := pos h (eq811 r) rfl
  let h33 := pos h (eq584 r) rfl
  let h34 := pos h (eq585 r) rfl
  let h35 := pos h (eq586 r) rfl
  let h36 := pos h (eq587 r) rfl
  let h37 := pos h (eq588 r) rfl
  let h38 := pos h (eq1193 r) rfl
  let h39 := pos h (eq1194 r) rfl
  let h40 := pos h (eq1195 r) rfl
  let h41 := pos h (eq1196 r) rfl
  let h42 := pos h (eq452 r) rfl
  let h43 := pos h (eq453 r) rfl
  let h44 := pos h (eq454 r) rfl
  let h45 := pos h (eq456 r) rfl
  fourTest r.q 3 9 2 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_5_up r 3 h4 h5 h6 h7)
    (cut3_2_5_9p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 2 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 5 h17)
    (cut9_2_z_up r 3 9 h18)
    (cut9_5_z_up r 3 2 h19)
    (cut2_3_9_5p r h20 h21 h22 h23)
    (cut2_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut2_5_9_up r 2 h29 h30 h31 h32)
    (cut5_3_z_up r 2 5 h33 h34 h35 h36 h37)
    (cut5_9_z_up r 2 3 h38 h39 h40 h41)
    (cut5_2_z_9p r 2 h42 h43 h44 h45)

theorem seed15223 (r : Model) : Yes (asgn r) (seeds 15223) :=
  moveClause r 15223 (sparseMask 0xc9030b0348034c034e035203a003a203a603e2045004540456045a04a804aa04ac04ae04ea07260728072a072e073c073e074007420744079e09260928092a092c092e09340938093a093c095c095e09600a970b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq421 r) rfl
  let h9 := pos h (eq423 r) rfl
  let h10 := pos h (eq424 r) rfl
  let h11 := pos h (eq426 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq553 r) rfl
  let h21 := pos h (eq555 r) rfl
  let h22 := pos h (eq556 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq1172 r) rfl
  let h25 := pos h (eq1173 r) rfl
  let h26 := pos h (eq1174 r) rfl
  let h27 := pos h (eq1175 r) rfl
  let h28 := pos h (eq1176 r) rfl
  let h29 := pos h (eq916 r) rfl
  let h30 := pos h (eq917 r) rfl
  let h31 := pos h (eq918 r) rfl
  let h32 := pos h (eq920 r) rfl
  let h33 := pos h (eq597 r) rfl
  let h34 := pos h (eq598 r) rfl
  let h35 := pos h (eq599 r) rfl
  let h36 := pos h (eq600 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq465 r) rfl
  let h41 := pos h (eq466 r) rfl
  let h42 := pos h (eq468 r) rfl
  fourTest r.q 3 9 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_6_up r 3 h4 h5 h6 h7)
    (cut3_2_6_9p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 2 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 6 h17)
    (cut9_2_z_up r 3 9 h18)
    (cut9_6_z_up r 3 2 h19)
    (cut2_3_9_6p r h20 h21 h22 h23)
    (cut2_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut2_6_9_up r 2 h29 h30 h31 h32)
    (cut6_3_z_up r 2 6 h33 h34 h35 h36)
    (cut6_9_z_up r 2 3 h37 h38 h39)
    (cut6_2_z_9p r 2 h40 h41 h42)

theorem seed15224 (r : Model) : Yes (asgn r) (seeds 15224) :=
  moveClause r 15224 (sparseMask 0xcd030b0348034a034e035203b803bc03e2045004520456045a04c004c204c404ea07ea07ec07ee07f207fe0800080208040806085609260928092a092c092e09340936093a093c096609680aa10b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq391 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq421 r) rfl
  let h9 := pos h (eq422 r) rfl
  let h10 := pos h (eq424 r) rfl
  let h11 := pos h (eq426 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq553 r) rfl
  let h21 := pos h (eq554 r) rfl
  let h22 := pos h (eq556 r) rfl
  let h23 := pos h (eq558 r) rfl
  let h24 := pos h (eq1172 r) rfl
  let h25 := pos h (eq1173 r) rfl
  let h26 := pos h (eq1174 r) rfl
  let h27 := pos h (eq1175 r) rfl
  let h28 := pos h (eq1176 r) rfl
  let h29 := pos h (eq1014 r) rfl
  let h30 := pos h (eq1015 r) rfl
  let h31 := pos h (eq1016 r) rfl
  let h32 := pos h (eq1018 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq477 r) rfl
  let h39 := pos h (eq479 r) rfl
  fourTest r.q 3 9 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_7_up r 3 h4 h5 h6 h7)
    (cut3_2_7_9p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 2 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 7 h17)
    (cut9_2_z_up r 3 9 h18)
    (cut9_7_z_up r 3 2 h19)
    (cut2_3_9_7p r h20 h21 h22 h23)
    (cut2_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut2_7_9_up r 2 h29 h30 h31 h32)
    (cut7_3_z_up r 2 7 h33 h34 h35)
    (cut7_9_z_up r 2 3 h36 h37)
    (cut7_2_z_9p r 2 h38 h39)

theorem seed15225 (r : Model) : Yes (asgn r) (seeds 15225) :=
  moveClause r 15225 (sparseMask 0xc5047404760478047c048e049004920494049604ea052105760578057a057e059005920594059805ec066406660668066a066c067c067e0680068406d009360938093a093c0942094409460948094a09500952095409560b110b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq1180 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq700 r) rfl
  let h9 := pos h (eq701 r) rfl
  let h10 := pos h (eq702 r) rfl
  let h11 := pos h (eq704 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq571 r) rfl
  let h21 := pos h (eq572 r) rfl
  let h22 := pos h (eq573 r) rfl
  let h23 := pos h (eq575 r) rfl
  let h24 := pos h (eq1186 r) rfl
  let h25 := pos h (eq1187 r) rfl
  let h26 := pos h (eq1188 r) rfl
  let h27 := pos h (eq1189 r) rfl
  let h28 := pos h (eq1190 r) rfl
  let h29 := pos h (eq831 r) rfl
  let h30 := pos h (eq832 r) rfl
  let h31 := pos h (eq833 r) rfl
  let h32 := pos h (eq835 r) rfl
  let h33 := pos h (eq584 r) rfl
  let h34 := pos h (eq585 r) rfl
  let h35 := pos h (eq586 r) rfl
  let h36 := pos h (eq587 r) rfl
  let h37 := pos h (eq588 r) rfl
  let h38 := pos h (eq1193 r) rfl
  let h39 := pos h (eq1194 r) rfl
  let h40 := pos h (eq1195 r) rfl
  let h41 := pos h (eq1196 r) rfl
  let h42 := pos h (eq713 r) rfl
  let h43 := pos h (eq714 r) rfl
  let h44 := pos h (eq715 r) rfl
  let h45 := pos h (eq717 r) rfl
  fourTest r.q 3 9 4 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_5_up r 3 h4 h5 h6 h7)
    (cut3_4_5_9p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 4 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 5 h17)
    (cut9_4_z_up r 3 9 h18)
    (cut9_5_z_up r 3 4 h19)
    (cut4_3_9_5p r h20 h21 h22 h23)
    (cut4_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut4_5_9_up r 4 h29 h30 h31 h32)
    (cut5_3_z_up r 4 5 h33 h34 h35 h36 h37)
    (cut5_9_z_up r 4 3 h38 h39 h40 h41)
    (cut5_4_z_9p r 4 h42 h43 h44 h45)

theorem seed15226 (r : Model) : Yes (asgn r) (seeds 15226) :=
  moveClause r 15226 (sparseMask 0xc9047204760478047c04a804aa04ac04ae04ea052105740578057a057e05aa05ac05b005ec073c073e074007420744075207540756075a079e09340938093a093c0942094409460948094a095c095e09600b110b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq701 r) rfl
  let h10 := pos h (eq702 r) rfl
  let h11 := pos h (eq704 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq570 r) rfl
  let h21 := pos h (eq572 r) rfl
  let h22 := pos h (eq573 r) rfl
  let h23 := pos h (eq575 r) rfl
  let h24 := pos h (eq1186 r) rfl
  let h25 := pos h (eq1187 r) rfl
  let h26 := pos h (eq1188 r) rfl
  let h27 := pos h (eq1189 r) rfl
  let h28 := pos h (eq1190 r) rfl
  let h29 := pos h (eq938 r) rfl
  let h30 := pos h (eq939 r) rfl
  let h31 := pos h (eq940 r) rfl
  let h32 := pos h (eq942 r) rfl
  let h33 := pos h (eq597 r) rfl
  let h34 := pos h (eq598 r) rfl
  let h35 := pos h (eq599 r) rfl
  let h36 := pos h (eq600 r) rfl
  let h37 := pos h (eq1199 r) rfl
  let h38 := pos h (eq1200 r) rfl
  let h39 := pos h (eq1201 r) rfl
  let h40 := pos h (eq726 r) rfl
  let h41 := pos h (eq727 r) rfl
  let h42 := pos h (eq729 r) rfl
  fourTest r.q 3 9 4 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_6_up r 3 h4 h5 h6 h7)
    (cut3_4_6_9p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 4 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 6 h17)
    (cut9_4_z_up r 3 9 h18)
    (cut9_6_z_up r 3 4 h19)
    (cut4_3_9_6p r h20 h21 h22 h23)
    (cut4_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut4_6_9_up r 4 h29 h30 h31 h32)
    (cut6_3_z_up r 4 6 h33 h34 h35 h36)
    (cut6_9_z_up r 4 3 h37 h38 h39)
    (cut6_4_z_9p r 4 h40 h41 h42)

theorem seed15227 (r : Model) : Yes (asgn r) (seeds 15227) :=
  moveClause r 15227 (sparseMask 0xcd047204740478047c04c004c204c404ea052105740576057a057e05c205c605ec07fe0800080208040806081208140816081a085609340936093a093c0942094409460948094a096609680b110b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq700 r) rfl
  let h10 := pos h (eq702 r) rfl
  let h11 := pos h (eq704 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq570 r) rfl
  let h21 := pos h (eq571 r) rfl
  let h22 := pos h (eq573 r) rfl
  let h23 := pos h (eq575 r) rfl
  let h24 := pos h (eq1186 r) rfl
  let h25 := pos h (eq1187 r) rfl
  let h26 := pos h (eq1188 r) rfl
  let h27 := pos h (eq1189 r) rfl
  let h28 := pos h (eq1190 r) rfl
  let h29 := pos h (eq1034 r) rfl
  let h30 := pos h (eq1035 r) rfl
  let h31 := pos h (eq1036 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq609 r) rfl
  let h34 := pos h (eq610 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq738 r) rfl
  let h39 := pos h (eq740 r) rfl
  fourTest r.q 3 9 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_7_up r 3 h4 h5 h6 h7)
    (cut3_4_7_9p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 4 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 7 h17)
    (cut9_4_z_up r 3 9 h18)
    (cut9_7_z_up r 3 4 h19)
    (cut4_3_9_7p r h20 h21 h22 h23)
    (cut4_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut4_7_9_up r 4 h29 h30 h31 h32)
    (cut7_3_z_up r 4 7 h33 h34 h35)
    (cut7_9_z_up r 4 3 h36 h37)
    (cut7_4_z_9p r 4 h38 h39)

theorem seed15228 (r : Model) : Yes (asgn r) (seeds 15228) :=
  moveClause r 15228 (sparseMask 0xd1047204740476047c04d604d804ea0521057405760578057e05da05ec08aa08ac08ae08b008b208bc08be08c008c408f6093409360938093c0942094409460948094a096e0b110b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq658 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq700 r) rfl
  let h10 := pos h (eq701 r) rfl
  let h11 := pos h (eq704 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq1148 r) rfl
  let h20 := pos h (eq570 r) rfl
  let h21 := pos h (eq571 r) rfl
  let h22 := pos h (eq572 r) rfl
  let h23 := pos h (eq575 r) rfl
  let h24 := pos h (eq1186 r) rfl
  let h25 := pos h (eq1187 r) rfl
  let h26 := pos h (eq1188 r) rfl
  let h27 := pos h (eq1189 r) rfl
  let h28 := pos h (eq1190 r) rfl
  let h29 := pos h (eq1119 r) rfl
  let h30 := pos h (eq1120 r) rfl
  let h31 := pos h (eq1121 r) rfl
  let h32 := pos h (eq1123 r) rfl
  let h33 := pos h (eq620 r) rfl
  let h34 := pos h (eq621 r) rfl
  let h35 := pos h (eq1208 r) rfl
  let h36 := pos h (eq750 r) rfl
  fourTest r.q 3 9 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_8_up r 3 h4 h5 h6 h7)
    (cut3_4_8_9p r h8 h9 h10 h11)
    (cut3_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut9_3_z_up r 3 8 h17)
    (cut9_4_z_up r 3 9 h18)
    (cut9_8_z_up r 3 4 h19)
    (cut4_3_9_8p r h20 h21 h22 h23)
    (cut4_9_z_up r 9 3 h24 h25 h26 h27 h28)
    (cut4_8_9_up r 4 h29 h30 h31 h32)
    (cut8_3_z_up r 4 8 h33 h34)
    (cut8_9_z_up r 4 3 h35)
    (cut8_4_z_9p r 4 h36)

theorem seed15229 (r : Model) : Yes (asgn r) (seeds 15229) :=
  moveClause r 15229 (sparseMask 0xc904900492049604a804aa04ac04ae04ea061b06660668066c06940696069a06d006e7073e0740074207440768076a076e079e09340938093a093c0950095209540956095c095e09600b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq820 r) rfl
  let h9 := pos h (eq821 r) rfl
  let h10 := pos h (eq823 r) rfl
  let h11 := pos h (eq928 r) rfl
  let h12 := pos h (eq929 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq585 r) rfl
  let h19 := pos h (eq586 r) rfl
  let h20 := pos h (eq588 r) rfl
  let h21 := pos h (eq1193 r) rfl
  let h22 := pos h (eq1194 r) rfl
  let h23 := pos h (eq1195 r) rfl
  let h24 := pos h (eq1196 r) rfl
  let h25 := pos h (eq949 r) rfl
  let h26 := pos h (eq950 r) rfl
  let h27 := pos h (eq952 r) rfl
  let h28 := pos h (eq597 r) rfl
  let h29 := pos h (eq598 r) rfl
  let h30 := pos h (eq599 r) rfl
  let h31 := pos h (eq600 r) rfl
  let h32 := pos h (eq1199 r) rfl
  let h33 := pos h (eq1200 r) rfl
  let h34 := pos h (eq1201 r) rfl
  let h35 := pos h (eq843 r) rfl
  let h36 := pos h (eq844 r) rfl
  let h37 := pos h (eq846 r) rfl
  fourTest r.q 3 9 5 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_6_up r 3 h4 h5 h6 h7)
    (cut3_5_6_9p r h8 h9 h10)
    (cut3_6_z_5p r 6 h11 h12 h13 h14)
    (cut9_3_z_up r 3 6 h15)
    (cut9_5_z_up r 3 9 h16)
    (cut9_6_z_up r 3 5 h17)
    (cut5_3_9_6p r h18 h19 h20)
    (cut5_9_z_up r 9 3 h21 h22 h23 h24)
    (cut5_6_9_up r 5 h25 h26 h27)
    (cut6_3_z_up r 5 6 h28 h29 h30 h31)
    (cut6_9_z_up r 5 3 h32 h33 h34)
    (cut6_5_z_9p r 5 h35 h36 h37)

theorem seed15230 (r : Model) : Yes (asgn r) (seeds 15230) :=
  moveClause r 15230 (sparseMask 0xcd048e0492049604c004c204c404ea061b06640668066c06aa06ae06d007b1080008020804080608260828082c085609340936093a093c0950095209540956096609680b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq819 r) rfl
  let h9 := pos h (eq821 r) rfl
  let h10 := pos h (eq823 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1026 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq584 r) rfl
  let h19 := pos h (eq586 r) rfl
  let h20 := pos h (eq588 r) rfl
  let h21 := pos h (eq1193 r) rfl
  let h22 := pos h (eq1194 r) rfl
  let h23 := pos h (eq1195 r) rfl
  let h24 := pos h (eq1196 r) rfl
  let h25 := pos h (eq1044 r) rfl
  let h26 := pos h (eq1045 r) rfl
  let h27 := pos h (eq1047 r) rfl
  let h28 := pos h (eq609 r) rfl
  let h29 := pos h (eq610 r) rfl
  let h30 := pos h (eq611 r) rfl
  let h31 := pos h (eq1204 r) rfl
  let h32 := pos h (eq1205 r) rfl
  let h33 := pos h (eq854 r) rfl
  let h34 := pos h (eq856 r) rfl
  fourTest r.q 3 9 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_7_up r 3 h4 h5 h6 h7)
    (cut3_5_7_9p r h8 h9 h10)
    (cut3_7_z_5p r 7 h11 h12 h13 h14)
    (cut9_3_z_up r 3 7 h15)
    (cut9_5_z_up r 3 9 h16)
    (cut9_7_z_up r 3 5 h17)
    (cut5_3_9_7p r h18 h19 h20)
    (cut5_9_z_up r 9 3 h21 h22 h23 h24)
    (cut5_7_9_up r 5 h25 h26 h27)
    (cut7_3_z_up r 5 7 h28 h29 h30)
    (cut7_9_z_up r 5 3 h31 h32)
    (cut7_5_z_9p r 5 h33 h34)

theorem seed15231 (r : Model) : Yes (asgn r) (seeds 15231) :=
  moveClause r 15231 (sparseMask 0xd1048e0490049604d604d804ea061b06640666066c06c006d0086508ac08ae08b008b208ce08d008d408f6093409360938093c0950095209540956096e0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq819 r) rfl
  let h9 := pos h (eq820 r) rfl
  let h10 := pos h (eq823 r) rfl
  let h11 := pos h (eq1111 r) rfl
  let h12 := pos h (eq1112 r) rfl
  let h13 := pos h (eq1113 r) rfl
  let h14 := pos h (eq1114 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1148 r) rfl
  let h18 := pos h (eq584 r) rfl
  let h19 := pos h (eq585 r) rfl
  let h20 := pos h (eq588 r) rfl
  let h21 := pos h (eq1193 r) rfl
  let h22 := pos h (eq1194 r) rfl
  let h23 := pos h (eq1195 r) rfl
  let h24 := pos h (eq1196 r) rfl
  let h25 := pos h (eq1128 r) rfl
  let h26 := pos h (eq1129 r) rfl
  let h27 := pos h (eq1131 r) rfl
  let h28 := pos h (eq620 r) rfl
  let h29 := pos h (eq621 r) rfl
  let h30 := pos h (eq1208 r) rfl
  let h31 := pos h (eq865 r) rfl
  fourTest r.q 3 9 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_8_up r 3 h4 h5 h6 h7)
    (cut3_5_8_9p r h8 h9 h10)
    (cut3_8_z_5p r 8 h11 h12 h13 h14)
    (cut9_3_z_up r 3 8 h15)
    (cut9_5_z_up r 3 9 h16)
    (cut9_8_z_up r 3 5 h17)
    (cut5_3_9_8p r h18 h19 h20)
    (cut5_9_z_up r 9 3 h21 h22 h23 h24)
    (cut5_8_9_up r 5 h25 h26 h27)
    (cut8_3_z_up r 5 8 h28 h29)
    (cut8_9_z_up r 5 3 h30)
    (cut8_5_z_9p r 5 h31)

theorem seed15232 (r : Model) : Yes (asgn r) (seeds 15232) :=
  moveClause r 15232 (sparseMask 0xd9048e04900492061b06640666066806d0093409360938093a0950095209540956097109a209a409a609a809b809ba09bc0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1182 r) rfl
  let h8 := pos h (eq819 r) rfl
  let h9 := pos h (eq820 r) rfl
  let h10 := pos h (eq821 r) rfl
  let h11 := pos h (eq1234 r) rfl
  let h12 := pos h (eq1235 r) rfl
  let h13 := pos h (eq1236 r) rfl
  let h14 := pos h (eq1237 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq584 r) rfl
  let h17 := pos h (eq585 r) rfl
  let h18 := pos h (eq586 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1247 r) rfl
  fourTest r.q 3 9 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_10_up r 3 h4 h5 h6 h7)
    (cut3_5_10_9p r h8 h9 h10)
    (cut3_10_z_5p r 10 h11 h12 h13 h14)
    (cut9_3_z_10p r 3)
    (cut9_5_z_up r 3 9 h15)
    (cut9_10_z_up r 3 5)
    (cut5_3_9_10p r h16 h17 h18)
    (cut5_9_z_up r 9 3 h19 h20 h21 h22)
    (cut5_10_9_up r 5 h23 h24 h25)
    (cut10_3_z_up r 5 10)
    (cut10_9_z_up r 5 3)
    (cut10_5_z_up r 5 9)

theorem seed15233 (r : Model) : Yes (asgn r) (seeds 15233) :=
  moveClause r 15233 (sparseMask 0xcd04aa04ae04c004c204c404ea06f9073c07400744077c0780079e07b507fe0802080408060838083c085609340936093a093c095c095e0960096609680b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq927 r) rfl
  let h9 := pos h (eq929 r) rfl
  let h10 := pos h (eq931 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1026 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq598 r) rfl
  let h19 := pos h (eq600 r) rfl
  let h20 := pos h (eq1199 r) rfl
  let h21 := pos h (eq1200 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq1053 r) rfl
  let h24 := pos h (eq1055 r) rfl
  let h25 := pos h (eq609 r) rfl
  let h26 := pos h (eq610 r) rfl
  let h27 := pos h (eq611 r) rfl
  let h28 := pos h (eq1204 r) rfl
  let h29 := pos h (eq1205 r) rfl
  let h30 := pos h (eq959 r) rfl
  let h31 := pos h (eq961 r) rfl
  fourTest r.q 3 9 6 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_7_up r 3 h4 h5 h6 h7)
    (cut3_6_7_9p r h8 h9 h10)
    (cut3_7_z_6p r 7 h11 h12 h13 h14)
    (cut9_3_z_up r 3 7 h15)
    (cut9_6_z_up r 3 9 h16)
    (cut9_7_z_up r 3 6 h17)
    (cut6_3_9_7p r h18 h19)
    (cut6_9_z_up r 9 3 h20 h21 h22)
    (cut6_7_9_up r 6 h23 h24)
    (cut7_3_z_up r 6 7 h25 h26 h27)
    (cut7_9_z_up r 6 3 h28 h29)
    (cut7_6_z_9p r 6 h30 h31)

theorem seed15234 (r : Model) : Yes (asgn r) (seeds 15234) :=
  moveClause r 15234 (sparseMask 0xd904a804aa06f9073c073e0740079e093409360938093a095c095e0960097509a009a409a609a809c209c40b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1182 r) rfl
  let h8 := pos h (eq927 r) rfl
  let h9 := pos h (eq928 r) rfl
  let h10 := pos h (eq929 r) rfl
  let h11 := pos h (eq1233 r) rfl
  let h12 := pos h (eq1235 r) rfl
  let h13 := pos h (eq1236 r) rfl
  let h14 := pos h (eq1237 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq597 r) rfl
  let h17 := pos h (eq598 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1251 r) rfl
  fourTest r.q 3 9 6 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_10_up r 3 h4 h5 h6 h7)
    (cut3_6_10_9p r h8 h9 h10)
    (cut3_10_z_6p r 10 h11 h12 h13 h14)
    (cut9_3_z_10p r 3)
    (cut9_6_z_up r 3 9 h15)
    (cut9_10_z_up r 3 6)
    (cut6_3_9_10p r h16 h17)
    (cut6_9_z_up r 9 3 h18 h19 h20)
    (cut6_10_9_up r 6 h21 h22)
    (cut10_3_z_up r 6 10)
    (cut10_9_z_up r 6 3)
    (cut10_6_z_up r 6 9)

theorem seed15235 (r : Model) : Yes (asgn r) (seeds 15235) :=
  moveClause r 15235 (sparseMask 0xc5048e04920494049604c004c404ea060f06640668066a066c06aa06ae06d007c108000802080608260828082c085609360938093a093c095009540956096609680b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq1180 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq1025 r) rfl
  let h9 := pos h (eq1026 r) rfl
  let h10 := pos h (eq1028 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq821 r) rfl
  let h13 := pos h (eq822 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq609 r) rfl
  let h19 := pos h (eq611 r) rfl
  let h20 := pos h (eq1204 r) rfl
  let h21 := pos h (eq1205 r) rfl
  let h22 := pos h (eq854 r) rfl
  let h23 := pos h (eq856 r) rfl
  let h24 := pos h (eq584 r) rfl
  let h25 := pos h (eq586 r) rfl
  let h26 := pos h (eq587 r) rfl
  let h27 := pos h (eq588 r) rfl
  let h28 := pos h (eq1193 r) rfl
  let h29 := pos h (eq1195 r) rfl
  let h30 := pos h (eq1196 r) rfl
  let h31 := pos h (eq1044 r) rfl
  let h32 := pos h (eq1045 r) rfl
  let h33 := pos h (eq1047 r) rfl
  fourTest r.q 3 9 7 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_9_5_up r 3 h4 h5 h6 h7)
    (cut3_7_5_9p r h8 h9 h10)
    (cut3_5_z_7p r 5 h11 h12 h13 h14)
    (cut9_3_z_up r 3 5 h15)
    (cut9_7_z_up r 3 9 h16)
    (cut9_5_z_up r 3 7 h17)
    (cut7_3_9_up r 5 h18 h19)
    (cut7_9_z_up r 9 3 h20 h21)
    (cut7_5_9_up r 7 h22 h23)
    (cut5_3_7_up r 5 h24 h25 h26 h27)
    (cut5_9_7_up r 3 h28 h29 h30)
    (cut5_7_z_9p r 7 h31 h32 h33)

theorem seed15236 (r : Model) : Yes (asgn r) (seeds 15236) :=
  moveClause r 15236 (sparseMask 0xc904aa04ac04ae04c004c404ea06ed073c074007420744077c0780079e07c107fe080208060838083c085609340938093a093c095e0960096609680b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1026 r) rfl
  let h10 := pos h (eq1028 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq929 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq609 r) rfl
  let h19 := pos h (eq611 r) rfl
  let h20 := pos h (eq1204 r) rfl
  let h21 := pos h (eq1205 r) rfl
  let h22 := pos h (eq959 r) rfl
  let h23 := pos h (eq961 r) rfl
  let h24 := pos h (eq598 r) rfl
  let h25 := pos h (eq599 r) rfl
  let h26 := pos h (eq600 r) rfl
  let h27 := pos h (eq1200 r) rfl
  let h28 := pos h (eq1201 r) rfl
  let h29 := pos h (eq1053 r) rfl
  let h30 := pos h (eq1055 r) rfl
  fourTest r.q 3 9 7 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_9_6_up r 3 h4 h5 h6 h7)
    (cut3_7_6_9p r h8 h9 h10)
    (cut3_6_z_7p r 6 h11 h12 h13 h14)
    (cut9_3_z_up r 3 6 h15)
    (cut9_7_z_up r 3 9 h16)
    (cut9_6_z_up r 3 7 h17)
    (cut7_3_9_up r 6 h18 h19)
    (cut7_9_z_up r 9 3 h20 h21)
    (cut7_6_9_up r 7 h22 h23)
    (cut6_3_7_up r 6 h24 h25 h26)
    (cut6_9_7_up r 3 h27 h28)
    (cut6_7_z_9p r 7 h29 h30)

theorem seed15237 (r : Model) : Yes (asgn r) (seeds 15237) :=
  moveClause r 15237 (sparseMask 0xd104c404d604d804ea07c107fe08000806084a0856086d08aa08ac08b008b208ee08f6093409360938093c09660968096e0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1028 r) rfl
  let h11 := pos h (eq1110 r) rfl
  let h12 := pos h (eq1111 r) rfl
  let h13 := pos h (eq1113 r) rfl
  let h14 := pos h (eq1114 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq1148 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq1204 r) rfl
  let h20 := pos h (eq1205 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq620 r) rfl
  let h23 := pos h (eq621 r) rfl
  let h24 := pos h (eq1208 r) rfl
  let h25 := pos h (eq1062 r) rfl
  fourTest r.q 3 9 7 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_8_up r 3 h4 h5 h6 h7)
    (cut3_7_8_9p r h8 h9 h10)
    (cut3_8_z_7p r 8 h11 h12 h13 h14)
    (cut9_3_z_up r 3 8 h15)
    (cut9_7_z_up r 3 9 h16)
    (cut9_8_z_up r 3 7 h17)
    (cut7_3_9_8p r h18)
    (cut7_9_z_up r 9 3 h19 h20)
    (cut7_8_9_up r 7 h21)
    (cut8_3_z_up r 7 8 h22 h23)
    (cut8_9_z_up r 7 3 h24)
    (cut8_7_z_9p r 7 h25)

theorem seed15238 (r : Model) : Yes (asgn r) (seeds 15238) :=
  moveClause r 15238 (sparseMask 0xd904c007c107fe080008020856093409360938093a09660968097909a009a209a609a809ca0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1182 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1026 r) rfl
  let h11 := pos h (eq1233 r) rfl
  let h12 := pos h (eq1234 r) rfl
  let h13 := pos h (eq1236 r) rfl
  let h14 := pos h (eq1237 r) rfl
  let h15 := pos h (eq1068 r) rfl
  let h16 := pos h (eq609 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1205 r) rfl
  let h19 := pos h (eq1254 r) rfl
  fourTest r.q 3 9 7 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_10_up r 3 h4 h5 h6 h7)
    (cut3_7_10_9p r h8 h9 h10)
    (cut3_10_z_7p r 10 h11 h12 h13 h14)
    (cut9_3_z_10p r 3)
    (cut9_7_z_up r 3 9 h15)
    (cut9_10_z_up r 3 7)
    (cut7_3_9_10p r h16)
    (cut7_9_z_up r 9 3 h17 h18)
    (cut7_10_9_up r 7 h19)
    (cut10_3_z_up r 7 10)
    (cut10_9_z_up r 7 3)
    (cut10_7_z_up r 7 9)

theorem seed15239 (r : Model) : Yes (asgn r) (seeds 15239) :=
  moveClause r 15239 (sparseMask 0xc5048e04900494049604d804ea061506640666066a066c06c006d0087308ac08ae08b208ce08d008d408f609360938093a093c095009520956096e0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq1180 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq820 r) rfl
  let h13 := pos h (eq822 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq1208 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq585 r) rfl
  let h23 := pos h (eq587 r) rfl
  let h24 := pos h (eq588 r) rfl
  let h25 := pos h (eq1193 r) rfl
  let h26 := pos h (eq1194 r) rfl
  let h27 := pos h (eq1196 r) rfl
  let h28 := pos h (eq1128 r) rfl
  let h29 := pos h (eq1129 r) rfl
  let h30 := pos h (eq1131 r) rfl
  fourTest r.q 3 9 8 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_9_5_up r 3 h4 h5 h6 h7)
    (cut3_8_5_9p r h8 h9 h10)
    (cut3_5_z_8p r 5 h11 h12 h13 h14)
    (cut9_3_z_up r 3 5 h15)
    (cut9_8_z_up r 3 9 h16)
    (cut9_5_z_up r 3 8 h17)
    (cut8_3_9_up r 5 h18)
    (cut8_9_z_up r 9 3 h19)
    (cut8_5_9_up r 8 h20)
    (cut5_3_8_up r 5 h21 h22 h23 h24)
    (cut5_9_8_up r 3 h25 h26 h27)
    (cut5_8_z_9p r 8 h28 h29 h30)

theorem seed15240 (r : Model) : Yes (asgn r) (seeds 15240) :=
  moveClause r 15240 (sparseMask 0xc904a804ac04ae04d804ea06f3073c073e074207440790079e087308aa08ae08b208de08e208f609340938093a093c095c0960096e0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq1110 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq1208 r) rfl
  let h20 := pos h (eq969 r) rfl
  let h21 := pos h (eq597 r) rfl
  let h22 := pos h (eq599 r) rfl
  let h23 := pos h (eq600 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1201 r) rfl
  let h26 := pos h (eq1136 r) rfl
  let h27 := pos h (eq1138 r) rfl
  fourTest r.q 3 9 8 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_9_6_up r 3 h4 h5 h6 h7)
    (cut3_8_6_9p r h8 h9 h10)
    (cut3_6_z_8p r 6 h11 h12 h13 h14)
    (cut9_3_z_up r 3 6 h15)
    (cut9_8_z_up r 3 9 h16)
    (cut9_6_z_up r 3 8 h17)
    (cut8_3_9_up r 6 h18)
    (cut8_9_z_up r 9 3 h19)
    (cut8_6_9_up r 8 h20)
    (cut6_3_8_up r 6 h21 h22 h23)
    (cut6_9_8_up r 3 h24 h25)
    (cut6_8_z_9p r 8 h26 h27)

theorem seed15241 (r : Model) : Yes (asgn r) (seeds 15241) :=
  moveClause r 15241 (sparseMask 0xcd04c204c404d804ea07bb07fe080008040806084a0856087308aa08ac08b208ee08f609340936093a093c0968096e0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq1110 r) rfl
  let h9 := pos h (eq1111 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq1208 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq610 r) rfl
  let h22 := pos h (eq611 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1144 r) rfl
  fourTest r.q 3 9 8 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_9_7_up r 3 h4 h5 h6 h7)
    (cut3_8_7_9p r h8 h9 h10)
    (cut3_7_z_8p r 7 h11 h12 h13 h14)
    (cut9_3_z_up r 3 7 h15)
    (cut9_8_z_up r 3 9 h16)
    (cut9_7_z_up r 3 8 h17)
    (cut8_3_9_up r 7 h18)
    (cut8_9_z_up r 9 3 h19)
    (cut8_7_9_up r 8 h20)
    (cut7_3_8_up r 7 h21 h22)
    (cut7_9_8_up r 3 h23)
    (cut7_8_z_9p r 8 h24)

theorem seed15242 (r : Model) : Yes (asgn r) (seeds 15242) :=
  moveClause r 15242 (sparseMask 0xd9087308aa08ac08ae08f6093409360938093a096e097d09a009a209a409a80b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1182 r) rfl
  let h8 := pos h (eq1110 r) rfl
  let h9 := pos h (eq1111 r) rfl
  let h10 := pos h (eq1112 r) rfl
  let h11 := pos h (eq1233 r) rfl
  let h12 := pos h (eq1234 r) rfl
  let h13 := pos h (eq1235 r) rfl
  let h14 := pos h (eq1237 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fourTest r.q 3 9 8 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_9_10_up r 3 h4 h5 h6 h7)
    (cut3_8_10_9p r h8 h9 h10)
    (cut3_10_z_8p r 10 h11 h12 h13 h14)
    (cut9_3_z_10p r 3)
    (cut9_8_z_up r 3 9 h15)
    (cut9_10_z_up r 3 8)
    (cut8_3_9_10p r )
    (cut8_9_z_up r 9 3 h16)
    (cut8_10_9_up r 8)
    (cut10_3_z_up r 8 10)
    (cut10_9_z_up r 8 3)
    (cut10_8_z_up r 8 9)

theorem seed15243 (r : Model) : Yes (asgn r) (seeds 15243) :=
  moveClause r 15243 (sparseMask 0xc5048e04900492049404ea0621066406660668066a09360938093a093c095009520954098109a209a409a609b809ba09bc0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq1180 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq1234 r) rfl
  let h9 := pos h (eq1235 r) rfl
  let h10 := pos h (eq1236 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq820 r) rfl
  let h13 := pos h (eq821 r) rfl
  let h14 := pos h (eq822 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq584 r) rfl
  let h17 := pos h (eq585 r) rfl
  let h18 := pos h (eq586 r) rfl
  let h19 := pos h (eq587 r) rfl
  let h20 := pos h (eq1193 r) rfl
  let h21 := pos h (eq1194 r) rfl
  let h22 := pos h (eq1195 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1247 r) rfl
  fourTest r.q 3 9 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_9_5_up r 3 h4 h5 h6 h7)
    (cut3_10_5_9p r h8 h9 h10)
    (cut3_5_z_10p r 5 h11 h12 h13 h14)
    (cut9_3_z_up r 3 5 h15)
    (cut9_10_z_up r 3 9)
    (cut9_5_z_10p r 3)
    (cut10_3_z_up r 9 5)
    (cut10_9_z_up r 9 3)
    (cut10_5_z_up r 9 10)
    (cut5_3_10_up r 5 h16 h17 h18 h19)
    (cut5_9_10_up r 3 h20 h21 h22)
    (cut5_10_z_9p r 10 h23 h24 h25)

theorem seed15244 (r : Model) : Yes (asgn r) (seeds 15244) :=
  moveClause r 15244 (sparseMask 0xc904a804aa04ac04ea06ff073c073e0740074209340938093a093c095c095e098109a009a409a609c209c40b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1181 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq1233 r) rfl
  let h9 := pos h (eq1235 r) rfl
  let h10 := pos h (eq1236 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq929 r) rfl
  let h14 := pos h (eq930 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq597 r) rfl
  let h17 := pos h (eq598 r) rfl
  let h18 := pos h (eq599 r) rfl
  let h19 := pos h (eq1199 r) rfl
  let h20 := pos h (eq1200 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1251 r) rfl
  fourTest r.q 3 9 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_9_6_up r 3 h4 h5 h6 h7)
    (cut3_10_6_9p r h8 h9 h10)
    (cut3_6_z_10p r 6 h11 h12 h13 h14)
    (cut9_3_z_up r 3 6 h15)
    (cut9_10_z_up r 3 9)
    (cut9_6_z_10p r 3)
    (cut10_3_z_up r 9 6)
    (cut10_9_z_up r 9 3)
    (cut10_6_z_up r 9 10)
    (cut6_3_10_up r 6 h16 h17 h18)
    (cut6_9_10_up r 3 h19 h20)
    (cut6_10_z_9p r 10 h21 h22)

theorem seed15245 (r : Model) : Yes (asgn r) (seeds 15245) :=
  moveClause r 15245 (sparseMask 0xcd04c004c204ea07c707fe08000802080409340936093a093c0966098109a009a209a609ca0b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1182 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq1233 r) rfl
  let h9 := pos h (eq1234 r) rfl
  let h10 := pos h (eq1236 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1026 r) rfl
  let h14 := pos h (eq1027 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq609 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq1204 r) rfl
  let h19 := pos h (eq1254 r) rfl
  fourTest r.q 3 9 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_9_7_up r 3 h4 h5 h6 h7)
    (cut3_10_7_9p r h8 h9 h10)
    (cut3_7_z_10p r 7 h11 h12 h13 h14)
    (cut9_3_z_up r 3 7 h15)
    (cut9_10_z_up r 3 9)
    (cut9_7_z_10p r 3)
    (cut10_3_z_up r 9 7)
    (cut10_9_z_up r 9 3)
    (cut10_7_z_up r 9 10)
    (cut7_3_10_up r 7 h16 h17)
    (cut7_9_10_up r 3 h18)
    (cut7_10_z_9p r 10 h19)

theorem seed15246 (r : Model) : Yes (asgn r) (seeds 15246) :=
  moveClause r 15246 (sparseMask 0xd104d604ea087908aa08ac08ae08b0093409360938093c098109a009a209a40b11) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1418 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq1179 r) rfl
  let h5 := pos h (eq1180 r) rfl
  let h6 := pos h (eq1181 r) rfl
  let h7 := pos h (eq1183 r) rfl
  let h8 := pos h (eq1233 r) rfl
  let h9 := pos h (eq1234 r) rfl
  let h10 := pos h (eq1235 r) rfl
  let h11 := pos h (eq1110 r) rfl
  let h12 := pos h (eq1111 r) rfl
  let h13 := pos h (eq1112 r) rfl
  let h14 := pos h (eq1113 r) rfl
  let h15 := pos h (eq630 r) rfl
  let h16 := pos h (eq620 r) rfl
  fourTest r.q 3 9 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_9_8_up r 3 h4 h5 h6 h7)
    (cut3_10_8_9p r h8 h9 h10)
    (cut3_8_z_10p r 8 h11 h12 h13 h14)
    (cut9_3_z_up r 3 8 h15)
    (cut9_10_z_up r 3 9)
    (cut9_8_z_10p r 3)
    (cut10_3_z_up r 9 8)
    (cut10_9_z_up r 9 3)
    (cut10_8_z_up r 9 10)
    (cut8_3_10_up r 8 h16)
    (cut8_9_10_up r 3)
    (cut8_10_z_9p r 10)

theorem seed15247 (r : Model) : Yes (asgn r) (seeds 15247) :=
  moveClause r 15247 (sparseMask 0x6500c500cc00d000d400d801340138013c0140040a04100416041c048e0490049204940496060c06120618061e066406660668066a066c09740978097c0980098409a209a409a609a809b809ba09bc09be0b150b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq1234 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq103 r) rfl
  let h9 := pos h (eq105 r) rfl
  let h10 := pos h (eq107 r) rfl
  let h11 := pos h (eq109 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq518 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq1211 r) rfl
  let h22 := pos h (eq1213 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1217 r) rfl
  let h25 := pos h (eq1219 r) rfl
  let h26 := pos h (eq775 r) rfl
  let h27 := pos h (eq778 r) rfl
  let h28 := pos h (eq781 r) rfl
  let h29 := pos h (eq784 r) rfl
  let h30 := pos h (eq584 r) rfl
  let h31 := pos h (eq585 r) rfl
  let h32 := pos h (eq586 r) rfl
  let h33 := pos h (eq587 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq1245 r) rfl
  let h36 := pos h (eq1246 r) rfl
  let h37 := pos h (eq1247 r) rfl
  let h38 := pos h (eq1248 r) rfl
  let h39 := pos h (eq155 r) rfl
  let h40 := pos h (eq157 r) rfl
  let h41 := pos h (eq159 r) rfl
  let h42 := pos h (eq161 r) rfl
  fourTest r.q 3 10 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_5_up r 3 h4 h5 h6 h7)
    (cut3_0_5_10p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 0 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 5)
    (cut10_0_z_up r 3 10)
    (cut10_5_z_up r 3 0)
    (cut0_3_10_5p r h17 h18 h19 h20)
    (cut0_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut0_5_10_up r 0 h26 h27 h28 h29)
    (cut5_3_z_up r 0 5 h30 h31 h32 h33 h34)
    (cut5_10_z_up r 0 3 h35 h36 h37 h38)
    (cut5_0_z_10p r 0 h39 h40 h41 h42)

theorem seed15248 (r : Model) : Yes (asgn r) (seeds 15248) :=
  moveClause r 15248 (sparseMask 0x6500c800c900d000d400d8016001640168040404100416041c04a804aa04ac04ae06ea06f006f606fc073c073e07400742074409740978097c0980098409a009a409a609a809c209c409c60b150bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq105 r) rfl
  let h10 := pos h (eq107 r) rfl
  let h11 := pos h (eq109 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq521 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq1211 r) rfl
  let h22 := pos h (eq1213 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1217 r) rfl
  let h25 := pos h (eq1219 r) rfl
  let h26 := pos h (eq886 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq597 r) rfl
  let h31 := pos h (eq598 r) rfl
  let h32 := pos h (eq599 r) rfl
  let h33 := pos h (eq600 r) rfl
  let h34 := pos h (eq1250 r) rfl
  let h35 := pos h (eq1251 r) rfl
  let h36 := pos h (eq1252 r) rfl
  let h37 := pos h (eq177 r) rfl
  let h38 := pos h (eq179 r) rfl
  let h39 := pos h (eq181 r) rfl
  fourTest r.q 3 10 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_6_up r 3 h4 h5 h6 h7)
    (cut3_0_6_10p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 6)
    (cut10_0_z_up r 3 10)
    (cut10_6_z_up r 3 0)
    (cut0_3_10_6p r h17 h18 h19 h20)
    (cut0_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut0_6_10_up r 0 h26 h27 h28 h29)
    (cut6_3_z_up r 0 6 h30 h31 h32 h33)
    (cut6_10_z_up r 0 3 h34 h35 h36)
    (cut6_0_z_10p r 0 h37 h38 h39)

theorem seed15249 (r : Model) : Yes (asgn r) (seeds 15249) :=
  moveClause r 15249 (sparseMask 0x6500c800cc00cd00d400d80186018a0404040a0416041c04c004c204c407b407b807be07c407fe080008020804080609740978097c0980098409a009a209a609a809ca09cc0b150c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq103 r) rfl
  let h10 := pos h (eq107 r) rfl
  let h11 := pos h (eq109 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq524 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq1211 r) rfl
  let h22 := pos h (eq1213 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1217 r) rfl
  let h25 := pos h (eq1219 r) rfl
  let h26 := pos h (eq987 r) rfl
  let h27 := pos h (eq989 r) rfl
  let h28 := pos h (eq992 r) rfl
  let h29 := pos h (eq995 r) rfl
  let h30 := pos h (eq609 r) rfl
  let h31 := pos h (eq610 r) rfl
  let h32 := pos h (eq611 r) rfl
  let h33 := pos h (eq1254 r) rfl
  let h34 := pos h (eq1255 r) rfl
  let h35 := pos h (eq196 r) rfl
  let h36 := pos h (eq198 r) rfl
  fourTest r.q 3 10 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_7_up r 3 h4 h5 h6 h7)
    (cut3_0_7_10p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 7)
    (cut10_0_z_up r 3 10)
    (cut10_7_z_up r 3 0)
    (cut0_3_10_7p r h17 h18 h19 h20)
    (cut0_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut0_7_10_up r 0 h26 h27 h28 h29)
    (cut7_3_z_up r 0 7 h30 h31 h32)
    (cut7_10_z_up r 0 3 h33 h34)
    (cut7_0_z_10p r 0 h35 h36)

theorem seed15250 (r : Model) : Yes (asgn r) (seeds 15250) :=
  moveClause r 15250 (sparseMask 0x6500c800cc00d000d100d801a60404040a0410041c04d604d80868086c0870087608aa08ac08ae08b008b209740978097c0980098409a009a209a409a809d00b150c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1235 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq103 r) rfl
  let h10 := pos h (eq105 r) rfl
  let h11 := pos h (eq109 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq527 r) rfl
  let h21 := pos h (eq1211 r) rfl
  let h22 := pos h (eq1213 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1217 r) rfl
  let h25 := pos h (eq1219 r) rfl
  let h26 := pos h (eq1077 r) rfl
  let h27 := pos h (eq1079 r) rfl
  let h28 := pos h (eq1081 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq620 r) rfl
  let h31 := pos h (eq621 r) rfl
  let h32 := pos h (eq1257 r) rfl
  let h33 := pos h (eq212 r) rfl
  fourTest r.q 3 10 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_8_up r 3 h4 h5 h6 h7)
    (cut3_0_8_10p r h8 h9 h10 h11)
    (cut3_8_z_up r 8 0 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 8)
    (cut10_0_z_up r 3 10)
    (cut10_8_z_up r 3 0)
    (cut0_3_10_8p r h17 h18 h19 h20)
    (cut0_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut0_8_10_up r 0 h26 h27 h28 h29)
    (cut8_3_z_up r 0 8 h30 h31)
    (cut8_10_z_up r 0 3 h32)
    (cut8_0_z_10p r 0 h33)

theorem seed15251 (r : Model) : Yes (asgn r) (seeds 15251) :=
  moveClause r 15251 (sparseMask 0x6500c800cc00d000d400d50404040a0410041604ea090009040908090c093409360938093a093c09740978097c0980098409a009a209a409a60b150c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq52 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1235 r) rfl
  let h7 := pos h (eq1236 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq103 r) rfl
  let h10 := pos h (eq105 r) rfl
  let h11 := pos h (eq107 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq515 r) rfl
  let h18 := pos h (eq518 r) rfl
  let h19 := pos h (eq521 r) rfl
  let h20 := pos h (eq524 r) rfl
  let h21 := pos h (eq1211 r) rfl
  let h22 := pos h (eq1213 r) rfl
  let h23 := pos h (eq1215 r) rfl
  let h24 := pos h (eq1217 r) rfl
  let h25 := pos h (eq1219 r) rfl
  let h26 := pos h (eq1153 r) rfl
  let h27 := pos h (eq1155 r) rfl
  let h28 := pos h (eq1157 r) rfl
  let h29 := pos h (eq1159 r) rfl
  let h30 := pos h (eq630 r) rfl
  fourTest r.q 3 10 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_9_up r 3 h4 h5 h6 h7)
    (cut3_0_9_10p r h8 h9 h10 h11)
    (cut3_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 9)
    (cut10_0_z_up r 3 10)
    (cut10_9_z_up r 3 0)
    (cut0_3_10_9p r h17 h18 h19 h20)
    (cut0_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut0_9_10_up r 0 h26 h27 h28 h29)
    (cut9_3_z_up r 0 9 h30)
    (cut9_10_z_up r 0 3)
    (cut9_0_z_10p r 0)

theorem seed15252 (r : Model) : Yes (asgn r) (seeds 15252) :=
  moveClause r 15252 (sparseMask 0xc501fd023c023e024002420278027a027c027e04360438043a043c048e0490049204940496063406360638063a066406660668066a066c0988098a098c098e099009a209a409a609a809b809ba09bc09be0a1d0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq1234 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq287 r) rfl
  let h9 := pos h (eq288 r) rfl
  let h10 := pos h (eq289 r) rfl
  let h11 := pos h (eq290 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq540 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq1221 r) rfl
  let h22 := pos h (eq1222 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1224 r) rfl
  let h25 := pos h (eq1225 r) rfl
  let h26 := pos h (eq795 r) rfl
  let h27 := pos h (eq796 r) rfl
  let h28 := pos h (eq797 r) rfl
  let h29 := pos h (eq798 r) rfl
  let h30 := pos h (eq584 r) rfl
  let h31 := pos h (eq585 r) rfl
  let h32 := pos h (eq586 r) rfl
  let h33 := pos h (eq587 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq1245 r) rfl
  let h36 := pos h (eq1246 r) rfl
  let h37 := pos h (eq1247 r) rfl
  let h38 := pos h (eq1248 r) rfl
  let h39 := pos h (eq317 r) rfl
  let h40 := pos h (eq318 r) rfl
  let h41 := pos h (eq319 r) rfl
  let h42 := pos h (eq320 r) rfl
  fourTest r.q 3 10 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_5_up r 3 h4 h5 h6 h7)
    (cut3_1_5_10p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 1 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 5)
    (cut10_1_z_up r 3 10)
    (cut10_5_z_up r 3 1)
    (cut1_3_10_5p r h17 h18 h19 h20)
    (cut1_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut1_5_10_up r 1 h26 h27 h28 h29)
    (cut5_3_z_up r 1 5 h30 h31 h32 h33 h34)
    (cut5_10_z_up r 1 3 h35 h36 h37 h38)
    (cut5_1_z_10p r 1 h39 h40 h41 h42)

theorem seed15253 (r : Model) : Yes (asgn r) (seeds 15253) :=
  moveClause r 15253 (sparseMask 0xc901fd023a023e0240024202920294029604340438043a043c04a804aa04ac04ae0710071207140716073c073e0740074207440988098a098c098e099009a009a409a609a809c209c409c60a2b0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq286 r) rfl
  let h9 := pos h (eq288 r) rfl
  let h10 := pos h (eq289 r) rfl
  let h11 := pos h (eq290 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq541 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq1221 r) rfl
  let h22 := pos h (eq1222 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1224 r) rfl
  let h25 := pos h (eq1225 r) rfl
  let h26 := pos h (eq905 r) rfl
  let h27 := pos h (eq906 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq597 r) rfl
  let h31 := pos h (eq598 r) rfl
  let h32 := pos h (eq599 r) rfl
  let h33 := pos h (eq600 r) rfl
  let h34 := pos h (eq1250 r) rfl
  let h35 := pos h (eq1251 r) rfl
  let h36 := pos h (eq1252 r) rfl
  let h37 := pos h (eq330 r) rfl
  let h38 := pos h (eq331 r) rfl
  let h39 := pos h (eq332 r) rfl
  fourTest r.q 3 10 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_6_up r 3 h4 h5 h6 h7)
    (cut3_1_6_10p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 1 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 6)
    (cut10_1_z_up r 3 10)
    (cut10_6_z_up r 3 1)
    (cut1_3_10_6p r h17 h18 h19 h20)
    (cut1_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut1_6_10_up r 1 h26 h27 h28 h29)
    (cut6_3_z_up r 1 6 h30 h31 h32 h33)
    (cut6_10_z_up r 1 3 h34 h35 h36)
    (cut6_1_z_10p r 1 h37 h38 h39)

theorem seed15254 (r : Model) : Yes (asgn r) (seeds 15254) :=
  moveClause r 15254 (sparseMask 0xcd01fd023a023c0240024202aa02ac04340436043a043c04c004c204c407d607d807da07dc07fe08000802080408060988098a098c098e099009a009a209a609a809ca09cc0a370b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq286 r) rfl
  let h9 := pos h (eq287 r) rfl
  let h10 := pos h (eq289 r) rfl
  let h11 := pos h (eq290 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq542 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq1221 r) rfl
  let h22 := pos h (eq1222 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1224 r) rfl
  let h25 := pos h (eq1225 r) rfl
  let h26 := pos h (eq1004 r) rfl
  let h27 := pos h (eq1005 r) rfl
  let h28 := pos h (eq1006 r) rfl
  let h29 := pos h (eq1007 r) rfl
  let h30 := pos h (eq609 r) rfl
  let h31 := pos h (eq610 r) rfl
  let h32 := pos h (eq611 r) rfl
  let h33 := pos h (eq1254 r) rfl
  let h34 := pos h (eq1255 r) rfl
  let h35 := pos h (eq342 r) rfl
  let h36 := pos h (eq343 r) rfl
  fourTest r.q 3 10 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_7_up r 3 h4 h5 h6 h7)
    (cut3_1_7_10p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 1 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 7)
    (cut10_1_z_up r 3 10)
    (cut10_7_z_up r 3 1)
    (cut1_3_10_7p r h17 h18 h19 h20)
    (cut1_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut1_7_10_up r 1 h26 h27 h28 h29)
    (cut7_3_z_up r 1 7 h30 h31 h32)
    (cut7_10_z_up r 1 3 h33 h34)
    (cut7_1_z_10p r 1 h35 h36)

theorem seed15255 (r : Model) : Yes (asgn r) (seeds 15255) :=
  moveClause r 15255 (sparseMask 0xd101fd023a023c023e024202c0043404360438043c04d604d808860888088a088c08aa08ac08ae08b008b20988098a098c098e099009a009a209a409a809d00a410b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1235 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq286 r) rfl
  let h9 := pos h (eq287 r) rfl
  let h10 := pos h (eq288 r) rfl
  let h11 := pos h (eq290 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq543 r) rfl
  let h21 := pos h (eq1221 r) rfl
  let h22 := pos h (eq1222 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1224 r) rfl
  let h25 := pos h (eq1225 r) rfl
  let h26 := pos h (eq1092 r) rfl
  let h27 := pos h (eq1093 r) rfl
  let h28 := pos h (eq1094 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq620 r) rfl
  let h31 := pos h (eq621 r) rfl
  let h32 := pos h (eq1257 r) rfl
  let h33 := pos h (eq353 r) rfl
  fourTest r.q 3 10 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_8_up r 3 h4 h5 h6 h7)
    (cut3_1_8_10p r h8 h9 h10 h11)
    (cut3_8_z_up r 8 1 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 8)
    (cut10_1_z_up r 3 10)
    (cut10_8_z_up r 3 1)
    (cut1_3_10_8p r h17 h18 h19 h20)
    (cut1_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut1_8_10_up r 1 h26 h27 h28 h29)
    (cut8_3_z_up r 1 8 h30 h31)
    (cut8_10_z_up r 1 3 h32)
    (cut8_1_z_10p r 1 h33)

theorem seed15256 (r : Model) : Yes (asgn r) (seeds 15256) :=
  moveClause r 15256 (sparseMask 0xd501fd023a023c023e0240043404360438043a04ea0918091a091c091e093409360938093a093c0988098a098c098e099009a009a209a409a60a490b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq256 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1235 r) rfl
  let h7 := pos h (eq1236 r) rfl
  let h8 := pos h (eq286 r) rfl
  let h9 := pos h (eq287 r) rfl
  let h10 := pos h (eq288 r) rfl
  let h11 := pos h (eq289 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq539 r) rfl
  let h18 := pos h (eq540 r) rfl
  let h19 := pos h (eq541 r) rfl
  let h20 := pos h (eq542 r) rfl
  let h21 := pos h (eq1221 r) rfl
  let h22 := pos h (eq1222 r) rfl
  let h23 := pos h (eq1223 r) rfl
  let h24 := pos h (eq1224 r) rfl
  let h25 := pos h (eq1225 r) rfl
  let h26 := pos h (eq1165 r) rfl
  let h27 := pos h (eq1166 r) rfl
  let h28 := pos h (eq1167 r) rfl
  let h29 := pos h (eq1168 r) rfl
  let h30 := pos h (eq630 r) rfl
  fourTest r.q 3 10 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_9_up r 3 h4 h5 h6 h7)
    (cut3_1_9_10p r h8 h9 h10 h11)
    (cut3_9_z_up r 9 1 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 9)
    (cut10_1_z_up r 3 10)
    (cut10_9_z_up r 3 1)
    (cut1_3_10_9p r h17 h18 h19 h20)
    (cut1_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut1_9_10_up r 1 h26 h27 h28 h29)
    (cut9_3_z_up r 1 9 h30)
    (cut9_10_z_up r 1 3)
    (cut9_1_z_10p r 1)

theorem seed15257 (r : Model) : Yes (asgn r) (seeds 15257) :=
  moveClause r 15257 (sparseMask 0xc50311034a034c034e035003860388038a038c0452045404560458048e0490049204940496064c064e06500652066406660668066a066c099409960998099a099c09a209a409a609a809b809ba09bc09be0a8b0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq1234 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq422 r) rfl
  let h9 := pos h (eq423 r) rfl
  let h10 := pos h (eq424 r) rfl
  let h11 := pos h (eq425 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq554 r) rfl
  let h18 := pos h (eq555 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq1227 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq807 r) rfl
  let h27 := pos h (eq808 r) rfl
  let h28 := pos h (eq809 r) rfl
  let h29 := pos h (eq810 r) rfl
  let h30 := pos h (eq584 r) rfl
  let h31 := pos h (eq585 r) rfl
  let h32 := pos h (eq586 r) rfl
  let h33 := pos h (eq587 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq1245 r) rfl
  let h36 := pos h (eq1246 r) rfl
  let h37 := pos h (eq1247 r) rfl
  let h38 := pos h (eq1248 r) rfl
  let h39 := pos h (eq452 r) rfl
  let h40 := pos h (eq453 r) rfl
  let h41 := pos h (eq454 r) rfl
  let h42 := pos h (eq455 r) rfl
  fourTest r.q 3 10 2 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_5_up r 3 h4 h5 h6 h7)
    (cut3_2_5_10p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 2 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 5)
    (cut10_2_z_up r 3 10)
    (cut10_5_z_up r 3 2)
    (cut2_3_10_5p r h17 h18 h19 h20)
    (cut2_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut2_5_10_up r 2 h26 h27 h28 h29)
    (cut5_3_z_up r 2 5 h30 h31 h32 h33 h34)
    (cut5_10_z_up r 2 3 h35 h36 h37 h38)
    (cut5_2_z_10p r 2 h39 h40 h41 h42)

theorem seed15258 (r : Model) : Yes (asgn r) (seeds 15258) :=
  moveClause r 15258 (sparseMask 0xc903110348034c034e035003a003a203a4045004540456045804a804aa04ac04ae07260728072a072c073c073e074007420744099409960998099a099c09a009a409a609a809c209c409c60a970b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq421 r) rfl
  let h9 := pos h (eq423 r) rfl
  let h10 := pos h (eq424 r) rfl
  let h11 := pos h (eq425 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq555 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq1227 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq916 r) rfl
  let h27 := pos h (eq917 r) rfl
  let h28 := pos h (eq918 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq597 r) rfl
  let h31 := pos h (eq598 r) rfl
  let h32 := pos h (eq599 r) rfl
  let h33 := pos h (eq600 r) rfl
  let h34 := pos h (eq1250 r) rfl
  let h35 := pos h (eq1251 r) rfl
  let h36 := pos h (eq1252 r) rfl
  let h37 := pos h (eq465 r) rfl
  let h38 := pos h (eq466 r) rfl
  let h39 := pos h (eq467 r) rfl
  fourTest r.q 3 10 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_6_up r 3 h4 h5 h6 h7)
    (cut3_2_6_10p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 2 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 6)
    (cut10_2_z_up r 3 10)
    (cut10_6_z_up r 3 2)
    (cut2_3_10_6p r h17 h18 h19 h20)
    (cut2_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut2_6_10_up r 2 h26 h27 h28 h29)
    (cut6_3_z_up r 2 6 h30 h31 h32 h33)
    (cut6_10_z_up r 2 3 h34 h35 h36)
    (cut6_2_z_10p r 2 h37 h38 h39)

theorem seed15259 (r : Model) : Yes (asgn r) (seeds 15259) :=
  moveClause r 15259 (sparseMask 0xcd03110348034a034e035003b803ba045004520456045804c004c204c407ea07ec07ee07f007fe0800080208040806099409960998099a099c09a009a209a609a809ca09cc0aa10b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq421 r) rfl
  let h9 := pos h (eq422 r) rfl
  let h10 := pos h (eq424 r) rfl
  let h11 := pos h (eq425 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq1227 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq1014 r) rfl
  let h27 := pos h (eq1015 r) rfl
  let h28 := pos h (eq1016 r) rfl
  let h29 := pos h (eq1017 r) rfl
  let h30 := pos h (eq609 r) rfl
  let h31 := pos h (eq610 r) rfl
  let h32 := pos h (eq611 r) rfl
  let h33 := pos h (eq1254 r) rfl
  let h34 := pos h (eq1255 r) rfl
  let h35 := pos h (eq477 r) rfl
  let h36 := pos h (eq478 r) rfl
  fourTest r.q 3 10 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_7_up r 3 h4 h5 h6 h7)
    (cut3_2_7_10p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 2 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 7)
    (cut10_2_z_up r 3 10)
    (cut10_7_z_up r 3 2)
    (cut2_3_10_7p r h17 h18 h19 h20)
    (cut2_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut2_7_10_up r 2 h26 h27 h28 h29)
    (cut7_3_z_up r 2 7 h30 h31 h32)
    (cut7_10_z_up r 2 3 h33 h34)
    (cut7_2_z_10p r 2 h35 h36)

theorem seed15260 (r : Model) : Yes (asgn r) (seeds 15260) :=
  moveClause r 15260 (sparseMask 0xd503110348034a034c034e045004520454045604ea09260928092a092c093409360938093a093c099409960998099a099c09a009a209a409a60aaf0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq394 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1235 r) rfl
  let h7 := pos h (eq1236 r) rfl
  let h8 := pos h (eq421 r) rfl
  let h9 := pos h (eq422 r) rfl
  let h10 := pos h (eq423 r) rfl
  let h11 := pos h (eq424 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq556 r) rfl
  let h21 := pos h (eq1227 r) rfl
  let h22 := pos h (eq1228 r) rfl
  let h23 := pos h (eq1229 r) rfl
  let h24 := pos h (eq1230 r) rfl
  let h25 := pos h (eq1231 r) rfl
  let h26 := pos h (eq1172 r) rfl
  let h27 := pos h (eq1173 r) rfl
  let h28 := pos h (eq1174 r) rfl
  let h29 := pos h (eq1175 r) rfl
  let h30 := pos h (eq630 r) rfl
  fourTest r.q 3 10 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_9_up r 3 h4 h5 h6 h7)
    (cut3_2_9_10p r h8 h9 h10 h11)
    (cut3_9_z_up r 9 2 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 9)
    (cut10_2_z_up r 3 10)
    (cut10_9_z_up r 3 2)
    (cut2_3_10_9p r h17 h18 h19 h20)
    (cut2_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut2_9_10_up r 2 h26 h27 h28 h29)
    (cut9_3_z_up r 2 9 h30)
    (cut9_10_z_up r 2 3)
    (cut9_2_z_10p r 2)

theorem seed15261 (r : Model) : Yes (asgn r) (seeds 15261) :=
  moveClause r 15261 (sparseMask 0xc5047404760478047a048e0490049204940496052705760578057a057c0590059205940596066406660668066a066c067c067e0680068209a209a409a609a809ac09ae09b009b209b409b809ba09bc09be0b150b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq1234 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq700 r) rfl
  let h9 := pos h (eq701 r) rfl
  let h10 := pos h (eq702 r) rfl
  let h11 := pos h (eq703 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq571 r) rfl
  let h18 := pos h (eq572 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq1239 r) rfl
  let h22 := pos h (eq1240 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq831 r) rfl
  let h27 := pos h (eq832 r) rfl
  let h28 := pos h (eq833 r) rfl
  let h29 := pos h (eq834 r) rfl
  let h30 := pos h (eq584 r) rfl
  let h31 := pos h (eq585 r) rfl
  let h32 := pos h (eq586 r) rfl
  let h33 := pos h (eq587 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq1245 r) rfl
  let h36 := pos h (eq1246 r) rfl
  let h37 := pos h (eq1247 r) rfl
  let h38 := pos h (eq1248 r) rfl
  let h39 := pos h (eq713 r) rfl
  let h40 := pos h (eq714 r) rfl
  let h41 := pos h (eq715 r) rfl
  let h42 := pos h (eq716 r) rfl
  fourTest r.q 3 10 4 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_5_up r 3 h4 h5 h6 h7)
    (cut3_4_5_10p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 4 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 5)
    (cut10_4_z_up r 3 10)
    (cut10_5_z_up r 3 4)
    (cut4_3_10_5p r h17 h18 h19 h20)
    (cut4_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut4_5_10_up r 4 h26 h27 h28 h29)
    (cut5_3_z_up r 4 5 h30 h31 h32 h33 h34)
    (cut5_10_z_up r 4 3 h35 h36 h37 h38)
    (cut5_4_z_10p r 4 h39 h40 h41 h42)

theorem seed15262 (r : Model) : Yes (asgn r) (seeds 15262) :=
  moveClause r 15262 (sparseMask 0xc9047204760478047a04a804aa04ac04ae052705740578057a057c05aa05ac05ae073c073e074007420744075207540756075809a009a409a609a809ac09ae09b009b209b409c209c409c60b150b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq701 r) rfl
  let h10 := pos h (eq702 r) rfl
  let h11 := pos h (eq703 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq572 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq1239 r) rfl
  let h22 := pos h (eq1240 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq938 r) rfl
  let h27 := pos h (eq939 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq597 r) rfl
  let h31 := pos h (eq598 r) rfl
  let h32 := pos h (eq599 r) rfl
  let h33 := pos h (eq600 r) rfl
  let h34 := pos h (eq1250 r) rfl
  let h35 := pos h (eq1251 r) rfl
  let h36 := pos h (eq1252 r) rfl
  let h37 := pos h (eq726 r) rfl
  let h38 := pos h (eq727 r) rfl
  let h39 := pos h (eq728 r) rfl
  fourTest r.q 3 10 4 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_6_up r 3 h4 h5 h6 h7)
    (cut3_4_6_10p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 4 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 6)
    (cut10_4_z_up r 3 10)
    (cut10_6_z_up r 3 4)
    (cut4_3_10_6p r h17 h18 h19 h20)
    (cut4_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut4_6_10_up r 4 h26 h27 h28 h29)
    (cut6_3_z_up r 4 6 h30 h31 h32 h33)
    (cut6_10_z_up r 4 3 h34 h35 h36)
    (cut6_4_z_10p r 4 h37 h38 h39)

theorem seed15263 (r : Model) : Yes (asgn r) (seeds 15263) :=
  moveClause r 15263 (sparseMask 0xcd047204740478047a04c004c204c4052705740576057a057c05c205c407fe0800080208040806081208140816081809a009a209a609a809ac09ae09b009b209b409ca09cc0b150b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq700 r) rfl
  let h10 := pos h (eq702 r) rfl
  let h11 := pos h (eq703 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq571 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq1239 r) rfl
  let h22 := pos h (eq1240 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq1034 r) rfl
  let h27 := pos h (eq1035 r) rfl
  let h28 := pos h (eq1036 r) rfl
  let h29 := pos h (eq1037 r) rfl
  let h30 := pos h (eq609 r) rfl
  let h31 := pos h (eq610 r) rfl
  let h32 := pos h (eq611 r) rfl
  let h33 := pos h (eq1254 r) rfl
  let h34 := pos h (eq1255 r) rfl
  let h35 := pos h (eq738 r) rfl
  let h36 := pos h (eq739 r) rfl
  fourTest r.q 3 10 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_7_up r 3 h4 h5 h6 h7)
    (cut3_4_7_10p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 4 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 7)
    (cut10_4_z_up r 3 10)
    (cut10_7_z_up r 3 4)
    (cut4_3_10_7p r h17 h18 h19 h20)
    (cut4_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut4_7_10_up r 4 h26 h27 h28 h29)
    (cut7_3_z_up r 4 7 h30 h31 h32)
    (cut7_10_z_up r 4 3 h33 h34)
    (cut7_4_z_10p r 4 h35 h36)

theorem seed15264 (r : Model) : Yes (asgn r) (seeds 15264) :=
  moveClause r 15264 (sparseMask 0xd1047204740476047a04d604d80527057405760578057c05d808aa08ac08ae08b008b208bc08be08c008c209a009a209a409a809ac09ae09b009b209b409d00b150b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1235 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq700 r) rfl
  let h10 := pos h (eq701 r) rfl
  let h11 := pos h (eq703 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq571 r) rfl
  let h19 := pos h (eq572 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq1239 r) rfl
  let h22 := pos h (eq1240 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq1119 r) rfl
  let h27 := pos h (eq1120 r) rfl
  let h28 := pos h (eq1121 r) rfl
  let h29 := pos h (eq1122 r) rfl
  let h30 := pos h (eq620 r) rfl
  let h31 := pos h (eq621 r) rfl
  let h32 := pos h (eq1257 r) rfl
  let h33 := pos h (eq749 r) rfl
  fourTest r.q 3 10 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_8_up r 3 h4 h5 h6 h7)
    (cut3_4_8_10p r h8 h9 h10 h11)
    (cut3_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 8)
    (cut10_4_z_up r 3 10)
    (cut10_8_z_up r 3 4)
    (cut4_3_10_8p r h17 h18 h19 h20)
    (cut4_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut4_8_10_up r 4 h26 h27 h28 h29)
    (cut8_3_z_up r 4 8 h30 h31)
    (cut8_10_z_up r 4 3 h32)
    (cut8_4_z_10p r 4 h33)

theorem seed15265 (r : Model) : Yes (asgn r) (seeds 15265) :=
  moveClause r 15265 (sparseMask 0xd5047204740476047804ea0527057405760578057a093409360938093a093c094209440946094809a009a209a409a609ac09ae09b009b209b40b150b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq661 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1235 r) rfl
  let h7 := pos h (eq1236 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq700 r) rfl
  let h10 := pos h (eq701 r) rfl
  let h11 := pos h (eq702 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq571 r) rfl
  let h19 := pos h (eq572 r) rfl
  let h20 := pos h (eq573 r) rfl
  let h21 := pos h (eq1239 r) rfl
  let h22 := pos h (eq1240 r) rfl
  let h23 := pos h (eq1241 r) rfl
  let h24 := pos h (eq1242 r) rfl
  let h25 := pos h (eq1243 r) rfl
  let h26 := pos h (eq1186 r) rfl
  let h27 := pos h (eq1187 r) rfl
  let h28 := pos h (eq1188 r) rfl
  let h29 := pos h (eq1189 r) rfl
  let h30 := pos h (eq630 r) rfl
  fourTest r.q 3 10 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_9_up r 3 h4 h5 h6 h7)
    (cut3_4_9_10p r h8 h9 h10 h11)
    (cut3_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut10_3_z_up r 3 9)
    (cut10_4_z_up r 3 10)
    (cut10_9_z_up r 3 4)
    (cut4_3_10_9p r h17 h18 h19 h20)
    (cut4_10_z_up r 10 3 h21 h22 h23 h24 h25)
    (cut4_9_10_up r 4 h26 h27 h28 h29)
    (cut9_3_z_up r 4 9 h30)
    (cut9_10_z_up r 4 3)
    (cut9_4_z_10p r 4)

theorem seed15266 (r : Model) : Yes (asgn r) (seeds 15266) :=
  moveClause r 15266 (sparseMask 0xc904900492049404a804aa04ac04ae062106660668066a06940696069806e7073e0740074207440768076a076c09a009a409a609a809b809ba09bc09be09c209c409c60b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq820 r) rfl
  let h9 := pos h (eq821 r) rfl
  let h10 := pos h (eq822 r) rfl
  let h11 := pos h (eq928 r) rfl
  let h12 := pos h (eq929 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq585 r) rfl
  let h16 := pos h (eq586 r) rfl
  let h17 := pos h (eq587 r) rfl
  let h18 := pos h (eq1245 r) rfl
  let h19 := pos h (eq1246 r) rfl
  let h20 := pos h (eq1247 r) rfl
  let h21 := pos h (eq1248 r) rfl
  let h22 := pos h (eq949 r) rfl
  let h23 := pos h (eq950 r) rfl
  let h24 := pos h (eq951 r) rfl
  let h25 := pos h (eq597 r) rfl
  let h26 := pos h (eq598 r) rfl
  let h27 := pos h (eq599 r) rfl
  let h28 := pos h (eq600 r) rfl
  let h29 := pos h (eq1250 r) rfl
  let h30 := pos h (eq1251 r) rfl
  let h31 := pos h (eq1252 r) rfl
  let h32 := pos h (eq843 r) rfl
  let h33 := pos h (eq844 r) rfl
  let h34 := pos h (eq845 r) rfl
  fourTest r.q 3 10 5 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_6_up r 3 h4 h5 h6 h7)
    (cut3_5_6_10p r h8 h9 h10)
    (cut3_6_z_5p r 6 h11 h12 h13 h14)
    (cut10_3_z_up r 3 6)
    (cut10_5_z_up r 3 10)
    (cut10_6_z_up r 3 5)
    (cut5_3_10_6p r h15 h16 h17)
    (cut5_10_z_up r 10 3 h18 h19 h20 h21)
    (cut5_6_10_up r 5 h22 h23 h24)
    (cut6_3_z_up r 5 6 h25 h26 h27 h28)
    (cut6_10_z_up r 5 3 h29 h30 h31)
    (cut6_5_z_10p r 5 h32 h33 h34)

theorem seed15267 (r : Model) : Yes (asgn r) (seeds 15267) :=
  moveClause r 15267 (sparseMask 0xcd048e0492049404c004c204c4062106640668066a06aa06ac07b1080008020804080608260828082a09a009a209a609a809b809ba09bc09be09ca09cc0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq819 r) rfl
  let h9 := pos h (eq821 r) rfl
  let h10 := pos h (eq822 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1026 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq584 r) rfl
  let h16 := pos h (eq586 r) rfl
  let h17 := pos h (eq587 r) rfl
  let h18 := pos h (eq1245 r) rfl
  let h19 := pos h (eq1246 r) rfl
  let h20 := pos h (eq1247 r) rfl
  let h21 := pos h (eq1248 r) rfl
  let h22 := pos h (eq1044 r) rfl
  let h23 := pos h (eq1045 r) rfl
  let h24 := pos h (eq1046 r) rfl
  let h25 := pos h (eq609 r) rfl
  let h26 := pos h (eq610 r) rfl
  let h27 := pos h (eq611 r) rfl
  let h28 := pos h (eq1254 r) rfl
  let h29 := pos h (eq1255 r) rfl
  let h30 := pos h (eq854 r) rfl
  let h31 := pos h (eq855 r) rfl
  fourTest r.q 3 10 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_7_up r 3 h4 h5 h6 h7)
    (cut3_5_7_10p r h8 h9 h10)
    (cut3_7_z_5p r 7 h11 h12 h13 h14)
    (cut10_3_z_up r 3 7)
    (cut10_5_z_up r 3 10)
    (cut10_7_z_up r 3 5)
    (cut5_3_10_7p r h15 h16 h17)
    (cut5_10_z_up r 10 3 h18 h19 h20 h21)
    (cut5_7_10_up r 5 h22 h23 h24)
    (cut7_3_z_up r 5 7 h25 h26 h27)
    (cut7_10_z_up r 5 3 h28 h29)
    (cut7_5_z_10p r 5 h30 h31)

theorem seed15268 (r : Model) : Yes (asgn r) (seeds 15268) :=
  moveClause r 15268 (sparseMask 0xd1048e0490049404d604d8062106640666066a06be086508ac08ae08b008b208ce08d008d209a009a209a409a809b809ba09bc09be09d00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1235 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq819 r) rfl
  let h9 := pos h (eq820 r) rfl
  let h10 := pos h (eq822 r) rfl
  let h11 := pos h (eq1111 r) rfl
  let h12 := pos h (eq1112 r) rfl
  let h13 := pos h (eq1113 r) rfl
  let h14 := pos h (eq1114 r) rfl
  let h15 := pos h (eq584 r) rfl
  let h16 := pos h (eq585 r) rfl
  let h17 := pos h (eq587 r) rfl
  let h18 := pos h (eq1245 r) rfl
  let h19 := pos h (eq1246 r) rfl
  let h20 := pos h (eq1247 r) rfl
  let h21 := pos h (eq1248 r) rfl
  let h22 := pos h (eq1128 r) rfl
  let h23 := pos h (eq1129 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq620 r) rfl
  let h26 := pos h (eq621 r) rfl
  let h27 := pos h (eq1257 r) rfl
  let h28 := pos h (eq864 r) rfl
  fourTest r.q 3 10 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_8_up r 3 h4 h5 h6 h7)
    (cut3_5_8_10p r h8 h9 h10)
    (cut3_8_z_5p r 8 h11 h12 h13 h14)
    (cut10_3_z_up r 3 8)
    (cut10_5_z_up r 3 10)
    (cut10_8_z_up r 3 5)
    (cut5_3_10_8p r h15 h16 h17)
    (cut5_10_z_up r 10 3 h18 h19 h20 h21)
    (cut5_8_10_up r 5 h22 h23 h24)
    (cut8_3_z_up r 5 8 h25 h26)
    (cut8_10_z_up r 5 3 h27)
    (cut8_5_z_10p r 5 h28)

theorem seed15269 (r : Model) : Yes (asgn r) (seeds 15269) :=
  moveClause r 15269 (sparseMask 0xd5048e0490049204ea062106640666066808fd09360938093a093c09500952095409a009a209a409a609b809ba09bc09be0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1235 r) rfl
  let h7 := pos h (eq1236 r) rfl
  let h8 := pos h (eq819 r) rfl
  let h9 := pos h (eq820 r) rfl
  let h10 := pos h (eq821 r) rfl
  let h11 := pos h (eq1180 r) rfl
  let h12 := pos h (eq1181 r) rfl
  let h13 := pos h (eq1182 r) rfl
  let h14 := pos h (eq1183 r) rfl
  let h15 := pos h (eq584 r) rfl
  let h16 := pos h (eq585 r) rfl
  let h17 := pos h (eq586 r) rfl
  let h18 := pos h (eq1245 r) rfl
  let h19 := pos h (eq1246 r) rfl
  let h20 := pos h (eq1247 r) rfl
  let h21 := pos h (eq1248 r) rfl
  let h22 := pos h (eq1193 r) rfl
  let h23 := pos h (eq1194 r) rfl
  let h24 := pos h (eq1195 r) rfl
  let h25 := pos h (eq630 r) rfl
  fourTest r.q 3 10 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_9_up r 3 h4 h5 h6 h7)
    (cut3_5_9_10p r h8 h9 h10)
    (cut3_9_z_5p r 9 h11 h12 h13 h14)
    (cut10_3_z_up r 3 9)
    (cut10_5_z_up r 3 10)
    (cut10_9_z_up r 3 5)
    (cut5_3_10_9p r h15 h16 h17)
    (cut5_10_z_up r 10 3 h18 h19 h20 h21)
    (cut5_9_10_up r 5 h22 h23 h24)
    (cut9_3_z_up r 5 9 h25)
    (cut9_10_z_up r 5 3)
    (cut9_5_z_10p r 5)

theorem seed15270 (r : Model) : Yes (asgn r) (seeds 15270) :=
  moveClause r 15270 (sparseMask 0xc5049004920494049604a804aa04ac060906660668066a066c06940696069806ff073e074007420768076a076c09a209a409a609a809ba09bc09be09c209c409c60b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq1234 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq928 r) rfl
  let h9 := pos h (eq929 r) rfl
  let h10 := pos h (eq930 r) rfl
  let h11 := pos h (eq820 r) rfl
  let h12 := pos h (eq821 r) rfl
  let h13 := pos h (eq822 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq597 r) rfl
  let h16 := pos h (eq598 r) rfl
  let h17 := pos h (eq599 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1252 r) rfl
  let h21 := pos h (eq843 r) rfl
  let h22 := pos h (eq844 r) rfl
  let h23 := pos h (eq845 r) rfl
  let h24 := pos h (eq585 r) rfl
  let h25 := pos h (eq586 r) rfl
  let h26 := pos h (eq587 r) rfl
  let h27 := pos h (eq588 r) rfl
  let h28 := pos h (eq1246 r) rfl
  let h29 := pos h (eq1247 r) rfl
  let h30 := pos h (eq1248 r) rfl
  let h31 := pos h (eq949 r) rfl
  let h32 := pos h (eq950 r) rfl
  let h33 := pos h (eq951 r) rfl
  fourTest r.q 3 10 6 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_10_5_up r 3 h4 h5 h6 h7)
    (cut3_6_5_10p r h8 h9 h10)
    (cut3_5_z_6p r 5 h11 h12 h13 h14)
    (cut10_3_z_up r 3 5)
    (cut10_6_z_up r 3 10)
    (cut10_5_z_up r 3 6)
    (cut6_3_10_up r 5 h15 h16 h17)
    (cut6_10_z_up r 10 3 h18 h19 h20)
    (cut6_5_10_up r 6 h21 h22 h23)
    (cut5_3_6_up r 5 h24 h25 h26 h27)
    (cut5_10_6_up r 3 h28 h29 h30)
    (cut5_6_z_10p r 6 h31 h32 h33)

theorem seed15271 (r : Model) : Yes (asgn r) (seeds 15271) :=
  moveClause r 15271 (sparseMask 0xcd04aa04ac04c004c204c406ff073c07400742077c077e07b507fe0802080408060838083a09a009a209a609a809c209c409c609ca09cc0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq927 r) rfl
  let h9 := pos h (eq929 r) rfl
  let h10 := pos h (eq930 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1026 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq598 r) rfl
  let h16 := pos h (eq599 r) rfl
  let h17 := pos h (eq1250 r) rfl
  let h18 := pos h (eq1251 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1053 r) rfl
  let h21 := pos h (eq1054 r) rfl
  let h22 := pos h (eq609 r) rfl
  let h23 := pos h (eq610 r) rfl
  let h24 := pos h (eq611 r) rfl
  let h25 := pos h (eq1254 r) rfl
  let h26 := pos h (eq1255 r) rfl
  let h27 := pos h (eq959 r) rfl
  let h28 := pos h (eq960 r) rfl
  fourTest r.q 3 10 6 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_7_up r 3 h4 h5 h6 h7)
    (cut3_6_7_10p r h8 h9 h10)
    (cut3_7_z_6p r 7 h11 h12 h13 h14)
    (cut10_3_z_up r 3 7)
    (cut10_6_z_up r 3 10)
    (cut10_7_z_up r 3 6)
    (cut6_3_10_7p r h15 h16)
    (cut6_10_z_up r 10 3 h17 h18 h19)
    (cut6_7_10_up r 6 h20 h21)
    (cut7_3_z_up r 6 7 h22 h23 h24)
    (cut7_10_z_up r 6 3 h25 h26)
    (cut7_6_z_10p r 6 h27 h28)

theorem seed15272 (r : Model) : Yes (asgn r) (seeds 15272) :=
  moveClause r 15272 (sparseMask 0xc5048e04920494049604c004c2060f06640668066a066c06aa06ac07c708000802080408260828082a09a209a409a609a809b809bc09be09ca09cc0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq1234 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq1025 r) rfl
  let h9 := pos h (eq1026 r) rfl
  let h10 := pos h (eq1027 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq821 r) rfl
  let h13 := pos h (eq822 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq610 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq854 r) rfl
  let h20 := pos h (eq855 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq586 r) rfl
  let h23 := pos h (eq587 r) rfl
  let h24 := pos h (eq588 r) rfl
  let h25 := pos h (eq1245 r) rfl
  let h26 := pos h (eq1247 r) rfl
  let h27 := pos h (eq1248 r) rfl
  let h28 := pos h (eq1044 r) rfl
  let h29 := pos h (eq1045 r) rfl
  let h30 := pos h (eq1046 r) rfl
  fourTest r.q 3 10 7 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_10_5_up r 3 h4 h5 h6 h7)
    (cut3_7_5_10p r h8 h9 h10)
    (cut3_5_z_7p r 5 h11 h12 h13 h14)
    (cut10_3_z_up r 3 5)
    (cut10_7_z_up r 3 10)
    (cut10_5_z_up r 3 7)
    (cut7_3_10_up r 5 h15 h16)
    (cut7_10_z_up r 10 3 h17 h18)
    (cut7_5_10_up r 7 h19 h20)
    (cut5_3_7_up r 5 h21 h22 h23 h24)
    (cut5_10_7_up r 3 h25 h26 h27)
    (cut5_7_z_10p r 7 h28 h29 h30)

theorem seed15273 (r : Model) : Yes (asgn r) (seeds 15273) :=
  moveClause r 15273 (sparseMask 0xc904aa04ac04ae04c004c206ed073c074007420744077c077e07c707fe080208040838083a09a009a409a609a809c409c609ca09cc0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1026 r) rfl
  let h10 := pos h (eq1027 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq929 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq610 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq959 r) rfl
  let h20 := pos h (eq960 r) rfl
  let h21 := pos h (eq598 r) rfl
  let h22 := pos h (eq599 r) rfl
  let h23 := pos h (eq600 r) rfl
  let h24 := pos h (eq1251 r) rfl
  let h25 := pos h (eq1252 r) rfl
  let h26 := pos h (eq1053 r) rfl
  let h27 := pos h (eq1054 r) rfl
  fourTest r.q 3 10 7 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_10_6_up r 3 h4 h5 h6 h7)
    (cut3_7_6_10p r h8 h9 h10)
    (cut3_6_z_7p r 6 h11 h12 h13 h14)
    (cut10_3_z_up r 3 6)
    (cut10_7_z_up r 3 10)
    (cut10_6_z_up r 3 7)
    (cut7_3_10_up r 6 h15 h16)
    (cut7_10_z_up r 10 3 h17 h18)
    (cut7_6_10_up r 7 h19 h20)
    (cut6_3_7_up r 6 h21 h22 h23)
    (cut6_10_7_up r 3 h24 h25)
    (cut6_7_z_10p r 7 h26 h27)

theorem seed15274 (r : Model) : Yes (asgn r) (seeds 15274) :=
  moveClause r 15274 (sparseMask 0xd504c004ea07c707fe08000802090509340936093a093c096609a009a209a409a609ca09cc0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1235 r) rfl
  let h7 := pos h (eq1236 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1026 r) rfl
  let h11 := pos h (eq1179 r) rfl
  let h12 := pos h (eq1180 r) rfl
  let h13 := pos h (eq1182 r) rfl
  let h14 := pos h (eq1183 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq1254 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq1204 r) rfl
  let h19 := pos h (eq630 r) rfl
  fourTest r.q 3 10 7 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_9_up r 3 h4 h5 h6 h7)
    (cut3_7_9_10p r h8 h9 h10)
    (cut3_9_z_7p r 9 h11 h12 h13 h14)
    (cut10_3_z_up r 3 9)
    (cut10_7_z_up r 3 10)
    (cut10_9_z_up r 3 7)
    (cut7_3_10_9p r h15)
    (cut7_10_z_up r 10 3 h16 h17)
    (cut7_9_10_up r 7 h18)
    (cut9_3_z_up r 7 9 h19)
    (cut9_10_z_up r 7 3)
    (cut9_7_z_10p r 7)

theorem seed15275 (r : Model) : Yes (asgn r) (seeds 15275) :=
  moveClause r 15275 (sparseMask 0xc5048e04900494049604d6061506640666066a066c06be087908ac08ae08b008ce08d008d209a209a409a609a809b809ba09be09d00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq1234 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1113 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq820 r) rfl
  let h13 := pos h (eq822 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq1257 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq584 r) rfl
  let h19 := pos h (eq585 r) rfl
  let h20 := pos h (eq587 r) rfl
  let h21 := pos h (eq588 r) rfl
  let h22 := pos h (eq1245 r) rfl
  let h23 := pos h (eq1246 r) rfl
  let h24 := pos h (eq1248 r) rfl
  let h25 := pos h (eq1128 r) rfl
  let h26 := pos h (eq1129 r) rfl
  let h27 := pos h (eq1130 r) rfl
  fourTest r.q 3 10 8 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_10_5_up r 3 h4 h5 h6 h7)
    (cut3_8_5_10p r h8 h9 h10)
    (cut3_5_z_8p r 5 h11 h12 h13 h14)
    (cut10_3_z_up r 3 5)
    (cut10_8_z_up r 3 10)
    (cut10_5_z_up r 3 8)
    (cut8_3_10_up r 5 h15)
    (cut8_10_z_up r 10 3 h16)
    (cut8_5_10_up r 8 h17)
    (cut5_3_8_up r 5 h18 h19 h20 h21)
    (cut5_10_8_up r 3 h22 h23 h24)
    (cut5_8_z_10p r 8 h25 h26 h27)

theorem seed15276 (r : Model) : Yes (asgn r) (seeds 15276) :=
  moveClause r 15276 (sparseMask 0xc904a804ac04ae04d606f3073c073e07420744078e087908aa08ae08b008de08e009a009a409a609a809c209c609d00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq1110 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1113 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq1257 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq597 r) rfl
  let h19 := pos h (eq599 r) rfl
  let h20 := pos h (eq600 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1252 r) rfl
  let h23 := pos h (eq1136 r) rfl
  let h24 := pos h (eq1137 r) rfl
  fourTest r.q 3 10 8 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_10_6_up r 3 h4 h5 h6 h7)
    (cut3_8_6_10p r h8 h9 h10)
    (cut3_6_z_8p r 6 h11 h12 h13 h14)
    (cut10_3_z_up r 3 6)
    (cut10_8_z_up r 3 10)
    (cut10_6_z_up r 3 8)
    (cut8_3_10_up r 6 h15)
    (cut8_10_z_up r 10 3 h16)
    (cut8_6_10_up r 8 h17)
    (cut6_3_8_up r 6 h18 h19 h20)
    (cut6_10_8_up r 3 h21 h22)
    (cut6_8_z_10p r 8 h23 h24)

theorem seed15277 (r : Model) : Yes (asgn r) (seeds 15277) :=
  moveClause r 15277 (sparseMask 0xcd04c204c404d607bb07fe0800080408060848087908aa08ac08b008ec09a009a209a609a809cc09d00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq1110 r) rfl
  let h9 := pos h (eq1111 r) rfl
  let h10 := pos h (eq1113 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq1257 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq610 r) rfl
  let h19 := pos h (eq611 r) rfl
  let h20 := pos h (eq1255 r) rfl
  let h21 := pos h (eq1143 r) rfl
  fourTest r.q 3 10 8 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_10_7_up r 3 h4 h5 h6 h7)
    (cut3_8_7_10p r h8 h9 h10)
    (cut3_7_z_8p r 7 h11 h12 h13 h14)
    (cut10_3_z_up r 3 7)
    (cut10_8_z_up r 3 10)
    (cut10_7_z_up r 3 8)
    (cut8_3_10_up r 7 h15)
    (cut8_10_z_up r 10 3 h16)
    (cut8_7_10_up r 8 h17)
    (cut7_3_8_up r 7 h18 h19)
    (cut7_10_8_up r 3 h20)
    (cut7_8_z_10p r 8 h21)

theorem seed15278 (r : Model) : Yes (asgn r) (seeds 15278) :=
  moveClause r 15278 (sparseMask 0xd504ea087908aa08ac08ae0909093409360938093c09a009a209a409a609d00b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1235 r) rfl
  let h7 := pos h (eq1236 r) rfl
  let h8 := pos h (eq1110 r) rfl
  let h9 := pos h (eq1111 r) rfl
  let h10 := pos h (eq1112 r) rfl
  let h11 := pos h (eq1179 r) rfl
  let h12 := pos h (eq1180 r) rfl
  let h13 := pos h (eq1181 r) rfl
  let h14 := pos h (eq1183 r) rfl
  let h15 := pos h (eq1257 r) rfl
  let h16 := pos h (eq630 r) rfl
  fourTest r.q 3 10 8 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_10_9_up r 3 h4 h5 h6 h7)
    (cut3_8_9_10p r h8 h9 h10)
    (cut3_9_z_8p r 9 h11 h12 h13 h14)
    (cut10_3_z_up r 3 9)
    (cut10_8_z_up r 3 10)
    (cut10_9_z_up r 3 8)
    (cut8_3_10_9p r )
    (cut8_10_z_up r 10 3 h15)
    (cut8_9_10_up r 8)
    (cut9_3_z_up r 8 9 h16)
    (cut9_10_z_up r 8 3)
    (cut9_8_z_10p r 8)

theorem seed15279 (r : Model) : Yes (asgn r) (seeds 15279) :=
  moveClause r 15279 (sparseMask 0xc5048e049004920496061b066406660668066c090f09360938093a09500952095409a209a409a609a809b809ba09bc0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq1234 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq1180 r) rfl
  let h9 := pos h (eq1181 r) rfl
  let h10 := pos h (eq1182 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq820 r) rfl
  let h13 := pos h (eq821 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq584 r) rfl
  let h16 := pos h (eq585 r) rfl
  let h17 := pos h (eq586 r) rfl
  let h18 := pos h (eq588 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1193 r) rfl
  let h23 := pos h (eq1194 r) rfl
  let h24 := pos h (eq1195 r) rfl
  fourTest r.q 3 10 9 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_10_5_up r 3 h4 h5 h6 h7)
    (cut3_9_5_10p r h8 h9 h10)
    (cut3_5_z_9p r 5 h11 h12 h13 h14)
    (cut10_3_z_up r 3 5)
    (cut10_9_z_up r 3 10)
    (cut10_5_z_up r 3 9)
    (cut9_3_10_up r 5)
    (cut9_10_z_up r 10 3)
    (cut9_5_10_up r 9)
    (cut5_3_9_up r 5 h15 h16 h17 h18)
    (cut5_10_9_up r 3 h19 h20 h21)
    (cut5_9_z_10p r 9 h22 h23 h24)

theorem seed15280 (r : Model) : Yes (asgn r) (seeds 15280) :=
  moveClause r 15280 (sparseMask 0xc904a804aa04ae06f9073c073e07400744090f09340938093a095c095e09a009a409a609a809c209c40b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1235 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq1179 r) rfl
  let h9 := pos h (eq1181 r) rfl
  let h10 := pos h (eq1182 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq929 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq597 r) rfl
  let h16 := pos h (eq598 r) rfl
  let h17 := pos h (eq600 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1199 r) rfl
  let h21 := pos h (eq1200 r) rfl
  fourTest r.q 3 10 9 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_10_6_up r 3 h4 h5 h6 h7)
    (cut3_9_6_10p r h8 h9 h10)
    (cut3_6_z_9p r 6 h11 h12 h13 h14)
    (cut10_3_z_up r 3 6)
    (cut10_9_z_up r 3 10)
    (cut10_6_z_up r 3 9)
    (cut9_3_10_up r 6)
    (cut9_10_z_up r 10 3)
    (cut9_6_10_up r 9)
    (cut6_3_9_up r 6 h15 h16 h17)
    (cut6_10_9_up r 3 h18 h19)
    (cut6_9_z_10p r 9 h20 h21)

theorem seed15281 (r : Model) : Yes (asgn r) (seeds 15281) :=
  moveClause r 15281 (sparseMask 0xcd04c004c407c107fe080008020806090f09340936093a096609a009a209a609a809ca0b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1236 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq1179 r) rfl
  let h9 := pos h (eq1180 r) rfl
  let h10 := pos h (eq1182 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1026 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq611 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fourTest r.q 3 10 9 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_10_7_up r 3 h4 h5 h6 h7)
    (cut3_9_7_10p r h8 h9 h10)
    (cut3_7_z_9p r 7 h11 h12 h13 h14)
    (cut10_3_z_up r 3 7)
    (cut10_9_z_up r 3 10)
    (cut10_7_z_up r 3 9)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)
    (cut9_7_10_up r 9)
    (cut7_3_9_up r 7 h15 h16)
    (cut7_10_9_up r 3 h17)
    (cut7_9_z_10p r 9 h18)

theorem seed15282 (r : Model) : Yes (asgn r) (seeds 15282) :=
  moveClause r 15282 (sparseMask 0xd104d8087308aa08ac08ae08b2090f09340936093809a009a209a409a80b15) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1420 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq1233 r) rfl
  let h5 := pos h (eq1234 r) rfl
  let h6 := pos h (eq1235 r) rfl
  let h7 := pos h (eq1237 r) rfl
  let h8 := pos h (eq1179 r) rfl
  let h9 := pos h (eq1180 r) rfl
  let h10 := pos h (eq1181 r) rfl
  let h11 := pos h (eq1110 r) rfl
  let h12 := pos h (eq1111 r) rfl
  let h13 := pos h (eq1112 r) rfl
  let h14 := pos h (eq1114 r) rfl
  let h15 := pos h (eq621 r) rfl
  fourTest r.q 3 10 9 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_10_8_up r 3 h4 h5 h6 h7)
    (cut3_9_8_10p r h8 h9 h10)
    (cut3_8_z_9p r 8 h11 h12 h13 h14)
    (cut10_3_z_up r 3 8)
    (cut10_9_z_up r 3 10)
    (cut10_8_z_up r 3 9)
    (cut9_3_10_up r 8)
    (cut9_10_z_up r 10 3)
    (cut9_8_10_up r 9)
    (cut8_3_9_up r 8 h15)
    (cut8_10_9_up r 3)
    (cut8_9_z_10p r 9)

theorem seed15283 (r : Model) : Yes (asgn r) (seeds 15283) :=
  moveClause r 15283 (sparseMask 0x360040004a0054005e006800ff0106010a010e0112011601340138013c0140014401e201e801ee01f401fa0200025e02600262026402660278027a027c027e028005120518051e0524052a053e054005420544054605900592059405960598060c06120618061e0624063406360638063a063c067c067e06800682068409e109fd0a1d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq132 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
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
  let h19 := pos h (eq650 r) rfl
  let h20 := pos h (eq653 r) rfl
  let h21 := pos h (eq656 r) rfl
  let h22 := pos h (eq659 r) rfl
  let h23 := pos h (eq662 r) rfl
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
  let h35 := pos h (eq672 r) rfl
  let h36 := pos h (eq673 r) rfl
  let h37 := pos h (eq674 r) rfl
  let h38 := pos h (eq675 r) rfl
  let h39 := pos h (eq676 r) rfl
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
  let h51 := pos h (eq713 r) rfl
  let h52 := pos h (eq714 r) rfl
  let h53 := pos h (eq715 r) rfl
  let h54 := pos h (eq716 r) rfl
  let h55 := pos h (eq717 r) rfl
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
  fourTest r.q 4 0 1 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_5_up r 0 h9 h10 h11 h12 h13)
    (cut4_5_z_up r 5 1 h14 h15 h16 h17 h18)
    (cut0_4_z_5p r 4 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_5_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_5p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut1_5_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut5_4_z_up r 1 5 h51 h52 h53 h54 h55)
    (cut5_0_z_up r 1 4 h56 h57 h58 h59 h60)
    (cut5_1_z_up r 1 0 h61 h62 h63 h64 h65)

theorem seed15284 (r : Model) : Yes (asgn r) (seeds 15284) :=
  moveClause r 15284 (sparseMask 0x360040004a0054005e006801020103010a010e01120116016001640168016c01e201e801ee01f401fa0200025c02600262026402660292029402960298050c0518051e0524052a053c054005420544054605aa05ac05ae05b006ea06f006f606fc0702071007120714071607180752075407560758075a09e109fd0a2b) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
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
  let h19 := pos h (eq647 r) rfl
  let h20 := pos h (eq653 r) rfl
  let h21 := pos h (eq656 r) rfl
  let h22 := pos h (eq659 r) rfl
  let h23 := pos h (eq662 r) rfl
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
  let h35 := pos h (eq671 r) rfl
  let h36 := pos h (eq673 r) rfl
  let h37 := pos h (eq674 r) rfl
  let h38 := pos h (eq675 r) rfl
  let h39 := pos h (eq676 r) rfl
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
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  let h55 := pos h (eq177 r) rfl
  let h56 := pos h (eq179 r) rfl
  let h57 := pos h (eq181 r) rfl
  let h58 := pos h (eq183 r) rfl
  let h59 := pos h (eq330 r) rfl
  let h60 := pos h (eq331 r) rfl
  let h61 := pos h (eq332 r) rfl
  let h62 := pos h (eq333 r) rfl
  fourTest r.q 4 0 1 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_6_up r 0 h9 h10 h11 h12 h13)
    (cut4_6_z_up r 6 1 h14 h15 h16 h17 h18)
    (cut0_4_z_6p r 4 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_6_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_6p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut1_6_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut6_4_z_up r 1 6 h51 h52 h53 h54)
    (cut6_0_z_up r 1 4 h55 h56 h57 h58)
    (cut6_1_z_up r 1 0 h59 h60 h61 h62)

theorem seed15285 (r : Model) : Yes (asgn r) (seeds 15285) :=
  moveClause r 15285 (sparseMask 0x360040004a0054005e0068010201060107010e011201160186018a018e01e201e801ee01f401fa0200025c025e02620264026602aa02ac02ae050c0512051e0524052a053c053e05420544054605c205c405c607b407b807be07c407ca07d607d807da07dc07de0812081408160818081a09e109fd0a37) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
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
  let h19 := pos h (eq647 r) rfl
  let h20 := pos h (eq650 r) rfl
  let h21 := pos h (eq656 r) rfl
  let h22 := pos h (eq659 r) rfl
  let h23 := pos h (eq662 r) rfl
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
  let h35 := pos h (eq671 r) rfl
  let h36 := pos h (eq672 r) rfl
  let h37 := pos h (eq674 r) rfl
  let h38 := pos h (eq675 r) rfl
  let h39 := pos h (eq676 r) rfl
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
  let h51 := pos h (eq738 r) rfl
  let h52 := pos h (eq739 r) rfl
  let h53 := pos h (eq740 r) rfl
  let h54 := pos h (eq196 r) rfl
  let h55 := pos h (eq198 r) rfl
  let h56 := pos h (eq200 r) rfl
  let h57 := pos h (eq342 r) rfl
  let h58 := pos h (eq343 r) rfl
  let h59 := pos h (eq344 r) rfl
  fourTest r.q 4 0 1 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_7_up r 0 h9 h10 h11 h12 h13)
    (cut4_7_z_up r 7 1 h14 h15 h16 h17 h18)
    (cut0_4_z_7p r 4 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_7_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_7p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut1_7_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut7_4_z_up r 1 7 h51 h52 h53)
    (cut7_0_z_up r 1 4 h54 h55 h56)
    (cut7_1_z_up r 1 0 h57 h58 h59)

theorem seed15286 (r : Model) : Yes (asgn r) (seeds 15286) :=
  moveClause r 15286 (sparseMask 0x360040004a0054005e006801020106010a010b0112011601a601aa01e201e801ee01f401fa0200025c025e02600264026602c002c2050c051205180524052a053c053e05400544054605d805da0868086c08700876087c08860888088a088c088e08bc08be08c008c208c409e109fd0a41) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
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
  let h19 := pos h (eq647 r) rfl
  let h20 := pos h (eq650 r) rfl
  let h21 := pos h (eq653 r) rfl
  let h22 := pos h (eq659 r) rfl
  let h23 := pos h (eq662 r) rfl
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
  let h35 := pos h (eq671 r) rfl
  let h36 := pos h (eq672 r) rfl
  let h37 := pos h (eq673 r) rfl
  let h38 := pos h (eq675 r) rfl
  let h39 := pos h (eq676 r) rfl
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
  let h51 := pos h (eq749 r) rfl
  let h52 := pos h (eq750 r) rfl
  let h53 := pos h (eq212 r) rfl
  let h54 := pos h (eq214 r) rfl
  let h55 := pos h (eq353 r) rfl
  let h56 := pos h (eq354 r) rfl
  fourTest r.q 4 0 1 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_8_up r 0 h9 h10 h11 h12 h13)
    (cut4_8_z_up r 8 1 h14 h15 h16 h17 h18)
    (cut0_4_z_8p r 4 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_8_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_8p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut1_8_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut8_4_z_up r 1 8 h51 h52)
    (cut8_0_z_up r 1 4 h53 h54)
    (cut8_1_z_up r 1 0 h55 h56)

theorem seed15287 (r : Model) : Yes (asgn r) (seeds 15287) :=
  moveClause r 15287 (sparseMask 0x360040004a0054005e006801020106010a010e010f011601c001e201e801ee01f401fa0200025c025e02600262026602d4050c05120518051e052a053c053e05400542054605ec090009040908090c09120918091a091c091e09200942094409460948094a09e109fd0a49) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1266 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq136 r) rfl
  let h8 := pos h (eq140 r) rfl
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
  let h19 := pos h (eq647 r) rfl
  let h20 := pos h (eq650 r) rfl
  let h21 := pos h (eq653 r) rfl
  let h22 := pos h (eq656 r) rfl
  let h23 := pos h (eq662 r) rfl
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
  let h35 := pos h (eq671 r) rfl
  let h36 := pos h (eq672 r) rfl
  let h37 := pos h (eq673 r) rfl
  let h38 := pos h (eq674 r) rfl
  let h39 := pos h (eq676 r) rfl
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
  let h51 := pos h (eq759 r) rfl
  let h52 := pos h (eq225 r) rfl
  let h53 := pos h (eq363 r) rfl
  fourTest r.q 4 0 1 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_1_9_up r 0 h9 h10 h11 h12 h13)
    (cut4_9_z_up r 9 1 h14 h15 h16 h17 h18)
    (cut0_4_z_9p r 4 h19 h20 h21 h22 h23)
    (cut0_1_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_9_z_up r 4 1 h30 h31 h32 h33 h34)
    (cut1_4_z_9p r 0 h35 h36 h37 h38 h39)
    (cut1_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut1_9_z_up r 0 1 h46 h47 h48 h49 h50)
    (cut9_4_z_up r 1 9 h51)
    (cut9_0_z_up r 1 4 h52)
    (cut9_1_z_up r 1 0 h53)

theorem seed15288 (r : Model) : Yes (asgn r) (seeds 15288) :=
  moveClause r 15288 (sparseMask 0x8e00920096009a009e00a200ff0106010a010e0112011601340138013c0140014402f602fc03020308030e0314036c036e03700372037403860388038a038c038e05120518051e0524052a055a055c055e0560056205900592059405960598060c06120618061e0624064c064e065006520654067c067e06800682068409fd0a5d0a8b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq132 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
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
  let h19 := pos h (eq650 r) rfl
  let h20 := pos h (eq653 r) rfl
  let h21 := pos h (eq656 r) rfl
  let h22 := pos h (eq659 r) rfl
  let h23 := pos h (eq662 r) rfl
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
  let h35 := pos h (eq686 r) rfl
  let h36 := pos h (eq687 r) rfl
  let h37 := pos h (eq688 r) rfl
  let h38 := pos h (eq689 r) rfl
  let h39 := pos h (eq690 r) rfl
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
  let h51 := pos h (eq713 r) rfl
  let h52 := pos h (eq714 r) rfl
  let h53 := pos h (eq715 r) rfl
  let h54 := pos h (eq716 r) rfl
  let h55 := pos h (eq717 r) rfl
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
  fourTest r.q 4 0 2 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_5_up r 0 h9 h10 h11 h12 h13)
    (cut4_5_z_up r 5 2 h14 h15 h16 h17 h18)
    (cut0_4_z_5p r 4 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_5_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_5p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut2_5_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut5_4_z_up r 2 5 h51 h52 h53 h54 h55)
    (cut5_0_z_up r 2 4 h56 h57 h58 h59 h60)
    (cut5_2_z_up r 2 0 h61 h62 h63 h64 h65)

theorem seed15289 (r : Model) : Yes (asgn r) (seeds 15289) :=
  moveClause r 15289 (sparseMask 0x8e00920096009a009e00a201020103010a010e01120116016001640168016c02f602fc03020308030e0314036a036e03700372037403a003a203a403a6050c0518051e0524052a0558055c055e0560056205aa05ac05ae05b006ea06f006f606fc070207260728072a072c072e0752075407560758075a09fd0a5d0a97) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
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
  let h19 := pos h (eq647 r) rfl
  let h20 := pos h (eq653 r) rfl
  let h21 := pos h (eq656 r) rfl
  let h22 := pos h (eq659 r) rfl
  let h23 := pos h (eq662 r) rfl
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
  let h35 := pos h (eq685 r) rfl
  let h36 := pos h (eq687 r) rfl
  let h37 := pos h (eq688 r) rfl
  let h38 := pos h (eq689 r) rfl
  let h39 := pos h (eq690 r) rfl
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
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  let h55 := pos h (eq177 r) rfl
  let h56 := pos h (eq179 r) rfl
  let h57 := pos h (eq181 r) rfl
  let h58 := pos h (eq183 r) rfl
  let h59 := pos h (eq465 r) rfl
  let h60 := pos h (eq466 r) rfl
  let h61 := pos h (eq467 r) rfl
  let h62 := pos h (eq468 r) rfl
  fourTest r.q 4 0 2 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_6_up r 0 h9 h10 h11 h12 h13)
    (cut4_6_z_up r 6 2 h14 h15 h16 h17 h18)
    (cut0_4_z_6p r 4 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_6_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_6p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut2_6_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut6_4_z_up r 2 6 h51 h52 h53 h54)
    (cut6_0_z_up r 2 4 h55 h56 h57 h58)
    (cut6_2_z_up r 2 0 h59 h60 h61 h62)

theorem seed15290 (r : Model) : Yes (asgn r) (seeds 15290) :=
  moveClause r 15290 (sparseMask 0x8e00920096009a009e00a2010201060107010e011201160186018a018e02f602fc03020308030e0314036a036c03700372037403b803ba03bc050c0512051e0524052a0558055a055e0560056205c205c405c607b407b807be07c407ca07ea07ec07ee07f007f20812081408160818081a09fd0a5d0aa1) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq438 r) rfl
  let h10 := pos h (eq439 r) rfl
  let h11 := pos h (eq441 r) rfl
  let h12 := pos h (eq442 r) rfl
  let h13 := pos h (eq443 r) rfl
  let h14 := pos h (eq1034 r) rfl
  let h15 := pos h (eq1035 r) rfl
  let h16 := pos h (eq1036 r) rfl
  let h17 := pos h (eq1037 r) rfl
  let h18 := pos h (eq1038 r) rfl
  let h19 := pos h (eq647 r) rfl
  let h20 := pos h (eq650 r) rfl
  let h21 := pos h (eq656 r) rfl
  let h22 := pos h (eq659 r) rfl
  let h23 := pos h (eq662 r) rfl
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
  let h35 := pos h (eq685 r) rfl
  let h36 := pos h (eq686 r) rfl
  let h37 := pos h (eq688 r) rfl
  let h38 := pos h (eq689 r) rfl
  let h39 := pos h (eq690 r) rfl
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
  let h51 := pos h (eq738 r) rfl
  let h52 := pos h (eq739 r) rfl
  let h53 := pos h (eq740 r) rfl
  let h54 := pos h (eq196 r) rfl
  let h55 := pos h (eq198 r) rfl
  let h56 := pos h (eq200 r) rfl
  let h57 := pos h (eq477 r) rfl
  let h58 := pos h (eq478 r) rfl
  let h59 := pos h (eq479 r) rfl
  fourTest r.q 4 0 2 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_7_up r 0 h9 h10 h11 h12 h13)
    (cut4_7_z_up r 7 2 h14 h15 h16 h17 h18)
    (cut0_4_z_7p r 4 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_7_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_7p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut2_7_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut7_4_z_up r 2 7 h51 h52 h53)
    (cut7_0_z_up r 2 4 h54 h55 h56)
    (cut7_2_z_up r 2 0 h57 h58 h59)

theorem seed15291 (r : Model) : Yes (asgn r) (seeds 15291) :=
  moveClause r 15291 (sparseMask 0x8e00920096009a009e00a201020106010a010b0112011601a601aa02f602fc03020308030e0314036a036c036e0372037403ce03d0050c051205180524052a0558055a055c0560056205d805da0868086c08700876087c0898089a089c089e08a008bc08be08c008c208c409fd0a5d0aa9) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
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
  let h19 := pos h (eq647 r) rfl
  let h20 := pos h (eq650 r) rfl
  let h21 := pos h (eq653 r) rfl
  let h22 := pos h (eq659 r) rfl
  let h23 := pos h (eq662 r) rfl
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
  let h35 := pos h (eq685 r) rfl
  let h36 := pos h (eq686 r) rfl
  let h37 := pos h (eq687 r) rfl
  let h38 := pos h (eq689 r) rfl
  let h39 := pos h (eq690 r) rfl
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
  let h51 := pos h (eq749 r) rfl
  let h52 := pos h (eq750 r) rfl
  let h53 := pos h (eq212 r) rfl
  let h54 := pos h (eq214 r) rfl
  let h55 := pos h (eq488 r) rfl
  let h56 := pos h (eq489 r) rfl
  fourTest r.q 4 0 2 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_8_up r 0 h9 h10 h11 h12 h13)
    (cut4_8_z_up r 8 2 h14 h15 h16 h17 h18)
    (cut0_4_z_8p r 4 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_8_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_8p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut2_8_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut8_4_z_up r 2 8 h51 h52)
    (cut8_0_z_up r 2 4 h53 h54)
    (cut8_2_z_up r 2 0 h55 h56)

theorem seed15292 (r : Model) : Yes (asgn r) (seeds 15292) :=
  moveClause r 15292 (sparseMask 0x8e00920096009a009e00a201020106010a010e010f011601c002f602fc03020308030e0314036a036c036e0370037403e2050c05120518051e052a0558055a055c055e056205ec090009040908090c091209260928092a092c092e0942094409460948094a09fd0a5d0aaf) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq136 r) rfl
  let h8 := pos h (eq140 r) rfl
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
  let h19 := pos h (eq647 r) rfl
  let h20 := pos h (eq650 r) rfl
  let h21 := pos h (eq653 r) rfl
  let h22 := pos h (eq656 r) rfl
  let h23 := pos h (eq662 r) rfl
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
  let h35 := pos h (eq685 r) rfl
  let h36 := pos h (eq686 r) rfl
  let h37 := pos h (eq687 r) rfl
  let h38 := pos h (eq688 r) rfl
  let h39 := pos h (eq690 r) rfl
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
  let h51 := pos h (eq759 r) rfl
  let h52 := pos h (eq225 r) rfl
  let h53 := pos h (eq498 r) rfl
  fourTest r.q 4 0 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_9_up r 0 h9 h10 h11 h12 h13)
    (cut4_9_z_up r 9 2 h14 h15 h16 h17 h18)
    (cut0_4_z_9p r 4 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_9_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_9p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut2_9_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut9_4_z_up r 2 9 h51)
    (cut9_0_z_up r 2 4 h52)
    (cut9_2_z_up r 2 0 h53)

theorem seed15293 (r : Model) : Yes (asgn r) (seeds 15293) :=
  moveClause r 15293 (sparseMask 0x8e00920096009a009e00a201020106010a010e0112011302f602fc03020308030e0314036a036c036e03700372050c05120518051e05240558055a055c055e056009740978097c09800984099409960998099a099c09ac09ae09b009b209b409fd0a5d0ab3) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1328 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq136 r) rfl
  let h8 := pos h (eq138 r) rfl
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
  let h19 := pos h (eq647 r) rfl
  let h20 := pos h (eq650 r) rfl
  let h21 := pos h (eq653 r) rfl
  let h22 := pos h (eq656 r) rfl
  let h23 := pos h (eq659 r) rfl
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
  let h35 := pos h (eq685 r) rfl
  let h36 := pos h (eq686 r) rfl
  let h37 := pos h (eq687 r) rfl
  let h38 := pos h (eq688 r) rfl
  let h39 := pos h (eq689 r) rfl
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
  fourTest r.q 4 0 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_10_up r 0 h9 h10 h11 h12 h13)
    (cut4_10_z_up r 10 2 h14 h15 h16 h17 h18)
    (cut0_4_z_10p r 4 h19 h20 h21 h22 h23)
    (cut0_2_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_10_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_10p r 0 h35 h36 h37 h38 h39)
    (cut2_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut2_10_z_up r 0 2 h46 h47 h48 h49 h50)
    (cut10_4_z_up r 2 10)
    (cut10_0_z_up r 2 4)
    (cut10_2_z_up r 2 0)

theorem seed15294 (r : Model) : Yes (asgn r) (seeds 15294) :=
  moveClause r 15294 (sparseMask 0xc800cc00d000d400d800dc00ff0106010a010e0112011601340138013c014001440404040a04100416041c0422047404760478047a047c048e049004920494049605120518051e0524052a05760578057a057c057e05900592059405960598060c06120618061e0624066406660668066a066c067c067e06800682068409fd0ac10aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq132 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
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
  let h19 := pos h (eq650 r) rfl
  let h20 := pos h (eq653 r) rfl
  let h21 := pos h (eq656 r) rfl
  let h22 := pos h (eq659 r) rfl
  let h23 := pos h (eq662 r) rfl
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
  let h35 := pos h (eq700 r) rfl
  let h36 := pos h (eq701 r) rfl
  let h37 := pos h (eq702 r) rfl
  let h38 := pos h (eq703 r) rfl
  let h39 := pos h (eq704 r) rfl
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
  let h51 := pos h (eq713 r) rfl
  let h52 := pos h (eq714 r) rfl
  let h53 := pos h (eq715 r) rfl
  let h54 := pos h (eq716 r) rfl
  let h55 := pos h (eq717 r) rfl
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
  fourTest r.q 4 0 3 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_5_up r 0 h9 h10 h11 h12 h13)
    (cut4_5_z_up r 5 3 h14 h15 h16 h17 h18)
    (cut0_4_z_5p r 4 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_5_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_5p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut3_5_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut5_4_z_up r 3 5 h51 h52 h53 h54 h55)
    (cut5_0_z_up r 3 4 h56 h57 h58 h59 h60)
    (cut5_3_z_up r 3 0 h61 h62 h63 h64 h65)

theorem seed15295 (r : Model) : Yes (asgn r) (seeds 15295) :=
  moveClause r 15295 (sparseMask 0xc800cc00d000d400d800dc01020103010a010e01120116016001640168016c0404040a04100416041c0422047204760478047a047c04a804aa04ac04ae050c0518051e0524052a05740578057a057c057e05aa05ac05ae05b006ea06f006f606fc0702073c073e0740074207440752075407560758075a09fd0ac10af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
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
  let h19 := pos h (eq647 r) rfl
  let h20 := pos h (eq653 r) rfl
  let h21 := pos h (eq656 r) rfl
  let h22 := pos h (eq659 r) rfl
  let h23 := pos h (eq662 r) rfl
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
  let h35 := pos h (eq699 r) rfl
  let h36 := pos h (eq701 r) rfl
  let h37 := pos h (eq702 r) rfl
  let h38 := pos h (eq703 r) rfl
  let h39 := pos h (eq704 r) rfl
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
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  let h55 := pos h (eq177 r) rfl
  let h56 := pos h (eq179 r) rfl
  let h57 := pos h (eq181 r) rfl
  let h58 := pos h (eq183 r) rfl
  let h59 := pos h (eq597 r) rfl
  let h60 := pos h (eq598 r) rfl
  let h61 := pos h (eq599 r) rfl
  let h62 := pos h (eq600 r) rfl
  fourTest r.q 4 0 3 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_6_up r 0 h9 h10 h11 h12 h13)
    (cut4_6_z_up r 6 3 h14 h15 h16 h17 h18)
    (cut0_4_z_6p r 4 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_6_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_6p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut3_6_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut6_4_z_up r 3 6 h51 h52 h53 h54)
    (cut6_0_z_up r 3 4 h55 h56 h57 h58)
    (cut6_3_z_up r 3 0 h59 h60 h61 h62)

theorem seed15296 (r : Model) : Yes (asgn r) (seeds 15296) :=
  moveClause r 15296 (sparseMask 0xc800cc00d000d400d800dc010201060107010e011201160186018a018e0404040a04100416041c0422047204740478047a047c04c004c204c4050c0512051e0524052a05740576057a057c057e05c205c405c607b407b807be07c407ca07fe08000802080408060812081408160818081a09fd0ac10b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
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
  let h19 := pos h (eq647 r) rfl
  let h20 := pos h (eq650 r) rfl
  let h21 := pos h (eq656 r) rfl
  let h22 := pos h (eq659 r) rfl
  let h23 := pos h (eq662 r) rfl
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
  let h35 := pos h (eq699 r) rfl
  let h36 := pos h (eq700 r) rfl
  let h37 := pos h (eq702 r) rfl
  let h38 := pos h (eq703 r) rfl
  let h39 := pos h (eq704 r) rfl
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
  let h51 := pos h (eq738 r) rfl
  let h52 := pos h (eq739 r) rfl
  let h53 := pos h (eq740 r) rfl
  let h54 := pos h (eq196 r) rfl
  let h55 := pos h (eq198 r) rfl
  let h56 := pos h (eq200 r) rfl
  let h57 := pos h (eq609 r) rfl
  let h58 := pos h (eq610 r) rfl
  let h59 := pos h (eq611 r) rfl
  fourTest r.q 4 0 3 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_7_up r 0 h9 h10 h11 h12 h13)
    (cut4_7_z_up r 7 3 h14 h15 h16 h17 h18)
    (cut0_4_z_7p r 4 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_7_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_7p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut3_7_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut7_4_z_up r 3 7 h51 h52 h53)
    (cut7_0_z_up r 3 4 h54 h55 h56)
    (cut7_3_z_up r 3 0 h57 h58 h59)

theorem seed15297 (r : Model) : Yes (asgn r) (seeds 15297) :=
  moveClause r 15297 (sparseMask 0xc800cc00d000d400d800dc01020106010a010b0112011601a601aa0404040a04100416041c0422047204740476047a047c04d604d8050c051205180524052a057405760578057c057e05d805da0868086c08700876087c08aa08ac08ae08b008b208bc08be08c008c208c409fd0ac10b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1378 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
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
  let h19 := pos h (eq647 r) rfl
  let h20 := pos h (eq650 r) rfl
  let h21 := pos h (eq653 r) rfl
  let h22 := pos h (eq659 r) rfl
  let h23 := pos h (eq662 r) rfl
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
  let h35 := pos h (eq699 r) rfl
  let h36 := pos h (eq700 r) rfl
  let h37 := pos h (eq701 r) rfl
  let h38 := pos h (eq703 r) rfl
  let h39 := pos h (eq704 r) rfl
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
  let h51 := pos h (eq749 r) rfl
  let h52 := pos h (eq750 r) rfl
  let h53 := pos h (eq212 r) rfl
  let h54 := pos h (eq214 r) rfl
  let h55 := pos h (eq620 r) rfl
  let h56 := pos h (eq621 r) rfl
  fourTest r.q 4 0 3 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_8_up r 0 h9 h10 h11 h12 h13)
    (cut4_8_z_up r 8 3 h14 h15 h16 h17 h18)
    (cut0_4_z_8p r 4 h19 h20 h21 h22 h23)
    (cut0_3_z_up r 4 0 h24 h25 h26 h27 h28 h29)
    (cut0_8_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_8p r 0 h35 h36 h37 h38 h39)
    (cut3_0_z_up r 0 4 h40 h41 h42 h43 h44 h45)
    (cut3_8_z_up r 0 3 h46 h47 h48 h49 h50)
    (cut8_4_z_up r 3 8 h51 h52)
    (cut8_0_z_up r 3 4 h53 h54)
    (cut8_3_z_up r 3 0 h55 h56)

theorem seed15298 (r : Model) : Yes (asgn r) (seeds 15298) :=
  moveClause r 15298 (sparseMask 0x1020103010a010e0112011601340138013c01400144016001640168016c050c0518051e0524052a059205940596059805aa05ac05ae05b0060c06120618061e0624067e068006820684069406960698069a06e706f006f606fc0702075407560758075a0768076a076c076e09fd0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq832 r) rfl
  let h10 := pos h (eq833 r) rfl
  let h11 := pos h (eq834 r) rfl
  let h12 := pos h (eq835 r) rfl
  let h13 := pos h (eq939 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq889 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq714 r) rfl
  let h32 := pos h (eq715 r) rfl
  let h33 := pos h (eq716 r) rfl
  let h34 := pos h (eq717 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq949 r) rfl
  let h41 := pos h (eq950 r) rfl
  let h42 := pos h (eq951 r) rfl
  let h43 := pos h (eq952 r) rfl
  let h44 := pos h (eq726 r) rfl
  let h45 := pos h (eq727 r) rfl
  let h46 := pos h (eq728 r) rfl
  let h47 := pos h (eq729 r) rfl
  let h48 := pos h (eq177 r) rfl
  let h49 := pos h (eq179 r) rfl
  let h50 := pos h (eq181 r) rfl
  let h51 := pos h (eq183 r) rfl
  let h52 := pos h (eq843 r) rfl
  let h53 := pos h (eq844 r) rfl
  let h54 := pos h (eq845 r) rfl
  let h55 := pos h (eq846 r) rfl
  fourTest r.q 4 0 5 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_5_6_up r 0 h9 h10 h11 h12)
    (cut4_6_z_5p r 6 h13 h14 h15 h16)
    (cut0_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_6_z_5p r 4 h27 h28 h29 h30)
    (cut5_4_z_6p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 4 h35 h36 h37 h38 h39)
    (cut5_6_z_up r 0 5 h40 h41 h42 h43)
    (cut6_4_z_up r 5 6 h44 h45 h46 h47)
    (cut6_0_z_up r 5 4 h48 h49 h50 h51)
    (cut6_5_z_up r 5 0 h52 h53 h54 h55)

theorem seed15299 (r : Model) : Yes (asgn r) (seeds 15299) :=
  moveClause r 15299 (sparseMask 0x10201060107010e0112011601340138013c014001440186018a018e050c0512051e0524052a059005940596059805c205c405c6060c06120618061e0624067c06800682068406aa06ac06ae07b107b807be07c407ca081408160818081a08260828082a082c09fd0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq831 r) rfl
  let h10 := pos h (eq833 r) rfl
  let h11 := pos h (eq834 r) rfl
  let h12 := pos h (eq835 r) rfl
  let h13 := pos h (eq1035 r) rfl
  let h14 := pos h (eq1036 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq989 r) rfl
  let h28 := pos h (eq992 r) rfl
  let h29 := pos h (eq995 r) rfl
  let h30 := pos h (eq998 r) rfl
  let h31 := pos h (eq713 r) rfl
  let h32 := pos h (eq715 r) rfl
  let h33 := pos h (eq716 r) rfl
  let h34 := pos h (eq717 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq1044 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  let h44 := pos h (eq738 r) rfl
  let h45 := pos h (eq739 r) rfl
  let h46 := pos h (eq740 r) rfl
  let h47 := pos h (eq196 r) rfl
  let h48 := pos h (eq198 r) rfl
  let h49 := pos h (eq200 r) rfl
  let h50 := pos h (eq854 r) rfl
  let h51 := pos h (eq855 r) rfl
  let h52 := pos h (eq856 r) rfl
  fourTest r.q 4 0 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_5_7_up r 0 h9 h10 h11 h12)
    (cut4_7_z_5p r 7 h13 h14 h15 h16)
    (cut0_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_7_z_5p r 4 h27 h28 h29 h30)
    (cut5_4_z_7p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 4 h35 h36 h37 h38 h39)
    (cut5_7_z_up r 0 5 h40 h41 h42 h43)
    (cut7_4_z_up r 5 7 h44 h45 h46)
    (cut7_0_z_up r 5 4 h47 h48 h49)
    (cut7_5_z_up r 5 0 h50 h51 h52)

theorem seed15300 (r : Model) : Yes (asgn r) (seeds 15300) :=
  moveClause r 15300 (sparseMask 0x1020106010a010b0112011601340138013c0140014401a601aa050c051205180524052a059005920596059805d805da060c06120618061e0624067c067e0682068406be06c00865086c08700876087c08be08c008c208c408ce08d008d208d409fd0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1474 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq831 r) rfl
  let h10 := pos h (eq832 r) rfl
  let h11 := pos h (eq834 r) rfl
  let h12 := pos h (eq835 r) rfl
  let h13 := pos h (eq1120 r) rfl
  let h14 := pos h (eq1121 r) rfl
  let h15 := pos h (eq1122 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq653 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq775 r) rfl
  let h23 := pos h (eq778 r) rfl
  let h24 := pos h (eq781 r) rfl
  let h25 := pos h (eq784 r) rfl
  let h26 := pos h (eq787 r) rfl
  let h27 := pos h (eq1079 r) rfl
  let h28 := pos h (eq1081 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq713 r) rfl
  let h32 := pos h (eq714 r) rfl
  let h33 := pos h (eq716 r) rfl
  let h34 := pos h (eq717 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq163 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq749 r) rfl
  let h45 := pos h (eq750 r) rfl
  let h46 := pos h (eq212 r) rfl
  let h47 := pos h (eq214 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 4 0 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_5_8_up r 0 h9 h10 h11 h12)
    (cut4_8_z_5p r 8 h13 h14 h15 h16)
    (cut0_4_z_8p r 4 h17 h18 h19 h20 h21)
    (cut0_5_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_8_z_5p r 4 h27 h28 h29 h30)
    (cut5_4_z_8p r 0 h31 h32 h33 h34)
    (cut5_0_z_up r 0 4 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 0 5 h40 h41 h42 h43)
    (cut8_4_z_up r 5 8 h44 h45)
    (cut8_0_z_up r 5 4 h46 h47)
    (cut8_5_z_up r 5 0 h48 h49)

theorem seed15301 (r : Model) : Yes (asgn r) (seeds 15301) :=
  moveClause r 15301 (sparseMask 0xff0106010a010e011201160138013c01400144016001640168016c05120518051e0524052a059205940596059805aa05ac05ae05b0060906120618061e0624067e068006820684069406960698069a06ea06f006f606fc0702075407560758075a0768076a076c076e09fd0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq132 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq939 r) rfl
  let h10 := pos h (eq940 r) rfl
  let h11 := pos h (eq941 r) rfl
  let h12 := pos h (eq942 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq650 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq778 r) rfl
  let h28 := pos h (eq781 r) rfl
  let h29 := pos h (eq784 r) rfl
  let h30 := pos h (eq787 r) rfl
  let h31 := pos h (eq726 r) rfl
  let h32 := pos h (eq727 r) rfl
  let h33 := pos h (eq728 r) rfl
  let h34 := pos h (eq729 r) rfl
  let h35 := pos h (eq177 r) rfl
  let h36 := pos h (eq179 r) rfl
  let h37 := pos h (eq181 r) rfl
  let h38 := pos h (eq183 r) rfl
  let h39 := pos h (eq843 r) rfl
  let h40 := pos h (eq844 r) rfl
  let h41 := pos h (eq845 r) rfl
  let h42 := pos h (eq846 r) rfl
  let h43 := pos h (eq714 r) rfl
  let h44 := pos h (eq715 r) rfl
  let h45 := pos h (eq716 r) rfl
  let h46 := pos h (eq717 r) rfl
  let h47 := pos h (eq157 r) rfl
  let h48 := pos h (eq159 r) rfl
  let h49 := pos h (eq161 r) rfl
  let h50 := pos h (eq163 r) rfl
  let h51 := pos h (eq949 r) rfl
  let h52 := pos h (eq950 r) rfl
  let h53 := pos h (eq951 r) rfl
  let h54 := pos h (eq952 r) rfl
  fourTest r.q 4 0 6 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_6_5_up r 0 h9 h10 h11 h12)
    (cut4_5_z_6p r 5 h13 h14 h15 h16)
    (cut0_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_5_z_6p r 4 h27 h28 h29 h30)
    (cut6_4_z_up r 0 5 h31 h32 h33 h34)
    (cut6_0_z_up r 0 4 h35 h36 h37 h38)
    (cut6_5_z_up r 0 6 h39 h40 h41 h42)
    (cut5_4_6_up r 5 h43 h44 h45 h46)
    (cut5_0_6_up r 4 h47 h48 h49 h50)
    (cut5_6_z_up r 6 0 h51 h52 h53 h54)

theorem seed15302 (r : Model) : Yes (asgn r) (seeds 15302) :=
  moveClause r 15302 (sparseMask 0x10201060107010e01120116016001640168016c0186018a018e050c0512051e0524052a05ac05ae05b005c205c405c606ea06f006f606fc0702075207560758075a077c077e078007b407b507be07c407ca081208160818081a0838083a083c09fd0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq938 r) rfl
  let h10 := pos h (eq940 r) rfl
  let h11 := pos h (eq941 r) rfl
  let h12 := pos h (eq942 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1036 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq987 r) rfl
  let h28 := pos h (eq992 r) rfl
  let h29 := pos h (eq995 r) rfl
  let h30 := pos h (eq998 r) rfl
  let h31 := pos h (eq727 r) rfl
  let h32 := pos h (eq728 r) rfl
  let h33 := pos h (eq729 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq738 r) rfl
  let h42 := pos h (eq739 r) rfl
  let h43 := pos h (eq740 r) rfl
  let h44 := pos h (eq196 r) rfl
  let h45 := pos h (eq198 r) rfl
  let h46 := pos h (eq200 r) rfl
  let h47 := pos h (eq959 r) rfl
  let h48 := pos h (eq960 r) rfl
  let h49 := pos h (eq961 r) rfl
  fourTest r.q 4 0 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_6_7_up r 0 h9 h10 h11 h12)
    (cut4_7_z_6p r 7 h13 h14 h15 h16)
    (cut0_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_7_z_6p r 4 h27 h28 h29 h30)
    (cut6_4_z_7p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 4 h34 h35 h36 h37)
    (cut6_7_z_up r 0 6 h38 h39 h40)
    (cut7_4_z_up r 6 7 h41 h42 h43)
    (cut7_0_z_up r 6 4 h44 h45 h46)
    (cut7_6_z_up r 6 0 h47 h48 h49)

theorem seed15303 (r : Model) : Yes (asgn r) (seeds 15303) :=
  moveClause r 15303 (sparseMask 0x1020106010a010b01120116016001640168016c01a601aa050c051205180524052a05aa05ae05b005d805da06ea06f006f606fc0702075207540758075a078e07900868086908700876087c08bc08c008c208c408de08e008e209fd0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq938 r) rfl
  let h10 := pos h (eq939 r) rfl
  let h11 := pos h (eq941 r) rfl
  let h12 := pos h (eq942 r) rfl
  let h13 := pos h (eq1119 r) rfl
  let h14 := pos h (eq1121 r) rfl
  let h15 := pos h (eq1122 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq653 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1081 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq726 r) rfl
  let h32 := pos h (eq728 r) rfl
  let h33 := pos h (eq729 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq749 r) rfl
  let h42 := pos h (eq750 r) rfl
  let h43 := pos h (eq212 r) rfl
  let h44 := pos h (eq214 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 4 0 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_6_8_up r 0 h9 h10 h11 h12)
    (cut4_8_z_6p r 8 h13 h14 h15 h16)
    (cut0_4_z_8p r 4 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_8_z_6p r 4 h27 h28 h29 h30)
    (cut6_4_z_8p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 4 h34 h35 h36 h37)
    (cut6_8_z_up r 0 6 h38 h39 h40)
    (cut8_4_z_up r 6 8 h41 h42)
    (cut8_0_z_up r 6 4 h43 h44)
    (cut8_6_z_up r 6 0 h45 h46)

theorem seed15304 (r : Model) : Yes (asgn r) (seeds 15304) :=
  moveClause r 15304 (sparseMask 0x1020106010a010e01120113016001640168016c050c05120518051e052405aa05ac05ae06ea06f006f606fc0702075207540756075809740975097c0980098409ac09b009b209b409c209c409c609fd0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1509 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq136 r) rfl
  let h8 := pos h (eq138 r) rfl
  let h9 := pos h (eq938 r) rfl
  let h10 := pos h (eq939 r) rfl
  let h11 := pos h (eq940 r) rfl
  let h12 := pos h (eq941 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1241 r) rfl
  let h15 := pos h (eq1242 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq653 r) rfl
  let h20 := pos h (eq656 r) rfl
  let h21 := pos h (eq659 r) rfl
  let h22 := pos h (eq886 r) rfl
  let h23 := pos h (eq889 r) rfl
  let h24 := pos h (eq892 r) rfl
  let h25 := pos h (eq895 r) rfl
  let h26 := pos h (eq898 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1215 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq726 r) rfl
  let h32 := pos h (eq727 r) rfl
  let h33 := pos h (eq728 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq183 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 4 0 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_6_10_up r 0 h9 h10 h11 h12)
    (cut4_10_z_6p r 10 h13 h14 h15 h16)
    (cut0_4_z_10p r 4 h17 h18 h19 h20 h21)
    (cut0_6_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_10_z_6p r 4 h27 h28 h29 h30)
    (cut6_4_z_10p r 0 h31 h32 h33)
    (cut6_0_z_up r 0 4 h34 h35 h36 h37)
    (cut6_10_z_up r 0 6 h38 h39 h40)
    (cut10_4_z_up r 6 10)
    (cut10_0_z_up r 6 4)
    (cut10_6_z_up r 6 0)

theorem seed15305 (r : Model) : Yes (asgn r) (seeds 15305) :=
  moveClause r 15305 (sparseMask 0xff0106010a010e011201160134013c014001440186018a018e05120518051e0524052a059005940596059805c205c405c6060c060f0618061e0624067c06800682068406aa06ac06ae07b407b807be07c407ca081408160818081a08260828082a082c09fd0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq132 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1037 r) rfl
  let h12 := pos h (eq1038 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq650 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq775 r) rfl
  let h28 := pos h (eq781 r) rfl
  let h29 := pos h (eq784 r) rfl
  let h30 := pos h (eq787 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq740 r) rfl
  let h34 := pos h (eq196 r) rfl
  let h35 := pos h (eq198 r) rfl
  let h36 := pos h (eq200 r) rfl
  let h37 := pos h (eq854 r) rfl
  let h38 := pos h (eq855 r) rfl
  let h39 := pos h (eq856 r) rfl
  let h40 := pos h (eq713 r) rfl
  let h41 := pos h (eq715 r) rfl
  let h42 := pos h (eq716 r) rfl
  let h43 := pos h (eq717 r) rfl
  let h44 := pos h (eq155 r) rfl
  let h45 := pos h (eq159 r) rfl
  let h46 := pos h (eq161 r) rfl
  let h47 := pos h (eq163 r) rfl
  let h48 := pos h (eq1044 r) rfl
  let h49 := pos h (eq1045 r) rfl
  let h50 := pos h (eq1046 r) rfl
  let h51 := pos h (eq1047 r) rfl
  fourTest r.q 4 0 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_5_up r 0 h9 h10 h11 h12)
    (cut4_5_z_7p r 5 h13 h14 h15 h16)
    (cut0_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_5_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_up r 0 5 h31 h32 h33)
    (cut7_0_z_up r 0 4 h34 h35 h36)
    (cut7_5_z_up r 0 7 h37 h38 h39)
    (cut5_4_7_up r 5 h40 h41 h42 h43)
    (cut5_0_7_up r 4 h44 h45 h46 h47)
    (cut5_7_z_up r 7 0 h48 h49 h50 h51)

theorem seed15306 (r : Model) : Yes (asgn r) (seeds 15306) :=
  moveClause r 15306 (sparseMask 0x1020103010a010e0112011601640168016c0186018a018e050c0518051e0524052a05ac05ae05b005c205c405c606ea06ed06f606fc0702075207560758075a077c077e078007b407b807be07c407ca081208160818081a0838083a083c09fd0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1034 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1037 r) rfl
  let h12 := pos h (eq1038 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq886 r) rfl
  let h28 := pos h (eq892 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq740 r) rfl
  let h34 := pos h (eq196 r) rfl
  let h35 := pos h (eq198 r) rfl
  let h36 := pos h (eq200 r) rfl
  let h37 := pos h (eq959 r) rfl
  let h38 := pos h (eq960 r) rfl
  let h39 := pos h (eq961 r) rfl
  let h40 := pos h (eq727 r) rfl
  let h41 := pos h (eq728 r) rfl
  let h42 := pos h (eq729 r) rfl
  let h43 := pos h (eq179 r) rfl
  let h44 := pos h (eq181 r) rfl
  let h45 := pos h (eq183 r) rfl
  let h46 := pos h (eq1053 r) rfl
  let h47 := pos h (eq1054 r) rfl
  let h48 := pos h (eq1055 r) rfl
  fourTest r.q 4 0 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_6_up r 0 h9 h10 h11 h12)
    (cut4_6_z_7p r 6 h13 h14 h15 h16)
    (cut0_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_6_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_up r 0 6 h31 h32 h33)
    (cut7_0_z_up r 0 4 h34 h35 h36)
    (cut7_6_z_up r 0 7 h37 h38 h39)
    (cut6_4_7_up r 6 h40 h41 h42)
    (cut6_0_7_up r 4 h43 h44 h45)
    (cut6_7_z_up r 7 0 h46 h47 h48)

theorem seed15307 (r : Model) : Yes (asgn r) (seeds 15307) :=
  moveClause r 15307 (sparseMask 0x1020106010a010b011201160186018a018e01a601aa050c051205180524052a05c405c605d805da07b407b807be07c407ca081208140818081a0848084a0868086c086d0876087c08bc08be08c208c408ec08ee09fd0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1034 r) rfl
  let h10 := pos h (eq1035 r) rfl
  let h11 := pos h (eq1037 r) rfl
  let h12 := pos h (eq1038 r) rfl
  let h13 := pos h (eq1119 r) rfl
  let h14 := pos h (eq1120 r) rfl
  let h15 := pos h (eq1122 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq653 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1084 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq739 r) rfl
  let h32 := pos h (eq740 r) rfl
  let h33 := pos h (eq196 r) rfl
  let h34 := pos h (eq198 r) rfl
  let h35 := pos h (eq200 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq749 r) rfl
  let h39 := pos h (eq750 r) rfl
  let h40 := pos h (eq212 r) rfl
  let h41 := pos h (eq214 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 4 0 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_8_up r 0 h9 h10 h11 h12)
    (cut4_8_z_7p r 8 h13 h14 h15 h16)
    (cut0_4_z_8p r 4 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_8_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_8p r 0 h31 h32)
    (cut7_0_z_up r 0 4 h33 h34 h35)
    (cut7_8_z_up r 0 7 h36 h37)
    (cut8_4_z_up r 7 8 h38 h39)
    (cut8_0_z_up r 7 4 h40 h41)
    (cut8_7_z_up r 7 0 h42 h43)

theorem seed15308 (r : Model) : Yes (asgn r) (seeds 15308) :=
  moveClause r 15308 (sparseMask 0x1020106010a010e011201130186018a018e050c05120518051e052405c205c407b407b807be07c407ca08120814081608180974097809790980098409ac09ae09b209b409ca09cc09fd0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1543 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq136 r) rfl
  let h8 := pos h (eq138 r) rfl
  let h9 := pos h (eq1034 r) rfl
  let h10 := pos h (eq1035 r) rfl
  let h11 := pos h (eq1036 r) rfl
  let h12 := pos h (eq1037 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1242 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq653 r) rfl
  let h20 := pos h (eq656 r) rfl
  let h21 := pos h (eq659 r) rfl
  let h22 := pos h (eq987 r) rfl
  let h23 := pos h (eq989 r) rfl
  let h24 := pos h (eq992 r) rfl
  let h25 := pos h (eq995 r) rfl
  let h26 := pos h (eq998 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1213 r) rfl
  let h29 := pos h (eq1217 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq196 r) rfl
  let h34 := pos h (eq198 r) rfl
  let h35 := pos h (eq200 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 4 0 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_10_up r 0 h9 h10 h11 h12)
    (cut4_10_z_7p r 10 h13 h14 h15 h16)
    (cut0_4_z_10p r 4 h17 h18 h19 h20 h21)
    (cut0_7_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_10_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_10p r 0 h31 h32)
    (cut7_0_z_up r 0 4 h33 h34 h35)
    (cut7_10_z_up r 0 7 h36 h37)
    (cut10_4_z_up r 7 10)
    (cut10_0_z_up r 7 4)
    (cut10_7_z_up r 7 0)

theorem seed15309 (r : Model) : Yes (asgn r) (seeds 15309) :=
  moveClause r 15309 (sparseMask 0xff0106010a010e01120116013401380140014401a601aa05120518051e0524052a059005920596059805d805da060c06120615061e0624067c067e0682068406be06c00868086c08700876087c08be08c008c208c408ce08d008d208d409fd0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq132 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1120 r) rfl
  let h10 := pos h (eq1121 r) rfl
  let h11 := pos h (eq1122 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq650 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq775 r) rfl
  let h28 := pos h (eq778 r) rfl
  let h29 := pos h (eq784 r) rfl
  let h30 := pos h (eq787 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq750 r) rfl
  let h33 := pos h (eq212 r) rfl
  let h34 := pos h (eq214 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq713 r) rfl
  let h38 := pos h (eq714 r) rfl
  let h39 := pos h (eq716 r) rfl
  let h40 := pos h (eq717 r) rfl
  let h41 := pos h (eq155 r) rfl
  let h42 := pos h (eq157 r) rfl
  let h43 := pos h (eq161 r) rfl
  let h44 := pos h (eq163 r) rfl
  let h45 := pos h (eq1128 r) rfl
  let h46 := pos h (eq1129 r) rfl
  let h47 := pos h (eq1130 r) rfl
  let h48 := pos h (eq1131 r) rfl
  fourTest r.q 4 0 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_5_up r 0 h9 h10 h11 h12)
    (cut4_5_z_8p r 5 h13 h14 h15 h16)
    (cut0_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_5_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_up r 0 5 h31 h32)
    (cut8_0_z_up r 0 4 h33 h34)
    (cut8_5_z_up r 0 8 h35 h36)
    (cut5_4_8_up r 5 h37 h38 h39 h40)
    (cut5_0_8_up r 4 h41 h42 h43 h44)
    (cut5_8_z_up r 8 0 h45 h46 h47 h48)

theorem seed15310 (r : Model) : Yes (asgn r) (seeds 15310) :=
  moveClause r 15310 (sparseMask 0x1020103010a010e0112011601600168016c01a601aa050c0518051e0524052a05aa05ae05b005d805da06ea06f006f306fc0702075207540758075a078e07900868086c08700876087c08bc08c008c208c408de08e008e209fd0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1121 r) rfl
  let h11 := pos h (eq1122 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq886 r) rfl
  let h28 := pos h (eq889 r) rfl
  let h29 := pos h (eq895 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq750 r) rfl
  let h33 := pos h (eq212 r) rfl
  let h34 := pos h (eq214 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq726 r) rfl
  let h38 := pos h (eq728 r) rfl
  let h39 := pos h (eq729 r) rfl
  let h40 := pos h (eq177 r) rfl
  let h41 := pos h (eq181 r) rfl
  let h42 := pos h (eq183 r) rfl
  let h43 := pos h (eq1136 r) rfl
  let h44 := pos h (eq1137 r) rfl
  let h45 := pos h (eq1138 r) rfl
  fourTest r.q 4 0 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_6_up r 0 h9 h10 h11 h12)
    (cut4_6_z_8p r 6 h13 h14 h15 h16)
    (cut0_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_6_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_up r 0 6 h31 h32)
    (cut8_0_z_up r 0 4 h33 h34)
    (cut8_6_z_up r 0 8 h35 h36)
    (cut6_4_8_up r 6 h37 h38 h39)
    (cut6_0_8_up r 4 h40 h41 h42)
    (cut6_8_z_up r 8 0 h43 h44 h45)

theorem seed15311 (r : Model) : Yes (asgn r) (seeds 15311) :=
  moveClause r 15311 (sparseMask 0x10201060107010e01120116018a018e01a601aa050c0512051e0524052a05c405c605d805da07b407b807bb07c407ca081208140818081a0848084a0868086c08700876087c08bc08be08c208c408ec08ee09fd0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1120 r) rfl
  let h11 := pos h (eq1122 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1035 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq987 r) rfl
  let h28 := pos h (eq989 r) rfl
  let h29 := pos h (eq995 r) rfl
  let h30 := pos h (eq998 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq750 r) rfl
  let h33 := pos h (eq212 r) rfl
  let h34 := pos h (eq214 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq739 r) rfl
  let h38 := pos h (eq740 r) rfl
  let h39 := pos h (eq198 r) rfl
  let h40 := pos h (eq200 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 4 0 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_7_up r 0 h9 h10 h11 h12)
    (cut4_7_z_8p r 7 h13 h14 h15 h16)
    (cut0_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_7_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_up r 0 7 h31 h32)
    (cut8_0_z_up r 0 4 h33 h34)
    (cut8_7_z_up r 0 8 h35 h36)
    (cut7_4_8_up r 7 h37 h38)
    (cut7_0_8_up r 4 h39 h40)
    (cut7_8_z_up r 8 0 h41 h42)

theorem seed15312 (r : Model) : Yes (asgn r) (seeds 15312) :=
  moveClause r 15312 (sparseMask 0x1020106010a010e010f011601a601aa01c0050c05120518051e052a05da05ec0868086c08700876087c08bc08be08c008c408f609000904090809090912094209440946094a096e09fd0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq136 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1120 r) rfl
  let h11 := pos h (eq1121 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq1186 r) rfl
  let h14 := pos h (eq1187 r) rfl
  let h15 := pos h (eq1188 r) rfl
  let h16 := pos h (eq1190 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq653 r) rfl
  let h20 := pos h (eq656 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq1153 r) rfl
  let h28 := pos h (eq1155 r) rfl
  let h29 := pos h (eq1157 r) rfl
  let h30 := pos h (eq1162 r) rfl
  let h31 := pos h (eq750 r) rfl
  let h32 := pos h (eq212 r) rfl
  let h33 := pos h (eq214 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq759 r) rfl
  let h36 := pos h (eq225 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 4 0 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_9_up r 0 h9 h10 h11 h12)
    (cut4_9_z_8p r 9 h13 h14 h15 h16)
    (cut0_4_z_9p r 4 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_9_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_9p r 0 h31)
    (cut8_0_z_up r 0 4 h32 h33)
    (cut8_9_z_up r 0 8 h34)
    (cut9_4_z_up r 8 9 h35)
    (cut9_0_z_up r 8 4 h36)
    (cut9_8_z_up r 8 0 h37)

theorem seed15313 (r : Model) : Yes (asgn r) (seeds 15313) :=
  moveClause r 15313 (sparseMask 0x1020106010a010e0112011301a601aa050c05120518051e052405d80868086c08700876087c08bc08be08c008c209740978097c097d098409ac09ae09b009b409d009fd0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1576 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq136 r) rfl
  let h8 := pos h (eq138 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1120 r) rfl
  let h11 := pos h (eq1121 r) rfl
  let h12 := pos h (eq1122 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq653 r) rfl
  let h20 := pos h (eq656 r) rfl
  let h21 := pos h (eq659 r) rfl
  let h22 := pos h (eq1077 r) rfl
  let h23 := pos h (eq1079 r) rfl
  let h24 := pos h (eq1081 r) rfl
  let h25 := pos h (eq1084 r) rfl
  let h26 := pos h (eq1087 r) rfl
  let h27 := pos h (eq1211 r) rfl
  let h28 := pos h (eq1213 r) rfl
  let h29 := pos h (eq1215 r) rfl
  let h30 := pos h (eq1219 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq212 r) rfl
  let h33 := pos h (eq214 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 4 0 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_0_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_10_up r 0 h9 h10 h11 h12)
    (cut4_10_z_8p r 10 h13 h14 h15 h16)
    (cut0_4_z_10p r 4 h17 h18 h19 h20 h21)
    (cut0_8_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_10_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_10p r 0 h31)
    (cut8_0_z_up r 0 4 h32 h33)
    (cut8_10_z_up r 0 8 h34)
    (cut10_4_z_up r 8 10)
    (cut10_0_z_up r 8 4)
    (cut10_8_z_up r 8 0)

theorem seed15314 (r : Model) : Yes (asgn r) (seeds 15314) :=
  moveClause r 15314 (sparseMask 0xff0106010a010e0112011601340138013c014401c005120518051e0524052a059005920594059805ec060c06120618061b0624067c067e0680068406d0090009040908090c0912094409460948094a095009520954095609fd0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq132 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1187 r) rfl
  let h10 := pos h (eq1188 r) rfl
  let h11 := pos h (eq1189 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq833 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq650 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1155 r) rfl
  let h24 := pos h (eq1157 r) rfl
  let h25 := pos h (eq1159 r) rfl
  let h26 := pos h (eq1162 r) rfl
  let h27 := pos h (eq775 r) rfl
  let h28 := pos h (eq778 r) rfl
  let h29 := pos h (eq781 r) rfl
  let h30 := pos h (eq787 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq225 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq713 r) rfl
  let h35 := pos h (eq714 r) rfl
  let h36 := pos h (eq715 r) rfl
  let h37 := pos h (eq717 r) rfl
  let h38 := pos h (eq155 r) rfl
  let h39 := pos h (eq157 r) rfl
  let h40 := pos h (eq159 r) rfl
  let h41 := pos h (eq163 r) rfl
  let h42 := pos h (eq1193 r) rfl
  let h43 := pos h (eq1194 r) rfl
  let h44 := pos h (eq1195 r) rfl
  let h45 := pos h (eq1196 r) rfl
  fourTest r.q 4 0 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_5_up r 0 h9 h10 h11 h12)
    (cut4_5_z_9p r 5 h13 h14 h15 h16)
    (cut0_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut0_9_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_5_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 0 5 h31)
    (cut9_0_z_up r 0 4 h32)
    (cut9_5_z_up r 0 9 h33)
    (cut5_4_9_up r 5 h34 h35 h36 h37)
    (cut5_0_9_up r 4 h38 h39 h40 h41)
    (cut5_9_z_up r 9 0 h42 h43 h44 h45)

theorem seed15315 (r : Model) : Yes (asgn r) (seeds 15315) :=
  moveClause r 15315 (sparseMask 0x1020103010a010e0112011601600164016c01c0050c0518051e0524052a05aa05ac05b005ec06ea06f006f606f90702075207540756075a079e090009040908090c0912094209460948094a095c095e096009fd0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1188 r) rfl
  let h11 := pos h (eq1189 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1155 r) rfl
  let h24 := pos h (eq1157 r) rfl
  let h25 := pos h (eq1159 r) rfl
  let h26 := pos h (eq1162 r) rfl
  let h27 := pos h (eq886 r) rfl
  let h28 := pos h (eq889 r) rfl
  let h29 := pos h (eq892 r) rfl
  let h30 := pos h (eq898 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq225 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq729 r) rfl
  let h37 := pos h (eq177 r) rfl
  let h38 := pos h (eq179 r) rfl
  let h39 := pos h (eq183 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 4 0 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_6_up r 0 h9 h10 h11 h12)
    (cut4_6_z_9p r 6 h13 h14 h15 h16)
    (cut0_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut0_9_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_6_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 0 6 h31)
    (cut9_0_z_up r 0 4 h32)
    (cut9_6_z_up r 0 9 h33)
    (cut6_4_9_up r 6 h34 h35 h36)
    (cut6_0_9_up r 4 h37 h38 h39)
    (cut6_9_z_up r 9 0 h40 h41 h42)

theorem seed15316 (r : Model) : Yes (asgn r) (seeds 15316) :=
  moveClause r 15316 (sparseMask 0x10201060107010e011201160186018e01c0050c0512051e0524052a05c205c605ec07b407b807be07c107ca081208140816081a0856090009040908090c0912094209440948094a0966096809fd0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1187 r) rfl
  let h11 := pos h (eq1189 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1035 r) rfl
  let h15 := pos h (eq1036 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1155 r) rfl
  let h24 := pos h (eq1157 r) rfl
  let h25 := pos h (eq1159 r) rfl
  let h26 := pos h (eq1162 r) rfl
  let h27 := pos h (eq987 r) rfl
  let h28 := pos h (eq989 r) rfl
  let h29 := pos h (eq992 r) rfl
  let h30 := pos h (eq998 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq225 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq738 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq196 r) rfl
  let h37 := pos h (eq200 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 4 0 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_7_up r 0 h9 h10 h11 h12)
    (cut4_7_z_9p r 7 h13 h14 h15 h16)
    (cut0_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut0_9_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_7_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 0 7 h31)
    (cut9_0_z_up r 0 4 h32)
    (cut9_7_z_up r 0 9 h33)
    (cut7_4_9_up r 7 h34 h35)
    (cut7_0_9_up r 4 h36 h37)
    (cut7_9_z_up r 9 0 h38 h39)

theorem seed15317 (r : Model) : Yes (asgn r) (seeds 15317) :=
  moveClause r 15317 (sparseMask 0x1020106010a010b0112011601aa01c0050c051205180524052a05da05ec0868086c08700873087c08bc08be08c008c408f6090009040908090c0912094209440946094a096e09fd0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1608 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1187 r) rfl
  let h11 := pos h (eq1188 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq1119 r) rfl
  let h14 := pos h (eq1120 r) rfl
  let h15 := pos h (eq1121 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq653 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1153 r) rfl
  let h23 := pos h (eq1155 r) rfl
  let h24 := pos h (eq1157 r) rfl
  let h25 := pos h (eq1159 r) rfl
  let h26 := pos h (eq1162 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1087 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq225 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq750 r) rfl
  let h35 := pos h (eq214 r) rfl
  let h36 := pos h (eq1208 r) rfl
  fourTest r.q 4 0 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_8_up r 0 h9 h10 h11 h12)
    (cut4_8_z_9p r 8 h13 h14 h15 h16)
    (cut0_4_z_8p r 4 h17 h18 h19 h20 h21)
    (cut0_9_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_8_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 0 8 h31)
    (cut9_0_z_up r 0 4 h32)
    (cut9_8_z_up r 0 9 h33)
    (cut8_4_9_up r 8 h34)
    (cut8_0_9_up r 4 h35)
    (cut8_9_z_up r 9 0 h36)

theorem seed15318 (r : Model) : Yes (asgn r) (seeds 15318) :=
  moveClause r 15318 (sparseMask 0xff0106010a010e0112011601340138013c014005120518051e0524052a0590059205940596060c06120618061e0621067c067e0680068209740978097c0980098409ae09b009b209b409b809ba09bc09be09fd0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq132 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1240 r) rfl
  let h10 := pos h (eq1241 r) rfl
  let h11 := pos h (eq1242 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq833 r) rfl
  let h16 := pos h (eq834 r) rfl
  let h17 := pos h (eq650 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq775 r) rfl
  let h28 := pos h (eq778 r) rfl
  let h29 := pos h (eq781 r) rfl
  let h30 := pos h (eq784 r) rfl
  let h31 := pos h (eq713 r) rfl
  let h32 := pos h (eq714 r) rfl
  let h33 := pos h (eq715 r) rfl
  let h34 := pos h (eq716 r) rfl
  let h35 := pos h (eq155 r) rfl
  let h36 := pos h (eq157 r) rfl
  let h37 := pos h (eq159 r) rfl
  let h38 := pos h (eq161 r) rfl
  let h39 := pos h (eq1245 r) rfl
  let h40 := pos h (eq1246 r) rfl
  let h41 := pos h (eq1247 r) rfl
  let h42 := pos h (eq1248 r) rfl
  fourTest r.q 4 0 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_5_up r 0 h9 h10 h11 h12)
    (cut4_5_z_10p r 5 h13 h14 h15 h16)
    (cut0_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_5_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 0 5)
    (cut10_0_z_up r 0 4)
    (cut10_5_z_up r 0 10)
    (cut5_4_10_up r 5 h31 h32 h33 h34)
    (cut5_0_10_up r 4 h35 h36 h37 h38)
    (cut5_10_z_up r 10 0 h39 h40 h41 h42)

theorem seed15319 (r : Model) : Yes (asgn r) (seeds 15319) :=
  moveClause r 15319 (sparseMask 0x1020103010a010e01120116016001640168050c0518051e0524052a05aa05ac05ae06ea06f006f606fc06ff075207540756075809740978097c0980098409ac09b009b209b409c209c409c609fd0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq134 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1241 r) rfl
  let h11 := pos h (eq1242 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq941 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq653 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq886 r) rfl
  let h28 := pos h (eq889 r) rfl
  let h29 := pos h (eq892 r) rfl
  let h30 := pos h (eq895 r) rfl
  let h31 := pos h (eq726 r) rfl
  let h32 := pos h (eq727 r) rfl
  let h33 := pos h (eq728 r) rfl
  let h34 := pos h (eq177 r) rfl
  let h35 := pos h (eq179 r) rfl
  let h36 := pos h (eq181 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 4 0 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_6_up r 0 h9 h10 h11 h12)
    (cut4_6_z_10p r 6 h13 h14 h15 h16)
    (cut0_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_6_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 0 6)
    (cut10_0_z_up r 0 4)
    (cut10_6_z_up r 0 10)
    (cut6_4_10_up r 6 h31 h32 h33)
    (cut6_0_10_up r 4 h34 h35 h36)
    (cut6_10_z_up r 10 0 h37 h38 h39)

theorem seed15320 (r : Model) : Yes (asgn r) (seeds 15320) :=
  moveClause r 15320 (sparseMask 0x10201060107010e011201160186018a050c0512051e0524052a05c205c407b407b807be07c407c7081208140816081809740978097c0980098409ac09ae09b209b409ca09cc09fd0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq136 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1240 r) rfl
  let h11 := pos h (eq1242 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1035 r) rfl
  let h15 := pos h (eq1036 r) rfl
  let h16 := pos h (eq1037 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq656 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq987 r) rfl
  let h28 := pos h (eq989 r) rfl
  let h29 := pos h (eq992 r) rfl
  let h30 := pos h (eq995 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq196 r) rfl
  let h34 := pos h (eq198 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 4 0 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_7_up r 0 h9 h10 h11 h12)
    (cut4_7_z_10p r 7 h13 h14 h15 h16)
    (cut0_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_7_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 0 7)
    (cut10_0_z_up r 0 4)
    (cut10_7_z_up r 0 10)
    (cut7_4_10_up r 7 h31 h32)
    (cut7_0_10_up r 4 h33 h34)
    (cut7_10_z_up r 10 0 h35 h36)

theorem seed15321 (r : Model) : Yes (asgn r) (seeds 15321) :=
  moveClause r 15321 (sparseMask 0x1020106010a010b0112011601a6050c051205180524052a05d80868086c08700876087908bc08be08c008c209740978097c0980098409ac09ae09b009b409d009fd0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq138 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1240 r) rfl
  let h11 := pos h (eq1241 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq1119 r) rfl
  let h14 := pos h (eq1120 r) rfl
  let h15 := pos h (eq1121 r) rfl
  let h16 := pos h (eq1122 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq653 r) rfl
  let h20 := pos h (eq659 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1084 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq212 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 4 0 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_8_up r 0 h9 h10 h11 h12)
    (cut4_8_z_10p r 8 h13 h14 h15 h16)
    (cut0_4_z_8p r 4 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_8_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 0 8)
    (cut10_0_z_up r 0 4)
    (cut10_8_z_up r 0 10)
    (cut8_4_10_up r 8 h31)
    (cut8_0_10_up r 4 h32)
    (cut8_10_z_up r 10 0 h33)

theorem seed15322 (r : Model) : Yes (asgn r) (seeds 15322) :=
  moveClause r 15322 (sparseMask 0x1020106010a010e010f0116050c05120518051e052a090009040908090c090f094209440946094809740978097c0980098409ac09ae09b009b209fd0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1280 r) rfl
  let h2 := neg h (eq1639 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq130 r) rfl
  let h5 := pos h (eq132 r) rfl
  let h6 := pos h (eq134 r) rfl
  let h7 := pos h (eq136 r) rfl
  let h8 := pos h (eq140 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1240 r) rfl
  let h11 := pos h (eq1241 r) rfl
  let h12 := pos h (eq1242 r) rfl
  let h13 := pos h (eq1186 r) rfl
  let h14 := pos h (eq1187 r) rfl
  let h15 := pos h (eq1188 r) rfl
  let h16 := pos h (eq1189 r) rfl
  let h17 := pos h (eq647 r) rfl
  let h18 := pos h (eq650 r) rfl
  let h19 := pos h (eq653 r) rfl
  let h20 := pos h (eq656 r) rfl
  let h21 := pos h (eq662 r) rfl
  let h22 := pos h (eq1211 r) rfl
  let h23 := pos h (eq1213 r) rfl
  let h24 := pos h (eq1215 r) rfl
  let h25 := pos h (eq1217 r) rfl
  let h26 := pos h (eq1219 r) rfl
  let h27 := pos h (eq1153 r) rfl
  let h28 := pos h (eq1155 r) rfl
  let h29 := pos h (eq1157 r) rfl
  let h30 := pos h (eq1159 r) rfl
  fourTest r.q 4 0 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_0_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_9_up r 0 h9 h10 h11 h12)
    (cut4_9_z_10p r 9 h13 h14 h15 h16)
    (cut0_4_z_9p r 4 h17 h18 h19 h20 h21)
    (cut0_10_z_up r 4 0 h22 h23 h24 h25 h26)
    (cut0_9_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 0 9)
    (cut10_0_z_up r 0 4)
    (cut10_9_z_up r 0 10)
    (cut9_4_10_up r 9)
    (cut9_0_10_up r 4)
    (cut9_10_z_up r 10 0)

theorem seed15323 (r : Model) : Yes (asgn r) (seeds 15323) :=
  moveClause r 15323 (sparseMask 0x360040004a0054005e006800ff0106010a010e0112011601340138013c0140014401e201e801ee01f401fa0200025e02600262026402660278027a027c027e028005120518051e0524052a053e054005420544054605900592059405960598060c06120618061e0624063406360638063a063c067c067e0680068206840a4f0b250b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq304 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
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
  let h19 := pos h (eq672 r) rfl
  let h20 := pos h (eq673 r) rfl
  let h21 := pos h (eq674 r) rfl
  let h22 := pos h (eq675 r) rfl
  let h23 := pos h (eq676 r) rfl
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
  let h35 := pos h (eq650 r) rfl
  let h36 := pos h (eq653 r) rfl
  let h37 := pos h (eq656 r) rfl
  let h38 := pos h (eq659 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq713 r) rfl
  let h52 := pos h (eq714 r) rfl
  let h53 := pos h (eq715 r) rfl
  let h54 := pos h (eq716 r) rfl
  let h55 := pos h (eq717 r) rfl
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
  fourTest r.q 4 1 0 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_5_up r 1 h9 h10 h11 h12 h13)
    (cut4_5_z_up r 5 0 h14 h15 h16 h17 h18)
    (cut1_4_z_5p r 4 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_5_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_5p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut0_5_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut5_4_z_up r 0 5 h51 h52 h53 h54 h55)
    (cut5_1_z_up r 0 4 h56 h57 h58 h59 h60)
    (cut5_0_z_up r 0 1 h61 h62 h63 h64 h65)

theorem seed15324 (r : Model) : Yes (asgn r) (seeds 15324) :=
  moveClause r 15324 (sparseMask 0x360040004a0054005e006801020103010a010e01120116016001640168016c01e201e801ee01f401fa0200025c02600262026402660292029402960298050c0518051e0524052a053c054005420544054605aa05ac05ae05b006ea06f006f606fc0702071007120714071607180752075407560758075a0a4f0b250bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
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
  let h19 := pos h (eq671 r) rfl
  let h20 := pos h (eq673 r) rfl
  let h21 := pos h (eq674 r) rfl
  let h22 := pos h (eq675 r) rfl
  let h23 := pos h (eq676 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq653 r) rfl
  let h37 := pos h (eq656 r) rfl
  let h38 := pos h (eq659 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  let h55 := pos h (eq330 r) rfl
  let h56 := pos h (eq331 r) rfl
  let h57 := pos h (eq332 r) rfl
  let h58 := pos h (eq333 r) rfl
  let h59 := pos h (eq177 r) rfl
  let h60 := pos h (eq179 r) rfl
  let h61 := pos h (eq181 r) rfl
  let h62 := pos h (eq183 r) rfl
  fourTest r.q 4 1 0 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_6_up r 1 h9 h10 h11 h12 h13)
    (cut4_6_z_up r 6 0 h14 h15 h16 h17 h18)
    (cut1_4_z_6p r 4 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_6_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_6p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut0_6_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut6_4_z_up r 0 6 h51 h52 h53 h54)
    (cut6_1_z_up r 0 4 h55 h56 h57 h58)
    (cut6_0_z_up r 0 1 h59 h60 h61 h62)

theorem seed15325 (r : Model) : Yes (asgn r) (seeds 15325) :=
  moveClause r 15325 (sparseMask 0x360040004a0054005e0068010201060107010e011201160186018a018e01e201e801ee01f401fa0200025c025e02620264026602aa02ac02ae050c0512051e0524052a053c053e05420544054605c205c405c607b407b807be07c407ca07d607d807da07dc07de0812081408160818081a0a4f0b250c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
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
  let h19 := pos h (eq671 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq674 r) rfl
  let h22 := pos h (eq675 r) rfl
  let h23 := pos h (eq676 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq650 r) rfl
  let h37 := pos h (eq656 r) rfl
  let h38 := pos h (eq659 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq738 r) rfl
  let h52 := pos h (eq739 r) rfl
  let h53 := pos h (eq740 r) rfl
  let h54 := pos h (eq342 r) rfl
  let h55 := pos h (eq343 r) rfl
  let h56 := pos h (eq344 r) rfl
  let h57 := pos h (eq196 r) rfl
  let h58 := pos h (eq198 r) rfl
  let h59 := pos h (eq200 r) rfl
  fourTest r.q 4 1 0 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_7_up r 1 h9 h10 h11 h12 h13)
    (cut4_7_z_up r 7 0 h14 h15 h16 h17 h18)
    (cut1_4_z_7p r 4 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_7_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_7p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut0_7_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut7_4_z_up r 0 7 h51 h52 h53)
    (cut7_1_z_up r 0 4 h54 h55 h56)
    (cut7_0_z_up r 0 1 h57 h58 h59)

theorem seed15326 (r : Model) : Yes (asgn r) (seeds 15326) :=
  moveClause r 15326 (sparseMask 0x360040004a0054005e006801020106010a010b0112011601a601aa01e201e801ee01f401fa0200025c025e02600264026602c002c2050c051205180524052a053c053e05400544054605d805da0868086c08700876087c08860888088a088c088e08bc08be08c008c208c40a4f0b250c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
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
  let h19 := pos h (eq671 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq673 r) rfl
  let h22 := pos h (eq675 r) rfl
  let h23 := pos h (eq676 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq650 r) rfl
  let h37 := pos h (eq653 r) rfl
  let h38 := pos h (eq659 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq749 r) rfl
  let h52 := pos h (eq750 r) rfl
  let h53 := pos h (eq353 r) rfl
  let h54 := pos h (eq354 r) rfl
  let h55 := pos h (eq212 r) rfl
  let h56 := pos h (eq214 r) rfl
  fourTest r.q 4 1 0 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_8_up r 1 h9 h10 h11 h12 h13)
    (cut4_8_z_up r 8 0 h14 h15 h16 h17 h18)
    (cut1_4_z_8p r 4 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_8_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_8p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut0_8_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut8_4_z_up r 0 8 h51 h52)
    (cut8_1_z_up r 0 4 h53 h54)
    (cut8_0_z_up r 0 1 h55 h56)

theorem seed15327 (r : Model) : Yes (asgn r) (seeds 15327) :=
  moveClause r 15327 (sparseMask 0x360040004a0054005e006801020106010a010e010f011601c001e201e801ee01f401fa0200025c025e02600262026602d4050c05120518051e052a053c053e05400542054605ec090009040908090c09120918091a091c091e09200942094409460948094a0a4f0b250c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq306 r) rfl
  let h8 := pos h (eq308 r) rfl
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
  let h19 := pos h (eq671 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq673 r) rfl
  let h22 := pos h (eq674 r) rfl
  let h23 := pos h (eq676 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq650 r) rfl
  let h37 := pos h (eq653 r) rfl
  let h38 := pos h (eq656 r) rfl
  let h39 := pos h (eq662 r) rfl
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
  let h51 := pos h (eq759 r) rfl
  let h52 := pos h (eq363 r) rfl
  let h53 := pos h (eq225 r) rfl
  fourTest r.q 4 1 0 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_9_up r 1 h9 h10 h11 h12 h13)
    (cut4_9_z_up r 9 0 h14 h15 h16 h17 h18)
    (cut1_4_z_9p r 4 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_9_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_9p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut0_9_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut9_4_z_up r 0 9 h51)
    (cut9_1_z_up r 0 4 h52)
    (cut9_0_z_up r 0 1 h53)

theorem seed15328 (r : Model) : Yes (asgn r) (seeds 15328) :=
  moveClause r 15328 (sparseMask 0x360040004a0054005e006801020106010a010e0112011301e201e801ee01f401fa0200025c025e026002620264050c05120518051e0524053c053e05400542054409740978097c098009840988098a098c098e099009ac09ae09b009b209b40a4f0b250ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq306 r) rfl
  let h8 := pos h (eq307 r) rfl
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
  let h19 := pos h (eq671 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq673 r) rfl
  let h22 := pos h (eq674 r) rfl
  let h23 := pos h (eq675 r) rfl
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
  let h35 := pos h (eq647 r) rfl
  let h36 := pos h (eq650 r) rfl
  let h37 := pos h (eq653 r) rfl
  let h38 := pos h (eq656 r) rfl
  let h39 := pos h (eq659 r) rfl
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
  fourTest r.q 4 1 0 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_0_10_up r 1 h9 h10 h11 h12 h13)
    (cut4_10_z_up r 10 0 h14 h15 h16 h17 h18)
    (cut1_4_z_10p r 4 h19 h20 h21 h22 h23)
    (cut1_0_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_10_z_up r 4 0 h30 h31 h32 h33 h34)
    (cut0_4_z_10p r 1 h35 h36 h37 h38 h39)
    (cut0_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut0_10_z_up r 1 0 h46 h47 h48 h49 h50)
    (cut10_4_z_up r 0 10)
    (cut10_1_z_up r 0 4)
    (cut10_0_z_up r 0 1)

theorem seed15329 (r : Model) : Yes (asgn r) (seeds 15329) :=
  moveClause r 15329 (sparseMask 0xff0218021a021c021e02200222025e02600262026402660278027a027c027e028003260328032a032c032e0330036c036e03700372037403860388038a038c038e053e0540054205440546055a055c055e0560056205900592059405960598063406360638063a063c064c064e065006520654067c067e06800682068409e30a8b0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq304 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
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
  let h19 := pos h (eq672 r) rfl
  let h20 := pos h (eq673 r) rfl
  let h21 := pos h (eq674 r) rfl
  let h22 := pos h (eq675 r) rfl
  let h23 := pos h (eq676 r) rfl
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
  let h35 := pos h (eq686 r) rfl
  let h36 := pos h (eq687 r) rfl
  let h37 := pos h (eq688 r) rfl
  let h38 := pos h (eq689 r) rfl
  let h39 := pos h (eq690 r) rfl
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
  let h51 := pos h (eq713 r) rfl
  let h52 := pos h (eq714 r) rfl
  let h53 := pos h (eq715 r) rfl
  let h54 := pos h (eq716 r) rfl
  let h55 := pos h (eq717 r) rfl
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
  fourTest r.q 4 1 2 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_5_up r 1 h9 h10 h11 h12 h13)
    (cut4_5_z_up r 5 2 h14 h15 h16 h17 h18)
    (cut1_4_z_5p r 4 h19 h20 h21 h22 h23)
    (cut1_2_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_5_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_5p r 1 h35 h36 h37 h38 h39)
    (cut2_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut2_5_z_up r 1 2 h46 h47 h48 h49 h50)
    (cut5_4_z_up r 2 5 h51 h52 h53 h54 h55)
    (cut5_1_z_up r 2 4 h56 h57 h58 h59 h60)
    (cut5_2_z_up r 2 1 h61 h62 h63 h64 h65)

theorem seed15330 (r : Model) : Yes (asgn r) (seeds 15330) :=
  moveClause r 15330 (sparseMask 0x1030218021a021c021e02200222025c0260026202640266029202940296029803260328032a032c032e0330036a036e03700372037403a003a203a403a6053c05400542054405460558055c055e0560056205aa05ac05ae05b00710071207140716071807260728072a072c072e0752075407560758075a09e30a970b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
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
  let h19 := pos h (eq671 r) rfl
  let h20 := pos h (eq673 r) rfl
  let h21 := pos h (eq674 r) rfl
  let h22 := pos h (eq675 r) rfl
  let h23 := pos h (eq676 r) rfl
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
  let h35 := pos h (eq685 r) rfl
  let h36 := pos h (eq687 r) rfl
  let h37 := pos h (eq688 r) rfl
  let h38 := pos h (eq689 r) rfl
  let h39 := pos h (eq690 r) rfl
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
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  let h55 := pos h (eq330 r) rfl
  let h56 := pos h (eq331 r) rfl
  let h57 := pos h (eq332 r) rfl
  let h58 := pos h (eq333 r) rfl
  let h59 := pos h (eq465 r) rfl
  let h60 := pos h (eq466 r) rfl
  let h61 := pos h (eq467 r) rfl
  let h62 := pos h (eq468 r) rfl
  fourTest r.q 4 1 2 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_6_up r 1 h9 h10 h11 h12 h13)
    (cut4_6_z_up r 6 2 h14 h15 h16 h17 h18)
    (cut1_4_z_6p r 4 h19 h20 h21 h22 h23)
    (cut1_2_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_6_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_6p r 1 h35 h36 h37 h38 h39)
    (cut2_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut2_6_z_up r 1 2 h46 h47 h48 h49 h50)
    (cut6_4_z_up r 2 6 h51 h52 h53 h54)
    (cut6_1_z_up r 2 4 h55 h56 h57 h58)
    (cut6_2_z_up r 2 1 h59 h60 h61 h62)

theorem seed15331 (r : Model) : Yes (asgn r) (seeds 15331) :=
  moveClause r 15331 (sparseMask 0x1070218021a021c021e02200222025c025e02620264026602aa02ac02ae03260328032a032c032e0330036a036c03700372037403b803ba03bc053c053e0542054405460558055a055e0560056205c205c405c607d607d807da07dc07de07ea07ec07ee07f007f20812081408160818081a09e30aa10b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq438 r) rfl
  let h10 := pos h (eq439 r) rfl
  let h11 := pos h (eq441 r) rfl
  let h12 := pos h (eq442 r) rfl
  let h13 := pos h (eq443 r) rfl
  let h14 := pos h (eq1034 r) rfl
  let h15 := pos h (eq1035 r) rfl
  let h16 := pos h (eq1036 r) rfl
  let h17 := pos h (eq1037 r) rfl
  let h18 := pos h (eq1038 r) rfl
  let h19 := pos h (eq671 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq674 r) rfl
  let h22 := pos h (eq675 r) rfl
  let h23 := pos h (eq676 r) rfl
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
  let h35 := pos h (eq685 r) rfl
  let h36 := pos h (eq686 r) rfl
  let h37 := pos h (eq688 r) rfl
  let h38 := pos h (eq689 r) rfl
  let h39 := pos h (eq690 r) rfl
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
  let h51 := pos h (eq738 r) rfl
  let h52 := pos h (eq739 r) rfl
  let h53 := pos h (eq740 r) rfl
  let h54 := pos h (eq342 r) rfl
  let h55 := pos h (eq343 r) rfl
  let h56 := pos h (eq344 r) rfl
  let h57 := pos h (eq477 r) rfl
  let h58 := pos h (eq478 r) rfl
  let h59 := pos h (eq479 r) rfl
  fourTest r.q 4 1 2 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_7_up r 1 h9 h10 h11 h12 h13)
    (cut4_7_z_up r 7 2 h14 h15 h16 h17 h18)
    (cut1_4_z_7p r 4 h19 h20 h21 h22 h23)
    (cut1_2_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_7_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_7p r 1 h35 h36 h37 h38 h39)
    (cut2_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut2_7_z_up r 1 2 h46 h47 h48 h49 h50)
    (cut7_4_z_up r 2 7 h51 h52 h53)
    (cut7_1_z_up r 2 4 h54 h55 h56)
    (cut7_2_z_up r 2 1 h57 h58 h59)

theorem seed15332 (r : Model) : Yes (asgn r) (seeds 15332) :=
  moveClause r 15332 (sparseMask 0x10f0218021a021c021e02200222025c025e02600262026602d403260328032a032c032e0330036a036c036e0370037403e2053c053e0540054205460558055a055c055e056205ec0918091a091c091e092009260928092a092c092e0942094409460948094a09e30aaf0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq306 r) rfl
  let h8 := pos h (eq308 r) rfl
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
  let h19 := pos h (eq671 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq673 r) rfl
  let h22 := pos h (eq674 r) rfl
  let h23 := pos h (eq676 r) rfl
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
  let h35 := pos h (eq685 r) rfl
  let h36 := pos h (eq686 r) rfl
  let h37 := pos h (eq687 r) rfl
  let h38 := pos h (eq688 r) rfl
  let h39 := pos h (eq690 r) rfl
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
  let h51 := pos h (eq759 r) rfl
  let h52 := pos h (eq363 r) rfl
  let h53 := pos h (eq498 r) rfl
  fourTest r.q 4 1 2 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_9_up r 1 h9 h10 h11 h12 h13)
    (cut4_9_z_up r 9 2 h14 h15 h16 h17 h18)
    (cut1_4_z_9p r 4 h19 h20 h21 h22 h23)
    (cut1_2_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_9_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_9p r 1 h35 h36 h37 h38 h39)
    (cut2_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut2_9_z_up r 1 2 h46 h47 h48 h49 h50)
    (cut9_4_z_up r 2 9 h51)
    (cut9_1_z_up r 2 4 h52)
    (cut9_2_z_up r 2 1 h53)

theorem seed15333 (r : Model) : Yes (asgn r) (seeds 15333) :=
  moveClause r 15333 (sparseMask 0x1130218021a021c021e02200222025c025e02600262026403260328032a032c032e0330036a036c036e03700372053c053e0540054205440558055a055c055e05600988098a098c098e0990099409960998099a099c09ac09ae09b009b209b409e30ab30b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1267 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq306 r) rfl
  let h8 := pos h (eq307 r) rfl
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
  let h19 := pos h (eq671 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq673 r) rfl
  let h22 := pos h (eq674 r) rfl
  let h23 := pos h (eq675 r) rfl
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
  let h35 := pos h (eq685 r) rfl
  let h36 := pos h (eq686 r) rfl
  let h37 := pos h (eq687 r) rfl
  let h38 := pos h (eq688 r) rfl
  let h39 := pos h (eq689 r) rfl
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
  fourTest r.q 4 1 2 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_2_10_up r 1 h9 h10 h11 h12 h13)
    (cut4_10_z_up r 10 2 h14 h15 h16 h17 h18)
    (cut1_4_z_10p r 4 h19 h20 h21 h22 h23)
    (cut1_2_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_10_z_up r 4 2 h30 h31 h32 h33 h34)
    (cut2_4_z_10p r 1 h35 h36 h37 h38 h39)
    (cut2_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut2_10_z_up r 1 2 h46 h47 h48 h49 h50)
    (cut10_4_z_up r 2 10)
    (cut10_1_z_up r 2 4)
    (cut10_2_z_up r 2 1)

theorem seed15334 (r : Model) : Yes (asgn r) (seeds 15334) :=
  moveClause r 15334 (sparseMask 0xff023a023c023e024002420244025e02600262026402660278027a027c027e0280043404360438043a043c043e047404760478047a047c048e0490049204940496053e054005420544054605760578057a057c057e05900592059405960598063406360638063a063c066406660668066a066c067c067e06800682068409f90aed0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := pos h (eq304 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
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
  let h19 := pos h (eq672 r) rfl
  let h20 := pos h (eq673 r) rfl
  let h21 := pos h (eq674 r) rfl
  let h22 := pos h (eq675 r) rfl
  let h23 := pos h (eq676 r) rfl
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
  let h35 := pos h (eq700 r) rfl
  let h36 := pos h (eq701 r) rfl
  let h37 := pos h (eq702 r) rfl
  let h38 := pos h (eq703 r) rfl
  let h39 := pos h (eq704 r) rfl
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
  let h51 := pos h (eq713 r) rfl
  let h52 := pos h (eq714 r) rfl
  let h53 := pos h (eq715 r) rfl
  let h54 := pos h (eq716 r) rfl
  let h55 := pos h (eq717 r) rfl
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
  fourTest r.q 4 1 3 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_5_up r 1 h9 h10 h11 h12 h13)
    (cut4_5_z_up r 5 3 h14 h15 h16 h17 h18)
    (cut1_4_z_5p r 4 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_5_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_5p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut3_5_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut5_4_z_up r 3 5 h51 h52 h53 h54 h55)
    (cut5_1_z_up r 3 4 h56 h57 h58 h59 h60)
    (cut5_3_z_up r 3 1 h61 h62 h63 h64 h65)

theorem seed15335 (r : Model) : Yes (asgn r) (seeds 15335) :=
  moveClause r 15335 (sparseMask 0x103023a023c023e024002420244025c02600262026402660292029402960298043404360438043a043c043e047204760478047a047c04a804aa04ac04ae053c054005420544054605740578057a057c057e05aa05ac05ae05b007100712071407160718073c073e0740074207440752075407560758075a09f90af90b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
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
  let h19 := pos h (eq671 r) rfl
  let h20 := pos h (eq673 r) rfl
  let h21 := pos h (eq674 r) rfl
  let h22 := pos h (eq675 r) rfl
  let h23 := pos h (eq676 r) rfl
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
  let h35 := pos h (eq699 r) rfl
  let h36 := pos h (eq701 r) rfl
  let h37 := pos h (eq702 r) rfl
  let h38 := pos h (eq703 r) rfl
  let h39 := pos h (eq704 r) rfl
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
  let h51 := pos h (eq726 r) rfl
  let h52 := pos h (eq727 r) rfl
  let h53 := pos h (eq728 r) rfl
  let h54 := pos h (eq729 r) rfl
  let h55 := pos h (eq330 r) rfl
  let h56 := pos h (eq331 r) rfl
  let h57 := pos h (eq332 r) rfl
  let h58 := pos h (eq333 r) rfl
  let h59 := pos h (eq597 r) rfl
  let h60 := pos h (eq598 r) rfl
  let h61 := pos h (eq599 r) rfl
  let h62 := pos h (eq600 r) rfl
  fourTest r.q 4 1 3 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_6_up r 1 h9 h10 h11 h12 h13)
    (cut4_6_z_up r 6 3 h14 h15 h16 h17 h18)
    (cut1_4_z_6p r 4 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_6_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_6p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut3_6_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut6_4_z_up r 3 6 h51 h52 h53 h54)
    (cut6_1_z_up r 3 4 h55 h56 h57 h58)
    (cut6_3_z_up r 3 1 h59 h60 h61 h62)

theorem seed15336 (r : Model) : Yes (asgn r) (seeds 15336) :=
  moveClause r 15336 (sparseMask 0x107023a023c023e024002420244025c025e02620264026602aa02ac02ae043404360438043a043c043e047204740478047a047c04c004c204c4053c053e05420544054605740576057a057c057e05c205c405c607d607d807da07dc07de07fe08000802080408060812081408160818081a09f90b030b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1411 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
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
  let h19 := pos h (eq671 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq674 r) rfl
  let h22 := pos h (eq675 r) rfl
  let h23 := pos h (eq676 r) rfl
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
  let h35 := pos h (eq699 r) rfl
  let h36 := pos h (eq700 r) rfl
  let h37 := pos h (eq702 r) rfl
  let h38 := pos h (eq703 r) rfl
  let h39 := pos h (eq704 r) rfl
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
  let h51 := pos h (eq738 r) rfl
  let h52 := pos h (eq739 r) rfl
  let h53 := pos h (eq740 r) rfl
  let h54 := pos h (eq342 r) rfl
  let h55 := pos h (eq343 r) rfl
  let h56 := pos h (eq344 r) rfl
  let h57 := pos h (eq609 r) rfl
  let h58 := pos h (eq610 r) rfl
  let h59 := pos h (eq611 r) rfl
  fourTest r.q 4 1 3 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_7_up r 1 h9 h10 h11 h12 h13)
    (cut4_7_z_up r 7 3 h14 h15 h16 h17 h18)
    (cut1_4_z_7p r 4 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_7_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_7p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut3_7_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut7_4_z_up r 3 7 h51 h52 h53)
    (cut7_1_z_up r 3 4 h54 h55 h56)
    (cut7_3_z_up r 3 1 h57 h58 h59)

theorem seed15337 (r : Model) : Yes (asgn r) (seeds 15337) :=
  moveClause r 15337 (sparseMask 0x10f023a023c023e024002420244025c025e02600262026602d4043404360438043a043c043e0472047404760478047c04ea053c053e054005420546057405760578057a057e05ec0918091a091c091e0920093409360938093a093c0942094409460948094a09f90b110b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq306 r) rfl
  let h8 := pos h (eq308 r) rfl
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
  let h19 := pos h (eq671 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq673 r) rfl
  let h22 := pos h (eq674 r) rfl
  let h23 := pos h (eq676 r) rfl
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
  let h35 := pos h (eq699 r) rfl
  let h36 := pos h (eq700 r) rfl
  let h37 := pos h (eq701 r) rfl
  let h38 := pos h (eq702 r) rfl
  let h39 := pos h (eq704 r) rfl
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
  let h51 := pos h (eq759 r) rfl
  let h52 := pos h (eq363 r) rfl
  let h53 := pos h (eq630 r) rfl
  fourTest r.q 4 1 3 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_9_up r 1 h9 h10 h11 h12 h13)
    (cut4_9_z_up r 9 3 h14 h15 h16 h17 h18)
    (cut1_4_z_9p r 4 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_9_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_9p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut3_9_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut9_4_z_up r 3 9 h51)
    (cut9_1_z_up r 3 4 h52)
    (cut9_3_z_up r 3 1 h53)

theorem seed15338 (r : Model) : Yes (asgn r) (seeds 15338) :=
  moveClause r 15338 (sparseMask 0x113023a023c023e024002420244025c025e026002620264043404360438043a043c043e0472047404760478047a053c053e054005420544057405760578057a057c0988098a098c098e099009a009a209a409a609a809ac09ae09b009b209b409f90b150b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq306 r) rfl
  let h8 := pos h (eq307 r) rfl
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
  let h19 := pos h (eq671 r) rfl
  let h20 := pos h (eq672 r) rfl
  let h21 := pos h (eq673 r) rfl
  let h22 := pos h (eq674 r) rfl
  let h23 := pos h (eq675 r) rfl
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
  let h35 := pos h (eq699 r) rfl
  let h36 := pos h (eq700 r) rfl
  let h37 := pos h (eq701 r) rfl
  let h38 := pos h (eq702 r) rfl
  let h39 := pos h (eq703 r) rfl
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
  fourTest r.q 4 1 3 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_3_10_up r 1 h9 h10 h11 h12 h13)
    (cut4_10_z_up r 10 3 h14 h15 h16 h17 h18)
    (cut1_4_z_10p r 4 h19 h20 h21 h22 h23)
    (cut1_3_z_up r 4 1 h24 h25 h26 h27 h28 h29)
    (cut1_10_z_up r 4 3 h30 h31 h32 h33 h34)
    (cut3_4_z_10p r 1 h35 h36 h37 h38 h39)
    (cut3_1_z_up r 1 4 h40 h41 h42 h43 h44 h45)
    (cut3_10_z_up r 1 3 h46 h47 h48 h49 h50)
    (cut10_4_z_up r 3 10)
    (cut10_1_z_up r 3 4)
    (cut10_3_z_up r 3 1)

theorem seed15339 (r : Model) : Yes (asgn r) (seeds 15339) :=
  moveClause r 15339 (sparseMask 0x10b025c025e0260026402660278027a027c027e028002c002c2053c053e054005440546059005920596059805d805da063406360638063a063c067c067e0682068406be06c008650888088a088c088e08be08c008c208c408ce08d008d208d40a1d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq831 r) rfl
  let h10 := pos h (eq832 r) rfl
  let h11 := pos h (eq834 r) rfl
  let h12 := pos h (eq835 r) rfl
  let h13 := pos h (eq1120 r) rfl
  let h14 := pos h (eq1121 r) rfl
  let h15 := pos h (eq1122 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq672 r) rfl
  let h19 := pos h (eq673 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1093 r) rfl
  let h28 := pos h (eq1094 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq713 r) rfl
  let h32 := pos h (eq714 r) rfl
  let h33 := pos h (eq716 r) rfl
  let h34 := pos h (eq717 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq749 r) rfl
  let h45 := pos h (eq750 r) rfl
  let h46 := pos h (eq353 r) rfl
  let h47 := pos h (eq354 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 4 1 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_5_8_up r 1 h9 h10 h11 h12)
    (cut4_8_z_5p r 8 h13 h14 h15 h16)
    (cut1_4_z_8p r 4 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_8_z_5p r 4 h27 h28 h29 h30)
    (cut5_4_z_8p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 4 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 1 5 h40 h41 h42 h43)
    (cut8_4_z_up r 5 8 h44 h45)
    (cut8_1_z_up r 5 4 h46 h47)
    (cut8_5_z_up r 5 1 h48 h49)

theorem seed15340 (r : Model) : Yes (asgn r) (seeds 15340) :=
  moveClause r 15340 (sparseMask 0x113025c025e0260026202640278027a027c027e0280053c053e0540054205440590059205940596063406360638063a063c067c067e068006820971098a098c098e099009ae09b009b209b409b809ba09bc09be0a1d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1296 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq306 r) rfl
  let h8 := pos h (eq307 r) rfl
  let h9 := pos h (eq831 r) rfl
  let h10 := pos h (eq832 r) rfl
  let h11 := pos h (eq833 r) rfl
  let h12 := pos h (eq834 r) rfl
  let h13 := pos h (eq1240 r) rfl
  let h14 := pos h (eq1241 r) rfl
  let h15 := pos h (eq1242 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq672 r) rfl
  let h19 := pos h (eq673 r) rfl
  let h20 := pos h (eq674 r) rfl
  let h21 := pos h (eq675 r) rfl
  let h22 := pos h (eq795 r) rfl
  let h23 := pos h (eq796 r) rfl
  let h24 := pos h (eq797 r) rfl
  let h25 := pos h (eq798 r) rfl
  let h26 := pos h (eq799 r) rfl
  let h27 := pos h (eq1222 r) rfl
  let h28 := pos h (eq1223 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq713 r) rfl
  let h32 := pos h (eq714 r) rfl
  let h33 := pos h (eq715 r) rfl
  let h34 := pos h (eq716 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq321 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 4 1 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_5_10_up r 1 h9 h10 h11 h12)
    (cut4_10_z_5p r 10 h13 h14 h15 h16)
    (cut1_4_z_10p r 4 h17 h18 h19 h20 h21)
    (cut1_5_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_10_z_5p r 4 h27 h28 h29 h30)
    (cut5_4_z_10p r 1 h31 h32 h33 h34)
    (cut5_1_z_up r 1 4 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 1 5 h40 h41 h42 h43)
    (cut10_4_z_up r 5 10)
    (cut10_1_z_up r 5 4)
    (cut10_5_z_up r 5 1)

theorem seed15341 (r : Model) : Yes (asgn r) (seeds 15341) :=
  moveClause r 15341 (sparseMask 0xff025e0260026202640266027a027c027e02800292029402960298053e0540054205440546059205940596059805aa05ac05ae05b0060906360638063a063c067e068006820684069406960698069a07100712071407160718075407560758075a0768076a076c076e0a2b0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq304 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq939 r) rfl
  let h10 := pos h (eq940 r) rfl
  let h11 := pos h (eq941 r) rfl
  let h12 := pos h (eq942 r) rfl
  let h13 := pos h (eq832 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq672 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq796 r) rfl
  let h28 := pos h (eq797 r) rfl
  let h29 := pos h (eq798 r) rfl
  let h30 := pos h (eq799 r) rfl
  let h31 := pos h (eq726 r) rfl
  let h32 := pos h (eq727 r) rfl
  let h33 := pos h (eq728 r) rfl
  let h34 := pos h (eq729 r) rfl
  let h35 := pos h (eq330 r) rfl
  let h36 := pos h (eq331 r) rfl
  let h37 := pos h (eq332 r) rfl
  let h38 := pos h (eq333 r) rfl
  let h39 := pos h (eq843 r) rfl
  let h40 := pos h (eq844 r) rfl
  let h41 := pos h (eq845 r) rfl
  let h42 := pos h (eq846 r) rfl
  let h43 := pos h (eq714 r) rfl
  let h44 := pos h (eq715 r) rfl
  let h45 := pos h (eq716 r) rfl
  let h46 := pos h (eq717 r) rfl
  let h47 := pos h (eq318 r) rfl
  let h48 := pos h (eq319 r) rfl
  let h49 := pos h (eq320 r) rfl
  let h50 := pos h (eq321 r) rfl
  let h51 := pos h (eq949 r) rfl
  let h52 := pos h (eq950 r) rfl
  let h53 := pos h (eq951 r) rfl
  let h54 := pos h (eq952 r) rfl
  fourTest r.q 4 1 6 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_1_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_6_5_up r 1 h9 h10 h11 h12)
    (cut4_5_z_6p r 5 h13 h14 h15 h16)
    (cut1_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_5_z_6p r 4 h27 h28 h29 h30)
    (cut6_4_z_up r 1 5 h31 h32 h33 h34)
    (cut6_1_z_up r 1 4 h35 h36 h37 h38)
    (cut6_5_z_up r 1 6 h39 h40 h41 h42)
    (cut5_4_6_up r 5 h43 h44 h45 h46)
    (cut5_1_6_up r 4 h47 h48 h49 h50)
    (cut5_6_z_up r 6 1 h51 h52 h53 h54)

theorem seed15342 (r : Model) : Yes (asgn r) (seeds 15342) :=
  moveClause r 15342 (sparseMask 0x107025c025e026202640266029202940296029802aa02ac02ae053c053e05420544054605ac05ae05b005c205c405c607100712071407160718075207560758075a077c077e078007b507d607da07dc07de081208160818081a0838083a083c0a2b0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq938 r) rfl
  let h10 := pos h (eq940 r) rfl
  let h11 := pos h (eq941 r) rfl
  let h12 := pos h (eq942 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1036 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq672 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq1004 r) rfl
  let h28 := pos h (eq1006 r) rfl
  let h29 := pos h (eq1007 r) rfl
  let h30 := pos h (eq1008 r) rfl
  let h31 := pos h (eq727 r) rfl
  let h32 := pos h (eq728 r) rfl
  let h33 := pos h (eq729 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq333 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq738 r) rfl
  let h42 := pos h (eq739 r) rfl
  let h43 := pos h (eq740 r) rfl
  let h44 := pos h (eq342 r) rfl
  let h45 := pos h (eq343 r) rfl
  let h46 := pos h (eq344 r) rfl
  let h47 := pos h (eq959 r) rfl
  let h48 := pos h (eq960 r) rfl
  let h49 := pos h (eq961 r) rfl
  fourTest r.q 4 1 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_6_7_up r 1 h9 h10 h11 h12)
    (cut4_7_z_6p r 7 h13 h14 h15 h16)
    (cut1_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_7_z_6p r 4 h27 h28 h29 h30)
    (cut6_4_z_7p r 1 h31 h32 h33)
    (cut6_1_z_up r 1 4 h34 h35 h36 h37)
    (cut6_7_z_up r 1 6 h38 h39 h40)
    (cut7_4_z_up r 6 7 h41 h42 h43)
    (cut7_1_z_up r 6 4 h44 h45 h46)
    (cut7_6_z_up r 6 1 h47 h48 h49)

theorem seed15343 (r : Model) : Yes (asgn r) (seeds 15343) :=
  moveClause r 15343 (sparseMask 0x10b025c025e026002640266029202940296029802c002c2053c053e05400544054605aa05ae05b005d805da07100712071407160718075207540758075a078e079008690886088a088c088e08bc08c008c208c408de08e008e20a2b0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq938 r) rfl
  let h10 := pos h (eq939 r) rfl
  let h11 := pos h (eq941 r) rfl
  let h12 := pos h (eq942 r) rfl
  let h13 := pos h (eq1119 r) rfl
  let h14 := pos h (eq1121 r) rfl
  let h15 := pos h (eq1122 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq672 r) rfl
  let h19 := pos h (eq673 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1094 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq726 r) rfl
  let h32 := pos h (eq728 r) rfl
  let h33 := pos h (eq729 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq333 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq749 r) rfl
  let h42 := pos h (eq750 r) rfl
  let h43 := pos h (eq353 r) rfl
  let h44 := pos h (eq354 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 4 1 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_6_8_up r 1 h9 h10 h11 h12)
    (cut4_8_z_6p r 8 h13 h14 h15 h16)
    (cut1_4_z_8p r 4 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_8_z_6p r 4 h27 h28 h29 h30)
    (cut6_4_z_8p r 1 h31 h32 h33)
    (cut6_1_z_up r 1 4 h34 h35 h36 h37)
    (cut6_8_z_up r 1 6 h38 h39 h40)
    (cut8_4_z_up r 6 8 h41 h42)
    (cut8_1_z_up r 6 4 h43 h44)
    (cut8_6_z_up r 6 1 h45 h46)

theorem seed15344 (r : Model) : Yes (asgn r) (seeds 15344) :=
  moveClause r 15344 (sparseMask 0x113025c025e0260026202640292029402960298053c053e05400542054405aa05ac05ae07100712071407160718075207540756075809750988098c098e099009ac09b009b209b409c209c409c60a2b0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1303 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq306 r) rfl
  let h8 := pos h (eq307 r) rfl
  let h9 := pos h (eq938 r) rfl
  let h10 := pos h (eq939 r) rfl
  let h11 := pos h (eq940 r) rfl
  let h12 := pos h (eq941 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1241 r) rfl
  let h15 := pos h (eq1242 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq672 r) rfl
  let h19 := pos h (eq673 r) rfl
  let h20 := pos h (eq674 r) rfl
  let h21 := pos h (eq675 r) rfl
  let h22 := pos h (eq905 r) rfl
  let h23 := pos h (eq906 r) rfl
  let h24 := pos h (eq907 r) rfl
  let h25 := pos h (eq908 r) rfl
  let h26 := pos h (eq909 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1223 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq726 r) rfl
  let h32 := pos h (eq727 r) rfl
  let h33 := pos h (eq728 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq333 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 4 1 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_6_10_up r 1 h9 h10 h11 h12)
    (cut4_10_z_6p r 10 h13 h14 h15 h16)
    (cut1_4_z_10p r 4 h17 h18 h19 h20 h21)
    (cut1_6_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_10_z_6p r 4 h27 h28 h29 h30)
    (cut6_4_z_10p r 1 h31 h32 h33)
    (cut6_1_z_up r 1 4 h34 h35 h36 h37)
    (cut6_10_z_up r 1 6 h38 h39 h40)
    (cut10_4_z_up r 6 10)
    (cut10_1_z_up r 6 4)
    (cut10_6_z_up r 6 1)

theorem seed15345 (r : Model) : Yes (asgn r) (seeds 15345) :=
  moveClause r 15345 (sparseMask 0xff025e02600262026402660278027c027e028002aa02ac02ae053e0540054205440546059005940596059805c205c405c6060f06340638063a063c067c06800682068406aa06ac06ae07d607d807da07dc07de081408160818081a08260828082a082c0a370b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq304 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1035 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1037 r) rfl
  let h12 := pos h (eq1038 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq833 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq672 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq795 r) rfl
  let h28 := pos h (eq797 r) rfl
  let h29 := pos h (eq798 r) rfl
  let h30 := pos h (eq799 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq740 r) rfl
  let h34 := pos h (eq342 r) rfl
  let h35 := pos h (eq343 r) rfl
  let h36 := pos h (eq344 r) rfl
  let h37 := pos h (eq854 r) rfl
  let h38 := pos h (eq855 r) rfl
  let h39 := pos h (eq856 r) rfl
  let h40 := pos h (eq713 r) rfl
  let h41 := pos h (eq715 r) rfl
  let h42 := pos h (eq716 r) rfl
  let h43 := pos h (eq717 r) rfl
  let h44 := pos h (eq317 r) rfl
  let h45 := pos h (eq319 r) rfl
  let h46 := pos h (eq320 r) rfl
  let h47 := pos h (eq321 r) rfl
  let h48 := pos h (eq1044 r) rfl
  let h49 := pos h (eq1045 r) rfl
  let h50 := pos h (eq1046 r) rfl
  let h51 := pos h (eq1047 r) rfl
  fourTest r.q 4 1 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_1_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_5_up r 1 h9 h10 h11 h12)
    (cut4_5_z_7p r 5 h13 h14 h15 h16)
    (cut1_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_5_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_up r 1 5 h31 h32 h33)
    (cut7_1_z_up r 1 4 h34 h35 h36)
    (cut7_5_z_up r 1 7 h37 h38 h39)
    (cut5_4_7_up r 5 h40 h41 h42 h43)
    (cut5_1_7_up r 4 h44 h45 h46 h47)
    (cut5_7_z_up r 7 1 h48 h49 h50 h51)

theorem seed15346 (r : Model) : Yes (asgn r) (seeds 15346) :=
  moveClause r 15346 (sparseMask 0x103025c026002620264026602940296029802aa02ac02ae053c054005420544054605ac05ae05b005c205c405c606ed0710071407160718075207560758075a077c077e078007d607d807da07dc07de081208160818081a0838083a083c0a370b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1034 r) rfl
  let h10 := pos h (eq1036 r) rfl
  let h11 := pos h (eq1037 r) rfl
  let h12 := pos h (eq1038 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq940 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq905 r) rfl
  let h28 := pos h (eq907 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq909 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq740 r) rfl
  let h34 := pos h (eq342 r) rfl
  let h35 := pos h (eq343 r) rfl
  let h36 := pos h (eq344 r) rfl
  let h37 := pos h (eq959 r) rfl
  let h38 := pos h (eq960 r) rfl
  let h39 := pos h (eq961 r) rfl
  let h40 := pos h (eq727 r) rfl
  let h41 := pos h (eq728 r) rfl
  let h42 := pos h (eq729 r) rfl
  let h43 := pos h (eq331 r) rfl
  let h44 := pos h (eq332 r) rfl
  let h45 := pos h (eq333 r) rfl
  let h46 := pos h (eq1053 r) rfl
  let h47 := pos h (eq1054 r) rfl
  let h48 := pos h (eq1055 r) rfl
  fourTest r.q 4 1 7 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_1_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_6_up r 1 h9 h10 h11 h12)
    (cut4_6_z_7p r 6 h13 h14 h15 h16)
    (cut1_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_6_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_up r 1 6 h31 h32 h33)
    (cut7_1_z_up r 1 4 h34 h35 h36)
    (cut7_6_z_up r 1 7 h37 h38 h39)
    (cut6_4_7_up r 6 h40 h41 h42)
    (cut6_1_7_up r 4 h43 h44 h45)
    (cut6_7_z_up r 7 1 h46 h47 h48)

theorem seed15347 (r : Model) : Yes (asgn r) (seeds 15347) :=
  moveClause r 15347 (sparseMask 0x10b025c025e02600264026602aa02ac02ae02c002c2053c053e05400544054605c405c605d805da07d607d807da07dc07de081208140818081a0848084a086d08860888088c088e08bc08be08c208c408ec08ee0a370b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1034 r) rfl
  let h10 := pos h (eq1035 r) rfl
  let h11 := pos h (eq1037 r) rfl
  let h12 := pos h (eq1038 r) rfl
  let h13 := pos h (eq1119 r) rfl
  let h14 := pos h (eq1120 r) rfl
  let h15 := pos h (eq1122 r) rfl
  let h16 := pos h (eq1123 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq672 r) rfl
  let h19 := pos h (eq673 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1095 r) rfl
  let h30 := pos h (eq1096 r) rfl
  let h31 := pos h (eq739 r) rfl
  let h32 := pos h (eq740 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq749 r) rfl
  let h39 := pos h (eq750 r) rfl
  let h40 := pos h (eq353 r) rfl
  let h41 := pos h (eq354 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 4 1 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_8_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_8_up r 1 h9 h10 h11 h12)
    (cut4_8_z_7p r 8 h13 h14 h15 h16)
    (cut1_4_z_8p r 4 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_8_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_8p r 1 h31 h32)
    (cut7_1_z_up r 1 4 h33 h34 h35)
    (cut7_8_z_up r 1 7 h36 h37)
    (cut8_4_z_up r 7 8 h38 h39)
    (cut8_1_z_up r 7 4 h40 h41)
    (cut8_7_z_up r 7 1 h42 h43)

theorem seed15348 (r : Model) : Yes (asgn r) (seeds 15348) :=
  moveClause r 15348 (sparseMask 0x10f025c025e02600262026602aa02ac02ae02d4053c053e05400542054605c205c605ec07d607d807da07dc07de081208140816081a085609050918091a091e0920094209440948094a096609680a370b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq306 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1034 r) rfl
  let h10 := pos h (eq1035 r) rfl
  let h11 := pos h (eq1036 r) rfl
  let h12 := pos h (eq1038 r) rfl
  let h13 := pos h (eq1186 r) rfl
  let h14 := pos h (eq1187 r) rfl
  let h15 := pos h (eq1189 r) rfl
  let h16 := pos h (eq1190 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq672 r) rfl
  let h19 := pos h (eq673 r) rfl
  let h20 := pos h (eq674 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq1165 r) rfl
  let h28 := pos h (eq1166 r) rfl
  let h29 := pos h (eq1168 r) rfl
  let h30 := pos h (eq1169 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq740 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq759 r) rfl
  let h39 := pos h (eq363 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 4 1 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_9_up r 1 h9 h10 h11 h12)
    (cut4_9_z_7p r 9 h13 h14 h15 h16)
    (cut1_4_z_9p r 4 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_9_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_9p r 1 h31 h32)
    (cut7_1_z_up r 1 4 h33 h34 h35)
    (cut7_9_z_up r 1 7 h36 h37)
    (cut9_4_z_up r 7 9 h38)
    (cut9_1_z_up r 7 4 h39)
    (cut9_7_z_up r 7 1 h40)

theorem seed15349 (r : Model) : Yes (asgn r) (seeds 15349) :=
  moveClause r 15349 (sparseMask 0x113025c025e02600262026402aa02ac02ae053c053e05400542054405c205c407d607d807da07dc07de081208140816081809790988098a098e099009ac09ae09b209b409ca09cc0a370b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1309 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq306 r) rfl
  let h8 := pos h (eq307 r) rfl
  let h9 := pos h (eq1034 r) rfl
  let h10 := pos h (eq1035 r) rfl
  let h11 := pos h (eq1036 r) rfl
  let h12 := pos h (eq1037 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1242 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq672 r) rfl
  let h19 := pos h (eq673 r) rfl
  let h20 := pos h (eq674 r) rfl
  let h21 := pos h (eq675 r) rfl
  let h22 := pos h (eq1004 r) rfl
  let h23 := pos h (eq1005 r) rfl
  let h24 := pos h (eq1006 r) rfl
  let h25 := pos h (eq1007 r) rfl
  let h26 := pos h (eq1008 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1222 r) rfl
  let h29 := pos h (eq1224 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq738 r) rfl
  let h32 := pos h (eq739 r) rfl
  let h33 := pos h (eq342 r) rfl
  let h34 := pos h (eq343 r) rfl
  let h35 := pos h (eq344 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 4 1 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_7_10_up r 1 h9 h10 h11 h12)
    (cut4_10_z_7p r 10 h13 h14 h15 h16)
    (cut1_4_z_10p r 4 h17 h18 h19 h20 h21)
    (cut1_7_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_10_z_7p r 4 h27 h28 h29 h30)
    (cut7_4_z_10p r 1 h31 h32)
    (cut7_1_z_up r 1 4 h33 h34 h35)
    (cut7_10_z_up r 1 7 h36 h37)
    (cut10_4_z_up r 7 10)
    (cut10_1_z_up r 7 4)
    (cut10_7_z_up r 7 1)

theorem seed15350 (r : Model) : Yes (asgn r) (seeds 15350) :=
  moveClause r 15350 (sparseMask 0xff025e02600262026402660278027a027e028002c002c2053e0540054205440546059005920596059805d805da061506340636063a063c067c067e0682068406be06c008860888088a088c088e08be08c008c208c408ce08d008d208d40a410b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq304 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1120 r) rfl
  let h10 := pos h (eq1121 r) rfl
  let h11 := pos h (eq1122 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq834 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq672 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq795 r) rfl
  let h28 := pos h (eq796 r) rfl
  let h29 := pos h (eq798 r) rfl
  let h30 := pos h (eq799 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq750 r) rfl
  let h33 := pos h (eq353 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq713 r) rfl
  let h38 := pos h (eq714 r) rfl
  let h39 := pos h (eq716 r) rfl
  let h40 := pos h (eq717 r) rfl
  let h41 := pos h (eq317 r) rfl
  let h42 := pos h (eq318 r) rfl
  let h43 := pos h (eq320 r) rfl
  let h44 := pos h (eq321 r) rfl
  let h45 := pos h (eq1128 r) rfl
  let h46 := pos h (eq1129 r) rfl
  let h47 := pos h (eq1130 r) rfl
  let h48 := pos h (eq1131 r) rfl
  fourTest r.q 4 1 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_1_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_5_up r 1 h9 h10 h11 h12)
    (cut4_5_z_8p r 5 h13 h14 h15 h16)
    (cut1_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_5_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_up r 1 5 h31 h32)
    (cut8_1_z_up r 1 4 h33 h34)
    (cut8_5_z_up r 1 8 h35 h36)
    (cut5_4_8_up r 5 h37 h38 h39 h40)
    (cut5_1_8_up r 4 h41 h42 h43 h44)
    (cut5_8_z_up r 8 1 h45 h46 h47 h48)

theorem seed15351 (r : Model) : Yes (asgn r) (seeds 15351) :=
  moveClause r 15351 (sparseMask 0x103025c026002620264026602920296029802c002c2053c054005420544054605aa05ae05b005d805da06f30710071207160718075207540758075a078e079008860888088a088c088e08bc08c008c208c408de08e008e20a410b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1121 r) rfl
  let h11 := pos h (eq1122 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq941 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq905 r) rfl
  let h28 := pos h (eq906 r) rfl
  let h29 := pos h (eq908 r) rfl
  let h30 := pos h (eq909 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq750 r) rfl
  let h33 := pos h (eq353 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq726 r) rfl
  let h38 := pos h (eq728 r) rfl
  let h39 := pos h (eq729 r) rfl
  let h40 := pos h (eq330 r) rfl
  let h41 := pos h (eq332 r) rfl
  let h42 := pos h (eq333 r) rfl
  let h43 := pos h (eq1136 r) rfl
  let h44 := pos h (eq1137 r) rfl
  let h45 := pos h (eq1138 r) rfl
  fourTest r.q 4 1 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_1_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_6_up r 1 h9 h10 h11 h12)
    (cut4_6_z_8p r 6 h13 h14 h15 h16)
    (cut1_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_6_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_up r 1 6 h31 h32)
    (cut8_1_z_up r 1 4 h33 h34)
    (cut8_6_z_up r 1 8 h35 h36)
    (cut6_4_8_up r 6 h37 h38 h39)
    (cut6_1_8_up r 4 h40 h41 h42)
    (cut6_8_z_up r 8 1 h43 h44 h45)

theorem seed15352 (r : Model) : Yes (asgn r) (seeds 15352) :=
  moveClause r 15352 (sparseMask 0x107025c025e02620264026602ac02ae02c002c2053c053e05420544054605c405c605d805da07bb07d607d807dc07de081208140818081a0848084a08860888088a088c088e08bc08be08c208c408ec08ee0a410b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1120 r) rfl
  let h11 := pos h (eq1122 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1035 r) rfl
  let h15 := pos h (eq1037 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq672 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq1004 r) rfl
  let h28 := pos h (eq1005 r) rfl
  let h29 := pos h (eq1007 r) rfl
  let h30 := pos h (eq1008 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq750 r) rfl
  let h33 := pos h (eq353 r) rfl
  let h34 := pos h (eq354 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq739 r) rfl
  let h38 := pos h (eq740 r) rfl
  let h39 := pos h (eq343 r) rfl
  let h40 := pos h (eq344 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 4 1 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_1_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_7_up r 1 h9 h10 h11 h12)
    (cut4_7_z_8p r 7 h13 h14 h15 h16)
    (cut1_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_7_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_up r 1 7 h31 h32)
    (cut8_1_z_up r 1 4 h33 h34)
    (cut8_7_z_up r 1 8 h35 h36)
    (cut7_4_8_up r 7 h37 h38)
    (cut7_1_8_up r 4 h39 h40)
    (cut7_8_z_up r 8 1 h41 h42)

theorem seed15353 (r : Model) : Yes (asgn r) (seeds 15353) :=
  moveClause r 15353 (sparseMask 0x10f025c025e02600262026602c002c202d4053c053e05400542054605da05ec08860888088a088c088e08bc08be08c008c408f609090918091a091c0920094209440946094a096e0a410b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq306 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1120 r) rfl
  let h11 := pos h (eq1121 r) rfl
  let h12 := pos h (eq1123 r) rfl
  let h13 := pos h (eq1186 r) rfl
  let h14 := pos h (eq1187 r) rfl
  let h15 := pos h (eq1188 r) rfl
  let h16 := pos h (eq1190 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq672 r) rfl
  let h19 := pos h (eq673 r) rfl
  let h20 := pos h (eq674 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq1165 r) rfl
  let h28 := pos h (eq1166 r) rfl
  let h29 := pos h (eq1167 r) rfl
  let h30 := pos h (eq1169 r) rfl
  let h31 := pos h (eq750 r) rfl
  let h32 := pos h (eq353 r) rfl
  let h33 := pos h (eq354 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq759 r) rfl
  let h36 := pos h (eq363 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 4 1 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_9_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_9_up r 1 h9 h10 h11 h12)
    (cut4_9_z_8p r 9 h13 h14 h15 h16)
    (cut1_4_z_9p r 4 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_9_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_9p r 1 h31)
    (cut8_1_z_up r 1 4 h32 h33)
    (cut8_9_z_up r 1 8 h34)
    (cut9_4_z_up r 8 9 h35)
    (cut9_1_z_up r 8 4 h36)
    (cut9_8_z_up r 8 1 h37)

theorem seed15354 (r : Model) : Yes (asgn r) (seeds 15354) :=
  moveClause r 15354 (sparseMask 0x113025c025e02600262026402c002c2053c053e05400542054405d808860888088a088c088e08bc08be08c008c2097d0988098a098c099009ac09ae09b009b409d00a410b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq305 r) rfl
  let h7 := pos h (eq306 r) rfl
  let h8 := pos h (eq307 r) rfl
  let h9 := pos h (eq1119 r) rfl
  let h10 := pos h (eq1120 r) rfl
  let h11 := pos h (eq1121 r) rfl
  let h12 := pos h (eq1122 r) rfl
  let h13 := pos h (eq1239 r) rfl
  let h14 := pos h (eq1240 r) rfl
  let h15 := pos h (eq1241 r) rfl
  let h16 := pos h (eq1243 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq672 r) rfl
  let h19 := pos h (eq673 r) rfl
  let h20 := pos h (eq674 r) rfl
  let h21 := pos h (eq675 r) rfl
  let h22 := pos h (eq1092 r) rfl
  let h23 := pos h (eq1093 r) rfl
  let h24 := pos h (eq1094 r) rfl
  let h25 := pos h (eq1095 r) rfl
  let h26 := pos h (eq1096 r) rfl
  let h27 := pos h (eq1221 r) rfl
  let h28 := pos h (eq1222 r) rfl
  let h29 := pos h (eq1223 r) rfl
  let h30 := pos h (eq1225 r) rfl
  let h31 := pos h (eq749 r) rfl
  let h32 := pos h (eq353 r) rfl
  let h33 := pos h (eq354 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 4 1 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut4_1_10_up r 4 h4 h5 h6 h7 h8)
    (cut4_8_10_up r 1 h9 h10 h11 h12)
    (cut4_10_z_8p r 10 h13 h14 h15 h16)
    (cut1_4_z_10p r 4 h17 h18 h19 h20 h21)
    (cut1_8_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_10_z_8p r 4 h27 h28 h29 h30)
    (cut8_4_z_10p r 1 h31)
    (cut8_1_z_up r 1 4 h32 h33)
    (cut8_10_z_up r 1 8 h34)
    (cut10_4_z_up r 8 10)
    (cut10_1_z_up r 8 4)
    (cut10_8_z_up r 8 1)

theorem seed15355 (r : Model) : Yes (asgn r) (seeds 15355) :=
  moveClause r 15355 (sparseMask 0xff025e02600262026402660278027a027c028002d4053e0540054205440546059005920594059805ec061b063406360638063c067c067e0680068406d00918091a091c091e0920094409460948094a09500952095409560a490b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq304 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1187 r) rfl
  let h10 := pos h (eq1188 r) rfl
  let h11 := pos h (eq1189 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq833 r) rfl
  let h16 := pos h (eq835 r) rfl
  let h17 := pos h (eq672 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq795 r) rfl
  let h28 := pos h (eq796 r) rfl
  let h29 := pos h (eq797 r) rfl
  let h30 := pos h (eq799 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq713 r) rfl
  let h35 := pos h (eq714 r) rfl
  let h36 := pos h (eq715 r) rfl
  let h37 := pos h (eq717 r) rfl
  let h38 := pos h (eq317 r) rfl
  let h39 := pos h (eq318 r) rfl
  let h40 := pos h (eq319 r) rfl
  let h41 := pos h (eq321 r) rfl
  let h42 := pos h (eq1193 r) rfl
  let h43 := pos h (eq1194 r) rfl
  let h44 := pos h (eq1195 r) rfl
  let h45 := pos h (eq1196 r) rfl
  fourTest r.q 4 1 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_1_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_5_up r 1 h9 h10 h11 h12)
    (cut4_5_z_9p r 5 h13 h14 h15 h16)
    (cut1_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut1_9_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_5_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 1 5 h31)
    (cut9_1_z_up r 1 4 h32)
    (cut9_5_z_up r 1 9 h33)
    (cut5_4_9_up r 5 h34 h35 h36 h37)
    (cut5_1_9_up r 4 h38 h39 h40 h41)
    (cut5_9_z_up r 9 1 h42 h43 h44 h45)

theorem seed15356 (r : Model) : Yes (asgn r) (seeds 15356) :=
  moveClause r 15356 (sparseMask 0x103025c026002620264026602920294029802d4053c054005420544054605aa05ac05b005ec06f90710071207140718075207540756075a079e0918091a091c091e0920094209460948094a095c095e09600a490b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1188 r) rfl
  let h11 := pos h (eq1189 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq942 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq905 r) rfl
  let h28 := pos h (eq906 r) rfl
  let h29 := pos h (eq907 r) rfl
  let h30 := pos h (eq909 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq729 r) rfl
  let h37 := pos h (eq330 r) rfl
  let h38 := pos h (eq331 r) rfl
  let h39 := pos h (eq333 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 4 1 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_1_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_6_up r 1 h9 h10 h11 h12)
    (cut4_6_z_9p r 6 h13 h14 h15 h16)
    (cut1_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut1_9_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_6_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 1 6 h31)
    (cut9_1_z_up r 1 4 h32)
    (cut9_6_z_up r 1 9 h33)
    (cut6_4_9_up r 6 h34 h35 h36)
    (cut6_1_9_up r 4 h37 h38 h39)
    (cut6_9_z_up r 9 1 h40 h41 h42)

theorem seed15357 (r : Model) : Yes (asgn r) (seeds 15357) :=
  moveClause r 15357 (sparseMask 0x107025c025e02620264026602aa02ae02d4053c053e05420544054605c205c605ec07c107d607d807da07de081208140816081a08560918091a091c091e0920094209440948094a096609680a490b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq304 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1186 r) rfl
  let h10 := pos h (eq1187 r) rfl
  let h11 := pos h (eq1189 r) rfl
  let h12 := pos h (eq1190 r) rfl
  let h13 := pos h (eq1034 r) rfl
  let h14 := pos h (eq1035 r) rfl
  let h15 := pos h (eq1036 r) rfl
  let h16 := pos h (eq1038 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq672 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1165 r) rfl
  let h23 := pos h (eq1166 r) rfl
  let h24 := pos h (eq1167 r) rfl
  let h25 := pos h (eq1168 r) rfl
  let h26 := pos h (eq1169 r) rfl
  let h27 := pos h (eq1004 r) rfl
  let h28 := pos h (eq1005 r) rfl
  let h29 := pos h (eq1006 r) rfl
  let h30 := pos h (eq1008 r) rfl
  let h31 := pos h (eq759 r) rfl
  let h32 := pos h (eq363 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq738 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq342 r) rfl
  let h37 := pos h (eq344 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 4 1 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_1_7_up r 4 h4 h5 h6 h7 h8)
    (cut4_9_7_up r 1 h9 h10 h11 h12)
    (cut4_7_z_9p r 7 h13 h14 h15 h16)
    (cut1_4_z_7p r 4 h17 h18 h19 h20 h21)
    (cut1_9_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_7_z_9p r 4 h27 h28 h29 h30)
    (cut9_4_z_up r 1 7 h31)
    (cut9_1_z_up r 1 4 h32)
    (cut9_7_z_up r 1 9 h33)
    (cut7_4_9_up r 7 h34 h35)
    (cut7_1_9_up r 4 h36 h37)
    (cut7_9_z_up r 9 1 h38 h39)

theorem seed15358 (r : Model) : Yes (asgn r) (seeds 15358) :=
  moveClause r 15358 (sparseMask 0xff025e02600262026402660278027a027c027e053e054005420544054605900592059405960621063406360638063a067c067e068006820988098a098c098e099009ae09b009b209b409b809ba09bc09be0a4d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq304 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1240 r) rfl
  let h10 := pos h (eq1241 r) rfl
  let h11 := pos h (eq1242 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq831 r) rfl
  let h14 := pos h (eq832 r) rfl
  let h15 := pos h (eq833 r) rfl
  let h16 := pos h (eq834 r) rfl
  let h17 := pos h (eq672 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1222 r) rfl
  let h24 := pos h (eq1223 r) rfl
  let h25 := pos h (eq1224 r) rfl
  let h26 := pos h (eq1225 r) rfl
  let h27 := pos h (eq795 r) rfl
  let h28 := pos h (eq796 r) rfl
  let h29 := pos h (eq797 r) rfl
  let h30 := pos h (eq798 r) rfl
  let h31 := pos h (eq713 r) rfl
  let h32 := pos h (eq714 r) rfl
  let h33 := pos h (eq715 r) rfl
  let h34 := pos h (eq716 r) rfl
  let h35 := pos h (eq317 r) rfl
  let h36 := pos h (eq318 r) rfl
  let h37 := pos h (eq319 r) rfl
  let h38 := pos h (eq320 r) rfl
  let h39 := pos h (eq1245 r) rfl
  let h40 := pos h (eq1246 r) rfl
  let h41 := pos h (eq1247 r) rfl
  let h42 := pos h (eq1248 r) rfl
  fourTest r.q 4 1 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_1_5_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_5_up r 1 h9 h10 h11 h12)
    (cut4_5_z_10p r 5 h13 h14 h15 h16)
    (cut1_4_z_5p r 4 h17 h18 h19 h20 h21)
    (cut1_10_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_5_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 1 5)
    (cut10_1_z_up r 1 4)
    (cut10_5_z_up r 1 10)
    (cut5_4_10_up r 5 h31 h32 h33 h34)
    (cut5_1_10_up r 4 h35 h36 h37 h38)
    (cut5_10_z_up r 10 1 h39 h40 h41 h42)

theorem seed15359 (r : Model) : Yes (asgn r) (seeds 15359) :=
  moveClause r 15359 (sparseMask 0x103025c0260026202640266029202940296053c054005420544054605aa05ac05ae06ff071007120714071607520754075607580988098a098c098e099009ac09b009b209b409c209c409c60a4d0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1428 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq303 r) rfl
  let h5 := pos h (eq305 r) rfl
  let h6 := pos h (eq306 r) rfl
  let h7 := pos h (eq307 r) rfl
  let h8 := pos h (eq308 r) rfl
  let h9 := pos h (eq1239 r) rfl
  let h10 := pos h (eq1241 r) rfl
  let h11 := pos h (eq1242 r) rfl
  let h12 := pos h (eq1243 r) rfl
  let h13 := pos h (eq938 r) rfl
  let h14 := pos h (eq939 r) rfl
  let h15 := pos h (eq940 r) rfl
  let h16 := pos h (eq941 r) rfl
  let h17 := pos h (eq671 r) rfl
  let h18 := pos h (eq673 r) rfl
  let h19 := pos h (eq674 r) rfl
  let h20 := pos h (eq675 r) rfl
  let h21 := pos h (eq676 r) rfl
  let h22 := pos h (eq1221 r) rfl
  let h23 := pos h (eq1222 r) rfl
  let h24 := pos h (eq1223 r) rfl
  let h25 := pos h (eq1224 r) rfl
  let h26 := pos h (eq1225 r) rfl
  let h27 := pos h (eq905 r) rfl
  let h28 := pos h (eq906 r) rfl
  let h29 := pos h (eq907 r) rfl
  let h30 := pos h (eq908 r) rfl
  let h31 := pos h (eq726 r) rfl
  let h32 := pos h (eq727 r) rfl
  let h33 := pos h (eq728 r) rfl
  let h34 := pos h (eq330 r) rfl
  let h35 := pos h (eq331 r) rfl
  let h36 := pos h (eq332 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 4 1 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut4_1_6_up r 4 h4 h5 h6 h7 h8)
    (cut4_10_6_up r 1 h9 h10 h11 h12)
    (cut4_6_z_10p r 6 h13 h14 h15 h16)
    (cut1_4_z_6p r 4 h17 h18 h19 h20 h21)
    (cut1_10_z_up r 4 1 h22 h23 h24 h25 h26)
    (cut1_6_z_10p r 4 h27 h28 h29 h30)
    (cut10_4_z_up r 1 6)
    (cut10_1_z_up r 1 4)
    (cut10_6_z_up r 1 10)
    (cut6_4_10_up r 6 h31 h32 h33)
    (cut6_1_10_up r 4 h34 h35 h36)
    (cut6_10_z_up r 10 1 h37 h38 h39)

end ElevenFiveSAT
