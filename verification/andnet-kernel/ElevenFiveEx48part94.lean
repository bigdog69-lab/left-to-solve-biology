import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed15040 (r : Model) : Yes (asgn r) (seeds 15040) :=
  moveClause r 15040 (sparseMask 0xcd0348034a034e0350035203860388038a038c038e03b803ba03bc0450045204560458045a048e04920494049604c004c204c4064c064e06500652065406640668066a066c06aa06ac06ae07b107ec07ee07f007f2080008020804080608260828082a082c0a8b0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq819 r) rfl
  let h10 := pos h (eq821 r) rfl
  let h11 := pos h (eq822 r) rfl
  let h12 := pos h (eq823 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq807 r) rfl
  let h23 := pos h (eq808 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq1015 r) rfl
  let h28 := pos h (eq1016 r) rfl
  let h29 := pos h (eq1017 r) rfl
  let h30 := pos h (eq1018 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq586 r) rfl
  let h33 := pos h (eq587 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq456 r) rfl
  let h40 := pos h (eq1044 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  let h44 := pos h (eq609 r) rfl
  let h45 := pos h (eq610 r) rfl
  let h46 := pos h (eq611 r) rfl
  let h47 := pos h (eq477 r) rfl
  let h48 := pos h (eq478 r) rfl
  let h49 := pos h (eq479 r) rfl
  let h50 := pos h (eq854 r) rfl
  let h51 := pos h (eq855 r) rfl
  let h52 := pos h (eq856 r) rfl
  fourTest r.q 3 2 5 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_7_up r 2 h9 h10 h11 h12)
    (cut3_7_z_5p r 7 h13 h14 h15 h16)
    (cut2_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut2_5_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_7_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_7p r 2 h31 h32 h33 h34)
    (cut5_2_z_up r 2 3 h35 h36 h37 h38 h39)
    (cut5_7_z_up r 2 5 h40 h41 h42 h43)
    (cut7_3_z_up r 5 7 h44 h45 h46)
    (cut7_2_z_up r 5 3 h47 h48 h49)
    (cut7_5_z_up r 5 2 h50 h51 h52)

theorem seed15041 (r : Model) : Yes (asgn r) (seeds 15041) :=
  moveClause r 15041 (sparseMask 0xd10348034a034c0350035203860388038a038c038e03ce03d00450045204540458045a048e04900494049604d604d8064c064e06500652065406640666066a066c06be06c00865089a089c089e08a008ac08ae08b008b208ce08d008d208d40a8b0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq819 r) rfl
  let h10 := pos h (eq820 r) rfl
  let h11 := pos h (eq822 r) rfl
  let h12 := pos h (eq823 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq807 r) rfl
  let h23 := pos h (eq808 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq1102 r) rfl
  let h28 := pos h (eq1103 r) rfl
  let h29 := pos h (eq1104 r) rfl
  let h30 := pos h (eq1105 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq585 r) rfl
  let h33 := pos h (eq587 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq456 r) rfl
  let h40 := pos h (eq1128 r) rfl
  let h41 := pos h (eq1129 r) rfl
  let h42 := pos h (eq1130 r) rfl
  let h43 := pos h (eq1131 r) rfl
  let h44 := pos h (eq620 r) rfl
  let h45 := pos h (eq621 r) rfl
  let h46 := pos h (eq488 r) rfl
  let h47 := pos h (eq489 r) rfl
  let h48 := pos h (eq864 r) rfl
  let h49 := pos h (eq865 r) rfl
  fourTest r.q 3 2 5 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_8_up r 2 h9 h10 h11 h12)
    (cut3_8_z_5p r 8 h13 h14 h15 h16)
    (cut2_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut2_5_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_8_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_8p r 2 h31 h32 h33 h34)
    (cut5_2_z_up r 2 3 h35 h36 h37 h38 h39)
    (cut5_8_z_up r 2 5 h40 h41 h42 h43)
    (cut8_3_z_up r 5 8 h44 h45)
    (cut8_2_z_up r 5 3 h46 h47)
    (cut8_5_z_up r 5 2 h48 h49)

theorem seed15042 (r : Model) : Yes (asgn r) (seeds 15042) :=
  moveClause r 15042 (sparseMask 0xd50348034a034c034e035203860388038a038c038e03e20450045204540456045a048e04900492049604ea064c064e065006520654066406660668066c06d008fd0928092a092c092e09360938093a093c09500952095409560a8b0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq819 r) rfl
  let h10 := pos h (eq820 r) rfl
  let h11 := pos h (eq821 r) rfl
  let h12 := pos h (eq823 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq556 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq807 r) rfl
  let h23 := pos h (eq808 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq1173 r) rfl
  let h28 := pos h (eq1174 r) rfl
  let h29 := pos h (eq1175 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq585 r) rfl
  let h33 := pos h (eq586 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq456 r) rfl
  let h40 := pos h (eq1193 r) rfl
  let h41 := pos h (eq1194 r) rfl
  let h42 := pos h (eq1195 r) rfl
  let h43 := pos h (eq1196 r) rfl
  let h44 := pos h (eq630 r) rfl
  let h45 := pos h (eq498 r) rfl
  let h46 := pos h (eq873 r) rfl
  fourTest r.q 3 2 5 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_9_up r 2 h9 h10 h11 h12)
    (cut3_9_z_5p r 9 h13 h14 h15 h16)
    (cut2_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut2_5_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_9_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_9p r 2 h31 h32 h33 h34)
    (cut5_2_z_up r 2 3 h35 h36 h37 h38 h39)
    (cut5_9_z_up r 2 5 h40 h41 h42 h43)
    (cut9_3_z_up r 5 9 h44)
    (cut9_2_z_up r 5 3 h45)
    (cut9_5_z_up r 5 2 h46)

theorem seed15043 (r : Model) : Yes (asgn r) (seeds 15043) :=
  moveClause r 15043 (sparseMask 0xd90348034a034c034e035003860388038a038c038e04500452045404560458048e049004920494064c064e065006520654066406660668066a097109960998099a099c09a209a409a609a809b809ba09bc09be0a8b0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq425 r) rfl
  let h9 := pos h (eq819 r) rfl
  let h10 := pos h (eq820 r) rfl
  let h11 := pos h (eq821 r) rfl
  let h12 := pos h (eq822 r) rfl
  let h13 := pos h (eq1234 r) rfl
  let h14 := pos h (eq1235 r) rfl
  let h15 := pos h (eq1236 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq556 r) rfl
  let h21 := pos h (eq557 r) rfl
  let h22 := pos h (eq807 r) rfl
  let h23 := pos h (eq808 r) rfl
  let h24 := pos h (eq809 r) rfl
  let h25 := pos h (eq810 r) rfl
  let h26 := pos h (eq811 r) rfl
  let h27 := pos h (eq1228 r) rfl
  let h28 := pos h (eq1229 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq585 r) rfl
  let h33 := pos h (eq586 r) rfl
  let h34 := pos h (eq587 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq456 r) rfl
  let h40 := pos h (eq1245 r) rfl
  let h41 := pos h (eq1246 r) rfl
  let h42 := pos h (eq1247 r) rfl
  let h43 := pos h (eq1248 r) rfl
  fourTest r.q 3 2 5 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_5_10_up r 2 h9 h10 h11 h12)
    (cut3_10_z_5p r 10 h13 h14 h15 h16)
    (cut2_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut2_5_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_10_z_5p r 3 h27 h28 h29 h30)
    (cut5_3_z_10p r 2 h31 h32 h33 h34)
    (cut5_2_z_up r 2 3 h35 h36 h37 h38 h39)
    (cut5_10_z_up r 2 5 h40 h41 h42 h43)
    (cut10_3_z_up r 5 10)
    (cut10_2_z_up r 5 3)
    (cut10_5_z_up r 5 2)

theorem seed15044 (r : Model) : Yes (asgn r) (seeds 15044) :=
  moveClause r 15044 (sparseMask 0xcd0348034a034e0350035203a003a203a403a603b803ba03bc0450045204560458045a04aa04ac04ae04c004c204c407260728072a072c072e073c074007420744077c077e078007b507ea07ee07f007f207fe0802080408060838083a083c0a970ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq927 r) rfl
  let h10 := pos h (eq929 r) rfl
  let h11 := pos h (eq930 r) rfl
  let h12 := pos h (eq931 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq1014 r) rfl
  let h28 := pos h (eq1016 r) rfl
  let h29 := pos h (eq1017 r) rfl
  let h30 := pos h (eq1018 r) rfl
  let h31 := pos h (eq598 r) rfl
  let h32 := pos h (eq599 r) rfl
  let h33 := pos h (eq600 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq609 r) rfl
  let h42 := pos h (eq610 r) rfl
  let h43 := pos h (eq611 r) rfl
  let h44 := pos h (eq477 r) rfl
  let h45 := pos h (eq478 r) rfl
  let h46 := pos h (eq479 r) rfl
  let h47 := pos h (eq959 r) rfl
  let h48 := pos h (eq960 r) rfl
  let h49 := pos h (eq961 r) rfl
  fourTest r.q 3 2 6 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_7_up r 2 h9 h10 h11 h12)
    (cut3_7_z_6p r 7 h13 h14 h15 h16)
    (cut2_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_7_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_7p r 2 h31 h32 h33)
    (cut6_2_z_up r 2 3 h34 h35 h36 h37)
    (cut6_7_z_up r 2 6 h38 h39 h40)
    (cut7_3_z_up r 6 7 h41 h42 h43)
    (cut7_2_z_up r 6 3 h44 h45 h46)
    (cut7_6_z_up r 6 2 h47 h48 h49)

theorem seed15045 (r : Model) : Yes (asgn r) (seeds 15045) :=
  moveClause r 15045 (sparseMask 0xd10348034a034c0350035203a003a203a403a603ce03d00450045204540458045a04a804ac04ae04d604d807260728072a072c072e073c073e07420744078e079008690898089c089e08a008aa08ae08b008b208de08e008e20a970ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq927 r) rfl
  let h10 := pos h (eq928 r) rfl
  let h11 := pos h (eq930 r) rfl
  let h12 := pos h (eq931 r) rfl
  let h13 := pos h (eq1110 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1103 r) rfl
  let h29 := pos h (eq1104 r) rfl
  let h30 := pos h (eq1105 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq599 r) rfl
  let h33 := pos h (eq600 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  let h41 := pos h (eq620 r) rfl
  let h42 := pos h (eq621 r) rfl
  let h43 := pos h (eq488 r) rfl
  let h44 := pos h (eq489 r) rfl
  let h45 := pos h (eq968 r) rfl
  let h46 := pos h (eq969 r) rfl
  fourTest r.q 3 2 6 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_8_up r 2 h9 h10 h11 h12)
    (cut3_8_z_6p r 8 h13 h14 h15 h16)
    (cut2_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_8_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_8p r 2 h31 h32 h33)
    (cut6_2_z_up r 2 3 h34 h35 h36 h37)
    (cut6_8_z_up r 2 6 h38 h39 h40)
    (cut8_3_z_up r 6 8 h41 h42)
    (cut8_2_z_up r 6 3 h43 h44)
    (cut8_6_z_up r 6 2 h45 h46)

theorem seed15046 (r : Model) : Yes (asgn r) (seeds 15046) :=
  moveClause r 15046 (sparseMask 0xd50348034a034c034e035203a003a203a403a603e20450045204540456045a04a804aa04ae04ea07260728072a072c072e073c073e07400744079e09010926092a092c092e09340938093a093c095c095e09600a970ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq927 r) rfl
  let h10 := pos h (eq928 r) rfl
  let h11 := pos h (eq929 r) rfl
  let h12 := pos h (eq931 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq556 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq1172 r) rfl
  let h28 := pos h (eq1174 r) rfl
  let h29 := pos h (eq1175 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq600 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1199 r) rfl
  let h39 := pos h (eq1200 r) rfl
  let h40 := pos h (eq1201 r) rfl
  let h41 := pos h (eq630 r) rfl
  let h42 := pos h (eq498 r) rfl
  let h43 := pos h (eq976 r) rfl
  fourTest r.q 3 2 6 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_9_up r 2 h9 h10 h11 h12)
    (cut3_9_z_6p r 9 h13 h14 h15 h16)
    (cut2_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_9_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_9p r 2 h31 h32 h33)
    (cut6_2_z_up r 2 3 h34 h35 h36 h37)
    (cut6_9_z_up r 2 6 h38 h39 h40)
    (cut9_3_z_up r 6 9 h41)
    (cut9_2_z_up r 6 3 h42)
    (cut9_6_z_up r 6 2 h43)

theorem seed15047 (r : Model) : Yes (asgn r) (seeds 15047) :=
  moveClause r 15047 (sparseMask 0xd90348034a034c034e035003a003a203a403a60450045204540456045804a804aa04ac07260728072a072c072e073c073e07400742097509940998099a099c09a009a409a609a809c209c409c60a970ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1357 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq425 r) rfl
  let h9 := pos h (eq927 r) rfl
  let h10 := pos h (eq928 r) rfl
  let h11 := pos h (eq929 r) rfl
  let h12 := pos h (eq930 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1235 r) rfl
  let h15 := pos h (eq1236 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq556 r) rfl
  let h21 := pos h (eq557 r) rfl
  let h22 := pos h (eq916 r) rfl
  let h23 := pos h (eq917 r) rfl
  let h24 := pos h (eq918 r) rfl
  let h25 := pos h (eq919 r) rfl
  let h26 := pos h (eq920 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1229 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq599 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq468 r) rfl
  let h38 := pos h (eq1250 r) rfl
  let h39 := pos h (eq1251 r) rfl
  let h40 := pos h (eq1252 r) rfl
  fourTest r.q 3 2 6 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_10_up r 2 h9 h10 h11 h12)
    (cut3_10_z_6p r 10 h13 h14 h15 h16)
    (cut2_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut2_6_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_10_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_10p r 2 h31 h32 h33)
    (cut6_2_z_up r 2 3 h34 h35 h36 h37)
    (cut6_10_z_up r 2 6 h38 h39 h40)
    (cut10_3_z_up r 6 10)
    (cut10_2_z_up r 6 3)
    (cut10_6_z_up r 6 2)

theorem seed15048 (r : Model) : Yes (asgn r) (seeds 15048) :=
  moveClause r 15048 (sparseMask 0xc5034a034c034e035003520386038a038c038e03b803ba03bc0452045404560458045a048e04920494049604c004c204c4060f064c06500652065406640668066a066c06aa06ac06ae07ea07ec07ee07f007f2080008020804080608260828082a082c0aa10ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq422 r) rfl
  let h5 := pos h (eq423 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1026 r) rfl
  let h11 := pos h (eq1027 r) rfl
  let h12 := pos h (eq1028 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq554 r) rfl
  let h18 := pos h (eq555 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1015 r) rfl
  let h24 := pos h (eq1016 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq807 r) rfl
  let h28 := pos h (eq809 r) rfl
  let h29 := pos h (eq810 r) rfl
  let h30 := pos h (eq811 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq611 r) rfl
  let h34 := pos h (eq477 r) rfl
  let h35 := pos h (eq478 r) rfl
  let h36 := pos h (eq479 r) rfl
  let h37 := pos h (eq854 r) rfl
  let h38 := pos h (eq855 r) rfl
  let h39 := pos h (eq856 r) rfl
  let h40 := pos h (eq584 r) rfl
  let h41 := pos h (eq586 r) rfl
  let h42 := pos h (eq587 r) rfl
  let h43 := pos h (eq588 r) rfl
  let h44 := pos h (eq452 r) rfl
  let h45 := pos h (eq454 r) rfl
  let h46 := pos h (eq455 r) rfl
  let h47 := pos h (eq456 r) rfl
  let h48 := pos h (eq1044 r) rfl
  let h49 := pos h (eq1045 r) rfl
  let h50 := pos h (eq1046 r) rfl
  let h51 := pos h (eq1047 r) rfl
  fourTest r.q 3 2 7 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_2_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_5_up r 2 h9 h10 h11 h12)
    (cut3_5_z_7p r 5 h13 h14 h15 h16)
    (cut2_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut2_7_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_5_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_up r 2 5 h31 h32 h33)
    (cut7_2_z_up r 2 3 h34 h35 h36)
    (cut7_5_z_up r 2 7 h37 h38 h39)
    (cut5_3_7_up r 5 h40 h41 h42 h43)
    (cut5_2_7_up r 3 h44 h45 h46 h47)
    (cut5_7_z_up r 7 2 h48 h49 h50 h51)

theorem seed15049 (r : Model) : Yes (asgn r) (seeds 15049) :=
  moveClause r 15049 (sparseMask 0xd10348034a034c0350035203b803ba03bc03ce03d00450045204540458045a04c204c404d604d807ea07ec07ee07f007f207fe0800080408060848084a086d0898089a089e08a008aa08ac08b008b208ec08ee0aa10ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1025 r) rfl
  let h11 := pos h (eq1027 r) rfl
  let h12 := pos h (eq1028 r) rfl
  let h13 := pos h (eq1110 r) rfl
  let h14 := pos h (eq1111 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1015 r) rfl
  let h24 := pos h (eq1016 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1104 r) rfl
  let h30 := pos h (eq1105 r) rfl
  let h31 := pos h (eq610 r) rfl
  let h32 := pos h (eq611 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  let h38 := pos h (eq620 r) rfl
  let h39 := pos h (eq621 r) rfl
  let h40 := pos h (eq488 r) rfl
  let h41 := pos h (eq489 r) rfl
  let h42 := pos h (eq1061 r) rfl
  let h43 := pos h (eq1062 r) rfl
  fourTest r.q 3 2 7 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_8_up r 2 h9 h10 h11 h12)
    (cut3_8_z_7p r 8 h13 h14 h15 h16)
    (cut2_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut2_7_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_8_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_8p r 2 h31 h32)
    (cut7_2_z_up r 2 3 h33 h34 h35)
    (cut7_8_z_up r 2 7 h36 h37)
    (cut8_3_z_up r 7 8 h38 h39)
    (cut8_2_z_up r 7 3 h40 h41)
    (cut8_7_z_up r 7 2 h42 h43)

theorem seed15050 (r : Model) : Yes (asgn r) (seeds 15050) :=
  moveClause r 15050 (sparseMask 0xd50348034a034c034e035203b803ba03bc03e20450045204540456045a04c004c404ea07ea07ec07ee07f007f207fe0800080208060856090509260928092c092e09340936093a093c096609680aa10ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1025 r) rfl
  let h11 := pos h (eq1026 r) rfl
  let h12 := pos h (eq1028 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1180 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq556 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1015 r) rfl
  let h24 := pos h (eq1016 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq1172 r) rfl
  let h28 := pos h (eq1173 r) rfl
  let h29 := pos h (eq1175 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq611 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq630 r) rfl
  let h39 := pos h (eq498 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 3 2 7 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_9_up r 2 h9 h10 h11 h12)
    (cut3_9_z_7p r 9 h13 h14 h15 h16)
    (cut2_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut2_7_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_9_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_9p r 2 h31 h32)
    (cut7_2_z_up r 2 3 h33 h34 h35)
    (cut7_9_z_up r 2 7 h36 h37)
    (cut9_3_z_up r 7 9 h38)
    (cut9_2_z_up r 7 3 h39)
    (cut9_7_z_up r 7 2 h40)

theorem seed15051 (r : Model) : Yes (asgn r) (seeds 15051) :=
  moveClause r 15051 (sparseMask 0xd90348034a034c034e035003b803ba03bc0450045204540456045804c004c207ea07ec07ee07f007f207fe080008020804097909940996099a099c09a009a209a609a809ca09cc0aa10ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq425 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1025 r) rfl
  let h11 := pos h (eq1026 r) rfl
  let h12 := pos h (eq1027 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1236 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq556 r) rfl
  let h21 := pos h (eq557 r) rfl
  let h22 := pos h (eq1014 r) rfl
  let h23 := pos h (eq1015 r) rfl
  let h24 := pos h (eq1016 r) rfl
  let h25 := pos h (eq1017 r) rfl
  let h26 := pos h (eq1018 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1228 r) rfl
  let h29 := pos h (eq1230 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq479 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 3 2 7 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_10_up r 2 h9 h10 h11 h12)
    (cut3_10_z_7p r 10 h13 h14 h15 h16)
    (cut2_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut2_7_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_10_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_10p r 2 h31 h32)
    (cut7_2_z_up r 2 3 h33 h34 h35)
    (cut7_10_z_up r 2 7 h36 h37)
    (cut10_3_z_up r 7 10)
    (cut10_2_z_up r 7 3)
    (cut10_7_z_up r 7 2)

theorem seed15052 (r : Model) : Yes (asgn r) (seeds 15052) :=
  moveClause r 15052 (sparseMask 0xc5034a034c034e0350035203860388038c038e03ce03d00452045404560458045a048e04900494049604d604d80615064c064e0652065406640666066a066c06be06c00898089a089c089e08a008ac08ae08b008b208ce08d008d208d40aa90ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq422 r) rfl
  let h5 := pos h (eq423 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1111 r) rfl
  let h10 := pos h (eq1112 r) rfl
  let h11 := pos h (eq1113 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq554 r) rfl
  let h18 := pos h (eq555 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq807 r) rfl
  let h28 := pos h (eq808 r) rfl
  let h29 := pos h (eq810 r) rfl
  let h30 := pos h (eq811 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq621 r) rfl
  let h33 := pos h (eq488 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq584 r) rfl
  let h38 := pos h (eq585 r) rfl
  let h39 := pos h (eq587 r) rfl
  let h40 := pos h (eq588 r) rfl
  let h41 := pos h (eq452 r) rfl
  let h42 := pos h (eq453 r) rfl
  let h43 := pos h (eq455 r) rfl
  let h44 := pos h (eq456 r) rfl
  let h45 := pos h (eq1128 r) rfl
  let h46 := pos h (eq1129 r) rfl
  let h47 := pos h (eq1130 r) rfl
  let h48 := pos h (eq1131 r) rfl
  fourTest r.q 3 2 8 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_2_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_5_up r 2 h9 h10 h11 h12)
    (cut3_5_z_8p r 5 h13 h14 h15 h16)
    (cut2_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_5_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_up r 2 5 h31 h32)
    (cut8_2_z_up r 2 3 h33 h34)
    (cut8_5_z_up r 2 8 h35 h36)
    (cut5_3_8_up r 5 h37 h38 h39 h40)
    (cut5_2_8_up r 3 h41 h42 h43 h44)
    (cut5_8_z_up r 8 2 h45 h46 h47 h48)

theorem seed15053 (r : Model) : Yes (asgn r) (seeds 15053) :=
  moveClause r 15053 (sparseMask 0xc90348034c034e0350035203a003a403a603ce03d00450045404560458045a04a804ac04ae04d604d806f307260728072c072e073c073e07420744078e07900898089a089c089e08a008aa08ae08b008b208de08e008e20aa90ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq423 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1112 r) rfl
  let h11 := pos h (eq1113 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq555 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq916 r) rfl
  let h28 := pos h (eq917 r) rfl
  let h29 := pos h (eq919 r) rfl
  let h30 := pos h (eq920 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq621 r) rfl
  let h33 := pos h (eq488 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq597 r) rfl
  let h38 := pos h (eq599 r) rfl
  let h39 := pos h (eq600 r) rfl
  let h40 := pos h (eq465 r) rfl
  let h41 := pos h (eq467 r) rfl
  let h42 := pos h (eq468 r) rfl
  let h43 := pos h (eq1136 r) rfl
  let h44 := pos h (eq1137 r) rfl
  let h45 := pos h (eq1138 r) rfl
  fourTest r.q 3 2 8 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_2_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_6_up r 2 h9 h10 h11 h12)
    (cut3_6_z_8p r 6 h13 h14 h15 h16)
    (cut2_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_6_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_up r 2 6 h31 h32)
    (cut8_2_z_up r 2 3 h33 h34)
    (cut8_6_z_up r 2 8 h35 h36)
    (cut6_3_8_up r 6 h37 h38 h39)
    (cut6_2_8_up r 3 h40 h41 h42)
    (cut6_8_z_up r 8 2 h43 h44 h45)

theorem seed15054 (r : Model) : Yes (asgn r) (seeds 15054) :=
  moveClause r 15054 (sparseMask 0xcd0348034a034e0350035203ba03bc03ce03d00450045204560458045a04c204c404d604d807bb07ea07ec07f007f207fe0800080408060848084a0898089a089c089e08a008aa08ac08b008b208ec08ee0aa90ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1111 r) rfl
  let h11 := pos h (eq1113 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1025 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq1014 r) rfl
  let h28 := pos h (eq1015 r) rfl
  let h29 := pos h (eq1017 r) rfl
  let h30 := pos h (eq1018 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq621 r) rfl
  let h33 := pos h (eq488 r) rfl
  let h34 := pos h (eq489 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq610 r) rfl
  let h38 := pos h (eq611 r) rfl
  let h39 := pos h (eq478 r) rfl
  let h40 := pos h (eq479 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 3 2 8 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_2_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_7_up r 2 h9 h10 h11 h12)
    (cut3_7_z_8p r 7 h13 h14 h15 h16)
    (cut2_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_7_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_up r 2 7 h31 h32)
    (cut8_2_z_up r 2 3 h33 h34)
    (cut8_7_z_up r 2 8 h35 h36)
    (cut7_3_8_up r 7 h37 h38)
    (cut7_2_8_up r 3 h39 h40)
    (cut7_8_z_up r 8 2 h41 h42)

theorem seed15055 (r : Model) : Yes (asgn r) (seeds 15055) :=
  moveClause r 15055 (sparseMask 0xd50348034a034c034e035203ce03d003e20450045204540456045a04d804ea0898089a089c089e08a008aa08ac08ae08b208f6090909260928092a092e093409360938093c096e0aa90ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1111 r) rfl
  let h11 := pos h (eq1112 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1180 r) rfl
  let h15 := pos h (eq1181 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq556 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq1172 r) rfl
  let h28 := pos h (eq1173 r) rfl
  let h29 := pos h (eq1174 r) rfl
  let h30 := pos h (eq1176 r) rfl
  let h31 := pos h (eq621 r) rfl
  let h32 := pos h (eq488 r) rfl
  let h33 := pos h (eq489 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq630 r) rfl
  let h36 := pos h (eq498 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 3 2 8 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_9_up r 2 h9 h10 h11 h12)
    (cut3_9_z_8p r 9 h13 h14 h15 h16)
    (cut2_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_9_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_9p r 2 h31)
    (cut8_2_z_up r 2 3 h32 h33)
    (cut8_9_z_up r 2 8 h34)
    (cut9_3_z_up r 8 9 h35)
    (cut9_2_z_up r 8 3 h36)
    (cut9_8_z_up r 8 2 h37)

theorem seed15056 (r : Model) : Yes (asgn r) (seeds 15056) :=
  moveClause r 15056 (sparseMask 0xd90348034a034c034e035003ce03d00450045204540456045804d60898089a089c089e08a008aa08ac08ae08b0097d099409960998099c09a009a209a409a809d00aa90ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq425 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1111 r) rfl
  let h11 := pos h (eq1112 r) rfl
  let h12 := pos h (eq1113 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq556 r) rfl
  let h21 := pos h (eq557 r) rfl
  let h22 := pos h (eq1101 r) rfl
  let h23 := pos h (eq1102 r) rfl
  let h24 := pos h (eq1103 r) rfl
  let h25 := pos h (eq1104 r) rfl
  let h26 := pos h (eq1105 r) rfl
  let h27 := pos h (eq1227 r) rfl
  let h28 := pos h (eq1228 r) rfl
  let h29 := pos h (eq1229 r) rfl
  let h30 := pos h (eq1231 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq488 r) rfl
  let h33 := pos h (eq489 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 3 2 8 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_10_up r 2 h9 h10 h11 h12)
    (cut3_10_z_8p r 10 h13 h14 h15 h16)
    (cut2_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut2_8_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_10_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_10p r 2 h31)
    (cut8_2_z_up r 2 3 h32 h33)
    (cut8_10_z_up r 2 8 h34)
    (cut10_3_z_up r 8 10)
    (cut10_2_z_up r 8 3)
    (cut10_8_z_up r 8 2)

theorem seed15057 (r : Model) : Yes (asgn r) (seeds 15057) :=
  moveClause r 15057 (sparseMask 0xc5034a034c034e0350035203860388038a038e03e20452045404560458045a048e04900492049604ea061b064c064e06500654066406660668066c06d009260928092a092c092e09360938093a093c09500952095409560aaf0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq422 r) rfl
  let h5 := pos h (eq423 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1180 r) rfl
  let h10 := pos h (eq1181 r) rfl
  let h11 := pos h (eq1182 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq554 r) rfl
  let h18 := pos h (eq555 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq807 r) rfl
  let h28 := pos h (eq808 r) rfl
  let h29 := pos h (eq809 r) rfl
  let h30 := pos h (eq811 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq584 r) rfl
  let h35 := pos h (eq585 r) rfl
  let h36 := pos h (eq586 r) rfl
  let h37 := pos h (eq588 r) rfl
  let h38 := pos h (eq452 r) rfl
  let h39 := pos h (eq453 r) rfl
  let h40 := pos h (eq454 r) rfl
  let h41 := pos h (eq456 r) rfl
  let h42 := pos h (eq1193 r) rfl
  let h43 := pos h (eq1194 r) rfl
  let h44 := pos h (eq1195 r) rfl
  let h45 := pos h (eq1196 r) rfl
  fourTest r.q 3 2 9 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_2_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_5_up r 2 h9 h10 h11 h12)
    (cut3_5_z_9p r 5 h13 h14 h15 h16)
    (cut2_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut2_9_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_5_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 2 5 h31)
    (cut9_2_z_up r 2 3 h32)
    (cut9_5_z_up r 2 9 h33)
    (cut5_3_9_up r 5 h34 h35 h36 h37)
    (cut5_2_9_up r 3 h38 h39 h40 h41)
    (cut5_9_z_up r 9 2 h42 h43 h44 h45)

theorem seed15058 (r : Model) : Yes (asgn r) (seeds 15058) :=
  moveClause r 15058 (sparseMask 0xc90348034c034e0350035203a003a203a603e20450045404560458045a04a804aa04ae04ea06f907260728072a072e073c073e07400744079e09260928092a092c092e09340938093a093c095c095e09600aaf0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq423 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1181 r) rfl
  let h11 := pos h (eq1182 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq555 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq916 r) rfl
  let h28 := pos h (eq917 r) rfl
  let h29 := pos h (eq918 r) rfl
  let h30 := pos h (eq920 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq600 r) rfl
  let h37 := pos h (eq465 r) rfl
  let h38 := pos h (eq466 r) rfl
  let h39 := pos h (eq468 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 3 2 9 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_2_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_6_up r 2 h9 h10 h11 h12)
    (cut3_6_z_9p r 6 h13 h14 h15 h16)
    (cut2_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut2_9_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_6_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 2 6 h31)
    (cut9_2_z_up r 2 3 h32)
    (cut9_6_z_up r 2 9 h33)
    (cut6_3_9_up r 6 h34 h35 h36)
    (cut6_2_9_up r 3 h37 h38 h39)
    (cut6_9_z_up r 9 2 h40 h41 h42)

theorem seed15059 (r : Model) : Yes (asgn r) (seeds 15059) :=
  moveClause r 15059 (sparseMask 0xcd0348034a034e0350035203b803bc03e20450045204560458045a04c004c404ea07c107ea07ec07ee07f207fe080008020806085609260928092a092c092e09340936093a093c096609680aaf0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1180 r) rfl
  let h11 := pos h (eq1182 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1025 r) rfl
  let h15 := pos h (eq1026 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq1014 r) rfl
  let h28 := pos h (eq1015 r) rfl
  let h29 := pos h (eq1016 r) rfl
  let h30 := pos h (eq1018 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq609 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq477 r) rfl
  let h37 := pos h (eq479 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 3 2 9 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_2_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_7_up r 2 h9 h10 h11 h12)
    (cut3_7_z_9p r 7 h13 h14 h15 h16)
    (cut2_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut2_9_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_7_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 2 7 h31)
    (cut9_2_z_up r 2 3 h32)
    (cut9_7_z_up r 2 9 h33)
    (cut7_3_9_up r 7 h34 h35)
    (cut7_2_9_up r 3 h36 h37)
    (cut7_9_z_up r 9 2 h38 h39)

theorem seed15060 (r : Model) : Yes (asgn r) (seeds 15060) :=
  moveClause r 15060 (sparseMask 0xd10348034a034c0350035203d003e20450045204540458045a04d804ea08730898089a089c08a008aa08ac08ae08b208f609260928092a092c092e093409360938093c096e0aaf0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1180 r) rfl
  let h11 := pos h (eq1181 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq1110 r) rfl
  let h14 := pos h (eq1111 r) rfl
  let h15 := pos h (eq1112 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1172 r) rfl
  let h23 := pos h (eq1173 r) rfl
  let h24 := pos h (eq1174 r) rfl
  let h25 := pos h (eq1175 r) rfl
  let h26 := pos h (eq1176 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1103 r) rfl
  let h30 := pos h (eq1105 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq498 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq621 r) rfl
  let h35 := pos h (eq489 r) rfl
  let h36 := pos h (eq1208 r) rfl
  fourTest r.q 3 2 9 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_2_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_8_up r 2 h9 h10 h11 h12)
    (cut3_8_z_9p r 8 h13 h14 h15 h16)
    (cut2_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut2_9_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_8_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 2 8 h31)
    (cut9_2_z_up r 2 3 h32)
    (cut9_8_z_up r 2 9 h33)
    (cut8_3_9_up r 8 h34)
    (cut8_2_9_up r 3 h35)
    (cut8_9_z_up r 9 2 h36)

theorem seed15061 (r : Model) : Yes (asgn r) (seeds 15061) :=
  moveClause r 15061 (sparseMask 0xd90348034a034c034e035003e20450045204540456045809260928092a092c092e093409360938093a0981099409960998099a09a009a209a409a60aaf0ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq425 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1180 r) rfl
  let h11 := pos h (eq1181 r) rfl
  let h12 := pos h (eq1182 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1236 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq556 r) rfl
  let h21 := pos h (eq557 r) rfl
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
  fourTest r.q 3 2 9 10 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_2_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_10_up r 2 h9 h10 h11 h12)
    (cut3_10_z_9p r 10 h13 h14 h15 h16)
    (cut2_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut2_9_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_10_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_10p r 2)
    (cut9_2_z_up r 2 3 h31)
    (cut9_10_z_up r 2 9)
    (cut10_3_z_up r 9 10)
    (cut10_2_z_up r 9 3)
    (cut10_9_z_up r 9 2)

theorem seed15062 (r : Model) : Yes (asgn r) (seeds 15062) :=
  moveClause r 15062 (sparseMask 0xc5034a034c034e0350035203860388038a038c0452045404560458045a048e0490049204940621064c064e06500652066406660668066a099409960998099a099c09a209a409a609a809b809ba09bc09be0ab30ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq422 r) rfl
  let h5 := pos h (eq423 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1234 r) rfl
  let h10 := pos h (eq1235 r) rfl
  let h11 := pos h (eq1236 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq554 r) rfl
  let h18 := pos h (eq555 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  let h26 := pos h (eq1231 r) rfl
  let h27 := pos h (eq807 r) rfl
  let h28 := pos h (eq808 r) rfl
  let h29 := pos h (eq809 r) rfl
  let h30 := pos h (eq810 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq585 r) rfl
  let h33 := pos h (eq586 r) rfl
  let h34 := pos h (eq587 r) rfl
  let h35 := pos h (eq452 r) rfl
  let h36 := pos h (eq453 r) rfl
  let h37 := pos h (eq454 r) rfl
  let h38 := pos h (eq455 r) rfl
  let h39 := pos h (eq1245 r) rfl
  let h40 := pos h (eq1246 r) rfl
  let h41 := pos h (eq1247 r) rfl
  let h42 := pos h (eq1248 r) rfl
  fourTest r.q 3 2 10 5 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_2_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_5_up r 2 h9 h10 h11 h12)
    (cut3_5_z_10p r 5 h13 h14 h15 h16)
    (cut2_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut2_10_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_5_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 2 5)
    (cut10_2_z_up r 2 3)
    (cut10_5_z_up r 2 10)
    (cut5_3_10_up r 5 h31 h32 h33 h34)
    (cut5_2_10_up r 3 h35 h36 h37 h38)
    (cut5_10_z_up r 10 2 h39 h40 h41 h42)

theorem seed15063 (r : Model) : Yes (asgn r) (seeds 15063) :=
  moveClause r 15063 (sparseMask 0xc90348034c034e0350035203a003a203a40450045404560458045a04a804aa04ac06ff07260728072a072c073c073e07400742099409960998099a099c09a009a409a609a809c209c409c60ab30ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq423 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1235 r) rfl
  let h11 := pos h (eq1236 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq930 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq555 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  let h26 := pos h (eq1231 r) rfl
  let h27 := pos h (eq916 r) rfl
  let h28 := pos h (eq917 r) rfl
  let h29 := pos h (eq918 r) rfl
  let h30 := pos h (eq919 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq599 r) rfl
  let h34 := pos h (eq465 r) rfl
  let h35 := pos h (eq466 r) rfl
  let h36 := pos h (eq467 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 3 2 10 6 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_2_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_6_up r 2 h9 h10 h11 h12)
    (cut3_6_z_10p r 6 h13 h14 h15 h16)
    (cut2_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut2_10_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_6_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 2 6)
    (cut10_2_z_up r 2 3)
    (cut10_6_z_up r 2 10)
    (cut6_3_10_up r 6 h31 h32 h33)
    (cut6_2_10_up r 3 h34 h35 h36)
    (cut6_10_z_up r 10 2 h37 h38 h39)

theorem seed15064 (r : Model) : Yes (asgn r) (seeds 15064) :=
  moveClause r 15064 (sparseMask 0xcd0348034a034e0350035203b803ba0450045204560458045a04c004c207c707ea07ec07ee07f007fe080008020804099409960998099a099c09a009a209a609a809ca09cc0ab30ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq424 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1234 r) rfl
  let h11 := pos h (eq1236 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1025 r) rfl
  let h15 := pos h (eq1026 r) rfl
  let h16 := pos h (eq1027 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq556 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  let h26 := pos h (eq1231 r) rfl
  let h27 := pos h (eq1014 r) rfl
  let h28 := pos h (eq1015 r) rfl
  let h29 := pos h (eq1016 r) rfl
  let h30 := pos h (eq1017 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq477 r) rfl
  let h34 := pos h (eq478 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 3 2 10 7 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_2_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_7_up r 2 h9 h10 h11 h12)
    (cut3_7_z_10p r 7 h13 h14 h15 h16)
    (cut2_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut2_10_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_7_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 2 7)
    (cut10_2_z_up r 2 3)
    (cut10_7_z_up r 2 10)
    (cut7_3_10_up r 7 h31 h32)
    (cut7_2_10_up r 3 h33 h34)
    (cut7_10_z_up r 10 2 h35 h36)

theorem seed15065 (r : Model) : Yes (asgn r) (seeds 15065) :=
  moveClause r 15065 (sparseMask 0xd10348034a034c0350035203ce0450045204540458045a04d608790898089a089c089e08aa08ac08ae08b0099409960998099a099c09a009a209a409a809d00ab30ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq425 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1234 r) rfl
  let h11 := pos h (eq1235 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq1110 r) rfl
  let h14 := pos h (eq1111 r) rfl
  let h15 := pos h (eq1112 r) rfl
  let h16 := pos h (eq1113 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq557 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  let h26 := pos h (eq1231 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1103 r) rfl
  let h30 := pos h (eq1104 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq488 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 3 2 10 8 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_2_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_8_up r 2 h9 h10 h11 h12)
    (cut3_8_z_10p r 8 h13 h14 h15 h16)
    (cut2_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut2_10_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_8_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 2 8)
    (cut10_2_z_up r 2 3)
    (cut10_8_z_up r 2 10)
    (cut8_3_10_up r 8 h31)
    (cut8_2_10_up r 3 h32)
    (cut8_10_z_up r 10 2 h33)

theorem seed15066 (r : Model) : Yes (asgn r) (seeds 15066) :=
  moveClause r 15066 (sparseMask 0xd50348034a034c034e03520450045204540456045a090f09260928092a092c093409360938093a099409960998099a099c09a009a209a409a60ab30ad1) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1386 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq421 r) rfl
  let h5 := pos h (eq422 r) rfl
  let h6 := pos h (eq423 r) rfl
  let h7 := pos h (eq424 r) rfl
  let h8 := pos h (eq426 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1234 r) rfl
  let h11 := pos h (eq1235 r) rfl
  let h12 := pos h (eq1236 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1180 r) rfl
  let h15 := pos h (eq1181 r) rfl
  let h16 := pos h (eq1182 r) rfl
  let h17 := pos h (eq553 r) rfl
  let h18 := pos h (eq554 r) rfl
  let h19 := pos h (eq555 r) rfl
  let h20 := pos h (eq556 r) rfl
  let h21 := pos h (eq558 r) rfl
  let h22 := pos h (eq1227 r) rfl
  let h23 := pos h (eq1228 r) rfl
  let h24 := pos h (eq1229 r) rfl
  let h25 := pos h (eq1230 r) rfl
  let h26 := pos h (eq1231 r) rfl
  let h27 := pos h (eq1172 r) rfl
  let h28 := pos h (eq1173 r) rfl
  let h29 := pos h (eq1174 r) rfl
  let h30 := pos h (eq1175 r) rfl
  fourTest r.q 3 2 10 9 h0 ⟨(swap r _ _ h1.2),h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_2_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_9_up r 2 h9 h10 h11 h12)
    (cut3_9_z_10p r 9 h13 h14 h15 h16)
    (cut2_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut2_10_z_up r 3 2 h22 h23 h24 h25 h26)
    (cut2_9_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 2 9)
    (cut10_2_z_up r 2 3)
    (cut10_9_z_up r 2 10)
    (cut9_3_10_up r 9)
    (cut9_2_10_up r 3)
    (cut9_10_z_up r 10 2)

theorem seed15067 (r : Model) : Yes (asgn r) (seeds 15067) :=
  moveClause r 15067 (sparseMask 0xc500cc00d000d400d800dc01020106010a010e0112011601340138013c01400144040a04100416041c0422047404760478047a047c048e0490049204940496050c05120518051e0524052a05760578057a057c057e05900592059405960598060c06120618061e0624066406660668066a066c067c067e06800682068409fd0adf0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq700 r) rfl
  let h5 := pos h (eq701 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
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
  let h19 := pos h (eq571 r) rfl
  let h20 := pos h (eq572 r) rfl
  let h21 := pos h (eq573 r) rfl
  let h22 := pos h (eq574 r) rfl
  let h23 := pos h (eq575 r) rfl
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
  let h35 := pos h (eq518 r) rfl
  let h36 := pos h (eq521 r) rfl
  let h37 := pos h (eq524 r) rfl
  let h38 := pos h (eq527 r) rfl
  let h39 := pos h (eq530 r) rfl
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
  let h51 := pos h (eq584 r) rfl
  let h52 := pos h (eq585 r) rfl
  let h53 := pos h (eq586 r) rfl
  let h54 := pos h (eq587 r) rfl
  let h55 := pos h (eq588 r) rfl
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
  fourTest r.q 3 4 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_5_up r 4 h9 h10 h11 h12 h13)
    (cut3_5_z_up r 5 0 h14 h15 h16 h17 h18)
    (cut4_3_z_5p r 3 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_5_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_5p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut0_5_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut5_3_z_up r 0 5 h51 h52 h53 h54 h55)
    (cut5_4_z_up r 0 3 h56 h57 h58 h59 h60)
    (cut5_0_z_up r 0 4 h61 h62 h63 h64 h65)

theorem seed15068 (r : Model) : Yes (asgn r) (seeds 15068) :=
  moveClause r 15068 (sparseMask 0xc800c900d000d400d800dc01020106010a010e01120116016001640168016c040404100416041c0422047204760478047a047c04a804aa04ac04ae050c05120518051e0524052a05740578057a057c057e05aa05ac05ae05b006ea06f006f606fc0702073c073e0740074207440752075407560758075a09fd0adf0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq701 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq572 r) rfl
  let h21 := pos h (eq573 r) rfl
  let h22 := pos h (eq574 r) rfl
  let h23 := pos h (eq575 r) rfl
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
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq521 r) rfl
  let h37 := pos h (eq524 r) rfl
  let h38 := pos h (eq527 r) rfl
  let h39 := pos h (eq530 r) rfl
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
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  let h55 := pos h (eq726 r) rfl
  let h56 := pos h (eq727 r) rfl
  let h57 := pos h (eq728 r) rfl
  let h58 := pos h (eq729 r) rfl
  let h59 := pos h (eq177 r) rfl
  let h60 := pos h (eq179 r) rfl
  let h61 := pos h (eq181 r) rfl
  let h62 := pos h (eq183 r) rfl
  fourTest r.q 3 4 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_6_up r 4 h9 h10 h11 h12 h13)
    (cut3_6_z_up r 6 0 h14 h15 h16 h17 h18)
    (cut4_3_z_6p r 3 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_6_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_6p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut0_6_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut6_3_z_up r 0 6 h51 h52 h53 h54)
    (cut6_4_z_up r 0 3 h55 h56 h57 h58)
    (cut6_0_z_up r 0 4 h59 h60 h61 h62)

theorem seed15069 (r : Model) : Yes (asgn r) (seeds 15069) :=
  moveClause r 15069 (sparseMask 0xc800cc00cd00d400d800dc01020106010a010e011201160186018a018e0404040a0416041c0422047204740478047a047c04c004c204c4050c05120518051e0524052a05740576057a057c057e05c205c405c607b407b807be07c407ca07fe08000802080408060812081408160818081a09fd0adf0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq571 r) rfl
  let h21 := pos h (eq573 r) rfl
  let h22 := pos h (eq574 r) rfl
  let h23 := pos h (eq575 r) rfl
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
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq518 r) rfl
  let h37 := pos h (eq524 r) rfl
  let h38 := pos h (eq527 r) rfl
  let h39 := pos h (eq530 r) rfl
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
  let h51 := pos h (eq609 r) rfl
  let h52 := pos h (eq610 r) rfl
  let h53 := pos h (eq611 r) rfl
  let h54 := pos h (eq738 r) rfl
  let h55 := pos h (eq739 r) rfl
  let h56 := pos h (eq740 r) rfl
  let h57 := pos h (eq196 r) rfl
  let h58 := pos h (eq198 r) rfl
  let h59 := pos h (eq200 r) rfl
  fourTest r.q 3 4 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_7_up r 4 h9 h10 h11 h12 h13)
    (cut3_7_z_up r 7 0 h14 h15 h16 h17 h18)
    (cut4_3_z_7p r 3 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_7_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_7p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut0_7_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut7_3_z_up r 0 7 h51 h52 h53)
    (cut7_4_z_up r 0 3 h54 h55 h56)
    (cut7_0_z_up r 0 4 h57 h58 h59)

theorem seed15070 (r : Model) : Yes (asgn r) (seeds 15070) :=
  moveClause r 15070 (sparseMask 0xc800cc00d000d100d800dc01020106010a010e0112011601a601aa0404040a0410041c0422047204740476047a047c04d604d8050c05120518051e0524052a057405760578057c057e05d805da0868086c08700876087c08aa08ac08ae08b008b208bc08be08c008c208c409fd0adf0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq571 r) rfl
  let h21 := pos h (eq572 r) rfl
  let h22 := pos h (eq574 r) rfl
  let h23 := pos h (eq575 r) rfl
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
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq518 r) rfl
  let h37 := pos h (eq521 r) rfl
  let h38 := pos h (eq527 r) rfl
  let h39 := pos h (eq530 r) rfl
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
  let h51 := pos h (eq620 r) rfl
  let h52 := pos h (eq621 r) rfl
  let h53 := pos h (eq749 r) rfl
  let h54 := pos h (eq750 r) rfl
  let h55 := pos h (eq212 r) rfl
  let h56 := pos h (eq214 r) rfl
  fourTest r.q 3 4 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_8_up r 4 h9 h10 h11 h12 h13)
    (cut3_8_z_up r 8 0 h14 h15 h16 h17 h18)
    (cut4_3_z_8p r 3 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_8_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_8p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut0_8_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut8_3_z_up r 0 8 h51 h52)
    (cut8_4_z_up r 0 3 h53 h54)
    (cut8_0_z_up r 0 4 h55 h56)

theorem seed15071 (r : Model) : Yes (asgn r) (seeds 15071) :=
  moveClause r 15071 (sparseMask 0xc800cc00d000d400d500dc01020106010a010e0112011601c00404040a0410041604220472047404760478047c04ea050c05120518051e0524052a057405760578057a057e05ec090009040908090c0912093409360938093a093c0942094409460948094a09fd0adf0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq702 r) rfl
  let h8 := pos h (eq704 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq571 r) rfl
  let h21 := pos h (eq572 r) rfl
  let h22 := pos h (eq573 r) rfl
  let h23 := pos h (eq575 r) rfl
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
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq518 r) rfl
  let h37 := pos h (eq521 r) rfl
  let h38 := pos h (eq524 r) rfl
  let h39 := pos h (eq530 r) rfl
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
  let h51 := pos h (eq630 r) rfl
  let h52 := pos h (eq759 r) rfl
  let h53 := pos h (eq225 r) rfl
  fourTest r.q 3 4 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_9_up r 4 h9 h10 h11 h12 h13)
    (cut3_9_z_up r 9 0 h14 h15 h16 h17 h18)
    (cut4_3_z_9p r 3 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_9_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_9p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut0_9_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut9_3_z_up r 0 9 h51)
    (cut9_4_z_up r 0 3 h52)
    (cut9_0_z_up r 0 4 h53)

theorem seed15072 (r : Model) : Yes (asgn r) (seeds 15072) :=
  moveClause r 15072 (sparseMask 0xc800cc00d000d400d800d901020106010a010e011201160404040a04100416041c0472047404760478047a050c05120518051e0524052a057405760578057a057c09740978097c0980098409a009a209a409a609a809ac09ae09b009b209b409fd0adf0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1280 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq702 r) rfl
  let h8 := pos h (eq703 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq571 r) rfl
  let h21 := pos h (eq572 r) rfl
  let h22 := pos h (eq573 r) rfl
  let h23 := pos h (eq574 r) rfl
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
  let h35 := pos h (eq515 r) rfl
  let h36 := pos h (eq518 r) rfl
  let h37 := pos h (eq521 r) rfl
  let h38 := pos h (eq524 r) rfl
  let h39 := pos h (eq527 r) rfl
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
  fourTest r.q 3 4 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_0_10_up r 4 h9 h10 h11 h12 h13)
    (cut3_10_z_up r 10 0 h14 h15 h16 h17 h18)
    (cut4_3_z_10p r 3 h19 h20 h21 h22 h23)
    (cut4_0_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_10_z_up r 3 0 h30 h31 h32 h33 h34)
    (cut0_3_z_10p r 4 h35 h36 h37 h38 h39)
    (cut0_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut0_10_z_up r 4 0 h46 h47 h48 h49 h50)
    (cut10_3_z_up r 0 10)
    (cut10_4_z_up r 0 3)
    (cut10_0_z_up r 0 4)

theorem seed15073 (r : Model) : Yes (asgn r) (seeds 15073) :=
  moveClause r 15073 (sparseMask 0xc5023c023e024002420244025c025e02600262026402660278027a027c027e028004360438043a043c043e047404760478047a047c048e0490049204940496053c053e054005420544054605760578057a057c057e05900592059405960598063406360638063a063c066406660668066a066c067c067e0680068206840a1d0adf0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq700 r) rfl
  let h5 := pos h (eq701 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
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
  let h19 := pos h (eq571 r) rfl
  let h20 := pos h (eq572 r) rfl
  let h21 := pos h (eq573 r) rfl
  let h22 := pos h (eq574 r) rfl
  let h23 := pos h (eq575 r) rfl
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
  let h35 := pos h (eq540 r) rfl
  let h36 := pos h (eq541 r) rfl
  let h37 := pos h (eq542 r) rfl
  let h38 := pos h (eq543 r) rfl
  let h39 := pos h (eq544 r) rfl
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
  let h51 := pos h (eq584 r) rfl
  let h52 := pos h (eq585 r) rfl
  let h53 := pos h (eq586 r) rfl
  let h54 := pos h (eq587 r) rfl
  let h55 := pos h (eq588 r) rfl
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
  fourTest r.q 3 4 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_5_up r 4 h9 h10 h11 h12 h13)
    (cut3_5_z_up r 5 1 h14 h15 h16 h17 h18)
    (cut4_3_z_5p r 3 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_5_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_5p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut1_5_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut5_3_z_up r 1 5 h51 h52 h53 h54 h55)
    (cut5_4_z_up r 1 3 h56 h57 h58 h59 h60)
    (cut5_1_z_up r 1 4 h61 h62 h63 h64 h65)

theorem seed15074 (r : Model) : Yes (asgn r) (seeds 15074) :=
  moveClause r 15074 (sparseMask 0xc9023a023e024002420244025c025e0260026202640266029202940296029804340438043a043c043e047204760478047a047c04a804aa04ac04ae053c053e054005420544054605740578057a057c057e05aa05ac05ae05b007100712071407160718073c073e0740074207440752075407560758075a0a2b0adf0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq701 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq572 r) rfl
  let h21 := pos h (eq573 r) rfl
  let h22 := pos h (eq574 r) rfl
  let h23 := pos h (eq575 r) rfl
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
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq541 r) rfl
  let h37 := pos h (eq542 r) rfl
  let h38 := pos h (eq543 r) rfl
  let h39 := pos h (eq544 r) rfl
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
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  let h55 := pos h (eq726 r) rfl
  let h56 := pos h (eq727 r) rfl
  let h57 := pos h (eq728 r) rfl
  let h58 := pos h (eq729 r) rfl
  let h59 := pos h (eq330 r) rfl
  let h60 := pos h (eq331 r) rfl
  let h61 := pos h (eq332 r) rfl
  let h62 := pos h (eq333 r) rfl
  fourTest r.q 3 4 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_6_up r 4 h9 h10 h11 h12 h13)
    (cut3_6_z_up r 6 1 h14 h15 h16 h17 h18)
    (cut4_3_z_6p r 3 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_6_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_6p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut1_6_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut6_3_z_up r 1 6 h51 h52 h53 h54)
    (cut6_4_z_up r 1 3 h55 h56 h57 h58)
    (cut6_1_z_up r 1 4 h59 h60 h61 h62)

theorem seed15075 (r : Model) : Yes (asgn r) (seeds 15075) :=
  moveClause r 15075 (sparseMask 0xcd023a023c024002420244025c025e026002620264026602aa02ac02ae04340436043a043c043e047204740478047a047c04c004c204c4053c053e054005420544054605740576057a057c057e05c205c405c607d607d807da07dc07de07fe08000802080408060812081408160818081a0a370adf0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq571 r) rfl
  let h21 := pos h (eq573 r) rfl
  let h22 := pos h (eq574 r) rfl
  let h23 := pos h (eq575 r) rfl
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
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq540 r) rfl
  let h37 := pos h (eq542 r) rfl
  let h38 := pos h (eq543 r) rfl
  let h39 := pos h (eq544 r) rfl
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
  let h51 := pos h (eq609 r) rfl
  let h52 := pos h (eq610 r) rfl
  let h53 := pos h (eq611 r) rfl
  let h54 := pos h (eq738 r) rfl
  let h55 := pos h (eq739 r) rfl
  let h56 := pos h (eq740 r) rfl
  let h57 := pos h (eq342 r) rfl
  let h58 := pos h (eq343 r) rfl
  let h59 := pos h (eq344 r) rfl
  fourTest r.q 3 4 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_7_up r 4 h9 h10 h11 h12 h13)
    (cut3_7_z_up r 7 1 h14 h15 h16 h17 h18)
    (cut4_3_z_7p r 3 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_7_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_7p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut1_7_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut7_3_z_up r 1 7 h51 h52 h53)
    (cut7_4_z_up r 1 3 h54 h55 h56)
    (cut7_1_z_up r 1 4 h57 h58 h59)

theorem seed15076 (r : Model) : Yes (asgn r) (seeds 15076) :=
  moveClause r 15076 (sparseMask 0xd1023a023c023e02420244025c025e026002620264026602c002c2043404360438043c043e047204740476047a047c04d604d8053c053e0540054205440546057405760578057c057e05d805da08860888088a088c088e08aa08ac08ae08b008b208bc08be08c008c208c40a410adf0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq571 r) rfl
  let h21 := pos h (eq572 r) rfl
  let h22 := pos h (eq574 r) rfl
  let h23 := pos h (eq575 r) rfl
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
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq540 r) rfl
  let h37 := pos h (eq541 r) rfl
  let h38 := pos h (eq543 r) rfl
  let h39 := pos h (eq544 r) rfl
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
  let h51 := pos h (eq620 r) rfl
  let h52 := pos h (eq621 r) rfl
  let h53 := pos h (eq749 r) rfl
  let h54 := pos h (eq750 r) rfl
  let h55 := pos h (eq353 r) rfl
  let h56 := pos h (eq354 r) rfl
  fourTest r.q 3 4 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_8_up r 4 h9 h10 h11 h12 h13)
    (cut3_8_z_up r 8 1 h14 h15 h16 h17 h18)
    (cut4_3_z_8p r 3 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_8_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_8p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut1_8_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut8_3_z_up r 1 8 h51 h52)
    (cut8_4_z_up r 1 3 h53 h54)
    (cut8_1_z_up r 1 4 h55 h56)

theorem seed15077 (r : Model) : Yes (asgn r) (seeds 15077) :=
  moveClause r 15077 (sparseMask 0xd5023a023c023e02400244025c025e026002620264026602d4043404360438043a043e0472047404760478047c04ea053c053e0540054205440546057405760578057a057e05ec0918091a091c091e0920093409360938093a093c0942094409460948094a0a490adf0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq702 r) rfl
  let h8 := pos h (eq704 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq571 r) rfl
  let h21 := pos h (eq572 r) rfl
  let h22 := pos h (eq573 r) rfl
  let h23 := pos h (eq575 r) rfl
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
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq540 r) rfl
  let h37 := pos h (eq541 r) rfl
  let h38 := pos h (eq542 r) rfl
  let h39 := pos h (eq544 r) rfl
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
  let h51 := pos h (eq630 r) rfl
  let h52 := pos h (eq759 r) rfl
  let h53 := pos h (eq363 r) rfl
  fourTest r.q 3 4 1 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_9_up r 4 h9 h10 h11 h12 h13)
    (cut3_9_z_up r 9 1 h14 h15 h16 h17 h18)
    (cut4_3_z_9p r 3 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_9_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_9p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut1_9_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut9_3_z_up r 1 9 h51)
    (cut9_4_z_up r 1 3 h52)
    (cut9_1_z_up r 1 4 h53)

theorem seed15078 (r : Model) : Yes (asgn r) (seeds 15078) :=
  moveClause r 15078 (sparseMask 0xd9023a023c023e02400242025c025e0260026202640266043404360438043a043c0472047404760478047a053c053e0540054205440546057405760578057a057c0988098a098c098e099009a009a209a409a609a809ac09ae09b009b209b40a4d0adf0b25) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1428 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq702 r) rfl
  let h8 := pos h (eq703 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq571 r) rfl
  let h21 := pos h (eq572 r) rfl
  let h22 := pos h (eq573 r) rfl
  let h23 := pos h (eq574 r) rfl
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
  let h35 := pos h (eq539 r) rfl
  let h36 := pos h (eq540 r) rfl
  let h37 := pos h (eq541 r) rfl
  let h38 := pos h (eq542 r) rfl
  let h39 := pos h (eq543 r) rfl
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
  fourTest r.q 3 4 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_1_10_up r 4 h9 h10 h11 h12 h13)
    (cut3_10_z_up r 10 1 h14 h15 h16 h17 h18)
    (cut4_3_z_10p r 3 h19 h20 h21 h22 h23)
    (cut4_1_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_10_z_up r 3 1 h30 h31 h32 h33 h34)
    (cut1_3_z_10p r 4 h35 h36 h37 h38 h39)
    (cut1_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut1_10_z_up r 4 1 h46 h47 h48 h49 h50)
    (cut10_3_z_up r 1 10)
    (cut10_4_z_up r 1 3)
    (cut10_1_z_up r 1 4)

theorem seed15079 (r : Model) : Yes (asgn r) (seeds 15079) :=
  moveClause r 15079 (sparseMask 0xc90348034c034e03500352036a036c036e03700372037403a003a203a403a60450045404560458045a047204760478047a047c04a804aa04ac04ae0558055a055c055e0560056205740578057a057c057e05aa05ac05ae05b007260728072a072c072e073c073e0740074207440752075407560758075a0a970adf0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq701 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq572 r) rfl
  let h21 := pos h (eq573 r) rfl
  let h22 := pos h (eq574 r) rfl
  let h23 := pos h (eq575 r) rfl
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
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq555 r) rfl
  let h37 := pos h (eq556 r) rfl
  let h38 := pos h (eq557 r) rfl
  let h39 := pos h (eq558 r) rfl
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
  let h51 := pos h (eq597 r) rfl
  let h52 := pos h (eq598 r) rfl
  let h53 := pos h (eq599 r) rfl
  let h54 := pos h (eq600 r) rfl
  let h55 := pos h (eq726 r) rfl
  let h56 := pos h (eq727 r) rfl
  let h57 := pos h (eq728 r) rfl
  let h58 := pos h (eq729 r) rfl
  let h59 := pos h (eq465 r) rfl
  let h60 := pos h (eq466 r) rfl
  let h61 := pos h (eq467 r) rfl
  let h62 := pos h (eq468 r) rfl
  fourTest r.q 3 4 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_6_up r 4 h9 h10 h11 h12 h13)
    (cut3_6_z_up r 6 2 h14 h15 h16 h17 h18)
    (cut4_3_z_6p r 3 h19 h20 h21 h22 h23)
    (cut4_2_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_6_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_6p r 4 h35 h36 h37 h38 h39)
    (cut2_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut2_6_z_up r 4 2 h46 h47 h48 h49 h50)
    (cut6_3_z_up r 2 6 h51 h52 h53 h54)
    (cut6_4_z_up r 2 3 h55 h56 h57 h58)
    (cut6_2_z_up r 2 4 h59 h60 h61 h62)

theorem seed15080 (r : Model) : Yes (asgn r) (seeds 15080) :=
  moveClause r 15080 (sparseMask 0xcd0348034a034e03500352036a036c036e03700372037403b803ba03bc0450045204560458045a047204740478047a047c04c004c204c40558055a055c055e0560056205740576057a057c057e05c205c405c607ea07ec07ee07f007f207fe08000802080408060812081408160818081a0aa10adf0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq571 r) rfl
  let h21 := pos h (eq573 r) rfl
  let h22 := pos h (eq574 r) rfl
  let h23 := pos h (eq575 r) rfl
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
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq554 r) rfl
  let h37 := pos h (eq556 r) rfl
  let h38 := pos h (eq557 r) rfl
  let h39 := pos h (eq558 r) rfl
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
  let h51 := pos h (eq609 r) rfl
  let h52 := pos h (eq610 r) rfl
  let h53 := pos h (eq611 r) rfl
  let h54 := pos h (eq738 r) rfl
  let h55 := pos h (eq739 r) rfl
  let h56 := pos h (eq740 r) rfl
  let h57 := pos h (eq477 r) rfl
  let h58 := pos h (eq478 r) rfl
  let h59 := pos h (eq479 r) rfl
  fourTest r.q 3 4 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_7_up r 4 h9 h10 h11 h12 h13)
    (cut3_7_z_up r 7 2 h14 h15 h16 h17 h18)
    (cut4_3_z_7p r 3 h19 h20 h21 h22 h23)
    (cut4_2_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_7_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_7p r 4 h35 h36 h37 h38 h39)
    (cut2_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut2_7_z_up r 4 2 h46 h47 h48 h49 h50)
    (cut7_3_z_up r 2 7 h51 h52 h53)
    (cut7_4_z_up r 2 3 h54 h55 h56)
    (cut7_2_z_up r 2 4 h57 h58 h59)

theorem seed15081 (r : Model) : Yes (asgn r) (seeds 15081) :=
  moveClause r 15081 (sparseMask 0xd10348034a034c03500352036a036c036e03700372037403ce03d00450045204540458045a047204740476047a047c04d604d80558055a055c055e05600562057405760578057c057e05d805da0898089a089c089e08a008aa08ac08ae08b008b208bc08be08c008c208c40aa90adf0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq571 r) rfl
  let h21 := pos h (eq572 r) rfl
  let h22 := pos h (eq574 r) rfl
  let h23 := pos h (eq575 r) rfl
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
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq554 r) rfl
  let h37 := pos h (eq555 r) rfl
  let h38 := pos h (eq557 r) rfl
  let h39 := pos h (eq558 r) rfl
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
  let h51 := pos h (eq620 r) rfl
  let h52 := pos h (eq621 r) rfl
  let h53 := pos h (eq749 r) rfl
  let h54 := pos h (eq750 r) rfl
  let h55 := pos h (eq488 r) rfl
  let h56 := pos h (eq489 r) rfl
  fourTest r.q 3 4 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_8_up r 4 h9 h10 h11 h12 h13)
    (cut3_8_z_up r 8 2 h14 h15 h16 h17 h18)
    (cut4_3_z_8p r 3 h19 h20 h21 h22 h23)
    (cut4_2_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_8_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_8p r 4 h35 h36 h37 h38 h39)
    (cut2_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut2_8_z_up r 4 2 h46 h47 h48 h49 h50)
    (cut8_3_z_up r 2 8 h51 h52)
    (cut8_4_z_up r 2 3 h53 h54)
    (cut8_2_z_up r 2 4 h55 h56)

theorem seed15082 (r : Model) : Yes (asgn r) (seeds 15082) :=
  moveClause r 15082 (sparseMask 0xd50348034a034c034e0352036a036c036e03700372037403e20450045204540456045a0472047404760478047c04ea0558055a055c055e05600562057405760578057a057e05ec09260928092a092c092e093409360938093a093c0942094409460948094a0aaf0adf0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq702 r) rfl
  let h8 := pos h (eq704 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq571 r) rfl
  let h21 := pos h (eq572 r) rfl
  let h22 := pos h (eq573 r) rfl
  let h23 := pos h (eq575 r) rfl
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
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq554 r) rfl
  let h37 := pos h (eq555 r) rfl
  let h38 := pos h (eq556 r) rfl
  let h39 := pos h (eq558 r) rfl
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
  let h51 := pos h (eq630 r) rfl
  let h52 := pos h (eq759 r) rfl
  let h53 := pos h (eq498 r) rfl
  fourTest r.q 3 4 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_9_up r 4 h9 h10 h11 h12 h13)
    (cut3_9_z_up r 9 2 h14 h15 h16 h17 h18)
    (cut4_3_z_9p r 3 h19 h20 h21 h22 h23)
    (cut4_2_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_9_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_9p r 4 h35 h36 h37 h38 h39)
    (cut2_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut2_9_z_up r 4 2 h46 h47 h48 h49 h50)
    (cut9_3_z_up r 2 9 h51)
    (cut9_4_z_up r 2 3 h52)
    (cut9_2_z_up r 2 4 h53)

theorem seed15083 (r : Model) : Yes (asgn r) (seeds 15083) :=
  moveClause r 15083 (sparseMask 0xd90348034a034c034e0350036a036c036e037003720374045004520454045604580472047404760478047a0558055a055c055e05600562057405760578057a057c099409960998099a099c09a009a209a409a609a809ac09ae09b009b209b40ab30adf0b33) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1435 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq702 r) rfl
  let h8 := pos h (eq703 r) rfl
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
  let h19 := pos h (eq570 r) rfl
  let h20 := pos h (eq571 r) rfl
  let h21 := pos h (eq572 r) rfl
  let h22 := pos h (eq573 r) rfl
  let h23 := pos h (eq574 r) rfl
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
  let h35 := pos h (eq553 r) rfl
  let h36 := pos h (eq554 r) rfl
  let h37 := pos h (eq555 r) rfl
  let h38 := pos h (eq556 r) rfl
  let h39 := pos h (eq557 r) rfl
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
  fourTest r.q 3 4 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_2_10_up r 4 h9 h10 h11 h12 h13)
    (cut3_10_z_up r 10 2 h14 h15 h16 h17 h18)
    (cut4_3_z_10p r 3 h19 h20 h21 h22 h23)
    (cut4_2_z_up r 3 4 h24 h25 h26 h27 h28 h29)
    (cut4_10_z_up r 3 2 h30 h31 h32 h33 h34)
    (cut2_3_z_10p r 4 h35 h36 h37 h38 h39)
    (cut2_4_z_up r 4 3 h40 h41 h42 h43 h44 h45)
    (cut2_10_z_up r 4 2 h46 h47 h48 h49 h50)
    (cut10_3_z_up r 2 10)
    (cut10_4_z_up r 2 3)
    (cut10_2_z_up r 2 4)

theorem seed15084 (r : Model) : Yes (asgn r) (seeds 15084) :=
  moveClause r 15084 (sparseMask 0xc5047404760478047a047c049004920494049604a804aa04ac04ae05760578057a057c057e059205940596059805aa05ac05ae05b0060906660668066a066c067e068006820684069406960698069a073e0740074207440752075407560758075a0768076a076c076e0adf0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1454 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq700 r) rfl
  let h5 := pos h (eq701 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq928 r) rfl
  let h10 := pos h (eq929 r) rfl
  let h11 := pos h (eq930 r) rfl
  let h12 := pos h (eq931 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq571 r) rfl
  let h18 := pos h (eq572 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq938 r) rfl
  let h23 := pos h (eq939 r) rfl
  let h24 := pos h (eq940 r) rfl
  let h25 := pos h (eq941 r) rfl
  let h26 := pos h (eq942 r) rfl
  let h27 := pos h (eq832 r) rfl
  let h28 := pos h (eq833 r) rfl
  let h29 := pos h (eq834 r) rfl
  let h30 := pos h (eq835 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq599 r) rfl
  let h34 := pos h (eq600 r) rfl
  let h35 := pos h (eq726 r) rfl
  let h36 := pos h (eq727 r) rfl
  let h37 := pos h (eq728 r) rfl
  let h38 := pos h (eq729 r) rfl
  let h39 := pos h (eq843 r) rfl
  let h40 := pos h (eq844 r) rfl
  let h41 := pos h (eq845 r) rfl
  let h42 := pos h (eq846 r) rfl
  let h43 := pos h (eq585 r) rfl
  let h44 := pos h (eq586 r) rfl
  let h45 := pos h (eq587 r) rfl
  let h46 := pos h (eq588 r) rfl
  let h47 := pos h (eq714 r) rfl
  let h48 := pos h (eq715 r) rfl
  let h49 := pos h (eq716 r) rfl
  let h50 := pos h (eq717 r) rfl
  let h51 := pos h (eq949 r) rfl
  let h52 := pos h (eq950 r) rfl
  let h53 := pos h (eq951 r) rfl
  let h54 := pos h (eq952 r) rfl
  fourTest r.q 3 4 6 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_6_5_up r 4 h9 h10 h11 h12)
    (cut3_5_z_6p r 5 h13 h14 h15 h16)
    (cut4_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut4_6_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_5_z_6p r 3 h27 h28 h29 h30)
    (cut6_3_z_up r 4 5 h31 h32 h33 h34)
    (cut6_4_z_up r 4 3 h35 h36 h37 h38)
    (cut6_5_z_up r 4 6 h39 h40 h41 h42)
    (cut5_3_6_up r 5 h43 h44 h45 h46)
    (cut5_4_6_up r 3 h47 h48 h49 h50)
    (cut5_6_z_up r 6 4 h51 h52 h53 h54)

theorem seed15085 (r : Model) : Yes (asgn r) (seeds 15085) :=
  moveClause r 15085 (sparseMask 0xc5047404760478047a047c048e04920494049604c004c204c405760578057a057c057e059005940596059805c205c405c6060f06640668066a066c067c06800682068406aa06ac06ae08000802080408060812081408160818081a08260828082a082c0adf0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq700 r) rfl
  let h5 := pos h (eq701 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1025 r) rfl
  let h10 := pos h (eq1026 r) rfl
  let h11 := pos h (eq1027 r) rfl
  let h12 := pos h (eq1028 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq571 r) rfl
  let h18 := pos h (eq572 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq831 r) rfl
  let h28 := pos h (eq833 r) rfl
  let h29 := pos h (eq834 r) rfl
  let h30 := pos h (eq835 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq611 r) rfl
  let h34 := pos h (eq738 r) rfl
  let h35 := pos h (eq739 r) rfl
  let h36 := pos h (eq740 r) rfl
  let h37 := pos h (eq854 r) rfl
  let h38 := pos h (eq855 r) rfl
  let h39 := pos h (eq856 r) rfl
  let h40 := pos h (eq584 r) rfl
  let h41 := pos h (eq586 r) rfl
  let h42 := pos h (eq587 r) rfl
  let h43 := pos h (eq588 r) rfl
  let h44 := pos h (eq713 r) rfl
  let h45 := pos h (eq715 r) rfl
  let h46 := pos h (eq716 r) rfl
  let h47 := pos h (eq717 r) rfl
  let h48 := pos h (eq1044 r) rfl
  let h49 := pos h (eq1045 r) rfl
  let h50 := pos h (eq1046 r) rfl
  let h51 := pos h (eq1047 r) rfl
  fourTest r.q 3 4 7 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_5_up r 4 h9 h10 h11 h12)
    (cut3_5_z_7p r 5 h13 h14 h15 h16)
    (cut4_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_5_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_up r 4 5 h31 h32 h33)
    (cut7_4_z_up r 4 3 h34 h35 h36)
    (cut7_5_z_up r 4 7 h37 h38 h39)
    (cut5_3_7_up r 5 h40 h41 h42 h43)
    (cut5_4_7_up r 3 h44 h45 h46 h47)
    (cut5_7_z_up r 7 4 h48 h49 h50 h51)

theorem seed15086 (r : Model) : Yes (asgn r) (seeds 15086) :=
  moveClause r 15086 (sparseMask 0xc9047204760478047a047c04aa04ac04ae04c004c204c405740578057a057c057e05ac05ae05b005c205c405c606ed073c074007420744075207560758075a077c077e078007fe0802080408060812081408160818081a0838083a083c0adf0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq701 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1026 r) rfl
  let h11 := pos h (eq1027 r) rfl
  let h12 := pos h (eq1028 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq572 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq938 r) rfl
  let h28 := pos h (eq940 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq942 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq611 r) rfl
  let h34 := pos h (eq738 r) rfl
  let h35 := pos h (eq739 r) rfl
  let h36 := pos h (eq740 r) rfl
  let h37 := pos h (eq959 r) rfl
  let h38 := pos h (eq960 r) rfl
  let h39 := pos h (eq961 r) rfl
  let h40 := pos h (eq598 r) rfl
  let h41 := pos h (eq599 r) rfl
  let h42 := pos h (eq600 r) rfl
  let h43 := pos h (eq727 r) rfl
  let h44 := pos h (eq728 r) rfl
  let h45 := pos h (eq729 r) rfl
  let h46 := pos h (eq1053 r) rfl
  let h47 := pos h (eq1054 r) rfl
  let h48 := pos h (eq1055 r) rfl
  fourTest r.q 3 4 7 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_6_up r 4 h9 h10 h11 h12)
    (cut3_6_z_7p r 6 h13 h14 h15 h16)
    (cut4_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_6_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_up r 4 6 h31 h32 h33)
    (cut7_4_z_up r 4 3 h34 h35 h36)
    (cut7_6_z_up r 4 7 h37 h38 h39)
    (cut6_3_7_up r 6 h40 h41 h42)
    (cut6_4_7_up r 3 h43 h44 h45)
    (cut6_7_z_up r 7 4 h46 h47 h48)

theorem seed15087 (r : Model) : Yes (asgn r) (seeds 15087) :=
  moveClause r 15087 (sparseMask 0xd50472047404760478047c04c004c404ea057405760578057a057e05c205c405c605ec07fe0800080208060812081408160818081a0856090509340936093a093c094209440948094a096609680adf0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq702 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1025 r) rfl
  let h11 := pos h (eq1026 r) rfl
  let h12 := pos h (eq1028 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1180 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq571 r) rfl
  let h19 := pos h (eq572 r) rfl
  let h20 := pos h (eq573 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq1186 r) rfl
  let h28 := pos h (eq1187 r) rfl
  let h29 := pos h (eq1189 r) rfl
  let h30 := pos h (eq1190 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq611 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq1204 r) rfl
  let h37 := pos h (eq1205 r) rfl
  let h38 := pos h (eq630 r) rfl
  let h39 := pos h (eq759 r) rfl
  let h40 := pos h (eq1068 r) rfl
  fourTest r.q 3 4 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_9_up r 4 h9 h10 h11 h12)
    (cut3_9_z_7p r 9 h13 h14 h15 h16)
    (cut4_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_9_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_9p r 4 h31 h32)
    (cut7_4_z_up r 4 3 h33 h34 h35)
    (cut7_9_z_up r 4 7 h36 h37)
    (cut9_3_z_up r 7 9 h38)
    (cut9_4_z_up r 7 3 h39)
    (cut9_7_z_up r 7 4 h40)

theorem seed15088 (r : Model) : Yes (asgn r) (seeds 15088) :=
  moveClause r 15088 (sparseMask 0xd90472047404760478047a04c004c2057405760578057a057c05c205c405c607fe0800080208040812081408160818081a097909a009a209a609a809ac09ae09b209b409ca09cc0adf0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1459 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq702 r) rfl
  let h8 := pos h (eq703 r) rfl
  let h9 := pos h (eq1024 r) rfl
  let h10 := pos h (eq1025 r) rfl
  let h11 := pos h (eq1026 r) rfl
  let h12 := pos h (eq1027 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1236 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq571 r) rfl
  let h19 := pos h (eq572 r) rfl
  let h20 := pos h (eq573 r) rfl
  let h21 := pos h (eq574 r) rfl
  let h22 := pos h (eq1034 r) rfl
  let h23 := pos h (eq1035 r) rfl
  let h24 := pos h (eq1036 r) rfl
  let h25 := pos h (eq1037 r) rfl
  let h26 := pos h (eq1038 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1240 r) rfl
  let h29 := pos h (eq1242 r) rfl
  let h30 := pos h (eq1243 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq740 r) rfl
  let h36 := pos h (eq1254 r) rfl
  let h37 := pos h (eq1255 r) rfl
  fourTest r.q 3 4 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_7_10_up r 4 h9 h10 h11 h12)
    (cut3_10_z_7p r 10 h13 h14 h15 h16)
    (cut4_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut4_7_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_10_z_7p r 3 h27 h28 h29 h30)
    (cut7_3_z_10p r 4 h31 h32)
    (cut7_4_z_up r 4 3 h33 h34 h35)
    (cut7_10_z_up r 4 7 h36 h37)
    (cut10_3_z_up r 7 10)
    (cut10_4_z_up r 7 3)
    (cut10_7_z_up r 7 4)

theorem seed15089 (r : Model) : Yes (asgn r) (seeds 15089) :=
  moveClause r 15089 (sparseMask 0xc5047404760478047a047c048e04900494049604d604d805760578057a057c057e059005920596059805d805da061506640666066a066c067c067e0682068406be06c008ac08ae08b008b208bc08be08c008c208c408ce08d008d208d40adf0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq700 r) rfl
  let h5 := pos h (eq701 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1111 r) rfl
  let h10 := pos h (eq1112 r) rfl
  let h11 := pos h (eq1113 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq571 r) rfl
  let h18 := pos h (eq572 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq831 r) rfl
  let h28 := pos h (eq832 r) rfl
  let h29 := pos h (eq834 r) rfl
  let h30 := pos h (eq835 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq621 r) rfl
  let h33 := pos h (eq749 r) rfl
  let h34 := pos h (eq750 r) rfl
  let h35 := pos h (eq864 r) rfl
  let h36 := pos h (eq865 r) rfl
  let h37 := pos h (eq584 r) rfl
  let h38 := pos h (eq585 r) rfl
  let h39 := pos h (eq587 r) rfl
  let h40 := pos h (eq588 r) rfl
  let h41 := pos h (eq713 r) rfl
  let h42 := pos h (eq714 r) rfl
  let h43 := pos h (eq716 r) rfl
  let h44 := pos h (eq717 r) rfl
  let h45 := pos h (eq1128 r) rfl
  let h46 := pos h (eq1129 r) rfl
  let h47 := pos h (eq1130 r) rfl
  let h48 := pos h (eq1131 r) rfl
  fourTest r.q 3 4 8 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_5_up r 4 h9 h10 h11 h12)
    (cut3_5_z_8p r 5 h13 h14 h15 h16)
    (cut4_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_5_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_up r 4 5 h31 h32)
    (cut8_4_z_up r 4 3 h33 h34)
    (cut8_5_z_up r 4 8 h35 h36)
    (cut5_3_8_up r 5 h37 h38 h39 h40)
    (cut5_4_8_up r 3 h41 h42 h43 h44)
    (cut5_8_z_up r 8 4 h45 h46 h47 h48)

theorem seed15090 (r : Model) : Yes (asgn r) (seeds 15090) :=
  moveClause r 15090 (sparseMask 0xc9047204760478047a047c04a804ac04ae04d604d805740578057a057c057e05aa05ae05b005d805da06f3073c073e07420744075207540758075a078e079008aa08ae08b008b208bc08be08c008c208c408de08e008e20adf0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq701 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1112 r) rfl
  let h11 := pos h (eq1113 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq572 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq938 r) rfl
  let h28 := pos h (eq939 r) rfl
  let h29 := pos h (eq941 r) rfl
  let h30 := pos h (eq942 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq621 r) rfl
  let h33 := pos h (eq749 r) rfl
  let h34 := pos h (eq750 r) rfl
  let h35 := pos h (eq968 r) rfl
  let h36 := pos h (eq969 r) rfl
  let h37 := pos h (eq597 r) rfl
  let h38 := pos h (eq599 r) rfl
  let h39 := pos h (eq600 r) rfl
  let h40 := pos h (eq726 r) rfl
  let h41 := pos h (eq728 r) rfl
  let h42 := pos h (eq729 r) rfl
  let h43 := pos h (eq1136 r) rfl
  let h44 := pos h (eq1137 r) rfl
  let h45 := pos h (eq1138 r) rfl
  fourTest r.q 3 4 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_6_up r 4 h9 h10 h11 h12)
    (cut3_6_z_8p r 6 h13 h14 h15 h16)
    (cut4_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_6_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_up r 4 6 h31 h32)
    (cut8_4_z_up r 4 3 h33 h34)
    (cut8_6_z_up r 4 8 h35 h36)
    (cut6_3_8_up r 6 h37 h38 h39)
    (cut6_4_8_up r 3 h40 h41 h42)
    (cut6_8_z_up r 8 4 h43 h44 h45)

theorem seed15091 (r : Model) : Yes (asgn r) (seeds 15091) :=
  moveClause r 15091 (sparseMask 0xcd047204740478047a047c04c204c404d604d805740576057a057c057e05c405c605d805da07bb07fe080008040806081208140818081a0848084a08aa08ac08b008b208bc08be08c008c208c408ec08ee0adf0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1111 r) rfl
  let h11 := pos h (eq1113 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1025 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq571 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq1034 r) rfl
  let h28 := pos h (eq1035 r) rfl
  let h29 := pos h (eq1037 r) rfl
  let h30 := pos h (eq1038 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq621 r) rfl
  let h33 := pos h (eq749 r) rfl
  let h34 := pos h (eq750 r) rfl
  let h35 := pos h (eq1061 r) rfl
  let h36 := pos h (eq1062 r) rfl
  let h37 := pos h (eq610 r) rfl
  let h38 := pos h (eq611 r) rfl
  let h39 := pos h (eq739 r) rfl
  let h40 := pos h (eq740 r) rfl
  let h41 := pos h (eq1143 r) rfl
  let h42 := pos h (eq1144 r) rfl
  fourTest r.q 3 4 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_7_up r 4 h9 h10 h11 h12)
    (cut3_7_z_8p r 7 h13 h14 h15 h16)
    (cut4_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_7_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_up r 4 7 h31 h32)
    (cut8_4_z_up r 4 3 h33 h34)
    (cut8_7_z_up r 4 8 h35 h36)
    (cut7_3_8_up r 7 h37 h38)
    (cut7_4_8_up r 3 h39 h40)
    (cut7_8_z_up r 8 4 h41 h42)

theorem seed15092 (r : Model) : Yes (asgn r) (seeds 15092) :=
  moveClause r 15092 (sparseMask 0xd50472047404760478047c04d804ea057405760578057a057e05d805da05ec08aa08ac08ae08b208bc08be08c008c208c408f60909093409360938093c094209440946094a096e0adf0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq702 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1111 r) rfl
  let h11 := pos h (eq1112 r) rfl
  let h12 := pos h (eq1114 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1180 r) rfl
  let h15 := pos h (eq1181 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq571 r) rfl
  let h19 := pos h (eq572 r) rfl
  let h20 := pos h (eq573 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq1186 r) rfl
  let h28 := pos h (eq1187 r) rfl
  let h29 := pos h (eq1188 r) rfl
  let h30 := pos h (eq1190 r) rfl
  let h31 := pos h (eq621 r) rfl
  let h32 := pos h (eq749 r) rfl
  let h33 := pos h (eq750 r) rfl
  let h34 := pos h (eq1208 r) rfl
  let h35 := pos h (eq630 r) rfl
  let h36 := pos h (eq759 r) rfl
  let h37 := pos h (eq1148 r) rfl
  fourTest r.q 3 4 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_9_up r 4 h9 h10 h11 h12)
    (cut3_9_z_8p r 9 h13 h14 h15 h16)
    (cut4_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_9_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_9p r 4 h31)
    (cut8_4_z_up r 4 3 h32 h33)
    (cut8_9_z_up r 4 8 h34)
    (cut9_3_z_up r 8 9 h35)
    (cut9_4_z_up r 8 3 h36)
    (cut9_8_z_up r 8 4 h37)

theorem seed15093 (r : Model) : Yes (asgn r) (seeds 15093) :=
  moveClause r 15093 (sparseMask 0xd90472047404760478047a04d6057405760578057a057c05d805da08aa08ac08ae08b008bc08be08c008c208c4097d09a009a209a409a809ac09ae09b009b409d00adf0b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1463 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq702 r) rfl
  let h8 := pos h (eq703 r) rfl
  let h9 := pos h (eq1110 r) rfl
  let h10 := pos h (eq1111 r) rfl
  let h11 := pos h (eq1112 r) rfl
  let h12 := pos h (eq1113 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq571 r) rfl
  let h19 := pos h (eq572 r) rfl
  let h20 := pos h (eq573 r) rfl
  let h21 := pos h (eq574 r) rfl
  let h22 := pos h (eq1119 r) rfl
  let h23 := pos h (eq1120 r) rfl
  let h24 := pos h (eq1121 r) rfl
  let h25 := pos h (eq1122 r) rfl
  let h26 := pos h (eq1123 r) rfl
  let h27 := pos h (eq1239 r) rfl
  let h28 := pos h (eq1240 r) rfl
  let h29 := pos h (eq1241 r) rfl
  let h30 := pos h (eq1243 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq749 r) rfl
  let h33 := pos h (eq750 r) rfl
  let h34 := pos h (eq1257 r) rfl
  fourTest r.q 3 4 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_8_10_up r 4 h9 h10 h11 h12)
    (cut3_10_z_8p r 10 h13 h14 h15 h16)
    (cut4_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut4_8_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_10_z_8p r 3 h27 h28 h29 h30)
    (cut8_3_z_10p r 4 h31)
    (cut8_4_z_up r 4 3 h32 h33)
    (cut8_10_z_up r 4 8 h34)
    (cut10_3_z_up r 8 10)
    (cut10_4_z_up r 8 3)
    (cut10_8_z_up r 8 4)

theorem seed15094 (r : Model) : Yes (asgn r) (seeds 15094) :=
  moveClause r 15094 (sparseMask 0xc5047404760478047a047c048e04900492049604ea05760578057a057c057e059005920594059805ec061b066406660668066c067c067e0680068406d009360938093a093c0942094409460948094a09500952095409560adf0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq700 r) rfl
  let h5 := pos h (eq701 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1180 r) rfl
  let h10 := pos h (eq1181 r) rfl
  let h11 := pos h (eq1182 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq571 r) rfl
  let h18 := pos h (eq572 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq831 r) rfl
  let h28 := pos h (eq832 r) rfl
  let h29 := pos h (eq833 r) rfl
  let h30 := pos h (eq835 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq873 r) rfl
  let h34 := pos h (eq584 r) rfl
  let h35 := pos h (eq585 r) rfl
  let h36 := pos h (eq586 r) rfl
  let h37 := pos h (eq588 r) rfl
  let h38 := pos h (eq713 r) rfl
  let h39 := pos h (eq714 r) rfl
  let h40 := pos h (eq715 r) rfl
  let h41 := pos h (eq717 r) rfl
  let h42 := pos h (eq1193 r) rfl
  let h43 := pos h (eq1194 r) rfl
  let h44 := pos h (eq1195 r) rfl
  let h45 := pos h (eq1196 r) rfl
  fourTest r.q 3 4 9 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_5_up r 4 h9 h10 h11 h12)
    (cut3_5_z_9p r 5 h13 h14 h15 h16)
    (cut4_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_5_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 4 5 h31)
    (cut9_4_z_up r 4 3 h32)
    (cut9_5_z_up r 4 9 h33)
    (cut5_3_9_up r 5 h34 h35 h36 h37)
    (cut5_4_9_up r 3 h38 h39 h40 h41)
    (cut5_9_z_up r 9 4 h42 h43 h44 h45)

theorem seed15095 (r : Model) : Yes (asgn r) (seeds 15095) :=
  moveClause r 15095 (sparseMask 0xc9047204760478047a047c04a804aa04ae04ea05740578057a057c057e05aa05ac05b005ec06f9073c073e07400744075207540756075a079e09340938093a093c0942094409460948094a095c095e09600adf0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq701 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1181 r) rfl
  let h11 := pos h (eq1182 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq572 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq938 r) rfl
  let h28 := pos h (eq939 r) rfl
  let h29 := pos h (eq940 r) rfl
  let h30 := pos h (eq942 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq976 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq600 r) rfl
  let h37 := pos h (eq726 r) rfl
  let h38 := pos h (eq727 r) rfl
  let h39 := pos h (eq729 r) rfl
  let h40 := pos h (eq1199 r) rfl
  let h41 := pos h (eq1200 r) rfl
  let h42 := pos h (eq1201 r) rfl
  fourTest r.q 3 4 9 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_6_up r 4 h9 h10 h11 h12)
    (cut3_6_z_9p r 6 h13 h14 h15 h16)
    (cut4_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_6_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 4 6 h31)
    (cut9_4_z_up r 4 3 h32)
    (cut9_6_z_up r 4 9 h33)
    (cut6_3_9_up r 6 h34 h35 h36)
    (cut6_4_9_up r 3 h37 h38 h39)
    (cut6_9_z_up r 9 4 h40 h41 h42)

theorem seed15096 (r : Model) : Yes (asgn r) (seeds 15096) :=
  moveClause r 15096 (sparseMask 0xcd047204740478047a047c04c004c404ea05740576057a057c057e05c205c605ec07c107fe080008020806081208140816081a085609340936093a093c0942094409460948094a096609680adf0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1180 r) rfl
  let h11 := pos h (eq1182 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1025 r) rfl
  let h15 := pos h (eq1026 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq571 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq1034 r) rfl
  let h28 := pos h (eq1035 r) rfl
  let h29 := pos h (eq1036 r) rfl
  let h30 := pos h (eq1038 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq609 r) rfl
  let h35 := pos h (eq611 r) rfl
  let h36 := pos h (eq738 r) rfl
  let h37 := pos h (eq740 r) rfl
  let h38 := pos h (eq1204 r) rfl
  let h39 := pos h (eq1205 r) rfl
  fourTest r.q 3 4 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_7_up r 4 h9 h10 h11 h12)
    (cut3_7_z_9p r 7 h13 h14 h15 h16)
    (cut4_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_7_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 4 7 h31)
    (cut9_4_z_up r 4 3 h32)
    (cut9_7_z_up r 4 9 h33)
    (cut7_3_9_up r 7 h34 h35)
    (cut7_4_9_up r 3 h36 h37)
    (cut7_9_z_up r 9 4 h38 h39)

theorem seed15097 (r : Model) : Yes (asgn r) (seeds 15097) :=
  moveClause r 15097 (sparseMask 0xd1047204740476047a047c04d804ea057405760578057c057e05da05ec087308aa08ac08ae08b208bc08be08c008c408f6093409360938093c0942094409460948094a096e0adf0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1180 r) rfl
  let h11 := pos h (eq1181 r) rfl
  let h12 := pos h (eq1183 r) rfl
  let h13 := pos h (eq1110 r) rfl
  let h14 := pos h (eq1111 r) rfl
  let h15 := pos h (eq1112 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq571 r) rfl
  let h19 := pos h (eq572 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1186 r) rfl
  let h23 := pos h (eq1187 r) rfl
  let h24 := pos h (eq1188 r) rfl
  let h25 := pos h (eq1189 r) rfl
  let h26 := pos h (eq1190 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1121 r) rfl
  let h30 := pos h (eq1123 r) rfl
  let h31 := pos h (eq630 r) rfl
  let h32 := pos h (eq759 r) rfl
  let h33 := pos h (eq1148 r) rfl
  let h34 := pos h (eq621 r) rfl
  let h35 := pos h (eq750 r) rfl
  let h36 := pos h (eq1208 r) rfl
  fourTest r.q 3 4 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_8_up r 4 h9 h10 h11 h12)
    (cut3_8_z_9p r 8 h13 h14 h15 h16)
    (cut4_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_8_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_up r 4 8 h31)
    (cut9_4_z_up r 4 3 h32)
    (cut9_8_z_up r 4 9 h33)
    (cut8_3_9_up r 8 h34)
    (cut8_4_9_up r 3 h35)
    (cut8_9_z_up r 9 4 h36)

theorem seed15098 (r : Model) : Yes (asgn r) (seeds 15098) :=
  moveClause r 15098 (sparseMask 0xd90472047404760478047a057405760578057a057c05ec093409360938093a0942094409460948094a098109a009a209a409a609ac09ae09b009b20adf0b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1466 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq702 r) rfl
  let h8 := pos h (eq703 r) rfl
  let h9 := pos h (eq1179 r) rfl
  let h10 := pos h (eq1180 r) rfl
  let h11 := pos h (eq1181 r) rfl
  let h12 := pos h (eq1182 r) rfl
  let h13 := pos h (eq1233 r) rfl
  let h14 := pos h (eq1234 r) rfl
  let h15 := pos h (eq1235 r) rfl
  let h16 := pos h (eq1236 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq571 r) rfl
  let h19 := pos h (eq572 r) rfl
  let h20 := pos h (eq573 r) rfl
  let h21 := pos h (eq574 r) rfl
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
  fourTest r.q 3 4 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_4_10_up r 3 h4 h5 h6 h7 h8)
    (cut3_9_10_up r 4 h9 h10 h11 h12)
    (cut3_10_z_9p r 10 h13 h14 h15 h16)
    (cut4_3_z_10p r 3 h17 h18 h19 h20 h21)
    (cut4_9_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_10_z_9p r 3 h27 h28 h29 h30)
    (cut9_3_z_10p r 4)
    (cut9_4_z_up r 4 3 h31)
    (cut9_10_z_up r 4 9)
    (cut10_3_z_up r 9 10)
    (cut10_4_z_up r 9 3)
    (cut10_9_z_up r 9 4)

theorem seed15099 (r : Model) : Yes (asgn r) (seeds 15099) :=
  moveClause r 15099 (sparseMask 0xc5047404760478047a047c048e04900492049405760578057a057c057e05900592059405960621066406660668066a067c067e0680068209a209a409a609a809ac09ae09b009b209b409b809ba09bc09be0adf0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq700 r) rfl
  let h5 := pos h (eq701 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1234 r) rfl
  let h10 := pos h (eq1235 r) rfl
  let h11 := pos h (eq1236 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq819 r) rfl
  let h14 := pos h (eq820 r) rfl
  let h15 := pos h (eq821 r) rfl
  let h16 := pos h (eq822 r) rfl
  let h17 := pos h (eq571 r) rfl
  let h18 := pos h (eq572 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  let h26 := pos h (eq1243 r) rfl
  let h27 := pos h (eq831 r) rfl
  let h28 := pos h (eq832 r) rfl
  let h29 := pos h (eq833 r) rfl
  let h30 := pos h (eq834 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq585 r) rfl
  let h33 := pos h (eq586 r) rfl
  let h34 := pos h (eq587 r) rfl
  let h35 := pos h (eq713 r) rfl
  let h36 := pos h (eq714 r) rfl
  let h37 := pos h (eq715 r) rfl
  let h38 := pos h (eq716 r) rfl
  let h39 := pos h (eq1245 r) rfl
  let h40 := pos h (eq1246 r) rfl
  let h41 := pos h (eq1247 r) rfl
  let h42 := pos h (eq1248 r) rfl
  fourTest r.q 3 4 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_5_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_5_up r 4 h9 h10 h11 h12)
    (cut3_5_z_10p r 5 h13 h14 h15 h16)
    (cut4_3_z_5p r 3 h17 h18 h19 h20 h21)
    (cut4_10_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_5_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 4 5)
    (cut10_4_z_up r 4 3)
    (cut10_5_z_up r 4 10)
    (cut5_3_10_up r 5 h31 h32 h33 h34)
    (cut5_4_10_up r 3 h35 h36 h37 h38)
    (cut5_10_z_up r 10 4 h39 h40 h41 h42)

theorem seed15100 (r : Model) : Yes (asgn r) (seeds 15100) :=
  moveClause r 15100 (sparseMask 0xc9047204760478047a047c04a804aa04ac05740578057a057c057e05aa05ac05ae06ff073c073e07400742075207540756075809a009a409a609a809ac09ae09b009b209b409c209c409c60adf0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq701 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1235 r) rfl
  let h11 := pos h (eq1236 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq927 r) rfl
  let h14 := pos h (eq928 r) rfl
  let h15 := pos h (eq929 r) rfl
  let h16 := pos h (eq930 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq572 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  let h26 := pos h (eq1243 r) rfl
  let h27 := pos h (eq938 r) rfl
  let h28 := pos h (eq939 r) rfl
  let h29 := pos h (eq940 r) rfl
  let h30 := pos h (eq941 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq599 r) rfl
  let h34 := pos h (eq726 r) rfl
  let h35 := pos h (eq727 r) rfl
  let h36 := pos h (eq728 r) rfl
  let h37 := pos h (eq1250 r) rfl
  let h38 := pos h (eq1251 r) rfl
  let h39 := pos h (eq1252 r) rfl
  fourTest r.q 3 4 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_6_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_6_up r 4 h9 h10 h11 h12)
    (cut3_6_z_10p r 6 h13 h14 h15 h16)
    (cut4_3_z_6p r 3 h17 h18 h19 h20 h21)
    (cut4_10_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_6_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 4 6)
    (cut10_4_z_up r 4 3)
    (cut10_6_z_up r 4 10)
    (cut6_3_10_up r 6 h31 h32 h33)
    (cut6_4_10_up r 3 h34 h35 h36)
    (cut6_10_z_up r 10 4 h37 h38 h39)

theorem seed15101 (r : Model) : Yes (asgn r) (seeds 15101) :=
  moveClause r 15101 (sparseMask 0xcd047204740478047a047c04c004c205740576057a057c057e05c205c407c707fe080008020804081208140816081809a009a209a609a809ac09ae09b009b209b409ca09cc0adf0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq702 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1234 r) rfl
  let h11 := pos h (eq1236 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq1024 r) rfl
  let h14 := pos h (eq1025 r) rfl
  let h15 := pos h (eq1026 r) rfl
  let h16 := pos h (eq1027 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq571 r) rfl
  let h19 := pos h (eq573 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  let h26 := pos h (eq1243 r) rfl
  let h27 := pos h (eq1034 r) rfl
  let h28 := pos h (eq1035 r) rfl
  let h29 := pos h (eq1036 r) rfl
  let h30 := pos h (eq1037 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq738 r) rfl
  let h34 := pos h (eq739 r) rfl
  let h35 := pos h (eq1254 r) rfl
  let h36 := pos h (eq1255 r) rfl
  fourTest r.q 3 4 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_7_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_7_up r 4 h9 h10 h11 h12)
    (cut3_7_z_10p r 7 h13 h14 h15 h16)
    (cut4_3_z_7p r 3 h17 h18 h19 h20 h21)
    (cut4_10_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_7_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 4 7)
    (cut10_4_z_up r 4 3)
    (cut10_7_z_up r 4 10)
    (cut7_3_10_up r 7 h31 h32)
    (cut7_4_10_up r 3 h33 h34)
    (cut7_10_z_up r 10 4 h35 h36)

theorem seed15102 (r : Model) : Yes (asgn r) (seeds 15102) :=
  moveClause r 15102 (sparseMask 0xd1047204740476047a047c04d6057405760578057c057e05d8087908aa08ac08ae08b008bc08be08c008c209a009a209a409a809ac09ae09b009b209b409d00adf0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq703 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1234 r) rfl
  let h11 := pos h (eq1235 r) rfl
  let h12 := pos h (eq1237 r) rfl
  let h13 := pos h (eq1110 r) rfl
  let h14 := pos h (eq1111 r) rfl
  let h15 := pos h (eq1112 r) rfl
  let h16 := pos h (eq1113 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq571 r) rfl
  let h19 := pos h (eq572 r) rfl
  let h20 := pos h (eq574 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  let h26 := pos h (eq1243 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1121 r) rfl
  let h30 := pos h (eq1122 r) rfl
  let h31 := pos h (eq620 r) rfl
  let h32 := pos h (eq749 r) rfl
  let h33 := pos h (eq1257 r) rfl
  fourTest r.q 3 4 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_8_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_8_up r 4 h9 h10 h11 h12)
    (cut3_8_z_10p r 8 h13 h14 h15 h16)
    (cut4_3_z_8p r 3 h17 h18 h19 h20 h21)
    (cut4_10_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_8_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 4 8)
    (cut10_4_z_up r 4 3)
    (cut10_8_z_up r 4 10)
    (cut8_3_10_up r 8 h31)
    (cut8_4_10_up r 3 h32)
    (cut8_10_z_up r 10 4 h33)

theorem seed15103 (r : Model) : Yes (asgn r) (seeds 15103) :=
  moveClause r 15103 (sparseMask 0xd50472047404760478047c057405760578057a057e090f093409360938093a094209440946094809a009a209a409a609ac09ae09b009b209b40adf0b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1393 r) rfl
  let h2 := neg h (eq1468 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq699 r) rfl
  let h5 := pos h (eq700 r) rfl
  let h6 := pos h (eq701 r) rfl
  let h7 := pos h (eq702 r) rfl
  let h8 := pos h (eq704 r) rfl
  let h9 := pos h (eq1233 r) rfl
  let h10 := pos h (eq1234 r) rfl
  let h11 := pos h (eq1235 r) rfl
  let h12 := pos h (eq1236 r) rfl
  let h13 := pos h (eq1179 r) rfl
  let h14 := pos h (eq1180 r) rfl
  let h15 := pos h (eq1181 r) rfl
  let h16 := pos h (eq1182 r) rfl
  let h17 := pos h (eq570 r) rfl
  let h18 := pos h (eq571 r) rfl
  let h19 := pos h (eq572 r) rfl
  let h20 := pos h (eq573 r) rfl
  let h21 := pos h (eq575 r) rfl
  let h22 := pos h (eq1239 r) rfl
  let h23 := pos h (eq1240 r) rfl
  let h24 := pos h (eq1241 r) rfl
  let h25 := pos h (eq1242 r) rfl
  let h26 := pos h (eq1243 r) rfl
  let h27 := pos h (eq1186 r) rfl
  let h28 := pos h (eq1187 r) rfl
  let h29 := pos h (eq1188 r) rfl
  let h30 := pos h (eq1189 r) rfl
  fourTest r.q 3 4 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_4_9_up r 3 h4 h5 h6 h7 h8)
    (cut3_10_9_up r 4 h9 h10 h11 h12)
    (cut3_9_z_10p r 9 h13 h14 h15 h16)
    (cut4_3_z_9p r 3 h17 h18 h19 h20 h21)
    (cut4_10_z_up r 3 4 h22 h23 h24 h25 h26)
    (cut4_9_z_10p r 3 h27 h28 h29 h30)
    (cut10_3_z_up r 4 9)
    (cut10_4_z_up r 4 3)
    (cut10_9_z_up r 4 10)
    (cut9_3_10_up r 9)
    (cut9_4_10_up r 3)
    (cut9_10_z_up r 10 4)

theorem seed15104 (r : Model) : Yes (asgn r) (seeds 15104) :=
  moveClause r 15104 (sparseMask 0x3300c900d000d400d800dc01340138013c01400144016001640168016c04100416041c0422049004920494049604a804aa04ac04ae060c06120618061e062406660668066a066c069406960698069a06f006f606fc0702073c073e0740074207440768076a076c076e0aed0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq820 r) rfl
  let h5 := pos h (eq821 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq105 r) rfl
  let h9 := pos h (eq107 r) rfl
  let h10 := pos h (eq109 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq585 r) rfl
  let h18 := pos h (eq586 r) rfl
  let h19 := pos h (eq587 r) rfl
  let h20 := pos h (eq588 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq949 r) rfl
  let h27 := pos h (eq950 r) rfl
  let h28 := pos h (eq951 r) rfl
  let h29 := pos h (eq952 r) rfl
  let h30 := pos h (eq521 r) rfl
  let h31 := pos h (eq524 r) rfl
  let h32 := pos h (eq527 r) rfl
  let h33 := pos h (eq530 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq889 r) rfl
  let h40 := pos h (eq892 r) rfl
  let h41 := pos h (eq895 r) rfl
  let h42 := pos h (eq898 r) rfl
  let h43 := pos h (eq597 r) rfl
  let h44 := pos h (eq598 r) rfl
  let h45 := pos h (eq599 r) rfl
  let h46 := pos h (eq600 r) rfl
  let h47 := pos h (eq843 r) rfl
  let h48 := pos h (eq844 r) rfl
  let h49 := pos h (eq845 r) rfl
  let h50 := pos h (eq846 r) rfl
  let h51 := pos h (eq177 r) rfl
  let h52 := pos h (eq179 r) rfl
  let h53 := pos h (eq181 r) rfl
  let h54 := pos h (eq183 r) rfl
  fourTest r.q 3 5 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_6_up r 3 h4 h5 h6 h7)
    (cut3_0_6_5p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut5_3_z_6p r 3 h17 h18 h19 h20)
    (cut5_0_z_up r 3 5 h21 h22 h23 h24 h25)
    (cut5_6_z_up r 3 0 h26 h27 h28 h29)
    (cut0_3_5_6p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 3 h34 h35 h36 h37 h38)
    (cut0_6_5_up r 0 h39 h40 h41 h42)
    (cut6_3_z_up r 0 6 h43 h44 h45 h46)
    (cut6_5_z_up r 0 3 h47 h48 h49 h50)
    (cut6_0_z_up r 0 5 h51 h52 h53 h54)

theorem seed15105 (r : Model) : Yes (asgn r) (seeds 15105) :=
  moveClause r 15105 (sparseMask 0x3300cc00cd00d400d800dc01340138013c014001440186018a018e040a0416041c0422048e04920494049604c004c204c4060c06120618061e062406640668066a066c06aa06ac06ae07b807be07c407ca07fe080008020804080608260828082a082c0aed0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq821 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq103 r) rfl
  let h9 := pos h (eq107 r) rfl
  let h10 := pos h (eq109 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq584 r) rfl
  let h18 := pos h (eq586 r) rfl
  let h19 := pos h (eq587 r) rfl
  let h20 := pos h (eq588 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq1044 r) rfl
  let h27 := pos h (eq1045 r) rfl
  let h28 := pos h (eq1046 r) rfl
  let h29 := pos h (eq1047 r) rfl
  let h30 := pos h (eq518 r) rfl
  let h31 := pos h (eq524 r) rfl
  let h32 := pos h (eq527 r) rfl
  let h33 := pos h (eq530 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq989 r) rfl
  let h40 := pos h (eq992 r) rfl
  let h41 := pos h (eq995 r) rfl
  let h42 := pos h (eq998 r) rfl
  let h43 := pos h (eq609 r) rfl
  let h44 := pos h (eq610 r) rfl
  let h45 := pos h (eq611 r) rfl
  let h46 := pos h (eq854 r) rfl
  let h47 := pos h (eq855 r) rfl
  let h48 := pos h (eq856 r) rfl
  let h49 := pos h (eq196 r) rfl
  let h50 := pos h (eq198 r) rfl
  let h51 := pos h (eq200 r) rfl
  fourTest r.q 3 5 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_7_up r 3 h4 h5 h6 h7)
    (cut3_0_7_5p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut5_3_z_7p r 3 h17 h18 h19 h20)
    (cut5_0_z_up r 3 5 h21 h22 h23 h24 h25)
    (cut5_7_z_up r 3 0 h26 h27 h28 h29)
    (cut0_3_5_7p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 3 h34 h35 h36 h37 h38)
    (cut0_7_5_up r 0 h39 h40 h41 h42)
    (cut7_3_z_up r 0 7 h43 h44 h45)
    (cut7_5_z_up r 0 3 h46 h47 h48)
    (cut7_0_z_up r 0 5 h49 h50 h51)

theorem seed15106 (r : Model) : Yes (asgn r) (seeds 15106) :=
  moveClause r 15106 (sparseMask 0x3300cc00d000d100d800dc01340138013c0140014401a601aa040a0410041c0422048e04900494049604d604d8060c06120618061e062406640666066a066c06be06c0086c08700876087c08aa08ac08ae08b008b208ce08d008d208d40aed0c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq820 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq103 r) rfl
  let h9 := pos h (eq105 r) rfl
  let h10 := pos h (eq109 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq584 r) rfl
  let h18 := pos h (eq585 r) rfl
  let h19 := pos h (eq587 r) rfl
  let h20 := pos h (eq588 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1130 r) rfl
  let h29 := pos h (eq1131 r) rfl
  let h30 := pos h (eq518 r) rfl
  let h31 := pos h (eq521 r) rfl
  let h32 := pos h (eq527 r) rfl
  let h33 := pos h (eq530 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq1079 r) rfl
  let h40 := pos h (eq1081 r) rfl
  let h41 := pos h (eq1084 r) rfl
  let h42 := pos h (eq1087 r) rfl
  let h43 := pos h (eq620 r) rfl
  let h44 := pos h (eq621 r) rfl
  let h45 := pos h (eq864 r) rfl
  let h46 := pos h (eq865 r) rfl
  let h47 := pos h (eq212 r) rfl
  let h48 := pos h (eq214 r) rfl
  fourTest r.q 3 5 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_8_up r 3 h4 h5 h6 h7)
    (cut3_0_8_5p r h8 h9 h10 h11)
    (cut3_8_z_up r 8 0 h12 h13 h14 h15 h16)
    (cut5_3_z_8p r 3 h17 h18 h19 h20)
    (cut5_0_z_up r 3 5 h21 h22 h23 h24 h25)
    (cut5_8_z_up r 3 0 h26 h27 h28 h29)
    (cut0_3_5_8p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 3 h34 h35 h36 h37 h38)
    (cut0_8_5_up r 0 h39 h40 h41 h42)
    (cut8_3_z_up r 0 8 h43 h44)
    (cut8_5_z_up r 0 3 h45 h46)
    (cut8_0_z_up r 0 5 h47 h48)

theorem seed15107 (r : Model) : Yes (asgn r) (seeds 15107) :=
  moveClause r 15107 (sparseMask 0x3300cc00d000d400d500dc01340138013c0140014401c0040a041004160422048e04900492049604ea060c06120618061e0624066406660668066c06d009040908090c0912093409360938093a093c09500952095409560aed0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq820 r) rfl
  let h6 := pos h (eq821 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq103 r) rfl
  let h9 := pos h (eq105 r) rfl
  let h10 := pos h (eq107 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq584 r) rfl
  let h18 := pos h (eq585 r) rfl
  let h19 := pos h (eq586 r) rfl
  let h20 := pos h (eq588 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1195 r) rfl
  let h29 := pos h (eq1196 r) rfl
  let h30 := pos h (eq518 r) rfl
  let h31 := pos h (eq521 r) rfl
  let h32 := pos h (eq524 r) rfl
  let h33 := pos h (eq530 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq1155 r) rfl
  let h40 := pos h (eq1157 r) rfl
  let h41 := pos h (eq1159 r) rfl
  let h42 := pos h (eq1162 r) rfl
  let h43 := pos h (eq630 r) rfl
  let h44 := pos h (eq873 r) rfl
  let h45 := pos h (eq225 r) rfl
  fourTest r.q 3 5 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_9_up r 3 h4 h5 h6 h7)
    (cut3_0_9_5p r h8 h9 h10 h11)
    (cut3_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut5_3_z_9p r 3 h17 h18 h19 h20)
    (cut5_0_z_up r 3 5 h21 h22 h23 h24 h25)
    (cut5_9_z_up r 3 0 h26 h27 h28 h29)
    (cut0_3_5_9p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 3 h34 h35 h36 h37 h38)
    (cut0_9_5_up r 0 h39 h40 h41 h42)
    (cut9_3_z_up r 0 9 h43)
    (cut9_5_z_up r 0 3 h44)
    (cut9_0_z_up r 0 5 h45)

theorem seed15108 (r : Model) : Yes (asgn r) (seeds 15108) :=
  moveClause r 15108 (sparseMask 0x3300cc00d000d400d800d901340138013c01400144040a04100416041c048e049004920494060c06120618061e0624066406660668066a0978097c0980098409a009a209a409a609a809b809ba09bc09be0aed0ccb) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq27 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq820 r) rfl
  let h6 := pos h (eq821 r) rfl
  let h7 := pos h (eq822 r) rfl
  let h8 := pos h (eq103 r) rfl
  let h9 := pos h (eq105 r) rfl
  let h10 := pos h (eq107 r) rfl
  let h11 := pos h (eq109 r) rfl
  let h12 := pos h (eq1233 r) rfl
  let h13 := pos h (eq1234 r) rfl
  let h14 := pos h (eq1235 r) rfl
  let h15 := pos h (eq1236 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq584 r) rfl
  let h18 := pos h (eq585 r) rfl
  let h19 := pos h (eq586 r) rfl
  let h20 := pos h (eq587 r) rfl
  let h21 := pos h (eq155 r) rfl
  let h22 := pos h (eq157 r) rfl
  let h23 := pos h (eq159 r) rfl
  let h24 := pos h (eq161 r) rfl
  let h25 := pos h (eq163 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1247 r) rfl
  let h29 := pos h (eq1248 r) rfl
  let h30 := pos h (eq518 r) rfl
  let h31 := pos h (eq521 r) rfl
  let h32 := pos h (eq524 r) rfl
  let h33 := pos h (eq527 r) rfl
  let h34 := pos h (eq775 r) rfl
  let h35 := pos h (eq778 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq1213 r) rfl
  let h40 := pos h (eq1215 r) rfl
  let h41 := pos h (eq1217 r) rfl
  let h42 := pos h (eq1219 r) rfl
  fourTest r.q 3 5 0 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_10_up r 3 h4 h5 h6 h7)
    (cut3_0_10_5p r h8 h9 h10 h11)
    (cut3_10_z_up r 10 0 h12 h13 h14 h15 h16)
    (cut5_3_z_10p r 3 h17 h18 h19 h20)
    (cut5_0_z_up r 3 5 h21 h22 h23 h24 h25)
    (cut5_10_z_up r 3 0 h26 h27 h28 h29)
    (cut0_3_5_10p r h30 h31 h32 h33)
    (cut0_5_z_up r 5 3 h34 h35 h36 h37 h38)
    (cut0_10_5_up r 0 h39 h40 h41 h42)
    (cut10_3_z_up r 0 10)
    (cut10_5_z_up r 0 3)
    (cut10_0_z_up r 0 5)

theorem seed15109 (r : Model) : Yes (asgn r) (seeds 15109) :=
  moveClause r 15109 (sparseMask 0xc901df023e0240024202440278027a027c027e028002920294029602980438043a043c043e049004920494049604a804aa04ac04ae063406360638063a063c06660668066a066c069406960698069a0712071407160718073c073e0740074207440768076a076c076e0a2b0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq820 r) rfl
  let h5 := pos h (eq821 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq288 r) rfl
  let h9 := pos h (eq289 r) rfl
  let h10 := pos h (eq290 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq585 r) rfl
  let h18 := pos h (eq586 r) rfl
  let h19 := pos h (eq587 r) rfl
  let h20 := pos h (eq588 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq321 r) rfl
  let h26 := pos h (eq949 r) rfl
  let h27 := pos h (eq950 r) rfl
  let h28 := pos h (eq951 r) rfl
  let h29 := pos h (eq952 r) rfl
  let h30 := pos h (eq541 r) rfl
  let h31 := pos h (eq542 r) rfl
  let h32 := pos h (eq543 r) rfl
  let h33 := pos h (eq544 r) rfl
  let h34 := pos h (eq795 r) rfl
  let h35 := pos h (eq796 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq906 r) rfl
  let h40 := pos h (eq907 r) rfl
  let h41 := pos h (eq908 r) rfl
  let h42 := pos h (eq909 r) rfl
  let h43 := pos h (eq597 r) rfl
  let h44 := pos h (eq598 r) rfl
  let h45 := pos h (eq599 r) rfl
  let h46 := pos h (eq600 r) rfl
  let h47 := pos h (eq843 r) rfl
  let h48 := pos h (eq844 r) rfl
  let h49 := pos h (eq845 r) rfl
  let h50 := pos h (eq846 r) rfl
  let h51 := pos h (eq330 r) rfl
  let h52 := pos h (eq331 r) rfl
  let h53 := pos h (eq332 r) rfl
  let h54 := pos h (eq333 r) rfl
  fourTest r.q 3 5 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_6_up r 3 h4 h5 h6 h7)
    (cut3_1_6_5p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 1 h12 h13 h14 h15 h16)
    (cut5_3_z_6p r 3 h17 h18 h19 h20)
    (cut5_1_z_up r 3 5 h21 h22 h23 h24 h25)
    (cut5_6_z_up r 3 1 h26 h27 h28 h29)
    (cut1_3_5_6p r h30 h31 h32 h33)
    (cut1_5_z_up r 5 3 h34 h35 h36 h37 h38)
    (cut1_6_5_up r 1 h39 h40 h41 h42)
    (cut6_3_z_up r 1 6 h43 h44 h45 h46)
    (cut6_5_z_up r 1 3 h47 h48 h49 h50)
    (cut6_1_z_up r 1 5 h51 h52 h53 h54)

theorem seed15110 (r : Model) : Yes (asgn r) (seeds 15110) :=
  moveClause r 15110 (sparseMask 0xcd01df023c0240024202440278027a027c027e028002aa02ac02ae0436043a043c043e048e04920494049604c004c204c4063406360638063a063c06640668066a066c06aa06ac06ae07d807da07dc07de07fe080008020804080608260828082a082c0a370aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq821 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq287 r) rfl
  let h9 := pos h (eq289 r) rfl
  let h10 := pos h (eq290 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq584 r) rfl
  let h18 := pos h (eq586 r) rfl
  let h19 := pos h (eq587 r) rfl
  let h20 := pos h (eq588 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq321 r) rfl
  let h26 := pos h (eq1044 r) rfl
  let h27 := pos h (eq1045 r) rfl
  let h28 := pos h (eq1046 r) rfl
  let h29 := pos h (eq1047 r) rfl
  let h30 := pos h (eq540 r) rfl
  let h31 := pos h (eq542 r) rfl
  let h32 := pos h (eq543 r) rfl
  let h33 := pos h (eq544 r) rfl
  let h34 := pos h (eq795 r) rfl
  let h35 := pos h (eq796 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq1005 r) rfl
  let h40 := pos h (eq1006 r) rfl
  let h41 := pos h (eq1007 r) rfl
  let h42 := pos h (eq1008 r) rfl
  let h43 := pos h (eq609 r) rfl
  let h44 := pos h (eq610 r) rfl
  let h45 := pos h (eq611 r) rfl
  let h46 := pos h (eq854 r) rfl
  let h47 := pos h (eq855 r) rfl
  let h48 := pos h (eq856 r) rfl
  let h49 := pos h (eq342 r) rfl
  let h50 := pos h (eq343 r) rfl
  let h51 := pos h (eq344 r) rfl
  fourTest r.q 3 5 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_7_up r 3 h4 h5 h6 h7)
    (cut3_1_7_5p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 1 h12 h13 h14 h15 h16)
    (cut5_3_z_7p r 3 h17 h18 h19 h20)
    (cut5_1_z_up r 3 5 h21 h22 h23 h24 h25)
    (cut5_7_z_up r 3 1 h26 h27 h28 h29)
    (cut1_3_5_7p r h30 h31 h32 h33)
    (cut1_5_z_up r 5 3 h34 h35 h36 h37 h38)
    (cut1_7_5_up r 1 h39 h40 h41 h42)
    (cut7_3_z_up r 1 7 h43 h44 h45)
    (cut7_5_z_up r 1 3 h46 h47 h48)
    (cut7_1_z_up r 1 5 h49 h50 h51)

theorem seed15111 (r : Model) : Yes (asgn r) (seeds 15111) :=
  moveClause r 15111 (sparseMask 0xd101df023c023e024202440278027a027c027e028002c002c204360438043c043e048e04900494049604d604d8063406360638063a063c06640666066a066c06be06c00888088a088c088e08aa08ac08ae08b008b208ce08d008d208d40a410aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq820 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq287 r) rfl
  let h9 := pos h (eq288 r) rfl
  let h10 := pos h (eq290 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq584 r) rfl
  let h18 := pos h (eq585 r) rfl
  let h19 := pos h (eq587 r) rfl
  let h20 := pos h (eq588 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq321 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1130 r) rfl
  let h29 := pos h (eq1131 r) rfl
  let h30 := pos h (eq540 r) rfl
  let h31 := pos h (eq541 r) rfl
  let h32 := pos h (eq543 r) rfl
  let h33 := pos h (eq544 r) rfl
  let h34 := pos h (eq795 r) rfl
  let h35 := pos h (eq796 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq1093 r) rfl
  let h40 := pos h (eq1094 r) rfl
  let h41 := pos h (eq1095 r) rfl
  let h42 := pos h (eq1096 r) rfl
  let h43 := pos h (eq620 r) rfl
  let h44 := pos h (eq621 r) rfl
  let h45 := pos h (eq864 r) rfl
  let h46 := pos h (eq865 r) rfl
  let h47 := pos h (eq353 r) rfl
  let h48 := pos h (eq354 r) rfl
  fourTest r.q 3 5 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_8_up r 3 h4 h5 h6 h7)
    (cut3_1_8_5p r h8 h9 h10 h11)
    (cut3_8_z_up r 8 1 h12 h13 h14 h15 h16)
    (cut5_3_z_8p r 3 h17 h18 h19 h20)
    (cut5_1_z_up r 3 5 h21 h22 h23 h24 h25)
    (cut5_8_z_up r 3 1 h26 h27 h28 h29)
    (cut1_3_5_8p r h30 h31 h32 h33)
    (cut1_5_z_up r 5 3 h34 h35 h36 h37 h38)
    (cut1_8_5_up r 1 h39 h40 h41 h42)
    (cut8_3_z_up r 1 8 h43 h44)
    (cut8_5_z_up r 1 3 h45 h46)
    (cut8_1_z_up r 1 5 h47 h48)

theorem seed15112 (r : Model) : Yes (asgn r) (seeds 15112) :=
  moveClause r 15112 (sparseMask 0xd901df023c023e024002420278027a027c027e028004360438043a043c048e049004920494063406360638063a063c066406660668066a098a098c098e099009a009a209a409a609a809b809ba09bc09be0a4d0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq241 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq820 r) rfl
  let h6 := pos h (eq821 r) rfl
  let h7 := pos h (eq822 r) rfl
  let h8 := pos h (eq287 r) rfl
  let h9 := pos h (eq288 r) rfl
  let h10 := pos h (eq289 r) rfl
  let h11 := pos h (eq290 r) rfl
  let h12 := pos h (eq1233 r) rfl
  let h13 := pos h (eq1234 r) rfl
  let h14 := pos h (eq1235 r) rfl
  let h15 := pos h (eq1236 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq584 r) rfl
  let h18 := pos h (eq585 r) rfl
  let h19 := pos h (eq586 r) rfl
  let h20 := pos h (eq587 r) rfl
  let h21 := pos h (eq317 r) rfl
  let h22 := pos h (eq318 r) rfl
  let h23 := pos h (eq319 r) rfl
  let h24 := pos h (eq320 r) rfl
  let h25 := pos h (eq321 r) rfl
  let h26 := pos h (eq1245 r) rfl
  let h27 := pos h (eq1246 r) rfl
  let h28 := pos h (eq1247 r) rfl
  let h29 := pos h (eq1248 r) rfl
  let h30 := pos h (eq540 r) rfl
  let h31 := pos h (eq541 r) rfl
  let h32 := pos h (eq542 r) rfl
  let h33 := pos h (eq543 r) rfl
  let h34 := pos h (eq795 r) rfl
  let h35 := pos h (eq796 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq1222 r) rfl
  let h40 := pos h (eq1223 r) rfl
  let h41 := pos h (eq1224 r) rfl
  let h42 := pos h (eq1225 r) rfl
  fourTest r.q 3 5 1 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_10_up r 3 h4 h5 h6 h7)
    (cut3_1_10_5p r h8 h9 h10 h11)
    (cut3_10_z_up r 10 1 h12 h13 h14 h15 h16)
    (cut5_3_z_10p r 3 h17 h18 h19 h20)
    (cut5_1_z_up r 3 5 h21 h22 h23 h24 h25)
    (cut5_10_z_up r 3 1 h26 h27 h28 h29)
    (cut1_3_5_10p r h30 h31 h32 h33)
    (cut1_5_z_up r 5 3 h34 h35 h36 h37 h38)
    (cut1_10_5_up r 1 h39 h40 h41 h42)
    (cut10_3_z_up r 1 10)
    (cut10_5_z_up r 1 3)
    (cut10_1_z_up r 1 5)

theorem seed15113 (r : Model) : Yes (asgn r) (seeds 15113) :=
  moveClause r 15113 (sparseMask 0xc902f3034c034e0350035203860388038a038c038e03a003a203a403a6045404560458045a049004920494049604a804aa04ac04ae064c064e06500652065406660668066a066c069406960698069a0728072a072c072e073c073e0740074207440768076a076c076e0a970aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq820 r) rfl
  let h5 := pos h (eq821 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq423 r) rfl
  let h9 := pos h (eq424 r) rfl
  let h10 := pos h (eq425 r) rfl
  let h11 := pos h (eq426 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq585 r) rfl
  let h18 := pos h (eq586 r) rfl
  let h19 := pos h (eq587 r) rfl
  let h20 := pos h (eq588 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq453 r) rfl
  let h23 := pos h (eq454 r) rfl
  let h24 := pos h (eq455 r) rfl
  let h25 := pos h (eq456 r) rfl
  let h26 := pos h (eq949 r) rfl
  let h27 := pos h (eq950 r) rfl
  let h28 := pos h (eq951 r) rfl
  let h29 := pos h (eq952 r) rfl
  let h30 := pos h (eq555 r) rfl
  let h31 := pos h (eq556 r) rfl
  let h32 := pos h (eq557 r) rfl
  let h33 := pos h (eq558 r) rfl
  let h34 := pos h (eq807 r) rfl
  let h35 := pos h (eq808 r) rfl
  let h36 := pos h (eq809 r) rfl
  let h37 := pos h (eq810 r) rfl
  let h38 := pos h (eq811 r) rfl
  let h39 := pos h (eq917 r) rfl
  let h40 := pos h (eq918 r) rfl
  let h41 := pos h (eq919 r) rfl
  let h42 := pos h (eq920 r) rfl
  let h43 := pos h (eq597 r) rfl
  let h44 := pos h (eq598 r) rfl
  let h45 := pos h (eq599 r) rfl
  let h46 := pos h (eq600 r) rfl
  let h47 := pos h (eq843 r) rfl
  let h48 := pos h (eq844 r) rfl
  let h49 := pos h (eq845 r) rfl
  let h50 := pos h (eq846 r) rfl
  let h51 := pos h (eq465 r) rfl
  let h52 := pos h (eq466 r) rfl
  let h53 := pos h (eq467 r) rfl
  let h54 := pos h (eq468 r) rfl
  fourTest r.q 3 5 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_6_up r 3 h4 h5 h6 h7)
    (cut3_2_6_5p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 2 h12 h13 h14 h15 h16)
    (cut5_3_z_6p r 3 h17 h18 h19 h20)
    (cut5_2_z_up r 3 5 h21 h22 h23 h24 h25)
    (cut5_6_z_up r 3 2 h26 h27 h28 h29)
    (cut2_3_5_6p r h30 h31 h32 h33)
    (cut2_5_z_up r 5 3 h34 h35 h36 h37 h38)
    (cut2_6_5_up r 2 h39 h40 h41 h42)
    (cut6_3_z_up r 2 6 h43 h44 h45 h46)
    (cut6_5_z_up r 2 3 h47 h48 h49 h50)
    (cut6_2_z_up r 2 5 h51 h52 h53 h54)

theorem seed15114 (r : Model) : Yes (asgn r) (seeds 15114) :=
  moveClause r 15114 (sparseMask 0xcd02f3034a034e0350035203860388038a038c038e03b803ba03bc045204560458045a048e04920494049604c004c204c4064c064e06500652065406640668066a066c06aa06ac06ae07ec07ee07f007f207fe080008020804080608260828082a082c0aa10aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq821 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq422 r) rfl
  let h9 := pos h (eq424 r) rfl
  let h10 := pos h (eq425 r) rfl
  let h11 := pos h (eq426 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq584 r) rfl
  let h18 := pos h (eq586 r) rfl
  let h19 := pos h (eq587 r) rfl
  let h20 := pos h (eq588 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq453 r) rfl
  let h23 := pos h (eq454 r) rfl
  let h24 := pos h (eq455 r) rfl
  let h25 := pos h (eq456 r) rfl
  let h26 := pos h (eq1044 r) rfl
  let h27 := pos h (eq1045 r) rfl
  let h28 := pos h (eq1046 r) rfl
  let h29 := pos h (eq1047 r) rfl
  let h30 := pos h (eq554 r) rfl
  let h31 := pos h (eq556 r) rfl
  let h32 := pos h (eq557 r) rfl
  let h33 := pos h (eq558 r) rfl
  let h34 := pos h (eq807 r) rfl
  let h35 := pos h (eq808 r) rfl
  let h36 := pos h (eq809 r) rfl
  let h37 := pos h (eq810 r) rfl
  let h38 := pos h (eq811 r) rfl
  let h39 := pos h (eq1015 r) rfl
  let h40 := pos h (eq1016 r) rfl
  let h41 := pos h (eq1017 r) rfl
  let h42 := pos h (eq1018 r) rfl
  let h43 := pos h (eq609 r) rfl
  let h44 := pos h (eq610 r) rfl
  let h45 := pos h (eq611 r) rfl
  let h46 := pos h (eq854 r) rfl
  let h47 := pos h (eq855 r) rfl
  let h48 := pos h (eq856 r) rfl
  let h49 := pos h (eq477 r) rfl
  let h50 := pos h (eq478 r) rfl
  let h51 := pos h (eq479 r) rfl
  fourTest r.q 3 5 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_7_up r 3 h4 h5 h6 h7)
    (cut3_2_7_5p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 2 h12 h13 h14 h15 h16)
    (cut5_3_z_7p r 3 h17 h18 h19 h20)
    (cut5_2_z_up r 3 5 h21 h22 h23 h24 h25)
    (cut5_7_z_up r 3 2 h26 h27 h28 h29)
    (cut2_3_5_7p r h30 h31 h32 h33)
    (cut2_5_z_up r 5 3 h34 h35 h36 h37 h38)
    (cut2_7_5_up r 2 h39 h40 h41 h42)
    (cut7_3_z_up r 2 7 h43 h44 h45)
    (cut7_5_z_up r 2 3 h46 h47 h48)
    (cut7_2_z_up r 2 5 h49 h50 h51)

theorem seed15115 (r : Model) : Yes (asgn r) (seeds 15115) :=
  moveClause r 15115 (sparseMask 0xd102f3034a034c0350035203860388038a038c038e03ce03d0045204540458045a048e04900494049604d604d8064c064e06500652065406640666066a066c06be06c0089a089c089e08a008aa08ac08ae08b008b208ce08d008d208d40aa90aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq379 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq820 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq422 r) rfl
  let h9 := pos h (eq423 r) rfl
  let h10 := pos h (eq425 r) rfl
  let h11 := pos h (eq426 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq584 r) rfl
  let h18 := pos h (eq585 r) rfl
  let h19 := pos h (eq587 r) rfl
  let h20 := pos h (eq588 r) rfl
  let h21 := pos h (eq452 r) rfl
  let h22 := pos h (eq453 r) rfl
  let h23 := pos h (eq454 r) rfl
  let h24 := pos h (eq455 r) rfl
  let h25 := pos h (eq456 r) rfl
  let h26 := pos h (eq1128 r) rfl
  let h27 := pos h (eq1129 r) rfl
  let h28 := pos h (eq1130 r) rfl
  let h29 := pos h (eq1131 r) rfl
  let h30 := pos h (eq554 r) rfl
  let h31 := pos h (eq555 r) rfl
  let h32 := pos h (eq557 r) rfl
  let h33 := pos h (eq558 r) rfl
  let h34 := pos h (eq807 r) rfl
  let h35 := pos h (eq808 r) rfl
  let h36 := pos h (eq809 r) rfl
  let h37 := pos h (eq810 r) rfl
  let h38 := pos h (eq811 r) rfl
  let h39 := pos h (eq1102 r) rfl
  let h40 := pos h (eq1103 r) rfl
  let h41 := pos h (eq1104 r) rfl
  let h42 := pos h (eq1105 r) rfl
  let h43 := pos h (eq620 r) rfl
  let h44 := pos h (eq621 r) rfl
  let h45 := pos h (eq864 r) rfl
  let h46 := pos h (eq865 r) rfl
  let h47 := pos h (eq488 r) rfl
  let h48 := pos h (eq489 r) rfl
  fourTest r.q 3 5 2 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_8_up r 3 h4 h5 h6 h7)
    (cut3_2_8_5p r h8 h9 h10 h11)
    (cut3_8_z_up r 8 2 h12 h13 h14 h15 h16)
    (cut5_3_z_8p r 3 h17 h18 h19 h20)
    (cut5_2_z_up r 3 5 h21 h22 h23 h24 h25)
    (cut5_8_z_up r 3 2 h26 h27 h28 h29)
    (cut2_3_5_8p r h30 h31 h32 h33)
    (cut2_5_z_up r 5 3 h34 h35 h36 h37 h38)
    (cut2_8_5_up r 2 h39 h40 h41 h42)
    (cut8_3_z_up r 2 8 h43 h44)
    (cut8_5_z_up r 2 3 h45 h46)
    (cut8_2_z_up r 2 5 h47 h48)

theorem seed15116 (r : Model) : Yes (asgn r) (seeds 15116) :=
  moveClause r 15116 (sparseMask 0xc9049004920494049604aa04ac04ae04c004c204c406660668066a066c06960698069a06aa06ac06ae06ed073c074007420744076a076c076e077c077e078007b108020804080608260828082a082c0838083a083c0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := pos h (eq820 r) rfl
  let h5 := pos h (eq821 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq1026 r) rfl
  let h9 := pos h (eq1027 r) rfl
  let h10 := pos h (eq1028 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq929 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq585 r) rfl
  let h16 := pos h (eq586 r) rfl
  let h17 := pos h (eq587 r) rfl
  let h18 := pos h (eq588 r) rfl
  let h19 := pos h (eq1044 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq950 r) rfl
  let h24 := pos h (eq951 r) rfl
  let h25 := pos h (eq952 r) rfl
  let h26 := pos h (eq609 r) rfl
  let h27 := pos h (eq610 r) rfl
  let h28 := pos h (eq611 r) rfl
  let h29 := pos h (eq854 r) rfl
  let h30 := pos h (eq855 r) rfl
  let h31 := pos h (eq856 r) rfl
  let h32 := pos h (eq959 r) rfl
  let h33 := pos h (eq960 r) rfl
  let h34 := pos h (eq961 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq600 r) rfl
  let h38 := pos h (eq844 r) rfl
  let h39 := pos h (eq845 r) rfl
  let h40 := pos h (eq846 r) rfl
  let h41 := pos h (eq1053 r) rfl
  let h42 := pos h (eq1054 r) rfl
  let h43 := pos h (eq1055 r) rfl
  fourTest r.q 3 5 7 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_5_6_up r 3 h4 h5 h6 h7)
    (cut3_7_6_5p r h8 h9 h10)
    (cut3_6_z_7p r 6 h11 h12 h13 h14)
    (cut5_3_z_6p r 3 h15 h16 h17 h18)
    (cut5_7_z_up r 3 5 h19 h20 h21 h22)
    (cut5_6_z_7p r 3 h23 h24 h25)
    (cut7_3_z_up r 5 6 h26 h27 h28)
    (cut7_5_z_up r 5 3 h29 h30 h31)
    (cut7_6_z_up r 5 7 h32 h33 h34)
    (cut6_3_7_up r 6 h35 h36 h37)
    (cut6_5_7_up r 3 h38 h39 h40)
    (cut6_7_z_up r 7 5 h41 h42 h43)

theorem seed15117 (r : Model) : Yes (asgn r) (seeds 15117) :=
  moveClause r 15117 (sparseMask 0xd9048e04900492049404c004c2066406660668066a06aa06ac06ae07b108000802080408260828082a082c097909a009a209a609a809b809bc09be09ca09cc0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq986 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq820 r) rfl
  let h6 := pos h (eq821 r) rfl
  let h7 := pos h (eq822 r) rfl
  let h8 := pos h (eq1025 r) rfl
  let h9 := pos h (eq1026 r) rfl
  let h10 := pos h (eq1027 r) rfl
  let h11 := pos h (eq1233 r) rfl
  let h12 := pos h (eq1234 r) rfl
  let h13 := pos h (eq1236 r) rfl
  let h14 := pos h (eq1237 r) rfl
  let h15 := pos h (eq584 r) rfl
  let h16 := pos h (eq585 r) rfl
  let h17 := pos h (eq586 r) rfl
  let h18 := pos h (eq587 r) rfl
  let h19 := pos h (eq1044 r) rfl
  let h20 := pos h (eq1045 r) rfl
  let h21 := pos h (eq1046 r) rfl
  let h22 := pos h (eq1047 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1247 r) rfl
  let h25 := pos h (eq1248 r) rfl
  let h26 := pos h (eq609 r) rfl
  let h27 := pos h (eq610 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq856 r) rfl
  let h31 := pos h (eq1254 r) rfl
  let h32 := pos h (eq1255 r) rfl
  fourTest r.q 3 5 7 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_10_up r 3 h4 h5 h6 h7)
    (cut3_7_10_5p r h8 h9 h10)
    (cut3_10_z_7p r 10 h11 h12 h13 h14)
    (cut5_3_z_10p r 3 h15 h16 h17 h18)
    (cut5_7_z_up r 3 5 h19 h20 h21 h22)
    (cut5_10_z_7p r 3 h23 h24 h25)
    (cut7_3_z_10p r 5 h26 h27)
    (cut7_5_z_up r 5 3 h28 h29 h30)
    (cut7_10_z_up r 5 7 h31 h32)
    (cut10_3_z_up r 7 10)
    (cut10_5_z_up r 7 3)
    (cut10_7_z_up r 7 5)

theorem seed15118 (r : Model) : Yes (asgn r) (seeds 15118) :=
  moveClause r 15118 (sparseMask 0xc9049004920494049604a804ac04ae04d604d806660668066a066c06940698069a06be06c006f3073c073e074207440768076c076e078e0790086508ae08b008b208ce08d008d208d408de08e008e20aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq820 r) rfl
  let h5 := pos h (eq821 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq1112 r) rfl
  let h9 := pos h (eq1113 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq585 r) rfl
  let h16 := pos h (eq586 r) rfl
  let h17 := pos h (eq587 r) rfl
  let h18 := pos h (eq588 r) rfl
  let h19 := pos h (eq1128 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq949 r) rfl
  let h24 := pos h (eq951 r) rfl
  let h25 := pos h (eq952 r) rfl
  let h26 := pos h (eq620 r) rfl
  let h27 := pos h (eq621 r) rfl
  let h28 := pos h (eq864 r) rfl
  let h29 := pos h (eq865 r) rfl
  let h30 := pos h (eq968 r) rfl
  let h31 := pos h (eq969 r) rfl
  let h32 := pos h (eq597 r) rfl
  let h33 := pos h (eq599 r) rfl
  let h34 := pos h (eq600 r) rfl
  let h35 := pos h (eq843 r) rfl
  let h36 := pos h (eq845 r) rfl
  let h37 := pos h (eq846 r) rfl
  let h38 := pos h (eq1136 r) rfl
  let h39 := pos h (eq1137 r) rfl
  let h40 := pos h (eq1138 r) rfl
  fourTest r.q 3 5 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_5_6_up r 3 h4 h5 h6 h7)
    (cut3_8_6_5p r h8 h9 h10)
    (cut3_6_z_8p r 6 h11 h12 h13 h14)
    (cut5_3_z_6p r 3 h15 h16 h17 h18)
    (cut5_8_z_up r 3 5 h19 h20 h21 h22)
    (cut5_6_z_8p r 3 h23 h24 h25)
    (cut8_3_z_up r 5 6 h26 h27)
    (cut8_5_z_up r 5 3 h28 h29)
    (cut8_6_z_up r 5 8 h30 h31)
    (cut6_3_8_up r 6 h32 h33 h34)
    (cut6_5_8_up r 3 h35 h36 h37)
    (cut6_8_z_up r 8 5 h38 h39 h40)

theorem seed15119 (r : Model) : Yes (asgn r) (seeds 15119) :=
  moveClause r 15119 (sparseMask 0xcd048e04920494049604c204c404d604d806640668066a066c06ac06ae06be06c007bb07fe0800080408060826082a082c0848084a086508ac08b008b208ce08d008d208d408ec08ee0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq821 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1113 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq584 r) rfl
  let h16 := pos h (eq586 r) rfl
  let h17 := pos h (eq587 r) rfl
  let h18 := pos h (eq588 r) rfl
  let h19 := pos h (eq1128 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq1044 r) rfl
  let h24 := pos h (eq1046 r) rfl
  let h25 := pos h (eq1047 r) rfl
  let h26 := pos h (eq620 r) rfl
  let h27 := pos h (eq621 r) rfl
  let h28 := pos h (eq864 r) rfl
  let h29 := pos h (eq865 r) rfl
  let h30 := pos h (eq1061 r) rfl
  let h31 := pos h (eq1062 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq611 r) rfl
  let h34 := pos h (eq855 r) rfl
  let h35 := pos h (eq856 r) rfl
  let h36 := pos h (eq1143 r) rfl
  let h37 := pos h (eq1144 r) rfl
  fourTest r.q 3 5 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_5_7_up r 3 h4 h5 h6 h7)
    (cut3_8_7_5p r h8 h9 h10)
    (cut3_7_z_8p r 7 h11 h12 h13 h14)
    (cut5_3_z_7p r 3 h15 h16 h17 h18)
    (cut5_8_z_up r 3 5 h19 h20 h21 h22)
    (cut5_7_z_8p r 3 h23 h24 h25)
    (cut8_3_z_up r 5 7 h26 h27)
    (cut8_5_z_up r 5 3 h28 h29)
    (cut8_7_z_up r 5 8 h30 h31)
    (cut7_3_8_up r 7 h32 h33)
    (cut7_5_8_up r 3 h34 h35)
    (cut7_8_z_up r 8 5 h36 h37)

theorem seed15120 (r : Model) : Yes (asgn r) (seeds 15120) :=
  moveClause r 15120 (sparseMask 0xd5048e04900492049604d804ea066406660668066c06be06c006d0086508ac08ae08b208ce08d008d208d408f60909093409360938093c095009520956096e0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq820 r) rfl
  let h6 := pos h (eq821 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq1179 r) rfl
  let h12 := pos h (eq1180 r) rfl
  let h13 := pos h (eq1181 r) rfl
  let h14 := pos h (eq1183 r) rfl
  let h15 := pos h (eq584 r) rfl
  let h16 := pos h (eq585 r) rfl
  let h17 := pos h (eq586 r) rfl
  let h18 := pos h (eq588 r) rfl
  let h19 := pos h (eq1128 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq1193 r) rfl
  let h24 := pos h (eq1194 r) rfl
  let h25 := pos h (eq1196 r) rfl
  let h26 := pos h (eq621 r) rfl
  let h27 := pos h (eq864 r) rfl
  let h28 := pos h (eq865 r) rfl
  let h29 := pos h (eq1208 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq873 r) rfl
  let h32 := pos h (eq1148 r) rfl
  fourTest r.q 3 5 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_9_up r 3 h4 h5 h6 h7)
    (cut3_8_9_5p r h8 h9 h10)
    (cut3_9_z_8p r 9 h11 h12 h13 h14)
    (cut5_3_z_9p r 3 h15 h16 h17 h18)
    (cut5_8_z_up r 3 5 h19 h20 h21 h22)
    (cut5_9_z_8p r 3 h23 h24 h25)
    (cut8_3_z_9p r 5 h26)
    (cut8_5_z_up r 5 3 h27 h28)
    (cut8_9_z_up r 5 8 h29)
    (cut9_3_z_up r 8 9 h30)
    (cut9_5_z_up r 8 3 h31)
    (cut9_8_z_up r 8 5 h32)

theorem seed15121 (r : Model) : Yes (asgn r) (seeds 15121) :=
  moveClause r 15121 (sparseMask 0xd9048e04900492049404d6066406660668066a06be06c0086508ac08ae08b008ce08d008d208d4097d09a009a209a409a809b809ba09be09d00aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1076 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq820 r) rfl
  let h6 := pos h (eq821 r) rfl
  let h7 := pos h (eq822 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1113 r) rfl
  let h11 := pos h (eq1233 r) rfl
  let h12 := pos h (eq1234 r) rfl
  let h13 := pos h (eq1235 r) rfl
  let h14 := pos h (eq1237 r) rfl
  let h15 := pos h (eq584 r) rfl
  let h16 := pos h (eq585 r) rfl
  let h17 := pos h (eq586 r) rfl
  let h18 := pos h (eq587 r) rfl
  let h19 := pos h (eq1128 r) rfl
  let h20 := pos h (eq1129 r) rfl
  let h21 := pos h (eq1130 r) rfl
  let h22 := pos h (eq1131 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1248 r) rfl
  let h26 := pos h (eq620 r) rfl
  let h27 := pos h (eq864 r) rfl
  let h28 := pos h (eq865 r) rfl
  let h29 := pos h (eq1257 r) rfl
  fourTest r.q 3 5 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_10_up r 3 h4 h5 h6 h7)
    (cut3_8_10_5p r h8 h9 h10)
    (cut3_10_z_8p r 10 h11 h12 h13 h14)
    (cut5_3_z_10p r 3 h15 h16 h17 h18)
    (cut5_8_z_up r 3 5 h19 h20 h21 h22)
    (cut5_10_z_8p r 3 h23 h24 h25)
    (cut8_3_z_10p r 5 h26)
    (cut8_5_z_up r 5 3 h27 h28)
    (cut8_10_z_up r 5 8 h29)
    (cut10_3_z_up r 8 10)
    (cut10_5_z_up r 8 3)
    (cut10_8_z_up r 8 5)

theorem seed15122 (r : Model) : Yes (asgn r) (seeds 15122) :=
  moveClause r 15122 (sparseMask 0xc9049004920494049604a804aa04ae04ea06660668066a066c06940696069a06d006f9073c073e074007440768076a076e079e08fd0938093a093c0950095209540956095c095e09600aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq820 r) rfl
  let h5 := pos h (eq821 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq1181 r) rfl
  let h9 := pos h (eq1182 r) rfl
  let h10 := pos h (eq1183 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq929 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq585 r) rfl
  let h16 := pos h (eq586 r) rfl
  let h17 := pos h (eq587 r) rfl
  let h18 := pos h (eq588 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq949 r) rfl
  let h24 := pos h (eq950 r) rfl
  let h25 := pos h (eq952 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq873 r) rfl
  let h28 := pos h (eq976 r) rfl
  let h29 := pos h (eq597 r) rfl
  let h30 := pos h (eq598 r) rfl
  let h31 := pos h (eq600 r) rfl
  let h32 := pos h (eq843 r) rfl
  let h33 := pos h (eq844 r) rfl
  let h34 := pos h (eq846 r) rfl
  let h35 := pos h (eq1199 r) rfl
  let h36 := pos h (eq1200 r) rfl
  let h37 := pos h (eq1201 r) rfl
  fourTest r.q 3 5 9 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_5_6_up r 3 h4 h5 h6 h7)
    (cut3_9_6_5p r h8 h9 h10)
    (cut3_6_z_9p r 6 h11 h12 h13 h14)
    (cut5_3_z_6p r 3 h15 h16 h17 h18)
    (cut5_9_z_up r 3 5 h19 h20 h21 h22)
    (cut5_6_z_9p r 3 h23 h24 h25)
    (cut9_3_z_up r 5 6 h26)
    (cut9_5_z_up r 5 3 h27)
    (cut9_6_z_up r 5 9 h28)
    (cut6_3_9_up r 6 h29 h30 h31)
    (cut6_5_9_up r 3 h32 h33 h34)
    (cut6_9_z_up r 9 5 h35 h36 h37)

theorem seed15123 (r : Model) : Yes (asgn r) (seeds 15123) :=
  moveClause r 15123 (sparseMask 0xcd048e04920494049604c004c404ea06640668066a066c06aa06ae06d007c107fe08000802080608260828082c085608fd0936093a093c0950095209540956096609680aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq821 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq1180 r) rfl
  let h9 := pos h (eq1182 r) rfl
  let h10 := pos h (eq1183 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1026 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq584 r) rfl
  let h16 := pos h (eq586 r) rfl
  let h17 := pos h (eq587 r) rfl
  let h18 := pos h (eq588 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq1044 r) rfl
  let h24 := pos h (eq1045 r) rfl
  let h25 := pos h (eq1047 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq873 r) rfl
  let h28 := pos h (eq1068 r) rfl
  let h29 := pos h (eq609 r) rfl
  let h30 := pos h (eq611 r) rfl
  let h31 := pos h (eq854 r) rfl
  let h32 := pos h (eq856 r) rfl
  let h33 := pos h (eq1204 r) rfl
  let h34 := pos h (eq1205 r) rfl
  fourTest r.q 3 5 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_5_7_up r 3 h4 h5 h6 h7)
    (cut3_9_7_5p r h8 h9 h10)
    (cut3_7_z_9p r 7 h11 h12 h13 h14)
    (cut5_3_z_7p r 3 h15 h16 h17 h18)
    (cut5_9_z_up r 3 5 h19 h20 h21 h22)
    (cut5_7_z_9p r 3 h23 h24 h25)
    (cut9_3_z_up r 5 7 h26)
    (cut9_5_z_up r 5 3 h27)
    (cut9_7_z_up r 5 9 h28)
    (cut7_3_9_up r 7 h29 h30)
    (cut7_5_9_up r 3 h31 h32)
    (cut7_9_z_up r 9 5 h33 h34)

theorem seed15124 (r : Model) : Yes (asgn r) (seeds 15124) :=
  moveClause r 15124 (sparseMask 0xd1048e04900494049604d804ea06640666066a066c06c006d0087308aa08ac08ae08b208ce08d008d408f608fd09360938093c0950095209540956096e0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq820 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq1180 r) rfl
  let h9 := pos h (eq1181 r) rfl
  let h10 := pos h (eq1183 r) rfl
  let h11 := pos h (eq1110 r) rfl
  let h12 := pos h (eq1111 r) rfl
  let h13 := pos h (eq1112 r) rfl
  let h14 := pos h (eq1114 r) rfl
  let h15 := pos h (eq584 r) rfl
  let h16 := pos h (eq585 r) rfl
  let h17 := pos h (eq587 r) rfl
  let h18 := pos h (eq588 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq1128 r) rfl
  let h24 := pos h (eq1129 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq630 r) rfl
  let h27 := pos h (eq873 r) rfl
  let h28 := pos h (eq1148 r) rfl
  let h29 := pos h (eq621 r) rfl
  let h30 := pos h (eq865 r) rfl
  let h31 := pos h (eq1208 r) rfl
  fourTest r.q 3 5 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_5_8_up r 3 h4 h5 h6 h7)
    (cut3_9_8_5p r h8 h9 h10)
    (cut3_8_z_9p r 8 h11 h12 h13 h14)
    (cut5_3_z_8p r 3 h15 h16 h17 h18)
    (cut5_9_z_up r 3 5 h19 h20 h21 h22)
    (cut5_8_z_9p r 3 h23 h24 h25)
    (cut9_3_z_up r 5 8 h26)
    (cut9_5_z_up r 5 3 h27)
    (cut9_8_z_up r 5 9 h28)
    (cut8_3_9_up r 8 h29)
    (cut8_5_9_up r 3 h30)
    (cut8_9_z_up r 9 5 h31)

theorem seed15125 (r : Model) : Yes (asgn r) (seeds 15125) :=
  moveClause r 15125 (sparseMask 0xd9048e049004920494066406660668066a06d008fd09360938093a0950095209540956098109a009a209a409a609b809ba09bc0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1152 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq820 r) rfl
  let h6 := pos h (eq821 r) rfl
  let h7 := pos h (eq822 r) rfl
  let h8 := pos h (eq1180 r) rfl
  let h9 := pos h (eq1181 r) rfl
  let h10 := pos h (eq1182 r) rfl
  let h11 := pos h (eq1233 r) rfl
  let h12 := pos h (eq1234 r) rfl
  let h13 := pos h (eq1235 r) rfl
  let h14 := pos h (eq1236 r) rfl
  let h15 := pos h (eq584 r) rfl
  let h16 := pos h (eq585 r) rfl
  let h17 := pos h (eq586 r) rfl
  let h18 := pos h (eq587 r) rfl
  let h19 := pos h (eq1193 r) rfl
  let h20 := pos h (eq1194 r) rfl
  let h21 := pos h (eq1195 r) rfl
  let h22 := pos h (eq1196 r) rfl
  let h23 := pos h (eq1245 r) rfl
  let h24 := pos h (eq1246 r) rfl
  let h25 := pos h (eq1247 r) rfl
  let h26 := pos h (eq873 r) rfl
  fourTest r.q 3 5 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_5_10_up r 3 h4 h5 h6 h7)
    (cut3_9_10_5p r h8 h9 h10)
    (cut3_10_z_9p r 10 h11 h12 h13 h14)
    (cut5_3_z_10p r 3 h15 h16 h17 h18)
    (cut5_9_z_up r 3 5 h19 h20 h21 h22)
    (cut5_10_z_9p r 3 h23 h24 h25)
    (cut9_3_z_10p r 5)
    (cut9_5_z_up r 5 3 h26)
    (cut9_10_z_up r 5 9)
    (cut10_3_z_up r 9 10)
    (cut10_5_z_up r 9 3)
    (cut10_9_z_up r 9 5)

theorem seed15126 (r : Model) : Yes (asgn r) (seeds 15126) :=
  moveClause r 15126 (sparseMask 0xc9049004920494049604a804aa04ac06660668066a066c06940696069806ff073c073e074007420768076a076c097109a409a609a809b809ba09bc09be09c209c409c60aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq820 r) rfl
  let h5 := pos h (eq821 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq1235 r) rfl
  let h9 := pos h (eq1236 r) rfl
  let h10 := pos h (eq1237 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq929 r) rfl
  let h14 := pos h (eq930 r) rfl
  let h15 := pos h (eq585 r) rfl
  let h16 := pos h (eq586 r) rfl
  let h17 := pos h (eq587 r) rfl
  let h18 := pos h (eq588 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1248 r) rfl
  let h23 := pos h (eq949 r) rfl
  let h24 := pos h (eq950 r) rfl
  let h25 := pos h (eq951 r) rfl
  let h26 := pos h (eq597 r) rfl
  let h27 := pos h (eq598 r) rfl
  let h28 := pos h (eq599 r) rfl
  let h29 := pos h (eq843 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq1250 r) rfl
  let h33 := pos h (eq1251 r) rfl
  let h34 := pos h (eq1252 r) rfl
  fourTest r.q 3 5 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_5_6_up r 3 h4 h5 h6 h7)
    (cut3_10_6_5p r h8 h9 h10)
    (cut3_6_z_10p r 6 h11 h12 h13 h14)
    (cut5_3_z_6p r 3 h15 h16 h17 h18)
    (cut5_10_z_up r 3 5 h19 h20 h21 h22)
    (cut5_6_z_10p r 3 h23 h24 h25)
    (cut10_3_z_up r 5 6)
    (cut10_5_z_up r 5 3)
    (cut10_6_z_up r 5 10)
    (cut6_3_10_up r 6 h26 h27 h28)
    (cut6_5_10_up r 3 h29 h30 h31)
    (cut6_10_z_up r 10 5 h32 h33 h34)

theorem seed15127 (r : Model) : Yes (asgn r) (seeds 15127) :=
  moveClause r 15127 (sparseMask 0xcd048e04920494049604c004c206640668066a066c06aa06ac07c707fe08000802080408260828082a097109a209a609a809b809ba09bc09be09ca09cc0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq821 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq1234 r) rfl
  let h9 := pos h (eq1236 r) rfl
  let h10 := pos h (eq1237 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1026 r) rfl
  let h14 := pos h (eq1027 r) rfl
  let h15 := pos h (eq584 r) rfl
  let h16 := pos h (eq586 r) rfl
  let h17 := pos h (eq587 r) rfl
  let h18 := pos h (eq588 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1248 r) rfl
  let h23 := pos h (eq1044 r) rfl
  let h24 := pos h (eq1045 r) rfl
  let h25 := pos h (eq1046 r) rfl
  let h26 := pos h (eq609 r) rfl
  let h27 := pos h (eq610 r) rfl
  let h28 := pos h (eq854 r) rfl
  let h29 := pos h (eq855 r) rfl
  let h30 := pos h (eq1254 r) rfl
  let h31 := pos h (eq1255 r) rfl
  fourTest r.q 3 5 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_5_7_up r 3 h4 h5 h6 h7)
    (cut3_10_7_5p r h8 h9 h10)
    (cut3_7_z_10p r 7 h11 h12 h13 h14)
    (cut5_3_z_7p r 3 h15 h16 h17 h18)
    (cut5_10_z_up r 3 5 h19 h20 h21 h22)
    (cut5_7_z_10p r 3 h23 h24 h25)
    (cut10_3_z_up r 5 7)
    (cut10_5_z_up r 5 3)
    (cut10_7_z_up r 5 10)
    (cut7_3_10_up r 7 h26 h27)
    (cut7_5_10_up r 3 h28 h29)
    (cut7_10_z_up r 10 5 h30 h31)

theorem seed15128 (r : Model) : Yes (asgn r) (seeds 15128) :=
  moveClause r 15128 (sparseMask 0xd1048e04900494049604d606640666066a066c06be087908aa08ac08ae08b008ce08d008d2097109a209a409a809b809ba09bc09be09d00aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq820 r) rfl
  let h6 := pos h (eq822 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq1234 r) rfl
  let h9 := pos h (eq1235 r) rfl
  let h10 := pos h (eq1237 r) rfl
  let h11 := pos h (eq1110 r) rfl
  let h12 := pos h (eq1111 r) rfl
  let h13 := pos h (eq1112 r) rfl
  let h14 := pos h (eq1113 r) rfl
  let h15 := pos h (eq584 r) rfl
  let h16 := pos h (eq585 r) rfl
  let h17 := pos h (eq587 r) rfl
  let h18 := pos h (eq588 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1248 r) rfl
  let h23 := pos h (eq1128 r) rfl
  let h24 := pos h (eq1129 r) rfl
  let h25 := pos h (eq1130 r) rfl
  let h26 := pos h (eq620 r) rfl
  let h27 := pos h (eq864 r) rfl
  let h28 := pos h (eq1257 r) rfl
  fourTest r.q 3 5 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_5_8_up r 3 h4 h5 h6 h7)
    (cut3_10_8_5p r h8 h9 h10)
    (cut3_8_z_10p r 8 h11 h12 h13 h14)
    (cut5_3_z_8p r 3 h15 h16 h17 h18)
    (cut5_10_z_up r 3 5 h19 h20 h21 h22)
    (cut5_8_z_10p r 3 h23 h24 h25)
    (cut10_3_z_up r 5 8)
    (cut10_5_z_up r 5 3)
    (cut10_8_z_up r 5 10)
    (cut8_3_10_up r 8 h26)
    (cut8_5_10_up r 3 h27)
    (cut8_10_z_up r 10 5 h28)

theorem seed15129 (r : Model) : Yes (asgn r) (seeds 15129) :=
  moveClause r 15129 (sparseMask 0xd5048e049004920496066406660668066c090f093409360938093a095009520954097109a209a409a609b809ba09bc09be0aed) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1400 r) rfl
  let h2 := neg h (eq1210 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq819 r) rfl
  let h5 := pos h (eq820 r) rfl
  let h6 := pos h (eq821 r) rfl
  let h7 := pos h (eq823 r) rfl
  let h8 := pos h (eq1234 r) rfl
  let h9 := pos h (eq1235 r) rfl
  let h10 := pos h (eq1236 r) rfl
  let h11 := pos h (eq1179 r) rfl
  let h12 := pos h (eq1180 r) rfl
  let h13 := pos h (eq1181 r) rfl
  let h14 := pos h (eq1182 r) rfl
  let h15 := pos h (eq584 r) rfl
  let h16 := pos h (eq585 r) rfl
  let h17 := pos h (eq586 r) rfl
  let h18 := pos h (eq588 r) rfl
  let h19 := pos h (eq1245 r) rfl
  let h20 := pos h (eq1246 r) rfl
  let h21 := pos h (eq1247 r) rfl
  let h22 := pos h (eq1248 r) rfl
  let h23 := pos h (eq1193 r) rfl
  let h24 := pos h (eq1194 r) rfl
  let h25 := pos h (eq1195 r) rfl
  fourTest r.q 3 5 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_5_9_up r 3 h4 h5 h6 h7)
    (cut3_10_9_5p r h8 h9 h10)
    (cut3_9_z_10p r 9 h11 h12 h13 h14)
    (cut5_3_z_9p r 3 h15 h16 h17 h18)
    (cut5_10_z_up r 3 5 h19 h20 h21 h22)
    (cut5_9_z_10p r 3 h23 h24 h25)
    (cut10_3_z_up r 5 9)
    (cut10_5_z_up r 5 3)
    (cut10_9_z_up r 5 10)
    (cut9_3_10_up r 9)
    (cut9_5_10_up r 3)
    (cut9_10_z_up r 10 5)

theorem seed15130 (r : Model) : Yes (asgn r) (seeds 15130) :=
  moveClause r 15130 (sparseMask 0x3d00c500d000d400d800dc0138013c01400144016001640168016c04100416041c0422048e049004920494049604a804aa04ac04ae06120618061e0624066406660668066a066c069406960698069a06ea06f006f606fc0702073e0740074207440768076a076c076e0af90b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq928 r) rfl
  let h5 := pos h (eq929 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq105 r) rfl
  let h9 := pos h (eq107 r) rfl
  let h10 := pos h (eq109 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq597 r) rfl
  let h18 := pos h (eq598 r) rfl
  let h19 := pos h (eq599 r) rfl
  let h20 := pos h (eq600 r) rfl
  let h21 := pos h (eq177 r) rfl
  let h22 := pos h (eq179 r) rfl
  let h23 := pos h (eq181 r) rfl
  let h24 := pos h (eq183 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq846 r) rfl
  let h29 := pos h (eq521 r) rfl
  let h30 := pos h (eq524 r) rfl
  let h31 := pos h (eq527 r) rfl
  let h32 := pos h (eq530 r) rfl
  let h33 := pos h (eq886 r) rfl
  let h34 := pos h (eq889 r) rfl
  let h35 := pos h (eq892 r) rfl
  let h36 := pos h (eq895 r) rfl
  let h37 := pos h (eq898 r) rfl
  let h38 := pos h (eq778 r) rfl
  let h39 := pos h (eq781 r) rfl
  let h40 := pos h (eq784 r) rfl
  let h41 := pos h (eq787 r) rfl
  let h42 := pos h (eq584 r) rfl
  let h43 := pos h (eq585 r) rfl
  let h44 := pos h (eq586 r) rfl
  let h45 := pos h (eq587 r) rfl
  let h46 := pos h (eq588 r) rfl
  let h47 := pos h (eq949 r) rfl
  let h48 := pos h (eq950 r) rfl
  let h49 := pos h (eq951 r) rfl
  let h50 := pos h (eq952 r) rfl
  let h51 := pos h (eq157 r) rfl
  let h52 := pos h (eq159 r) rfl
  let h53 := pos h (eq161 r) rfl
  let h54 := pos h (eq163 r) rfl
  fourTest r.q 3 6 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_6_5_up r 3 h4 h5 h6 h7)
    (cut3_0_5_6p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 0 h12 h13 h14 h15 h16)
    (cut6_3_z_up r 3 5 h17 h18 h19 h20)
    (cut6_0_z_up r 3 6 h21 h22 h23 h24)
    (cut6_5_z_up r 3 0 h25 h26 h27 h28)
    (cut0_3_6_5p r h29 h30 h31 h32)
    (cut0_6_z_up r 6 3 h33 h34 h35 h36 h37)
    (cut0_5_6_up r 0 h38 h39 h40 h41)
    (cut5_3_z_up r 0 5 h42 h43 h44 h45 h46)
    (cut5_6_z_up r 0 3 h47 h48 h49 h50)
    (cut5_0_z_6p r 0 h51 h52 h53 h54)

theorem seed15131 (r : Model) : Yes (asgn r) (seeds 15131) :=
  moveClause r 15131 (sparseMask 0x3d00c800cd00d400d800dc016001640168016c0186018a018e04040416041c042204aa04ac04ae04c004c204c406ea06f006f606fc0702073c074007420744077c077e078007b407be07c407ca07fe08000802080408060838083a083c0af90c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq929 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq107 r) rfl
  let h10 := pos h (eq109 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq598 r) rfl
  let h18 := pos h (eq599 r) rfl
  let h19 := pos h (eq600 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq179 r) rfl
  let h22 := pos h (eq181 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq515 r) rfl
  let h28 := pos h (eq524 r) rfl
  let h29 := pos h (eq527 r) rfl
  let h30 := pos h (eq530 r) rfl
  let h31 := pos h (eq886 r) rfl
  let h32 := pos h (eq889 r) rfl
  let h33 := pos h (eq892 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq987 r) rfl
  let h37 := pos h (eq992 r) rfl
  let h38 := pos h (eq995 r) rfl
  let h39 := pos h (eq998 r) rfl
  let h40 := pos h (eq609 r) rfl
  let h41 := pos h (eq610 r) rfl
  let h42 := pos h (eq611 r) rfl
  let h43 := pos h (eq959 r) rfl
  let h44 := pos h (eq960 r) rfl
  let h45 := pos h (eq961 r) rfl
  let h46 := pos h (eq196 r) rfl
  let h47 := pos h (eq198 r) rfl
  let h48 := pos h (eq200 r) rfl
  fourTest r.q 3 6 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_6_7_up r 3 h4 h5 h6 h7)
    (cut3_0_7_6p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut6_3_z_7p r 3 h17 h18 h19)
    (cut6_0_z_up r 3 6 h20 h21 h22 h23)
    (cut6_7_z_up r 3 0 h24 h25 h26)
    (cut0_3_6_7p r h27 h28 h29 h30)
    (cut0_6_z_up r 6 3 h31 h32 h33 h34 h35)
    (cut0_7_6_up r 0 h36 h37 h38 h39)
    (cut7_3_z_up r 0 7 h40 h41 h42)
    (cut7_6_z_up r 0 3 h43 h44 h45)
    (cut7_0_z_up r 0 6 h46 h47 h48)

theorem seed15132 (r : Model) : Yes (asgn r) (seeds 15132) :=
  moveClause r 15132 (sparseMask 0x3d00c800d000d100d800dc016001640168016c01a601aa04040410041c042204a804ac04ae04d604d806ea06f006f606fc0702073c073e07420744078e0790086808700876087c08aa08ac08ae08b008b208de08e008e20af90c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq928 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq105 r) rfl
  let h10 := pos h (eq109 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq597 r) rfl
  let h18 := pos h (eq599 r) rfl
  let h19 := pos h (eq600 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq179 r) rfl
  let h22 := pos h (eq181 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq515 r) rfl
  let h28 := pos h (eq521 r) rfl
  let h29 := pos h (eq527 r) rfl
  let h30 := pos h (eq530 r) rfl
  let h31 := pos h (eq886 r) rfl
  let h32 := pos h (eq889 r) rfl
  let h33 := pos h (eq892 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq1077 r) rfl
  let h37 := pos h (eq1081 r) rfl
  let h38 := pos h (eq1084 r) rfl
  let h39 := pos h (eq1087 r) rfl
  let h40 := pos h (eq620 r) rfl
  let h41 := pos h (eq621 r) rfl
  let h42 := pos h (eq968 r) rfl
  let h43 := pos h (eq969 r) rfl
  let h44 := pos h (eq212 r) rfl
  let h45 := pos h (eq214 r) rfl
  fourTest r.q 3 6 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_6_8_up r 3 h4 h5 h6 h7)
    (cut3_0_8_6p r h8 h9 h10 h11)
    (cut3_8_z_up r 8 0 h12 h13 h14 h15 h16)
    (cut6_3_z_8p r 3 h17 h18 h19)
    (cut6_0_z_up r 3 6 h20 h21 h22 h23)
    (cut6_8_z_up r 3 0 h24 h25 h26)
    (cut0_3_6_8p r h27 h28 h29 h30)
    (cut0_6_z_up r 6 3 h31 h32 h33 h34 h35)
    (cut0_8_6_up r 0 h36 h37 h38 h39)
    (cut8_3_z_up r 0 8 h40 h41)
    (cut8_6_z_up r 0 3 h42 h43)
    (cut8_0_z_up r 0 6 h44 h45)

theorem seed15133 (r : Model) : Yes (asgn r) (seeds 15133) :=
  moveClause r 15133 (sparseMask 0x3d00c800d000d400d500dc016001640168016c01c0040404100416042204a804aa04ae04ea06ea06f006f606fc0702073c073e07400744079e09000908090c0912093409360938093a093c095c095e09600af90c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq32 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq928 r) rfl
  let h6 := pos h (eq929 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq105 r) rfl
  let h10 := pos h (eq107 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq597 r) rfl
  let h18 := pos h (eq598 r) rfl
  let h19 := pos h (eq600 r) rfl
  let h20 := pos h (eq177 r) rfl
  let h21 := pos h (eq179 r) rfl
  let h22 := pos h (eq181 r) rfl
  let h23 := pos h (eq183 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1200 r) rfl
  let h26 := pos h (eq1201 r) rfl
  let h27 := pos h (eq515 r) rfl
  let h28 := pos h (eq521 r) rfl
  let h29 := pos h (eq524 r) rfl
  let h30 := pos h (eq530 r) rfl
  let h31 := pos h (eq886 r) rfl
  let h32 := pos h (eq889 r) rfl
  let h33 := pos h (eq892 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq1153 r) rfl
  let h37 := pos h (eq1157 r) rfl
  let h38 := pos h (eq1159 r) rfl
  let h39 := pos h (eq1162 r) rfl
  let h40 := pos h (eq630 r) rfl
  let h41 := pos h (eq976 r) rfl
  let h42 := pos h (eq225 r) rfl
  fourTest r.q 3 6 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_6_9_up r 3 h4 h5 h6 h7)
    (cut3_0_9_6p r h8 h9 h10 h11)
    (cut3_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut6_3_z_9p r 3 h17 h18 h19)
    (cut6_0_z_up r 3 6 h20 h21 h22 h23)
    (cut6_9_z_up r 3 0 h24 h25 h26)
    (cut0_3_6_9p r h27 h28 h29 h30)
    (cut0_6_z_up r 6 3 h31 h32 h33 h34 h35)
    (cut0_9_6_up r 0 h36 h37 h38 h39)
    (cut9_3_z_up r 0 9 h40)
    (cut9_6_z_up r 0 3 h41)
    (cut9_0_z_up r 0 6 h42)

theorem seed15134 (r : Model) : Yes (asgn r) (seeds 15134) :=
  moveClause r 15134 (sparseMask 0xc501e5023e024002420244027a027c027e028002920294029602980438043a043c043e048e049004920494049604a804aa04ac04ae06360638063a063c066406660668066a066c069406960698069a07100712071407160718073e0740074207440768076a076c076e0a1d0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq928 r) rfl
  let h5 := pos h (eq929 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq288 r) rfl
  let h9 := pos h (eq289 r) rfl
  let h10 := pos h (eq290 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq597 r) rfl
  let h18 := pos h (eq598 r) rfl
  let h19 := pos h (eq599 r) rfl
  let h20 := pos h (eq600 r) rfl
  let h21 := pos h (eq330 r) rfl
  let h22 := pos h (eq331 r) rfl
  let h23 := pos h (eq332 r) rfl
  let h24 := pos h (eq333 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq846 r) rfl
  let h29 := pos h (eq541 r) rfl
  let h30 := pos h (eq542 r) rfl
  let h31 := pos h (eq543 r) rfl
  let h32 := pos h (eq544 r) rfl
  let h33 := pos h (eq905 r) rfl
  let h34 := pos h (eq906 r) rfl
  let h35 := pos h (eq907 r) rfl
  let h36 := pos h (eq908 r) rfl
  let h37 := pos h (eq909 r) rfl
  let h38 := pos h (eq796 r) rfl
  let h39 := pos h (eq797 r) rfl
  let h40 := pos h (eq798 r) rfl
  let h41 := pos h (eq799 r) rfl
  let h42 := pos h (eq584 r) rfl
  let h43 := pos h (eq585 r) rfl
  let h44 := pos h (eq586 r) rfl
  let h45 := pos h (eq587 r) rfl
  let h46 := pos h (eq588 r) rfl
  let h47 := pos h (eq949 r) rfl
  let h48 := pos h (eq950 r) rfl
  let h49 := pos h (eq951 r) rfl
  let h50 := pos h (eq952 r) rfl
  let h51 := pos h (eq318 r) rfl
  let h52 := pos h (eq319 r) rfl
  let h53 := pos h (eq320 r) rfl
  let h54 := pos h (eq321 r) rfl
  fourTest r.q 3 6 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_6_5_up r 3 h4 h5 h6 h7)
    (cut3_1_5_6p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 1 h12 h13 h14 h15 h16)
    (cut6_3_z_up r 3 5 h17 h18 h19 h20)
    (cut6_1_z_up r 3 6 h21 h22 h23 h24)
    (cut6_5_z_up r 3 1 h25 h26 h27 h28)
    (cut1_3_6_5p r h29 h30 h31 h32)
    (cut1_6_z_up r 6 3 h33 h34 h35 h36 h37)
    (cut1_5_6_up r 1 h38 h39 h40 h41)
    (cut5_3_z_up r 1 5 h42 h43 h44 h45 h46)
    (cut5_6_z_up r 1 3 h47 h48 h49 h50)
    (cut5_1_z_6p r 1 h51 h52 h53 h54)

theorem seed15135 (r : Model) : Yes (asgn r) (seeds 15135) :=
  moveClause r 15135 (sparseMask 0xcd01e5023a024002420244029202940296029802aa02ac02ae0434043a043c043e04aa04ac04ae04c004c204c407100712071407160718073c074007420744077c077e078007d607da07dc07de07fe08000802080408060838083a083c0a370af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq244 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq929 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq286 r) rfl
  let h9 := pos h (eq289 r) rfl
  let h10 := pos h (eq290 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq598 r) rfl
  let h18 := pos h (eq599 r) rfl
  let h19 := pos h (eq600 r) rfl
  let h20 := pos h (eq330 r) rfl
  let h21 := pos h (eq331 r) rfl
  let h22 := pos h (eq332 r) rfl
  let h23 := pos h (eq333 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq539 r) rfl
  let h28 := pos h (eq542 r) rfl
  let h29 := pos h (eq543 r) rfl
  let h30 := pos h (eq544 r) rfl
  let h31 := pos h (eq905 r) rfl
  let h32 := pos h (eq906 r) rfl
  let h33 := pos h (eq907 r) rfl
  let h34 := pos h (eq908 r) rfl
  let h35 := pos h (eq909 r) rfl
  let h36 := pos h (eq1004 r) rfl
  let h37 := pos h (eq1006 r) rfl
  let h38 := pos h (eq1007 r) rfl
  let h39 := pos h (eq1008 r) rfl
  let h40 := pos h (eq609 r) rfl
  let h41 := pos h (eq610 r) rfl
  let h42 := pos h (eq611 r) rfl
  let h43 := pos h (eq959 r) rfl
  let h44 := pos h (eq960 r) rfl
  let h45 := pos h (eq961 r) rfl
  let h46 := pos h (eq342 r) rfl
  let h47 := pos h (eq343 r) rfl
  let h48 := pos h (eq344 r) rfl
  fourTest r.q 3 6 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_6_7_up r 3 h4 h5 h6 h7)
    (cut3_1_7_6p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 1 h12 h13 h14 h15 h16)
    (cut6_3_z_7p r 3 h17 h18 h19)
    (cut6_1_z_up r 3 6 h20 h21 h22 h23)
    (cut6_7_z_up r 3 1 h24 h25 h26)
    (cut1_3_6_7p r h27 h28 h29 h30)
    (cut1_6_z_up r 6 3 h31 h32 h33 h34 h35)
    (cut1_7_6_up r 1 h36 h37 h38 h39)
    (cut7_3_z_up r 1 7 h40 h41 h42)
    (cut7_6_z_up r 1 3 h43 h44 h45)
    (cut7_1_z_up r 1 6 h46 h47 h48)

theorem seed15136 (r : Model) : Yes (asgn r) (seeds 15136) :=
  moveClause r 15136 (sparseMask 0xcd02f90348034e0350035203a003a203a403a603b803ba03bc045004560458045a04aa04ac04ae04c004c204c407260728072a072c072e073c074007420744077c077e078007ea07ee07f007f207fe08000802080408060838083a083c0aa10af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq382 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq929 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq421 r) rfl
  let h9 := pos h (eq424 r) rfl
  let h10 := pos h (eq425 r) rfl
  let h11 := pos h (eq426 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq598 r) rfl
  let h18 := pos h (eq599 r) rfl
  let h19 := pos h (eq600 r) rfl
  let h20 := pos h (eq465 r) rfl
  let h21 := pos h (eq466 r) rfl
  let h22 := pos h (eq467 r) rfl
  let h23 := pos h (eq468 r) rfl
  let h24 := pos h (eq1053 r) rfl
  let h25 := pos h (eq1054 r) rfl
  let h26 := pos h (eq1055 r) rfl
  let h27 := pos h (eq553 r) rfl
  let h28 := pos h (eq556 r) rfl
  let h29 := pos h (eq557 r) rfl
  let h30 := pos h (eq558 r) rfl
  let h31 := pos h (eq916 r) rfl
  let h32 := pos h (eq917 r) rfl
  let h33 := pos h (eq918 r) rfl
  let h34 := pos h (eq919 r) rfl
  let h35 := pos h (eq920 r) rfl
  let h36 := pos h (eq1014 r) rfl
  let h37 := pos h (eq1016 r) rfl
  let h38 := pos h (eq1017 r) rfl
  let h39 := pos h (eq1018 r) rfl
  let h40 := pos h (eq609 r) rfl
  let h41 := pos h (eq610 r) rfl
  let h42 := pos h (eq611 r) rfl
  let h43 := pos h (eq959 r) rfl
  let h44 := pos h (eq960 r) rfl
  let h45 := pos h (eq961 r) rfl
  let h46 := pos h (eq477 r) rfl
  let h47 := pos h (eq478 r) rfl
  let h48 := pos h (eq479 r) rfl
  fourTest r.q 3 6 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_6_7_up r 3 h4 h5 h6 h7)
    (cut3_2_7_6p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 2 h12 h13 h14 h15 h16)
    (cut6_3_z_7p r 3 h17 h18 h19)
    (cut6_2_z_up r 3 6 h20 h21 h22 h23)
    (cut6_7_z_up r 3 2 h24 h25 h26)
    (cut2_3_6_7p r h27 h28 h29 h30)
    (cut2_6_z_up r 6 3 h31 h32 h33 h34 h35)
    (cut2_7_6_up r 2 h36 h37 h38 h39)
    (cut7_3_z_up r 2 7 h40 h41 h42)
    (cut7_6_z_up r 2 3 h43 h44 h45)
    (cut7_2_z_up r 2 6 h46 h47 h48)

theorem seed15137 (r : Model) : Yes (asgn r) (seeds 15137) :=
  moveClause r 15137 (sparseMask 0xc504760478047a047c048e049004920494049604a804aa04ac04ae050f0578057a057c057e059205940596059805aa05ac05ae05b0066406660668066a066c067e068006820684069406960698069a073e0740074207440752075407560758075a0768076a076c076e0af90b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq928 r) rfl
  let h5 := pos h (eq929 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq701 r) rfl
  let h9 := pos h (eq702 r) rfl
  let h10 := pos h (eq703 r) rfl
  let h11 := pos h (eq704 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq597 r) rfl
  let h18 := pos h (eq598 r) rfl
  let h19 := pos h (eq599 r) rfl
  let h20 := pos h (eq600 r) rfl
  let h21 := pos h (eq726 r) rfl
  let h22 := pos h (eq727 r) rfl
  let h23 := pos h (eq728 r) rfl
  let h24 := pos h (eq729 r) rfl
  let h25 := pos h (eq843 r) rfl
  let h26 := pos h (eq844 r) rfl
  let h27 := pos h (eq845 r) rfl
  let h28 := pos h (eq846 r) rfl
  let h29 := pos h (eq572 r) rfl
  let h30 := pos h (eq573 r) rfl
  let h31 := pos h (eq574 r) rfl
  let h32 := pos h (eq575 r) rfl
  let h33 := pos h (eq938 r) rfl
  let h34 := pos h (eq939 r) rfl
  let h35 := pos h (eq940 r) rfl
  let h36 := pos h (eq941 r) rfl
  let h37 := pos h (eq942 r) rfl
  let h38 := pos h (eq832 r) rfl
  let h39 := pos h (eq833 r) rfl
  let h40 := pos h (eq834 r) rfl
  let h41 := pos h (eq835 r) rfl
  let h42 := pos h (eq584 r) rfl
  let h43 := pos h (eq585 r) rfl
  let h44 := pos h (eq586 r) rfl
  let h45 := pos h (eq587 r) rfl
  let h46 := pos h (eq588 r) rfl
  let h47 := pos h (eq949 r) rfl
  let h48 := pos h (eq950 r) rfl
  let h49 := pos h (eq951 r) rfl
  let h50 := pos h (eq952 r) rfl
  let h51 := pos h (eq714 r) rfl
  let h52 := pos h (eq715 r) rfl
  let h53 := pos h (eq716 r) rfl
  let h54 := pos h (eq717 r) rfl
  fourTest r.q 3 6 4 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_6_5_up r 3 h4 h5 h6 h7)
    (cut3_4_5_6p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 4 h12 h13 h14 h15 h16)
    (cut6_3_z_up r 3 5 h17 h18 h19 h20)
    (cut6_4_z_up r 3 6 h21 h22 h23 h24)
    (cut6_5_z_up r 3 4 h25 h26 h27 h28)
    (cut4_3_6_5p r h29 h30 h31 h32)
    (cut4_6_z_up r 6 3 h33 h34 h35 h36 h37)
    (cut4_5_6_up r 4 h38 h39 h40 h41)
    (cut5_3_z_up r 4 5 h42 h43 h44 h45 h46)
    (cut5_6_z_up r 4 3 h47 h48 h49 h50)
    (cut5_4_z_6p r 4 h51 h52 h53 h54)

theorem seed15138 (r : Model) : Yes (asgn r) (seeds 15138) :=
  moveClause r 15138 (sparseMask 0xd104720476047a047c04a804ac04ae04d604d8050f05740578057c057e05aa05ac05ae05b005d805da073c073e074207440752075407560758075a078e079008aa08ac08ae08b008b208bc08c008c208c408de08e008e20af90b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq928 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq701 r) rfl
  let h10 := pos h (eq703 r) rfl
  let h11 := pos h (eq704 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq597 r) rfl
  let h18 := pos h (eq599 r) rfl
  let h19 := pos h (eq600 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq727 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1136 r) rfl
  let h25 := pos h (eq1137 r) rfl
  let h26 := pos h (eq1138 r) rfl
  let h27 := pos h (eq570 r) rfl
  let h28 := pos h (eq572 r) rfl
  let h29 := pos h (eq574 r) rfl
  let h30 := pos h (eq575 r) rfl
  let h31 := pos h (eq938 r) rfl
  let h32 := pos h (eq939 r) rfl
  let h33 := pos h (eq940 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq1119 r) rfl
  let h37 := pos h (eq1121 r) rfl
  let h38 := pos h (eq1122 r) rfl
  let h39 := pos h (eq1123 r) rfl
  let h40 := pos h (eq620 r) rfl
  let h41 := pos h (eq621 r) rfl
  let h42 := pos h (eq968 r) rfl
  let h43 := pos h (eq969 r) rfl
  let h44 := pos h (eq749 r) rfl
  let h45 := pos h (eq750 r) rfl
  fourTest r.q 3 6 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_6_8_up r 3 h4 h5 h6 h7)
    (cut3_4_8_6p r h8 h9 h10 h11)
    (cut3_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut6_3_z_8p r 3 h17 h18 h19)
    (cut6_4_z_up r 3 6 h20 h21 h22 h23)
    (cut6_8_z_up r 3 4 h24 h25 h26)
    (cut4_3_6_8p r h27 h28 h29 h30)
    (cut4_6_z_up r 6 3 h31 h32 h33 h34 h35)
    (cut4_8_6_up r 4 h36 h37 h38 h39)
    (cut8_3_z_up r 4 8 h40 h41)
    (cut8_6_z_up r 4 3 h42 h43)
    (cut8_4_z_up r 4 6 h44 h45)

theorem seed15139 (r : Model) : Yes (asgn r) (seeds 15139) :=
  moveClause r 15139 (sparseMask 0xd5047204760478047c04a804aa04ae04ea050f05740578057a057e05aa05ac05ae05b005ec073c073e074007440752075407560758075a079e093409360938093a093c094209460948094a095c095e09600af90b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq649 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq928 r) rfl
  let h6 := pos h (eq929 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq701 r) rfl
  let h10 := pos h (eq702 r) rfl
  let h11 := pos h (eq704 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq597 r) rfl
  let h18 := pos h (eq598 r) rfl
  let h19 := pos h (eq600 r) rfl
  let h20 := pos h (eq726 r) rfl
  let h21 := pos h (eq727 r) rfl
  let h22 := pos h (eq728 r) rfl
  let h23 := pos h (eq729 r) rfl
  let h24 := pos h (eq1199 r) rfl
  let h25 := pos h (eq1200 r) rfl
  let h26 := pos h (eq1201 r) rfl
  let h27 := pos h (eq570 r) rfl
  let h28 := pos h (eq572 r) rfl
  let h29 := pos h (eq573 r) rfl
  let h30 := pos h (eq575 r) rfl
  let h31 := pos h (eq938 r) rfl
  let h32 := pos h (eq939 r) rfl
  let h33 := pos h (eq940 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq1186 r) rfl
  let h37 := pos h (eq1188 r) rfl
  let h38 := pos h (eq1189 r) rfl
  let h39 := pos h (eq1190 r) rfl
  let h40 := pos h (eq630 r) rfl
  let h41 := pos h (eq976 r) rfl
  let h42 := pos h (eq759 r) rfl
  fourTest r.q 3 6 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_6_9_up r 3 h4 h5 h6 h7)
    (cut3_4_9_6p r h8 h9 h10 h11)
    (cut3_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut6_3_z_9p r 3 h17 h18 h19)
    (cut6_4_z_up r 3 6 h20 h21 h22 h23)
    (cut6_9_z_up r 3 4 h24 h25 h26)
    (cut4_3_6_9p r h27 h28 h29 h30)
    (cut4_6_z_up r 6 3 h31 h32 h33 h34 h35)
    (cut4_9_6_up r 4 h36 h37 h38 h39)
    (cut9_3_z_up r 4 9 h40)
    (cut9_6_z_up r 4 3 h41)
    (cut9_4_z_up r 4 6 h42)

theorem seed15140 (r : Model) : Yes (asgn r) (seeds 15140) :=
  moveClause r 15140 (sparseMask 0xd904900492049404a804aa04ac060906660668066a069406960698069a073c073e074007420768076a076c076e097109a209a409a609a809ba09bc09be09c209c409c60af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq774 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq928 r) rfl
  let h6 := pos h (eq929 r) rfl
  let h7 := pos h (eq930 r) rfl
  let h8 := pos h (eq820 r) rfl
  let h9 := pos h (eq821 r) rfl
  let h10 := pos h (eq822 r) rfl
  let h11 := pos h (eq1234 r) rfl
  let h12 := pos h (eq1235 r) rfl
  let h13 := pos h (eq1236 r) rfl
  let h14 := pos h (eq1237 r) rfl
  let h15 := pos h (eq597 r) rfl
  let h16 := pos h (eq598 r) rfl
  let h17 := pos h (eq599 r) rfl
  let h18 := pos h (eq843 r) rfl
  let h19 := pos h (eq844 r) rfl
  let h20 := pos h (eq845 r) rfl
  let h21 := pos h (eq846 r) rfl
  let h22 := pos h (eq1250 r) rfl
  let h23 := pos h (eq1251 r) rfl
  let h24 := pos h (eq1252 r) rfl
  let h25 := pos h (eq585 r) rfl
  let h26 := pos h (eq586 r) rfl
  let h27 := pos h (eq587 r) rfl
  let h28 := pos h (eq949 r) rfl
  let h29 := pos h (eq950 r) rfl
  let h30 := pos h (eq951 r) rfl
  let h31 := pos h (eq952 r) rfl
  let h32 := pos h (eq1246 r) rfl
  let h33 := pos h (eq1247 r) rfl
  let h34 := pos h (eq1248 r) rfl
  fourTest r.q 3 6 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_6_10_up r 3 h4 h5 h6 h7)
    (cut3_5_10_6p r h8 h9 h10)
    (cut3_10_z_5p r 10 h11 h12 h13 h14)
    (cut6_3_z_10p r 3 h15 h16 h17)
    (cut6_5_z_up r 3 6 h18 h19 h20 h21)
    (cut6_10_z_up r 3 5 h22 h23 h24)
    (cut5_3_6_10p r h25 h26 h27)
    (cut5_6_z_up r 6 3 h28 h29 h30 h31)
    (cut5_10_6_up r 5 h32 h33 h34)
    (cut10_3_z_up r 5 10)
    (cut10_6_z_up r 5 3)
    (cut10_5_z_up r 5 6)

theorem seed15141 (r : Model) : Yes (asgn r) (seeds 15141) :=
  moveClause r 15141 (sparseMask 0xc5048e04920494049604a804aa04ac04ae04c004c204c4060f06640668066a066c06960698069a06aa06ac06ae073e074007420744076a076c076e077c077e078007b50802080408060828082a082c0838083a083c0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := pos h (eq928 r) rfl
  let h5 := pos h (eq929 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq1026 r) rfl
  let h9 := pos h (eq1027 r) rfl
  let h10 := pos h (eq1028 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq821 r) rfl
  let h13 := pos h (eq822 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq597 r) rfl
  let h16 := pos h (eq598 r) rfl
  let h17 := pos h (eq599 r) rfl
  let h18 := pos h (eq600 r) rfl
  let h19 := pos h (eq1053 r) rfl
  let h20 := pos h (eq1054 r) rfl
  let h21 := pos h (eq1055 r) rfl
  let h22 := pos h (eq844 r) rfl
  let h23 := pos h (eq845 r) rfl
  let h24 := pos h (eq846 r) rfl
  let h25 := pos h (eq609 r) rfl
  let h26 := pos h (eq610 r) rfl
  let h27 := pos h (eq611 r) rfl
  let h28 := pos h (eq959 r) rfl
  let h29 := pos h (eq960 r) rfl
  let h30 := pos h (eq961 r) rfl
  let h31 := pos h (eq854 r) rfl
  let h32 := pos h (eq855 r) rfl
  let h33 := pos h (eq856 r) rfl
  let h34 := pos h (eq584 r) rfl
  let h35 := pos h (eq586 r) rfl
  let h36 := pos h (eq587 r) rfl
  let h37 := pos h (eq588 r) rfl
  let h38 := pos h (eq950 r) rfl
  let h39 := pos h (eq951 r) rfl
  let h40 := pos h (eq952 r) rfl
  let h41 := pos h (eq1045 r) rfl
  let h42 := pos h (eq1046 r) rfl
  let h43 := pos h (eq1047 r) rfl
  fourTest r.q 3 6 7 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_6_5_up r 3 h4 h5 h6 h7)
    (cut3_7_5_6p r h8 h9 h10)
    (cut3_5_z_7p r 5 h11 h12 h13 h14)
    (cut6_3_z_up r 3 5 h15 h16 h17 h18)
    (cut6_7_z_up r 3 6 h19 h20 h21)
    (cut6_5_z_7p r 3 h22 h23 h24)
    (cut7_3_z_up r 6 5 h25 h26 h27)
    (cut7_6_z_up r 6 3 h28 h29 h30)
    (cut7_5_z_up r 6 7 h31 h32 h33)
    (cut5_3_7_up r 5 h34 h35 h36 h37)
    (cut5_6_7_up r 3 h38 h39 h40)
    (cut5_7_z_6p r 7 h41 h42 h43)

theorem seed15142 (r : Model) : Yes (asgn r) (seeds 15142) :=
  moveClause r 15142 (sparseMask 0xd504a804aa04ae04c004c404ea073c073e07400744077c077e0780079e07b507fe080208060838083a083c0856090509340936093a093c095e0960096609680af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq928 r) rfl
  let h6 := pos h (eq929 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq1024 r) rfl
  let h9 := pos h (eq1026 r) rfl
  let h10 := pos h (eq1028 r) rfl
  let h11 := pos h (eq1179 r) rfl
  let h12 := pos h (eq1180 r) rfl
  let h13 := pos h (eq1182 r) rfl
  let h14 := pos h (eq1183 r) rfl
  let h15 := pos h (eq597 r) rfl
  let h16 := pos h (eq598 r) rfl
  let h17 := pos h (eq600 r) rfl
  let h18 := pos h (eq1053 r) rfl
  let h19 := pos h (eq1054 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1200 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq609 r) rfl
  let h24 := pos h (eq611 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq961 r) rfl
  let h28 := pos h (eq1204 r) rfl
  let h29 := pos h (eq1205 r) rfl
  let h30 := pos h (eq630 r) rfl
  let h31 := pos h (eq976 r) rfl
  let h32 := pos h (eq1068 r) rfl
  fourTest r.q 3 6 7 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_6_9_up r 3 h4 h5 h6 h7)
    (cut3_7_9_6p r h8 h9 h10)
    (cut3_9_z_7p r 9 h11 h12 h13 h14)
    (cut6_3_z_9p r 3 h15 h16 h17)
    (cut6_7_z_up r 3 6 h18 h19 h20)
    (cut6_9_z_7p r 3 h21 h22)
    (cut7_3_z_9p r 6 h23 h24)
    (cut7_6_z_up r 6 3 h25 h26 h27)
    (cut7_9_z_up r 6 7 h28 h29)
    (cut9_3_z_up r 7 9 h30)
    (cut9_6_z_up r 7 3 h31)
    (cut9_7_z_up r 7 6 h32)

theorem seed15143 (r : Model) : Yes (asgn r) (seeds 15143) :=
  moveClause r 15143 (sparseMask 0xc5048e04900494049604a804aa04ac04ae04d604d8061506640666066a066c06940698069a06be06c0073e0740074207440768076c076e078e0790086908ae08b008b208d008d208d408de08e008e20af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq928 r) rfl
  let h5 := pos h (eq929 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq1112 r) rfl
  let h9 := pos h (eq1113 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq820 r) rfl
  let h13 := pos h (eq822 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq597 r) rfl
  let h16 := pos h (eq598 r) rfl
  let h17 := pos h (eq599 r) rfl
  let h18 := pos h (eq600 r) rfl
  let h19 := pos h (eq1136 r) rfl
  let h20 := pos h (eq1137 r) rfl
  let h21 := pos h (eq1138 r) rfl
  let h22 := pos h (eq843 r) rfl
  let h23 := pos h (eq845 r) rfl
  let h24 := pos h (eq846 r) rfl
  let h25 := pos h (eq620 r) rfl
  let h26 := pos h (eq621 r) rfl
  let h27 := pos h (eq968 r) rfl
  let h28 := pos h (eq969 r) rfl
  let h29 := pos h (eq864 r) rfl
  let h30 := pos h (eq865 r) rfl
  let h31 := pos h (eq584 r) rfl
  let h32 := pos h (eq585 r) rfl
  let h33 := pos h (eq587 r) rfl
  let h34 := pos h (eq588 r) rfl
  let h35 := pos h (eq949 r) rfl
  let h36 := pos h (eq951 r) rfl
  let h37 := pos h (eq952 r) rfl
  let h38 := pos h (eq1129 r) rfl
  let h39 := pos h (eq1130 r) rfl
  let h40 := pos h (eq1131 r) rfl
  fourTest r.q 3 6 8 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_6_5_up r 3 h4 h5 h6 h7)
    (cut3_8_5_6p r h8 h9 h10)
    (cut3_5_z_8p r 5 h11 h12 h13 h14)
    (cut6_3_z_up r 3 5 h15 h16 h17 h18)
    (cut6_8_z_up r 3 6 h19 h20 h21)
    (cut6_5_z_8p r 3 h22 h23 h24)
    (cut8_3_z_up r 6 5 h25 h26)
    (cut8_6_z_up r 6 3 h27 h28)
    (cut8_5_z_up r 6 8 h29 h30)
    (cut5_3_8_up r 5 h31 h32 h33 h34)
    (cut5_6_8_up r 3 h35 h36 h37)
    (cut5_8_z_6p r 8 h38 h39 h40)

theorem seed15144 (r : Model) : Yes (asgn r) (seeds 15144) :=
  moveClause r 15144 (sparseMask 0xcd04aa04ac04ae04c204c404d604d8073c074007420744077e0780078e079007bb07fe080008040806083a083c0848084a086908aa08b008b208de08e008e208ec08ee0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq929 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq1110 r) rfl
  let h9 := pos h (eq1113 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq598 r) rfl
  let h16 := pos h (eq599 r) rfl
  let h17 := pos h (eq600 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1054 r) rfl
  let h22 := pos h (eq1055 r) rfl
  let h23 := pos h (eq620 r) rfl
  let h24 := pos h (eq621 r) rfl
  let h25 := pos h (eq968 r) rfl
  let h26 := pos h (eq969 r) rfl
  let h27 := pos h (eq1061 r) rfl
  let h28 := pos h (eq1062 r) rfl
  let h29 := pos h (eq610 r) rfl
  let h30 := pos h (eq611 r) rfl
  let h31 := pos h (eq960 r) rfl
  let h32 := pos h (eq961 r) rfl
  let h33 := pos h (eq1143 r) rfl
  let h34 := pos h (eq1144 r) rfl
  fourTest r.q 3 6 8 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_6_7_up r 3 h4 h5 h6 h7)
    (cut3_8_7_6p r h8 h9 h10)
    (cut3_7_z_8p r 7 h11 h12 h13 h14)
    (cut6_3_z_7p r 3 h15 h16 h17)
    (cut6_8_z_up r 3 6 h18 h19 h20)
    (cut6_7_z_8p r 3 h21 h22)
    (cut8_3_z_up r 6 7 h23 h24)
    (cut8_6_z_up r 6 3 h25 h26)
    (cut8_7_z_up r 6 8 h27 h28)
    (cut7_3_8_up r 7 h29 h30)
    (cut7_6_8_up r 3 h31 h32)
    (cut7_8_z_up r 8 6 h33 h34)

theorem seed15145 (r : Model) : Yes (asgn r) (seeds 15145) :=
  moveClause r 15145 (sparseMask 0xd504a804aa04ae04d804ea073c073e07400744078e0790079e086908aa08ae08b208de08e008e208f60909093409360938093c095c0960096e0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq928 r) rfl
  let h6 := pos h (eq929 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq1110 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq1179 r) rfl
  let h12 := pos h (eq1180 r) rfl
  let h13 := pos h (eq1181 r) rfl
  let h14 := pos h (eq1183 r) rfl
  let h15 := pos h (eq597 r) rfl
  let h16 := pos h (eq598 r) rfl
  let h17 := pos h (eq600 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1199 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq621 r) rfl
  let h24 := pos h (eq968 r) rfl
  let h25 := pos h (eq969 r) rfl
  let h26 := pos h (eq1208 r) rfl
  let h27 := pos h (eq630 r) rfl
  let h28 := pos h (eq976 r) rfl
  let h29 := pos h (eq1148 r) rfl
  fourTest r.q 3 6 8 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_6_9_up r 3 h4 h5 h6 h7)
    (cut3_8_9_6p r h8 h9 h10)
    (cut3_9_z_8p r 9 h11 h12 h13 h14)
    (cut6_3_z_9p r 3 h15 h16 h17)
    (cut6_8_z_up r 3 6 h18 h19 h20)
    (cut6_9_z_8p r 3 h21 h22)
    (cut8_3_z_9p r 6 h23)
    (cut8_6_z_up r 6 3 h24 h25)
    (cut8_9_z_up r 6 8 h26)
    (cut9_3_z_up r 8 9 h27)
    (cut9_6_z_up r 8 3 h28)
    (cut9_8_z_up r 8 6 h29)

theorem seed15146 (r : Model) : Yes (asgn r) (seeds 15146) :=
  moveClause r 15146 (sparseMask 0xd904a804aa04ac04d6073c073e07400742078e0790086908aa08ae08b008de08e008e2097d09a009a209a409a809c209c609d00af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq928 r) rfl
  let h6 := pos h (eq929 r) rfl
  let h7 := pos h (eq930 r) rfl
  let h8 := pos h (eq1110 r) rfl
  let h9 := pos h (eq1112 r) rfl
  let h10 := pos h (eq1113 r) rfl
  let h11 := pos h (eq1233 r) rfl
  let h12 := pos h (eq1234 r) rfl
  let h13 := pos h (eq1235 r) rfl
  let h14 := pos h (eq1237 r) rfl
  let h15 := pos h (eq597 r) rfl
  let h16 := pos h (eq598 r) rfl
  let h17 := pos h (eq599 r) rfl
  let h18 := pos h (eq1136 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1250 r) rfl
  let h22 := pos h (eq1252 r) rfl
  let h23 := pos h (eq620 r) rfl
  let h24 := pos h (eq968 r) rfl
  let h25 := pos h (eq969 r) rfl
  let h26 := pos h (eq1257 r) rfl
  fourTest r.q 3 6 8 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_6_10_up r 3 h4 h5 h6 h7)
    (cut3_8_10_6p r h8 h9 h10)
    (cut3_10_z_8p r 10 h11 h12 h13 h14)
    (cut6_3_z_10p r 3 h15 h16 h17)
    (cut6_8_z_up r 3 6 h18 h19 h20)
    (cut6_10_z_8p r 3 h21 h22)
    (cut8_3_z_10p r 6 h23)
    (cut8_6_z_up r 6 3 h24 h25)
    (cut8_10_z_up r 6 8 h26)
    (cut10_3_z_up r 8 10)
    (cut10_6_z_up r 8 3)
    (cut10_8_z_up r 8 6)

theorem seed15147 (r : Model) : Yes (asgn r) (seeds 15147) :=
  moveClause r 15147 (sparseMask 0xc5048e04900492049604a804aa04ac04ae04ea061b066406660668066c06940696069a06d0073e0740074207440768076a076e079e09010938093a093c095209540956095c095e09600af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq928 r) rfl
  let h5 := pos h (eq929 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq1181 r) rfl
  let h9 := pos h (eq1182 r) rfl
  let h10 := pos h (eq1183 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq820 r) rfl
  let h13 := pos h (eq821 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq597 r) rfl
  let h16 := pos h (eq598 r) rfl
  let h17 := pos h (eq599 r) rfl
  let h18 := pos h (eq600 r) rfl
  let h19 := pos h (eq1199 r) rfl
  let h20 := pos h (eq1200 r) rfl
  let h21 := pos h (eq1201 r) rfl
  let h22 := pos h (eq843 r) rfl
  let h23 := pos h (eq844 r) rfl
  let h24 := pos h (eq846 r) rfl
  let h25 := pos h (eq630 r) rfl
  let h26 := pos h (eq976 r) rfl
  let h27 := pos h (eq873 r) rfl
  let h28 := pos h (eq584 r) rfl
  let h29 := pos h (eq585 r) rfl
  let h30 := pos h (eq586 r) rfl
  let h31 := pos h (eq588 r) rfl
  let h32 := pos h (eq949 r) rfl
  let h33 := pos h (eq950 r) rfl
  let h34 := pos h (eq952 r) rfl
  let h35 := pos h (eq1194 r) rfl
  let h36 := pos h (eq1195 r) rfl
  let h37 := pos h (eq1196 r) rfl
  fourTest r.q 3 6 9 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_6_5_up r 3 h4 h5 h6 h7)
    (cut3_9_5_6p r h8 h9 h10)
    (cut3_5_z_9p r 5 h11 h12 h13 h14)
    (cut6_3_z_up r 3 5 h15 h16 h17 h18)
    (cut6_9_z_up r 3 6 h19 h20 h21)
    (cut6_5_z_9p r 3 h22 h23 h24)
    (cut9_3_z_up r 6 5 h25)
    (cut9_6_z_up r 6 3 h26)
    (cut9_5_z_up r 6 9 h27)
    (cut5_3_9_up r 5 h28 h29 h30 h31)
    (cut5_6_9_up r 3 h32 h33 h34)
    (cut5_9_z_6p r 9 h35 h36 h37)

theorem seed15148 (r : Model) : Yes (asgn r) (seeds 15148) :=
  moveClause r 15148 (sparseMask 0xcd04aa04ac04ae04c004c404ea073c074007420744077c0780079e07c107fe0800080208060838083c085609010934093a093c095c095e0960096609680af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq929 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq1179 r) rfl
  let h9 := pos h (eq1182 r) rfl
  let h10 := pos h (eq1183 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1026 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq598 r) rfl
  let h16 := pos h (eq599 r) rfl
  let h17 := pos h (eq600 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1055 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  let h25 := pos h (eq1068 r) rfl
  let h26 := pos h (eq609 r) rfl
  let h27 := pos h (eq611 r) rfl
  let h28 := pos h (eq959 r) rfl
  let h29 := pos h (eq961 r) rfl
  let h30 := pos h (eq1204 r) rfl
  let h31 := pos h (eq1205 r) rfl
  fourTest r.q 3 6 9 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_6_7_up r 3 h4 h5 h6 h7)
    (cut3_9_7_6p r h8 h9 h10)
    (cut3_7_z_9p r 7 h11 h12 h13 h14)
    (cut6_3_z_7p r 3 h15 h16 h17)
    (cut6_9_z_up r 3 6 h18 h19 h20)
    (cut6_7_z_9p r 3 h21 h22)
    (cut9_3_z_up r 6 7 h23)
    (cut9_6_z_up r 6 3 h24)
    (cut9_7_z_up r 6 9 h25)
    (cut7_3_9_up r 7 h26 h27)
    (cut7_6_9_up r 3 h28 h29)
    (cut7_9_z_up r 9 6 h30 h31)

theorem seed15149 (r : Model) : Yes (asgn r) (seeds 15149) :=
  moveClause r 15149 (sparseMask 0xd104a804ac04ae04d804ea073c073e074207440790079e087308aa08ac08ae08b208de08e208f6090109340938093c095c095e0960096e0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq928 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq1179 r) rfl
  let h9 := pos h (eq1181 r) rfl
  let h10 := pos h (eq1183 r) rfl
  let h11 := pos h (eq1110 r) rfl
  let h12 := pos h (eq1111 r) rfl
  let h13 := pos h (eq1112 r) rfl
  let h14 := pos h (eq1114 r) rfl
  let h15 := pos h (eq597 r) rfl
  let h16 := pos h (eq599 r) rfl
  let h17 := pos h (eq600 r) rfl
  let h18 := pos h (eq1199 r) rfl
  let h19 := pos h (eq1200 r) rfl
  let h20 := pos h (eq1201 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1138 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq976 r) rfl
  let h25 := pos h (eq1148 r) rfl
  let h26 := pos h (eq621 r) rfl
  let h27 := pos h (eq969 r) rfl
  let h28 := pos h (eq1208 r) rfl
  fourTest r.q 3 6 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_6_8_up r 3 h4 h5 h6 h7)
    (cut3_9_8_6p r h8 h9 h10)
    (cut3_8_z_9p r 8 h11 h12 h13 h14)
    (cut6_3_z_8p r 3 h15 h16 h17)
    (cut6_9_z_up r 3 6 h18 h19 h20)
    (cut6_8_z_9p r 3 h21 h22)
    (cut9_3_z_up r 6 8 h23)
    (cut9_6_z_up r 6 3 h24)
    (cut9_8_z_up r 6 9 h25)
    (cut8_3_9_up r 8 h26)
    (cut8_6_9_up r 3 h27)
    (cut8_9_z_up r 9 6 h28)

theorem seed15150 (r : Model) : Yes (asgn r) (seeds 15150) :=
  moveClause r 15150 (sparseMask 0xc5048e04900492049404a804aa04ac04ae0621066406660668066a069406960698073e0740074207440768076a076c097509a409a609a809ba09bc09be09c209c409c60af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq928 r) rfl
  let h5 := pos h (eq929 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq1235 r) rfl
  let h9 := pos h (eq1236 r) rfl
  let h10 := pos h (eq1237 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq820 r) rfl
  let h13 := pos h (eq821 r) rfl
  let h14 := pos h (eq822 r) rfl
  let h15 := pos h (eq597 r) rfl
  let h16 := pos h (eq598 r) rfl
  let h17 := pos h (eq599 r) rfl
  let h18 := pos h (eq600 r) rfl
  let h19 := pos h (eq1250 r) rfl
  let h20 := pos h (eq1251 r) rfl
  let h21 := pos h (eq1252 r) rfl
  let h22 := pos h (eq843 r) rfl
  let h23 := pos h (eq844 r) rfl
  let h24 := pos h (eq845 r) rfl
  let h25 := pos h (eq584 r) rfl
  let h26 := pos h (eq585 r) rfl
  let h27 := pos h (eq586 r) rfl
  let h28 := pos h (eq587 r) rfl
  let h29 := pos h (eq949 r) rfl
  let h30 := pos h (eq950 r) rfl
  let h31 := pos h (eq951 r) rfl
  let h32 := pos h (eq1246 r) rfl
  let h33 := pos h (eq1247 r) rfl
  let h34 := pos h (eq1248 r) rfl
  fourTest r.q 3 6 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_6_5_up r 3 h4 h5 h6 h7)
    (cut3_10_5_6p r h8 h9 h10)
    (cut3_5_z_10p r 5 h11 h12 h13 h14)
    (cut6_3_z_up r 3 5 h15 h16 h17 h18)
    (cut6_10_z_up r 3 6 h19 h20 h21)
    (cut6_5_z_10p r 3 h22 h23 h24)
    (cut10_3_z_up r 6 5)
    (cut10_6_z_up r 6 3)
    (cut10_5_z_up r 6 10)
    (cut5_3_10_up r 5 h25 h26 h27 h28)
    (cut5_6_10_up r 3 h29 h30 h31)
    (cut5_10_z_6p r 10 h32 h33 h34)

theorem seed15151 (r : Model) : Yes (asgn r) (seeds 15151) :=
  moveClause r 15151 (sparseMask 0xcd04aa04ac04ae04c004c2073c074007420744077c077e07c707fe0800080208040838083a097509a009a609a809c209c409c609ca09cc0af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq929 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq1233 r) rfl
  let h9 := pos h (eq1236 r) rfl
  let h10 := pos h (eq1237 r) rfl
  let h11 := pos h (eq1024 r) rfl
  let h12 := pos h (eq1025 r) rfl
  let h13 := pos h (eq1026 r) rfl
  let h14 := pos h (eq1027 r) rfl
  let h15 := pos h (eq598 r) rfl
  let h16 := pos h (eq599 r) rfl
  let h17 := pos h (eq600 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1252 r) rfl
  let h21 := pos h (eq1053 r) rfl
  let h22 := pos h (eq1054 r) rfl
  let h23 := pos h (eq609 r) rfl
  let h24 := pos h (eq610 r) rfl
  let h25 := pos h (eq959 r) rfl
  let h26 := pos h (eq960 r) rfl
  let h27 := pos h (eq1254 r) rfl
  let h28 := pos h (eq1255 r) rfl
  fourTest r.q 3 6 10 7 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_6_7_up r 3 h4 h5 h6 h7)
    (cut3_10_7_6p r h8 h9 h10)
    (cut3_7_z_10p r 7 h11 h12 h13 h14)
    (cut6_3_z_7p r 3 h15 h16 h17)
    (cut6_10_z_up r 3 6 h18 h19 h20)
    (cut6_7_z_10p r 3 h21 h22)
    (cut10_3_z_up r 6 7)
    (cut10_6_z_up r 6 3)
    (cut10_7_z_up r 6 10)
    (cut7_3_10_up r 7 h23 h24)
    (cut7_6_10_up r 3 h25 h26)
    (cut7_10_z_up r 10 6 h27 h28)

theorem seed15152 (r : Model) : Yes (asgn r) (seeds 15152) :=
  moveClause r 15152 (sparseMask 0xd104a804ac04ae04d6073c073e07420744078e087908aa08ac08ae08b008de08e0097509a009a409a809c209c409c609d00af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq928 r) rfl
  let h6 := pos h (eq930 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq1233 r) rfl
  let h9 := pos h (eq1235 r) rfl
  let h10 := pos h (eq1237 r) rfl
  let h11 := pos h (eq1110 r) rfl
  let h12 := pos h (eq1111 r) rfl
  let h13 := pos h (eq1112 r) rfl
  let h14 := pos h (eq1113 r) rfl
  let h15 := pos h (eq597 r) rfl
  let h16 := pos h (eq599 r) rfl
  let h17 := pos h (eq600 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1252 r) rfl
  let h21 := pos h (eq1136 r) rfl
  let h22 := pos h (eq1137 r) rfl
  let h23 := pos h (eq620 r) rfl
  let h24 := pos h (eq968 r) rfl
  let h25 := pos h (eq1257 r) rfl
  fourTest r.q 3 6 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_6_8_up r 3 h4 h5 h6 h7)
    (cut3_10_8_6p r h8 h9 h10)
    (cut3_8_z_10p r 8 h11 h12 h13 h14)
    (cut6_3_z_8p r 3 h15 h16 h17)
    (cut6_10_z_up r 3 6 h18 h19 h20)
    (cut6_8_z_10p r 3 h21 h22)
    (cut10_3_z_up r 6 8)
    (cut10_6_z_up r 6 3)
    (cut10_8_z_up r 6 10)
    (cut8_3_10_up r 8 h23)
    (cut8_6_10_up r 3 h24)
    (cut8_10_z_up r 10 6 h25)

theorem seed15153 (r : Model) : Yes (asgn r) (seeds 15153) :=
  moveClause r 15153 (sparseMask 0xd504a804aa04ae073c073e07400744090f093409360938093a095c095e097509a009a409a609c209c409c60af9) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1406 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq927 r) rfl
  let h5 := pos h (eq928 r) rfl
  let h6 := pos h (eq929 r) rfl
  let h7 := pos h (eq931 r) rfl
  let h8 := pos h (eq1233 r) rfl
  let h9 := pos h (eq1235 r) rfl
  let h10 := pos h (eq1236 r) rfl
  let h11 := pos h (eq1179 r) rfl
  let h12 := pos h (eq1180 r) rfl
  let h13 := pos h (eq1181 r) rfl
  let h14 := pos h (eq1182 r) rfl
  let h15 := pos h (eq597 r) rfl
  let h16 := pos h (eq598 r) rfl
  let h17 := pos h (eq600 r) rfl
  let h18 := pos h (eq1250 r) rfl
  let h19 := pos h (eq1251 r) rfl
  let h20 := pos h (eq1252 r) rfl
  let h21 := pos h (eq1199 r) rfl
  let h22 := pos h (eq1200 r) rfl
  fourTest r.q 3 6 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_6_9_up r 3 h4 h5 h6 h7)
    (cut3_10_9_6p r h8 h9 h10)
    (cut3_9_z_10p r 9 h11 h12 h13 h14)
    (cut6_3_z_9p r 3 h15 h16 h17)
    (cut6_10_z_up r 3 6 h18 h19 h20)
    (cut6_9_z_10p r 3 h21 h22)
    (cut10_3_z_up r 6 9)
    (cut10_6_z_up r 6 3)
    (cut10_9_z_up r 6 10)
    (cut9_3_10_up r 9)
    (cut9_6_10_up r 3)
    (cut9_10_z_up r 10 6)

theorem seed15154 (r : Model) : Yes (asgn r) (seeds 15154) :=
  moveClause r 15154 (sparseMask 0x4700c500cc00d400d800dc0134013c014001440186018a018e040a0416041c0422048e049004920494049604c004c204c4060c0618061e0624066406660668066a066c06aa06ac06ae07b407b807be07c407ca080008020804080608260828082a082c0b030b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq1025 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq103 r) rfl
  let h9 := pos h (eq107 r) rfl
  let h10 := pos h (eq109 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq609 r) rfl
  let h18 := pos h (eq610 r) rfl
  let h19 := pos h (eq611 r) rfl
  let h20 := pos h (eq196 r) rfl
  let h21 := pos h (eq198 r) rfl
  let h22 := pos h (eq200 r) rfl
  let h23 := pos h (eq854 r) rfl
  let h24 := pos h (eq855 r) rfl
  let h25 := pos h (eq856 r) rfl
  let h26 := pos h (eq518 r) rfl
  let h27 := pos h (eq524 r) rfl
  let h28 := pos h (eq527 r) rfl
  let h29 := pos h (eq530 r) rfl
  let h30 := pos h (eq987 r) rfl
  let h31 := pos h (eq989 r) rfl
  let h32 := pos h (eq992 r) rfl
  let h33 := pos h (eq995 r) rfl
  let h34 := pos h (eq998 r) rfl
  let h35 := pos h (eq775 r) rfl
  let h36 := pos h (eq781 r) rfl
  let h37 := pos h (eq784 r) rfl
  let h38 := pos h (eq787 r) rfl
  let h39 := pos h (eq584 r) rfl
  let h40 := pos h (eq585 r) rfl
  let h41 := pos h (eq586 r) rfl
  let h42 := pos h (eq587 r) rfl
  let h43 := pos h (eq588 r) rfl
  let h44 := pos h (eq1044 r) rfl
  let h45 := pos h (eq1045 r) rfl
  let h46 := pos h (eq1046 r) rfl
  let h47 := pos h (eq1047 r) rfl
  let h48 := pos h (eq155 r) rfl
  let h49 := pos h (eq159 r) rfl
  let h50 := pos h (eq161 r) rfl
  let h51 := pos h (eq163 r) rfl
  fourTest r.q 3 7 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_5_up r 3 h4 h5 h6 h7)
    (cut3_0_5_7p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 0 h12 h13 h14 h15 h16)
    (cut7_3_z_up r 3 5 h17 h18 h19)
    (cut7_0_z_up r 3 7 h20 h21 h22)
    (cut7_5_z_up r 3 0 h23 h24 h25)
    (cut0_3_7_5p r h26 h27 h28 h29)
    (cut0_7_z_up r 7 3 h30 h31 h32 h33 h34)
    (cut0_5_7_up r 0 h35 h36 h37 h38)
    (cut5_3_z_up r 0 5 h39 h40 h41 h42 h43)
    (cut5_7_z_up r 0 3 h44 h45 h46 h47)
    (cut5_0_z_7p r 0 h48 h49 h50 h51)

theorem seed15155 (r : Model) : Yes (asgn r) (seeds 15155) :=
  moveClause r 15155 (sparseMask 0x4700c800c900d400d800dc01640168016c0186018a018e04040416041c042204a804aa04ac04ae04c004c204c406ea06f606fc0702073c073e074007420744077c077e078007b407b807be07c407ca07fe0802080408060838083a083c0b030bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq107 r) rfl
  let h10 := pos h (eq109 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq609 r) rfl
  let h18 := pos h (eq610 r) rfl
  let h19 := pos h (eq611 r) rfl
  let h20 := pos h (eq196 r) rfl
  let h21 := pos h (eq198 r) rfl
  let h22 := pos h (eq200 r) rfl
  let h23 := pos h (eq959 r) rfl
  let h24 := pos h (eq960 r) rfl
  let h25 := pos h (eq961 r) rfl
  let h26 := pos h (eq515 r) rfl
  let h27 := pos h (eq524 r) rfl
  let h28 := pos h (eq527 r) rfl
  let h29 := pos h (eq530 r) rfl
  let h30 := pos h (eq987 r) rfl
  let h31 := pos h (eq989 r) rfl
  let h32 := pos h (eq992 r) rfl
  let h33 := pos h (eq995 r) rfl
  let h34 := pos h (eq998 r) rfl
  let h35 := pos h (eq886 r) rfl
  let h36 := pos h (eq892 r) rfl
  let h37 := pos h (eq895 r) rfl
  let h38 := pos h (eq898 r) rfl
  let h39 := pos h (eq597 r) rfl
  let h40 := pos h (eq598 r) rfl
  let h41 := pos h (eq599 r) rfl
  let h42 := pos h (eq600 r) rfl
  let h43 := pos h (eq1053 r) rfl
  let h44 := pos h (eq1054 r) rfl
  let h45 := pos h (eq1055 r) rfl
  let h46 := pos h (eq179 r) rfl
  let h47 := pos h (eq181 r) rfl
  let h48 := pos h (eq183 r) rfl
  fourTest r.q 3 7 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_6_up r 3 h4 h5 h6 h7)
    (cut3_0_6_7p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut7_3_z_up r 3 6 h17 h18 h19)
    (cut7_0_z_up r 3 7 h20 h21 h22)
    (cut7_6_z_up r 3 0 h23 h24 h25)
    (cut0_3_7_6p r h26 h27 h28 h29)
    (cut0_7_z_up r 7 3 h30 h31 h32 h33 h34)
    (cut0_6_7_up r 0 h35 h36 h37 h38)
    (cut6_3_z_up r 0 6 h39 h40 h41 h42)
    (cut6_7_z_up r 0 3 h43 h44 h45)
    (cut6_0_z_7p r 0 h46 h47 h48)

theorem seed15156 (r : Model) : Yes (asgn r) (seeds 15156) :=
  moveClause r 15156 (sparseMask 0x4700c800cc00d100d800dc0186018a018e01a601aa0404040a041c042204c204c404d604d807b407b807be07c407ca07fe0800080408060848084a0868086c0876087c08aa08ac08ae08b008b208ec08ee0b030c4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq37 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1025 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq103 r) rfl
  let h10 := pos h (eq109 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq196 r) rfl
  let h20 := pos h (eq198 r) rfl
  let h21 := pos h (eq200 r) rfl
  let h22 := pos h (eq1143 r) rfl
  let h23 := pos h (eq1144 r) rfl
  let h24 := pos h (eq515 r) rfl
  let h25 := pos h (eq518 r) rfl
  let h26 := pos h (eq527 r) rfl
  let h27 := pos h (eq530 r) rfl
  let h28 := pos h (eq987 r) rfl
  let h29 := pos h (eq989 r) rfl
  let h30 := pos h (eq992 r) rfl
  let h31 := pos h (eq995 r) rfl
  let h32 := pos h (eq998 r) rfl
  let h33 := pos h (eq1077 r) rfl
  let h34 := pos h (eq1079 r) rfl
  let h35 := pos h (eq1084 r) rfl
  let h36 := pos h (eq1087 r) rfl
  let h37 := pos h (eq620 r) rfl
  let h38 := pos h (eq621 r) rfl
  let h39 := pos h (eq1061 r) rfl
  let h40 := pos h (eq1062 r) rfl
  let h41 := pos h (eq212 r) rfl
  let h42 := pos h (eq214 r) rfl
  fourTest r.q 3 7 0 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_8_up r 3 h4 h5 h6 h7)
    (cut3_0_8_7p r h8 h9 h10 h11)
    (cut3_8_z_up r 8 0 h12 h13 h14 h15 h16)
    (cut7_3_z_8p r 3 h17 h18)
    (cut7_0_z_up r 3 7 h19 h20 h21)
    (cut7_8_z_up r 3 0 h22 h23)
    (cut0_3_7_8p r h24 h25 h26 h27)
    (cut0_7_z_up r 7 3 h28 h29 h30 h31 h32)
    (cut0_8_7_up r 0 h33 h34 h35 h36)
    (cut8_3_z_up r 0 8 h37 h38)
    (cut8_7_z_up r 0 3 h39 h40)
    (cut8_0_z_up r 0 7 h41 h42)

theorem seed15157 (r : Model) : Yes (asgn r) (seeds 15157) :=
  moveClause r 15157 (sparseMask 0xc501eb023c0240024202440278027c027e028002aa02ac02ae0436043a043c043e048e049004920494049604c004c204c406340638063a063c066406660668066a066c06aa06ac06ae07d607d807da07dc07de080008020804080608260828082a082c0a1d0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq1025 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq287 r) rfl
  let h9 := pos h (eq289 r) rfl
  let h10 := pos h (eq290 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq609 r) rfl
  let h18 := pos h (eq610 r) rfl
  let h19 := pos h (eq611 r) rfl
  let h20 := pos h (eq342 r) rfl
  let h21 := pos h (eq343 r) rfl
  let h22 := pos h (eq344 r) rfl
  let h23 := pos h (eq854 r) rfl
  let h24 := pos h (eq855 r) rfl
  let h25 := pos h (eq856 r) rfl
  let h26 := pos h (eq540 r) rfl
  let h27 := pos h (eq542 r) rfl
  let h28 := pos h (eq543 r) rfl
  let h29 := pos h (eq544 r) rfl
  let h30 := pos h (eq1004 r) rfl
  let h31 := pos h (eq1005 r) rfl
  let h32 := pos h (eq1006 r) rfl
  let h33 := pos h (eq1007 r) rfl
  let h34 := pos h (eq1008 r) rfl
  let h35 := pos h (eq795 r) rfl
  let h36 := pos h (eq797 r) rfl
  let h37 := pos h (eq798 r) rfl
  let h38 := pos h (eq799 r) rfl
  let h39 := pos h (eq584 r) rfl
  let h40 := pos h (eq585 r) rfl
  let h41 := pos h (eq586 r) rfl
  let h42 := pos h (eq587 r) rfl
  let h43 := pos h (eq588 r) rfl
  let h44 := pos h (eq1044 r) rfl
  let h45 := pos h (eq1045 r) rfl
  let h46 := pos h (eq1046 r) rfl
  let h47 := pos h (eq1047 r) rfl
  let h48 := pos h (eq317 r) rfl
  let h49 := pos h (eq319 r) rfl
  let h50 := pos h (eq320 r) rfl
  let h51 := pos h (eq321 r) rfl
  fourTest r.q 3 7 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_5_up r 3 h4 h5 h6 h7)
    (cut3_1_5_7p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 1 h12 h13 h14 h15 h16)
    (cut7_3_z_up r 3 5 h17 h18 h19)
    (cut7_1_z_up r 3 7 h20 h21 h22)
    (cut7_5_z_up r 3 1 h23 h24 h25)
    (cut1_3_7_5p r h26 h27 h28 h29)
    (cut1_7_z_up r 7 3 h30 h31 h32 h33 h34)
    (cut1_5_7_up r 1 h35 h36 h37 h38)
    (cut5_3_z_up r 1 5 h39 h40 h41 h42 h43)
    (cut5_7_z_up r 1 3 h44 h45 h46 h47)
    (cut5_1_z_7p r 1 h48 h49 h50 h51)

theorem seed15158 (r : Model) : Yes (asgn r) (seeds 15158) :=
  moveClause r 15158 (sparseMask 0xc901eb023a02400242024402940296029802aa02ac02ae0434043a043c043e04a804aa04ac04ae04c004c204c40710071407160718073c073e074007420744077c077e078007d607d807da07dc07de07fe0802080408060838083a083c0a2b0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq286 r) rfl
  let h9 := pos h (eq289 r) rfl
  let h10 := pos h (eq290 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq609 r) rfl
  let h18 := pos h (eq610 r) rfl
  let h19 := pos h (eq611 r) rfl
  let h20 := pos h (eq342 r) rfl
  let h21 := pos h (eq343 r) rfl
  let h22 := pos h (eq344 r) rfl
  let h23 := pos h (eq959 r) rfl
  let h24 := pos h (eq960 r) rfl
  let h25 := pos h (eq961 r) rfl
  let h26 := pos h (eq539 r) rfl
  let h27 := pos h (eq542 r) rfl
  let h28 := pos h (eq543 r) rfl
  let h29 := pos h (eq544 r) rfl
  let h30 := pos h (eq1004 r) rfl
  let h31 := pos h (eq1005 r) rfl
  let h32 := pos h (eq1006 r) rfl
  let h33 := pos h (eq1007 r) rfl
  let h34 := pos h (eq1008 r) rfl
  let h35 := pos h (eq905 r) rfl
  let h36 := pos h (eq907 r) rfl
  let h37 := pos h (eq908 r) rfl
  let h38 := pos h (eq909 r) rfl
  let h39 := pos h (eq597 r) rfl
  let h40 := pos h (eq598 r) rfl
  let h41 := pos h (eq599 r) rfl
  let h42 := pos h (eq600 r) rfl
  let h43 := pos h (eq1053 r) rfl
  let h44 := pos h (eq1054 r) rfl
  let h45 := pos h (eq1055 r) rfl
  let h46 := pos h (eq331 r) rfl
  let h47 := pos h (eq332 r) rfl
  let h48 := pos h (eq333 r) rfl
  fourTest r.q 3 7 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_6_up r 3 h4 h5 h6 h7)
    (cut3_1_6_7p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 1 h12 h13 h14 h15 h16)
    (cut7_3_z_up r 3 6 h17 h18 h19)
    (cut7_1_z_up r 3 7 h20 h21 h22)
    (cut7_6_z_up r 3 1 h23 h24 h25)
    (cut1_3_7_6p r h26 h27 h28 h29)
    (cut1_7_z_up r 7 3 h30 h31 h32 h33 h34)
    (cut1_6_7_up r 1 h35 h36 h37 h38)
    (cut6_3_z_up r 1 6 h39 h40 h41 h42)
    (cut6_7_z_up r 1 3 h43 h44 h45)
    (cut6_1_z_7p r 1 h46 h47 h48)

theorem seed15159 (r : Model) : Yes (asgn r) (seeds 15159) :=
  moveClause r 15159 (sparseMask 0xd101eb023a023c0242024402aa02ac02ae02c002c204340436043c043e04c204c404d604d807d607d807da07dc07de07fe0800080408060848084a08860888088c088e08aa08ac08ae08b008b208ec08ee0a410b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq247 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1025 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq286 r) rfl
  let h9 := pos h (eq287 r) rfl
  let h10 := pos h (eq290 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq342 r) rfl
  let h20 := pos h (eq343 r) rfl
  let h21 := pos h (eq344 r) rfl
  let h22 := pos h (eq1143 r) rfl
  let h23 := pos h (eq1144 r) rfl
  let h24 := pos h (eq539 r) rfl
  let h25 := pos h (eq540 r) rfl
  let h26 := pos h (eq543 r) rfl
  let h27 := pos h (eq544 r) rfl
  let h28 := pos h (eq1004 r) rfl
  let h29 := pos h (eq1005 r) rfl
  let h30 := pos h (eq1006 r) rfl
  let h31 := pos h (eq1007 r) rfl
  let h32 := pos h (eq1008 r) rfl
  let h33 := pos h (eq1092 r) rfl
  let h34 := pos h (eq1093 r) rfl
  let h35 := pos h (eq1095 r) rfl
  let h36 := pos h (eq1096 r) rfl
  let h37 := pos h (eq620 r) rfl
  let h38 := pos h (eq621 r) rfl
  let h39 := pos h (eq1061 r) rfl
  let h40 := pos h (eq1062 r) rfl
  let h41 := pos h (eq353 r) rfl
  let h42 := pos h (eq354 r) rfl
  fourTest r.q 3 7 1 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_8_up r 3 h4 h5 h6 h7)
    (cut3_1_8_7p r h8 h9 h10 h11)
    (cut3_8_z_up r 8 1 h12 h13 h14 h15 h16)
    (cut7_3_z_8p r 3 h17 h18)
    (cut7_1_z_up r 3 7 h19 h20 h21)
    (cut7_8_z_up r 3 1 h22 h23)
    (cut1_3_7_8p r h24 h25 h26 h27)
    (cut1_7_z_up r 7 3 h28 h29 h30 h31 h32)
    (cut1_8_7_up r 1 h33 h34 h35 h36)
    (cut8_3_z_up r 1 8 h37 h38)
    (cut8_7_z_up r 1 3 h39 h40)
    (cut8_1_z_up r 1 7 h41 h42)

theorem seed15160 (r : Model) : Yes (asgn r) (seeds 15160) :=
  moveClause r 15160 (sparseMask 0xc502ff034a034e035003520386038a038c038e03b803ba03bc045204560458045a048e049004920494049604c004c204c4064c065006520654066406660668066a066c06aa06ac06ae07ea07ec07ee07f007f2080008020804080608260828082a082c0a8b0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq1025 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq422 r) rfl
  let h9 := pos h (eq424 r) rfl
  let h10 := pos h (eq425 r) rfl
  let h11 := pos h (eq426 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq609 r) rfl
  let h18 := pos h (eq610 r) rfl
  let h19 := pos h (eq611 r) rfl
  let h20 := pos h (eq477 r) rfl
  let h21 := pos h (eq478 r) rfl
  let h22 := pos h (eq479 r) rfl
  let h23 := pos h (eq854 r) rfl
  let h24 := pos h (eq855 r) rfl
  let h25 := pos h (eq856 r) rfl
  let h26 := pos h (eq554 r) rfl
  let h27 := pos h (eq556 r) rfl
  let h28 := pos h (eq557 r) rfl
  let h29 := pos h (eq558 r) rfl
  let h30 := pos h (eq1014 r) rfl
  let h31 := pos h (eq1015 r) rfl
  let h32 := pos h (eq1016 r) rfl
  let h33 := pos h (eq1017 r) rfl
  let h34 := pos h (eq1018 r) rfl
  let h35 := pos h (eq807 r) rfl
  let h36 := pos h (eq809 r) rfl
  let h37 := pos h (eq810 r) rfl
  let h38 := pos h (eq811 r) rfl
  let h39 := pos h (eq584 r) rfl
  let h40 := pos h (eq585 r) rfl
  let h41 := pos h (eq586 r) rfl
  let h42 := pos h (eq587 r) rfl
  let h43 := pos h (eq588 r) rfl
  let h44 := pos h (eq1044 r) rfl
  let h45 := pos h (eq1045 r) rfl
  let h46 := pos h (eq1046 r) rfl
  let h47 := pos h (eq1047 r) rfl
  let h48 := pos h (eq452 r) rfl
  let h49 := pos h (eq454 r) rfl
  let h50 := pos h (eq455 r) rfl
  let h51 := pos h (eq456 r) rfl
  fourTest r.q 3 7 2 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_5_up r 3 h4 h5 h6 h7)
    (cut3_2_5_7p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 2 h12 h13 h14 h15 h16)
    (cut7_3_z_up r 3 5 h17 h18 h19)
    (cut7_2_z_up r 3 7 h20 h21 h22)
    (cut7_5_z_up r 3 2 h23 h24 h25)
    (cut2_3_7_5p r h26 h27 h28 h29)
    (cut2_7_z_up r 7 3 h30 h31 h32 h33 h34)
    (cut2_5_7_up r 2 h35 h36 h37 h38)
    (cut5_3_z_up r 2 5 h39 h40 h41 h42 h43)
    (cut5_7_z_up r 2 3 h44 h45 h46 h47)
    (cut5_2_z_7p r 2 h48 h49 h50 h51)

theorem seed15161 (r : Model) : Yes (asgn r) (seeds 15161) :=
  moveClause r 15161 (sparseMask 0xd502ff0348034a034e035203b803ba03bc03e2045004520456045a04c004c404ea07ea07ec07ee07f007f207fe080008020806085609260928092c092e093409360938093a093c096609680aaf0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1025 r) rfl
  let h6 := pos h (eq1026 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq421 r) rfl
  let h9 := pos h (eq422 r) rfl
  let h10 := pos h (eq424 r) rfl
  let h11 := pos h (eq426 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq609 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq477 r) rfl
  let h20 := pos h (eq478 r) rfl
  let h21 := pos h (eq479 r) rfl
  let h22 := pos h (eq1204 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq553 r) rfl
  let h25 := pos h (eq554 r) rfl
  let h26 := pos h (eq556 r) rfl
  let h27 := pos h (eq558 r) rfl
  let h28 := pos h (eq1014 r) rfl
  let h29 := pos h (eq1015 r) rfl
  let h30 := pos h (eq1016 r) rfl
  let h31 := pos h (eq1017 r) rfl
  let h32 := pos h (eq1018 r) rfl
  let h33 := pos h (eq1172 r) rfl
  let h34 := pos h (eq1173 r) rfl
  let h35 := pos h (eq1175 r) rfl
  let h36 := pos h (eq1176 r) rfl
  let h37 := pos h (eq630 r) rfl
  let h38 := pos h (eq1068 r) rfl
  let h39 := pos h (eq498 r) rfl
  fourTest r.q 3 7 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_9_up r 3 h4 h5 h6 h7)
    (cut3_2_9_7p r h8 h9 h10 h11)
    (cut3_9_z_up r 9 2 h12 h13 h14 h15 h16)
    (cut7_3_z_9p r 3 h17 h18)
    (cut7_2_z_up r 3 7 h19 h20 h21)
    (cut7_9_z_up r 3 2 h22 h23)
    (cut2_3_7_9p r h24 h25 h26 h27)
    (cut2_7_z_up r 7 3 h28 h29 h30 h31 h32)
    (cut2_9_7_up r 2 h33 h34 h35 h36)
    (cut9_3_z_up r 2 9 h37)
    (cut9_7_z_up r 2 3 h38)
    (cut9_2_z_up r 2 7 h39)

theorem seed15162 (r : Model) : Yes (asgn r) (seeds 15162) :=
  moveClause r 15162 (sparseMask 0xc504740478047a047c048e049004920494049604c004c204c405150576057a057c057e059005940596059805c205c405c6066406660668066a066c067c06800682068406aa06ac06ae08000802080408060812081408160818081a08260828082a082c0b030b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq1025 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq700 r) rfl
  let h9 := pos h (eq702 r) rfl
  let h10 := pos h (eq703 r) rfl
  let h11 := pos h (eq704 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq609 r) rfl
  let h18 := pos h (eq610 r) rfl
  let h19 := pos h (eq611 r) rfl
  let h20 := pos h (eq738 r) rfl
  let h21 := pos h (eq739 r) rfl
  let h22 := pos h (eq740 r) rfl
  let h23 := pos h (eq854 r) rfl
  let h24 := pos h (eq855 r) rfl
  let h25 := pos h (eq856 r) rfl
  let h26 := pos h (eq571 r) rfl
  let h27 := pos h (eq573 r) rfl
  let h28 := pos h (eq574 r) rfl
  let h29 := pos h (eq575 r) rfl
  let h30 := pos h (eq1034 r) rfl
  let h31 := pos h (eq1035 r) rfl
  let h32 := pos h (eq1036 r) rfl
  let h33 := pos h (eq1037 r) rfl
  let h34 := pos h (eq1038 r) rfl
  let h35 := pos h (eq831 r) rfl
  let h36 := pos h (eq833 r) rfl
  let h37 := pos h (eq834 r) rfl
  let h38 := pos h (eq835 r) rfl
  let h39 := pos h (eq584 r) rfl
  let h40 := pos h (eq585 r) rfl
  let h41 := pos h (eq586 r) rfl
  let h42 := pos h (eq587 r) rfl
  let h43 := pos h (eq588 r) rfl
  let h44 := pos h (eq1044 r) rfl
  let h45 := pos h (eq1045 r) rfl
  let h46 := pos h (eq1046 r) rfl
  let h47 := pos h (eq1047 r) rfl
  let h48 := pos h (eq713 r) rfl
  let h49 := pos h (eq715 r) rfl
  let h50 := pos h (eq716 r) rfl
  let h51 := pos h (eq717 r) rfl
  fourTest r.q 3 7 4 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_5_up r 3 h4 h5 h6 h7)
    (cut3_4_5_7p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 4 h12 h13 h14 h15 h16)
    (cut7_3_z_up r 3 5 h17 h18 h19)
    (cut7_4_z_up r 3 7 h20 h21 h22)
    (cut7_5_z_up r 3 4 h23 h24 h25)
    (cut4_3_7_5p r h26 h27 h28 h29)
    (cut4_7_z_up r 7 3 h30 h31 h32 h33 h34)
    (cut4_5_7_up r 4 h35 h36 h37 h38)
    (cut5_3_z_up r 4 5 h39 h40 h41 h42 h43)
    (cut5_7_z_up r 4 3 h44 h45 h46 h47)
    (cut5_4_z_7p r 4 h48 h49 h50 h51)

theorem seed15163 (r : Model) : Yes (asgn r) (seeds 15163) :=
  moveClause r 15163 (sparseMask 0xc904720478047a047c04a804aa04ac04ae04c004c204c405150574057a057c057e05ac05ae05b005c205c405c6073c073e074007420744075207560758075a077c077e078007fe0802080408060812081408160818081a0838083a083c0b030b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq702 r) rfl
  let h10 := pos h (eq703 r) rfl
  let h11 := pos h (eq704 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq609 r) rfl
  let h18 := pos h (eq610 r) rfl
  let h19 := pos h (eq611 r) rfl
  let h20 := pos h (eq738 r) rfl
  let h21 := pos h (eq739 r) rfl
  let h22 := pos h (eq740 r) rfl
  let h23 := pos h (eq959 r) rfl
  let h24 := pos h (eq960 r) rfl
  let h25 := pos h (eq961 r) rfl
  let h26 := pos h (eq570 r) rfl
  let h27 := pos h (eq573 r) rfl
  let h28 := pos h (eq574 r) rfl
  let h29 := pos h (eq575 r) rfl
  let h30 := pos h (eq1034 r) rfl
  let h31 := pos h (eq1035 r) rfl
  let h32 := pos h (eq1036 r) rfl
  let h33 := pos h (eq1037 r) rfl
  let h34 := pos h (eq1038 r) rfl
  let h35 := pos h (eq938 r) rfl
  let h36 := pos h (eq940 r) rfl
  let h37 := pos h (eq941 r) rfl
  let h38 := pos h (eq942 r) rfl
  let h39 := pos h (eq597 r) rfl
  let h40 := pos h (eq598 r) rfl
  let h41 := pos h (eq599 r) rfl
  let h42 := pos h (eq600 r) rfl
  let h43 := pos h (eq1053 r) rfl
  let h44 := pos h (eq1054 r) rfl
  let h45 := pos h (eq1055 r) rfl
  let h46 := pos h (eq727 r) rfl
  let h47 := pos h (eq728 r) rfl
  let h48 := pos h (eq729 r) rfl
  fourTest r.q 3 7 4 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_6_up r 3 h4 h5 h6 h7)
    (cut3_4_6_7p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 4 h12 h13 h14 h15 h16)
    (cut7_3_z_up r 3 6 h17 h18 h19)
    (cut7_4_z_up r 3 7 h20 h21 h22)
    (cut7_6_z_up r 3 4 h23 h24 h25)
    (cut4_3_7_6p r h26 h27 h28 h29)
    (cut4_7_z_up r 7 3 h30 h31 h32 h33 h34)
    (cut4_6_7_up r 4 h35 h36 h37 h38)
    (cut6_3_z_up r 4 6 h39 h40 h41 h42)
    (cut6_7_z_up r 4 3 h43 h44 h45)
    (cut6_4_z_7p r 4 h46 h47 h48)

theorem seed15164 (r : Model) : Yes (asgn r) (seeds 15164) :=
  moveClause r 15164 (sparseMask 0xd104720474047a047c04c204c404d604d8051505740576057c057e05c205c405c605d805da07fe0800080408060812081408160818081a0848084a08aa08ac08ae08b008b208bc08be08c208c408ec08ee0b030b6b) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1025 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq700 r) rfl
  let h10 := pos h (eq703 r) rfl
  let h11 := pos h (eq704 r) rfl
  let h12 := pos h (eq1110 r) rfl
  let h13 := pos h (eq1111 r) rfl
  let h14 := pos h (eq1112 r) rfl
  let h15 := pos h (eq1113 r) rfl
  let h16 := pos h (eq1114 r) rfl
  let h17 := pos h (eq610 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq738 r) rfl
  let h20 := pos h (eq739 r) rfl
  let h21 := pos h (eq740 r) rfl
  let h22 := pos h (eq1143 r) rfl
  let h23 := pos h (eq1144 r) rfl
  let h24 := pos h (eq570 r) rfl
  let h25 := pos h (eq571 r) rfl
  let h26 := pos h (eq574 r) rfl
  let h27 := pos h (eq575 r) rfl
  let h28 := pos h (eq1034 r) rfl
  let h29 := pos h (eq1035 r) rfl
  let h30 := pos h (eq1036 r) rfl
  let h31 := pos h (eq1037 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq1119 r) rfl
  let h34 := pos h (eq1120 r) rfl
  let h35 := pos h (eq1122 r) rfl
  let h36 := pos h (eq1123 r) rfl
  let h37 := pos h (eq620 r) rfl
  let h38 := pos h (eq621 r) rfl
  let h39 := pos h (eq1061 r) rfl
  let h40 := pos h (eq1062 r) rfl
  let h41 := pos h (eq749 r) rfl
  let h42 := pos h (eq750 r) rfl
  fourTest r.q 3 7 4 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_8_up r 3 h4 h5 h6 h7)
    (cut3_4_8_7p r h8 h9 h10 h11)
    (cut3_8_z_up r 8 4 h12 h13 h14 h15 h16)
    (cut7_3_z_8p r 3 h17 h18)
    (cut7_4_z_up r 3 7 h19 h20 h21)
    (cut7_8_z_up r 3 4 h22 h23)
    (cut4_3_7_8p r h24 h25 h26 h27)
    (cut4_7_z_up r 7 3 h28 h29 h30 h31 h32)
    (cut4_8_7_up r 4 h33 h34 h35 h36)
    (cut8_3_z_up r 4 8 h37 h38)
    (cut8_7_z_up r 4 3 h39 h40)
    (cut8_4_z_up r 4 7 h41 h42)

theorem seed15165 (r : Model) : Yes (asgn r) (seeds 15165) :=
  moveClause r 15165 (sparseMask 0xd5047204740478047c04c004c404ea051505740576057a057e05c205c405c605ec07fe0800080208060812081408160818081a0856093409360938093a093c094209440948094a096609680b030b71) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1025 r) rfl
  let h6 := pos h (eq1026 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq700 r) rfl
  let h10 := pos h (eq702 r) rfl
  let h11 := pos h (eq704 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq609 r) rfl
  let h18 := pos h (eq611 r) rfl
  let h19 := pos h (eq738 r) rfl
  let h20 := pos h (eq739 r) rfl
  let h21 := pos h (eq740 r) rfl
  let h22 := pos h (eq1204 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq570 r) rfl
  let h25 := pos h (eq571 r) rfl
  let h26 := pos h (eq573 r) rfl
  let h27 := pos h (eq575 r) rfl
  let h28 := pos h (eq1034 r) rfl
  let h29 := pos h (eq1035 r) rfl
  let h30 := pos h (eq1036 r) rfl
  let h31 := pos h (eq1037 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq1186 r) rfl
  let h34 := pos h (eq1187 r) rfl
  let h35 := pos h (eq1189 r) rfl
  let h36 := pos h (eq1190 r) rfl
  let h37 := pos h (eq630 r) rfl
  let h38 := pos h (eq1068 r) rfl
  let h39 := pos h (eq759 r) rfl
  fourTest r.q 3 7 4 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_9_up r 3 h4 h5 h6 h7)
    (cut3_4_9_7p r h8 h9 h10 h11)
    (cut3_9_z_up r 9 4 h12 h13 h14 h15 h16)
    (cut7_3_z_9p r 3 h17 h18)
    (cut7_4_z_up r 3 7 h19 h20 h21)
    (cut7_9_z_up r 3 4 h22 h23)
    (cut4_3_7_9p r h24 h25 h26 h27)
    (cut4_7_z_up r 7 3 h28 h29 h30 h31 h32)
    (cut4_9_7_up r 4 h33 h34 h35 h36)
    (cut9_3_z_up r 4 9 h37)
    (cut9_7_z_up r 4 3 h38)
    (cut9_4_z_up r 4 7 h39)

theorem seed15166 (r : Model) : Yes (asgn r) (seeds 15166) :=
  moveClause r 15166 (sparseMask 0xd9047204740478047a04c004c2051505740576057a057c05c205c405c607fe0800080208040812081408160818081a09a009a209a409a609a809ac09ae09b209b409ca09cc0b030b75) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1025 r) rfl
  let h6 := pos h (eq1026 r) rfl
  let h7 := pos h (eq1027 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq700 r) rfl
  let h10 := pos h (eq702 r) rfl
  let h11 := pos h (eq703 r) rfl
  let h12 := pos h (eq1233 r) rfl
  let h13 := pos h (eq1234 r) rfl
  let h14 := pos h (eq1235 r) rfl
  let h15 := pos h (eq1236 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq609 r) rfl
  let h18 := pos h (eq610 r) rfl
  let h19 := pos h (eq738 r) rfl
  let h20 := pos h (eq739 r) rfl
  let h21 := pos h (eq740 r) rfl
  let h22 := pos h (eq1254 r) rfl
  let h23 := pos h (eq1255 r) rfl
  let h24 := pos h (eq570 r) rfl
  let h25 := pos h (eq571 r) rfl
  let h26 := pos h (eq573 r) rfl
  let h27 := pos h (eq574 r) rfl
  let h28 := pos h (eq1034 r) rfl
  let h29 := pos h (eq1035 r) rfl
  let h30 := pos h (eq1036 r) rfl
  let h31 := pos h (eq1037 r) rfl
  let h32 := pos h (eq1038 r) rfl
  let h33 := pos h (eq1239 r) rfl
  let h34 := pos h (eq1240 r) rfl
  let h35 := pos h (eq1242 r) rfl
  let h36 := pos h (eq1243 r) rfl
  fourTest r.q 3 7 4 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_10_up r 3 h4 h5 h6 h7)
    (cut3_4_10_7p r h8 h9 h10 h11)
    (cut3_10_z_up r 10 4 h12 h13 h14 h15 h16)
    (cut7_3_z_10p r 3 h17 h18)
    (cut7_4_z_up r 3 7 h19 h20 h21)
    (cut7_10_z_up r 3 4 h22 h23)
    (cut4_3_7_10p r h24 h25 h26 h27)
    (cut4_7_z_up r 7 3 h28 h29 h30 h31 h32)
    (cut4_10_7_up r 4 h33 h34 h35 h36)
    (cut10_3_z_up r 4 10)
    (cut10_7_z_up r 4 3)
    (cut10_4_z_up r 4 7)

theorem seed15167 (r : Model) : Yes (asgn r) (seeds 15167) :=
  moveClause r 15167 (sparseMask 0xc904920494049604a804aa04ac04ae04c004c204c4060f0668066a066c06960698069a06aa06ac06ae06e7073e074007420744076a076c076e077c077e078007fe08020804080608260828082a082c0838083a083c0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq821 r) rfl
  let h9 := pos h (eq822 r) rfl
  let h10 := pos h (eq823 r) rfl
  let h11 := pos h (eq928 r) rfl
  let h12 := pos h (eq929 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq610 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq854 r) rfl
  let h19 := pos h (eq855 r) rfl
  let h20 := pos h (eq856 r) rfl
  let h21 := pos h (eq959 r) rfl
  let h22 := pos h (eq960 r) rfl
  let h23 := pos h (eq961 r) rfl
  let h24 := pos h (eq586 r) rfl
  let h25 := pos h (eq587 r) rfl
  let h26 := pos h (eq588 r) rfl
  let h27 := pos h (eq1044 r) rfl
  let h28 := pos h (eq1045 r) rfl
  let h29 := pos h (eq1046 r) rfl
  let h30 := pos h (eq1047 r) rfl
  let h31 := pos h (eq950 r) rfl
  let h32 := pos h (eq951 r) rfl
  let h33 := pos h (eq952 r) rfl
  let h34 := pos h (eq597 r) rfl
  let h35 := pos h (eq598 r) rfl
  let h36 := pos h (eq599 r) rfl
  let h37 := pos h (eq600 r) rfl
  let h38 := pos h (eq1053 r) rfl
  let h39 := pos h (eq1054 r) rfl
  let h40 := pos h (eq1055 r) rfl
  let h41 := pos h (eq844 r) rfl
  let h42 := pos h (eq845 r) rfl
  let h43 := pos h (eq846 r) rfl
  fourTest r.q 3 7 5 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_6_up r 3 h4 h5 h6 h7)
    (cut3_5_6_7p r h8 h9 h10)
    (cut3_6_z_5p r 6 h11 h12 h13 h14)
    (cut7_3_z_up r 3 6 h15 h16 h17)
    (cut7_5_z_up r 3 7 h18 h19 h20)
    (cut7_6_z_up r 3 5 h21 h22 h23)
    (cut5_3_7_6p r h24 h25 h26)
    (cut5_7_z_up r 7 3 h27 h28 h29 h30)
    (cut5_6_7_up r 5 h31 h32 h33)
    (cut6_3_z_up r 5 6 h34 h35 h36 h37)
    (cut6_7_z_up r 5 3 h38 h39 h40)
    (cut6_5_z_7p r 5 h41 h42 h43)

theorem seed15168 (r : Model) : Yes (asgn r) (seeds 15168) :=
  moveClause r 15168 (sparseMask 0xd1048e0494049604c204c404d604d8060f0664066a066c06aa06ac06ae06be06c007fe08000804080608260828082a082c0848084a086508ac08ae08b008b208ce08d208d408ec08ee0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1025 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq819 r) rfl
  let h9 := pos h (eq822 r) rfl
  let h10 := pos h (eq823 r) rfl
  let h11 := pos h (eq1111 r) rfl
  let h12 := pos h (eq1112 r) rfl
  let h13 := pos h (eq1113 r) rfl
  let h14 := pos h (eq1114 r) rfl
  let h15 := pos h (eq610 r) rfl
  let h16 := pos h (eq611 r) rfl
  let h17 := pos h (eq854 r) rfl
  let h18 := pos h (eq855 r) rfl
  let h19 := pos h (eq856 r) rfl
  let h20 := pos h (eq1143 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq584 r) rfl
  let h23 := pos h (eq587 r) rfl
  let h24 := pos h (eq588 r) rfl
  let h25 := pos h (eq1044 r) rfl
  let h26 := pos h (eq1045 r) rfl
  let h27 := pos h (eq1046 r) rfl
  let h28 := pos h (eq1047 r) rfl
  let h29 := pos h (eq1128 r) rfl
  let h30 := pos h (eq1130 r) rfl
  let h31 := pos h (eq1131 r) rfl
  let h32 := pos h (eq620 r) rfl
  let h33 := pos h (eq621 r) rfl
  let h34 := pos h (eq1061 r) rfl
  let h35 := pos h (eq1062 r) rfl
  let h36 := pos h (eq864 r) rfl
  let h37 := pos h (eq865 r) rfl
  fourTest r.q 3 7 5 8 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_8_up r 3 h4 h5 h6 h7)
    (cut3_5_8_7p r h8 h9 h10)
    (cut3_8_z_5p r 8 h11 h12 h13 h14)
    (cut7_3_z_8p r 3 h15 h16)
    (cut7_5_z_up r 3 7 h17 h18 h19)
    (cut7_8_z_up r 3 5 h20 h21)
    (cut5_3_7_8p r h22 h23 h24)
    (cut5_7_z_up r 7 3 h25 h26 h27 h28)
    (cut5_8_7_up r 5 h29 h30 h31)
    (cut8_3_z_up r 5 8 h32 h33)
    (cut8_7_z_up r 5 3 h34 h35)
    (cut8_5_z_up r 5 7 h36 h37)

theorem seed15169 (r : Model) : Yes (asgn r) (seeds 15169) :=
  moveClause r 15169 (sparseMask 0xd5048e0492049604c004c404ea060f06640668066c06aa06ac06ae06d007fe08000802080608260828082a082c085608fd09360938093a093c095009540956096609680b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1025 r) rfl
  let h6 := pos h (eq1026 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq819 r) rfl
  let h9 := pos h (eq821 r) rfl
  let h10 := pos h (eq823 r) rfl
  let h11 := pos h (eq1180 r) rfl
  let h12 := pos h (eq1181 r) rfl
  let h13 := pos h (eq1182 r) rfl
  let h14 := pos h (eq1183 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq611 r) rfl
  let h17 := pos h (eq854 r) rfl
  let h18 := pos h (eq855 r) rfl
  let h19 := pos h (eq856 r) rfl
  let h20 := pos h (eq1204 r) rfl
  let h21 := pos h (eq1205 r) rfl
  let h22 := pos h (eq584 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq588 r) rfl
  let h25 := pos h (eq1044 r) rfl
  let h26 := pos h (eq1045 r) rfl
  let h27 := pos h (eq1046 r) rfl
  let h28 := pos h (eq1047 r) rfl
  let h29 := pos h (eq1193 r) rfl
  let h30 := pos h (eq1195 r) rfl
  let h31 := pos h (eq1196 r) rfl
  let h32 := pos h (eq630 r) rfl
  let h33 := pos h (eq1068 r) rfl
  let h34 := pos h (eq873 r) rfl
  fourTest r.q 3 7 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_9_up r 3 h4 h5 h6 h7)
    (cut3_5_9_7p r h8 h9 h10)
    (cut3_9_z_5p r 9 h11 h12 h13 h14)
    (cut7_3_z_9p r 3 h15 h16)
    (cut7_5_z_up r 3 7 h17 h18 h19)
    (cut7_9_z_up r 3 5 h20 h21)
    (cut5_3_7_9p r h22 h23 h24)
    (cut5_7_z_up r 7 3 h25 h26 h27 h28)
    (cut5_9_7_up r 5 h29 h30 h31)
    (cut9_3_z_up r 5 9 h32)
    (cut9_7_z_up r 5 3 h33)
    (cut9_5_z_up r 5 7 h34)

theorem seed15170 (r : Model) : Yes (asgn r) (seeds 15170) :=
  moveClause r 15170 (sparseMask 0xd9048e0492049404c004c2060f06640668066a06aa06ac06ae07fe08000802080408260828082a082c097109a209a409a609a809b809bc09be09ca09cc0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1025 r) rfl
  let h6 := pos h (eq1026 r) rfl
  let h7 := pos h (eq1027 r) rfl
  let h8 := pos h (eq819 r) rfl
  let h9 := pos h (eq821 r) rfl
  let h10 := pos h (eq822 r) rfl
  let h11 := pos h (eq1234 r) rfl
  let h12 := pos h (eq1235 r) rfl
  let h13 := pos h (eq1236 r) rfl
  let h14 := pos h (eq1237 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq610 r) rfl
  let h17 := pos h (eq854 r) rfl
  let h18 := pos h (eq855 r) rfl
  let h19 := pos h (eq856 r) rfl
  let h20 := pos h (eq1254 r) rfl
  let h21 := pos h (eq1255 r) rfl
  let h22 := pos h (eq584 r) rfl
  let h23 := pos h (eq586 r) rfl
  let h24 := pos h (eq587 r) rfl
  let h25 := pos h (eq1044 r) rfl
  let h26 := pos h (eq1045 r) rfl
  let h27 := pos h (eq1046 r) rfl
  let h28 := pos h (eq1047 r) rfl
  let h29 := pos h (eq1245 r) rfl
  let h30 := pos h (eq1247 r) rfl
  let h31 := pos h (eq1248 r) rfl
  fourTest r.q 3 7 5 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_10_up r 3 h4 h5 h6 h7)
    (cut3_5_10_7p r h8 h9 h10)
    (cut3_10_z_5p r 10 h11 h12 h13 h14)
    (cut7_3_z_10p r 3 h15 h16)
    (cut7_5_z_up r 3 7 h17 h18 h19)
    (cut7_10_z_up r 3 5 h20 h21)
    (cut5_3_7_10p r h22 h23 h24)
    (cut5_7_z_up r 7 3 h25 h26 h27 h28)
    (cut5_10_7_up r 5 h29 h30 h31)
    (cut10_3_z_up r 5 10)
    (cut10_7_z_up r 5 3)
    (cut10_5_z_up r 5 7)

theorem seed15171 (r : Model) : Yes (asgn r) (seeds 15171) :=
  moveClause r 15171 (sparseMask 0xc5049004920494049604aa04ac04ae04c004c204c4060906660668066a066c06960698069a06aa06ac06ae06ed074007420744076a076c076e077c077e078008000802080408060828082a082c0838083a083c0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := pos h (eq1025 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq929 r) rfl
  let h9 := pos h (eq930 r) rfl
  let h10 := pos h (eq931 r) rfl
  let h11 := pos h (eq820 r) rfl
  let h12 := pos h (eq821 r) rfl
  let h13 := pos h (eq822 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq610 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq959 r) rfl
  let h19 := pos h (eq960 r) rfl
  let h20 := pos h (eq961 r) rfl
  let h21 := pos h (eq854 r) rfl
  let h22 := pos h (eq855 r) rfl
  let h23 := pos h (eq856 r) rfl
  let h24 := pos h (eq598 r) rfl
  let h25 := pos h (eq599 r) rfl
  let h26 := pos h (eq600 r) rfl
  let h27 := pos h (eq1053 r) rfl
  let h28 := pos h (eq1054 r) rfl
  let h29 := pos h (eq1055 r) rfl
  let h30 := pos h (eq844 r) rfl
  let h31 := pos h (eq845 r) rfl
  let h32 := pos h (eq846 r) rfl
  let h33 := pos h (eq585 r) rfl
  let h34 := pos h (eq586 r) rfl
  let h35 := pos h (eq587 r) rfl
  let h36 := pos h (eq588 r) rfl
  let h37 := pos h (eq1045 r) rfl
  let h38 := pos h (eq1046 r) rfl
  let h39 := pos h (eq1047 r) rfl
  let h40 := pos h (eq950 r) rfl
  let h41 := pos h (eq951 r) rfl
  let h42 := pos h (eq952 r) rfl
  fourTest r.q 3 7 6 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_7_5_up r 3 h4 h5 h6 h7)
    (cut3_6_5_7p r h8 h9 h10)
    (cut3_5_z_6p r 5 h11 h12 h13 h14)
    (cut7_3_z_up r 3 5 h15 h16 h17)
    (cut7_6_z_up r 3 7 h18 h19 h20)
    (cut7_5_z_up r 3 6 h21 h22 h23)
    (cut6_3_7_up r 5 h24 h25 h26)
    (cut6_7_z_up r 7 3 h27 h28 h29)
    (cut6_5_7_up r 6 h30 h31 h32)
    (cut5_3_6_up r 5 h33 h34 h35 h36)
    (cut5_7_6_up r 3 h37 h38 h39)
    (cut5_6_z_7p r 6 h40 h41 h42)

theorem seed15172 (r : Model) : Yes (asgn r) (seeds 15172) :=
  moveClause r 15172 (sparseMask 0xc5048e04900494049604c004c204c404d604d8061506640666066a066c06ac06ae06be06c008000802080408060826082a082c0848084a086d08ac08b008b208ce08d208d408ec08ee0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := pos h (eq1025 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq1111 r) rfl
  let h9 := pos h (eq1113 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq820 r) rfl
  let h13 := pos h (eq822 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq610 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1144 r) rfl
  let h20 := pos h (eq855 r) rfl
  let h21 := pos h (eq856 r) rfl
  let h22 := pos h (eq620 r) rfl
  let h23 := pos h (eq621 r) rfl
  let h24 := pos h (eq1061 r) rfl
  let h25 := pos h (eq1062 r) rfl
  let h26 := pos h (eq864 r) rfl
  let h27 := pos h (eq865 r) rfl
  let h28 := pos h (eq584 r) rfl
  let h29 := pos h (eq585 r) rfl
  let h30 := pos h (eq587 r) rfl
  let h31 := pos h (eq588 r) rfl
  let h32 := pos h (eq1044 r) rfl
  let h33 := pos h (eq1046 r) rfl
  let h34 := pos h (eq1047 r) rfl
  let h35 := pos h (eq1128 r) rfl
  let h36 := pos h (eq1130 r) rfl
  let h37 := pos h (eq1131 r) rfl
  fourTest r.q 3 7 8 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_7_5_up r 3 h4 h5 h6 h7)
    (cut3_8_5_7p r h8 h9 h10)
    (cut3_5_z_8p r 5 h11 h12 h13 h14)
    (cut7_3_z_up r 3 5 h15 h16 h17)
    (cut7_8_z_up r 3 7 h18 h19)
    (cut7_5_z_8p r 3 h20 h21)
    (cut8_3_z_up r 7 5 h22 h23)
    (cut8_7_z_up r 7 3 h24 h25)
    (cut8_5_z_up r 7 8 h26 h27)
    (cut5_3_8_up r 5 h28 h29 h30 h31)
    (cut5_7_8_up r 3 h32 h33 h34)
    (cut5_8_z_7p r 8 h35 h36 h37)

theorem seed15173 (r : Model) : Yes (asgn r) (seeds 15173) :=
  moveClause r 15173 (sparseMask 0xc904a804ac04ae04c004c204c404d604d806f3073c073e07420744077e0780078e079007fe080208040806083a083c0848084a086d08aa08b008b208e008e208ec08ee0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq1110 r) rfl
  let h9 := pos h (eq1113 r) rfl
  let h10 := pos h (eq1114 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq610 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1144 r) rfl
  let h20 := pos h (eq960 r) rfl
  let h21 := pos h (eq961 r) rfl
  let h22 := pos h (eq620 r) rfl
  let h23 := pos h (eq621 r) rfl
  let h24 := pos h (eq1061 r) rfl
  let h25 := pos h (eq1062 r) rfl
  let h26 := pos h (eq968 r) rfl
  let h27 := pos h (eq969 r) rfl
  let h28 := pos h (eq597 r) rfl
  let h29 := pos h (eq599 r) rfl
  let h30 := pos h (eq600 r) rfl
  let h31 := pos h (eq1054 r) rfl
  let h32 := pos h (eq1055 r) rfl
  let h33 := pos h (eq1137 r) rfl
  let h34 := pos h (eq1138 r) rfl
  fourTest r.q 3 7 8 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_7_6_up r 3 h4 h5 h6 h7)
    (cut3_8_6_7p r h8 h9 h10)
    (cut3_6_z_8p r 6 h11 h12 h13 h14)
    (cut7_3_z_up r 3 6 h15 h16 h17)
    (cut7_8_z_up r 3 7 h18 h19)
    (cut7_6_z_8p r 3 h20 h21)
    (cut8_3_z_up r 7 6 h22 h23)
    (cut8_7_z_up r 7 3 h24 h25)
    (cut8_6_z_up r 7 8 h26 h27)
    (cut6_3_8_up r 6 h28 h29 h30)
    (cut6_7_8_up r 3 h31 h32)
    (cut6_8_z_7p r 8 h33 h34)

theorem seed15174 (r : Model) : Yes (asgn r) (seeds 15174) :=
  moveClause r 15174 (sparseMask 0xc5048e04900492049604c004c204c404ea061b066406660668066c06aa06ae06d0080008020804080608260828082c085609050936093a093c095009540956096609680b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := pos h (eq1025 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq1180 r) rfl
  let h9 := pos h (eq1182 r) rfl
  let h10 := pos h (eq1183 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq820 r) rfl
  let h13 := pos h (eq821 r) rfl
  let h14 := pos h (eq823 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq610 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq1204 r) rfl
  let h19 := pos h (eq1205 r) rfl
  let h20 := pos h (eq854 r) rfl
  let h21 := pos h (eq856 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq873 r) rfl
  let h25 := pos h (eq584 r) rfl
  let h26 := pos h (eq585 r) rfl
  let h27 := pos h (eq586 r) rfl
  let h28 := pos h (eq588 r) rfl
  let h29 := pos h (eq1044 r) rfl
  let h30 := pos h (eq1045 r) rfl
  let h31 := pos h (eq1047 r) rfl
  let h32 := pos h (eq1193 r) rfl
  let h33 := pos h (eq1195 r) rfl
  let h34 := pos h (eq1196 r) rfl
  fourTest r.q 3 7 9 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_7_5_up r 3 h4 h5 h6 h7)
    (cut3_9_5_7p r h8 h9 h10)
    (cut3_5_z_9p r 5 h11 h12 h13 h14)
    (cut7_3_z_up r 3 5 h15 h16 h17)
    (cut7_9_z_up r 3 7 h18 h19)
    (cut7_5_z_9p r 3 h20 h21)
    (cut9_3_z_up r 7 5 h22)
    (cut9_7_z_up r 7 3 h23)
    (cut9_5_z_up r 7 9 h24)
    (cut5_3_9_up r 5 h25 h26 h27 h28)
    (cut5_7_9_up r 3 h29 h30 h31)
    (cut5_9_z_7p r 9 h32 h33 h34)

theorem seed15175 (r : Model) : Yes (asgn r) (seeds 15175) :=
  moveClause r 15175 (sparseMask 0xc904a804aa04ae04c004c204c404ea06f9073c073e07400744077c0780079e07fe0802080408060838083c085609050934093a093c095e0960096609680b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq1179 r) rfl
  let h9 := pos h (eq1182 r) rfl
  let h10 := pos h (eq1183 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq929 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq610 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq1204 r) rfl
  let h19 := pos h (eq1205 r) rfl
  let h20 := pos h (eq959 r) rfl
  let h21 := pos h (eq961 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1068 r) rfl
  let h24 := pos h (eq976 r) rfl
  let h25 := pos h (eq597 r) rfl
  let h26 := pos h (eq598 r) rfl
  let h27 := pos h (eq600 r) rfl
  let h28 := pos h (eq1053 r) rfl
  let h29 := pos h (eq1055 r) rfl
  let h30 := pos h (eq1200 r) rfl
  let h31 := pos h (eq1201 r) rfl
  fourTest r.q 3 7 9 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_7_6_up r 3 h4 h5 h6 h7)
    (cut3_9_6_7p r h8 h9 h10)
    (cut3_6_z_9p r 6 h11 h12 h13 h14)
    (cut7_3_z_up r 3 6 h15 h16 h17)
    (cut7_9_z_up r 3 7 h18 h19)
    (cut7_6_z_9p r 3 h20 h21)
    (cut9_3_z_up r 7 6 h22)
    (cut9_7_z_up r 7 3 h23)
    (cut9_6_z_up r 7 9 h24)
    (cut6_3_9_up r 6 h25 h26 h27)
    (cut6_7_9_up r 3 h28 h29)
    (cut6_9_z_7p r 9 h30 h31)

theorem seed15176 (r : Model) : Yes (asgn r) (seeds 15176) :=
  moveClause r 15176 (sparseMask 0xd104c204c404d804ea07fe080008040806084a0856087308aa08ac08ae08b208ee08f6090509340936093c09660968096e0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1025 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq1179 r) rfl
  let h9 := pos h (eq1180 r) rfl
  let h10 := pos h (eq1183 r) rfl
  let h11 := pos h (eq1110 r) rfl
  let h12 := pos h (eq1111 r) rfl
  let h13 := pos h (eq1112 r) rfl
  let h14 := pos h (eq1114 r) rfl
  let h15 := pos h (eq610 r) rfl
  let h16 := pos h (eq611 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1205 r) rfl
  let h19 := pos h (eq1144 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq621 r) rfl
  let h24 := pos h (eq1062 r) rfl
  let h25 := pos h (eq1208 r) rfl
  fourTest r.q 3 7 9 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_7_8_up r 3 h4 h5 h6 h7)
    (cut3_9_8_7p r h8 h9 h10)
    (cut3_8_z_9p r 8 h11 h12 h13 h14)
    (cut7_3_z_8p r 3 h15 h16)
    (cut7_9_z_up r 3 7 h17 h18)
    (cut7_8_z_9p r 3 h19)
    (cut9_3_z_up r 7 8 h20)
    (cut9_7_z_up r 7 3 h21)
    (cut9_8_z_up r 7 9 h22)
    (cut8_3_9_up r 8 h23)
    (cut8_7_9_up r 3 h24)
    (cut8_9_z_up r 9 7 h25)

theorem seed15177 (r : Model) : Yes (asgn r) (seeds 15177) :=
  moveClause r 15177 (sparseMask 0xd904c004c207fe0800080208040856090509340936093a09660968098109a009a209a409a609ca0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1025 r) rfl
  let h6 := pos h (eq1026 r) rfl
  let h7 := pos h (eq1027 r) rfl
  let h8 := pos h (eq1179 r) rfl
  let h9 := pos h (eq1180 r) rfl
  let h10 := pos h (eq1182 r) rfl
  let h11 := pos h (eq1233 r) rfl
  let h12 := pos h (eq1234 r) rfl
  let h13 := pos h (eq1235 r) rfl
  let h14 := pos h (eq1236 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq610 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1205 r) rfl
  let h19 := pos h (eq1254 r) rfl
  let h20 := pos h (eq1068 r) rfl
  fourTest r.q 3 7 9 10 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_7_10_up r 3 h4 h5 h6 h7)
    (cut3_9_10_7p r h8 h9 h10)
    (cut3_10_z_9p r 10 h11 h12 h13 h14)
    (cut7_3_z_10p r 3 h15 h16)
    (cut7_9_z_up r 3 7 h17 h18)
    (cut7_10_z_9p r 3 h19)
    (cut9_3_z_10p r 7)
    (cut9_7_z_up r 7 3 h20)
    (cut9_10_z_up r 7 9)
    (cut10_3_z_up r 9 10)
    (cut10_7_z_up r 9 3)
    (cut10_9_z_up r 9 7)

theorem seed15178 (r : Model) : Yes (asgn r) (seeds 15178) :=
  moveClause r 15178 (sparseMask 0xc5048e04900492049404c004c204c40621066406660668066a06aa06ac080008020804080608260828082a097909a209a609a809b809bc09be09ca09cc0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := pos h (eq1025 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq1234 r) rfl
  let h9 := pos h (eq1236 r) rfl
  let h10 := pos h (eq1237 r) rfl
  let h11 := pos h (eq819 r) rfl
  let h12 := pos h (eq820 r) rfl
  let h13 := pos h (eq821 r) rfl
  let h14 := pos h (eq822 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq610 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq1254 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq854 r) rfl
  let h21 := pos h (eq855 r) rfl
  let h22 := pos h (eq584 r) rfl
  let h23 := pos h (eq585 r) rfl
  let h24 := pos h (eq586 r) rfl
  let h25 := pos h (eq587 r) rfl
  let h26 := pos h (eq1044 r) rfl
  let h27 := pos h (eq1045 r) rfl
  let h28 := pos h (eq1046 r) rfl
  let h29 := pos h (eq1245 r) rfl
  let h30 := pos h (eq1247 r) rfl
  let h31 := pos h (eq1248 r) rfl
  fourTest r.q 3 7 10 5 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_7_5_up r 3 h4 h5 h6 h7)
    (cut3_10_5_7p r h8 h9 h10)
    (cut3_5_z_10p r 5 h11 h12 h13 h14)
    (cut7_3_z_up r 3 5 h15 h16 h17)
    (cut7_10_z_up r 3 7 h18 h19)
    (cut7_5_z_10p r 3 h20 h21)
    (cut10_3_z_up r 7 5)
    (cut10_7_z_up r 7 3)
    (cut10_5_z_up r 7 10)
    (cut5_3_10_up r 5 h22 h23 h24 h25)
    (cut5_7_10_up r 3 h26 h27 h28)
    (cut5_10_z_7p r 10 h29 h30 h31)

theorem seed15179 (r : Model) : Yes (asgn r) (seeds 15179) :=
  moveClause r 15179 (sparseMask 0xc904a804aa04ac04c004c204c406ff073c073e07400742077c077e07fe0802080408060838083a097909a009a609a809c409c609ca09cc0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1026 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq1233 r) rfl
  let h9 := pos h (eq1236 r) rfl
  let h10 := pos h (eq1237 r) rfl
  let h11 := pos h (eq927 r) rfl
  let h12 := pos h (eq928 r) rfl
  let h13 := pos h (eq929 r) rfl
  let h14 := pos h (eq930 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq610 r) rfl
  let h17 := pos h (eq611 r) rfl
  let h18 := pos h (eq1254 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq959 r) rfl
  let h21 := pos h (eq960 r) rfl
  let h22 := pos h (eq597 r) rfl
  let h23 := pos h (eq598 r) rfl
  let h24 := pos h (eq599 r) rfl
  let h25 := pos h (eq1053 r) rfl
  let h26 := pos h (eq1054 r) rfl
  let h27 := pos h (eq1251 r) rfl
  let h28 := pos h (eq1252 r) rfl
  fourTest r.q 3 7 10 6 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_7_6_up r 3 h4 h5 h6 h7)
    (cut3_10_6_7p r h8 h9 h10)
    (cut3_6_z_10p r 6 h11 h12 h13 h14)
    (cut7_3_z_up r 3 6 h15 h16 h17)
    (cut7_10_z_up r 3 7 h18 h19)
    (cut7_6_z_10p r 3 h20 h21)
    (cut10_3_z_up r 7 6)
    (cut10_7_z_up r 7 3)
    (cut10_6_z_up r 7 10)
    (cut6_3_10_up r 6 h22 h23 h24)
    (cut6_7_10_up r 3 h25 h26)
    (cut6_10_z_7p r 10 h27 h28)

theorem seed15180 (r : Model) : Yes (asgn r) (seeds 15180) :=
  moveClause r 15180 (sparseMask 0xd104c204c404d607fe0800080408060848087908aa08ac08ae08b008ec097909a009a209a809ca09cc09d00b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq106 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1025 r) rfl
  let h6 := pos h (eq1027 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq1233 r) rfl
  let h9 := pos h (eq1234 r) rfl
  let h10 := pos h (eq1237 r) rfl
  let h11 := pos h (eq1110 r) rfl
  let h12 := pos h (eq1111 r) rfl
  let h13 := pos h (eq1112 r) rfl
  let h14 := pos h (eq1113 r) rfl
  let h15 := pos h (eq610 r) rfl
  let h16 := pos h (eq611 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq620 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1257 r) rfl
  fourTest r.q 3 7 10 8 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_7_8_up r 3 h4 h5 h6 h7)
    (cut3_10_8_7p r h8 h9 h10)
    (cut3_8_z_10p r 8 h11 h12 h13 h14)
    (cut7_3_z_8p r 3 h15 h16)
    (cut7_10_z_up r 3 7 h17 h18)
    (cut7_8_z_10p r 3 h19)
    (cut10_3_z_up r 7 8)
    (cut10_7_z_up r 7 3)
    (cut10_8_z_up r 7 10)
    (cut8_3_10_up r 8 h20)
    (cut8_7_10_up r 3 h21)
    (cut8_10_z_up r 10 7 h22)

theorem seed15181 (r : Model) : Yes (asgn r) (seeds 15181) :=
  moveClause r 15181 (sparseMask 0xd504c004c407fe080008020806090f093409360938093a0966097909a009a209a609ca09cc0b03) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1411 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := pos h (eq1024 r) rfl
  let h5 := pos h (eq1025 r) rfl
  let h6 := pos h (eq1026 r) rfl
  let h7 := pos h (eq1028 r) rfl
  let h8 := pos h (eq1233 r) rfl
  let h9 := pos h (eq1234 r) rfl
  let h10 := pos h (eq1236 r) rfl
  let h11 := pos h (eq1179 r) rfl
  let h12 := pos h (eq1180 r) rfl
  let h13 := pos h (eq1181 r) rfl
  let h14 := pos h (eq1182 r) rfl
  let h15 := pos h (eq609 r) rfl
  let h16 := pos h (eq611 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1255 r) rfl
  let h19 := pos h (eq1204 r) rfl
  fourTest r.q 3 7 10 9 h0 ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩
    (cut3_7_9_up r 3 h4 h5 h6 h7)
    (cut3_10_9_7p r h8 h9 h10)
    (cut3_9_z_10p r 9 h11 h12 h13 h14)
    (cut7_3_z_9p r 3 h15 h16)
    (cut7_10_z_up r 3 7 h17 h18)
    (cut7_9_z_10p r 3 h19)
    (cut10_3_z_up r 7 9)
    (cut10_7_z_up r 7 3)
    (cut10_9_z_up r 7 10)
    (cut9_3_10_up r 9)
    (cut9_7_10_up r 3)
    (cut9_10_z_up r 10 7)

theorem seed15182 (r : Model) : Yes (asgn r) (seeds 15182) :=
  moveClause r 15182 (sparseMask 0x5100c500cc00d000d800dc013401380140014401a601aa040a0410041c0422048e049004920494049604d604d8060c0612061e0624066406660668066a066c06be06c00868086c08700876087c08ac08ae08b008b208ce08d008d208d40b0b0b81) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := pos h (eq1111 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq103 r) rfl
  let h9 := pos h (eq105 r) rfl
  let h10 := pos h (eq109 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq214 r) rfl
  let h21 := pos h (eq864 r) rfl
  let h22 := pos h (eq865 r) rfl
  let h23 := pos h (eq518 r) rfl
  let h24 := pos h (eq521 r) rfl
  let h25 := pos h (eq527 r) rfl
  let h26 := pos h (eq530 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1084 r) rfl
  let h31 := pos h (eq1087 r) rfl
  let h32 := pos h (eq775 r) rfl
  let h33 := pos h (eq778 r) rfl
  let h34 := pos h (eq784 r) rfl
  let h35 := pos h (eq787 r) rfl
  let h36 := pos h (eq584 r) rfl
  let h37 := pos h (eq585 r) rfl
  let h38 := pos h (eq586 r) rfl
  let h39 := pos h (eq587 r) rfl
  let h40 := pos h (eq588 r) rfl
  let h41 := pos h (eq1128 r) rfl
  let h42 := pos h (eq1129 r) rfl
  let h43 := pos h (eq1130 r) rfl
  let h44 := pos h (eq1131 r) rfl
  let h45 := pos h (eq155 r) rfl
  let h46 := pos h (eq157 r) rfl
  let h47 := pos h (eq161 r) rfl
  let h48 := pos h (eq163 r) rfl
  fourTest r.q 3 8 0 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_5_up r 3 h4 h5 h6 h7)
    (cut3_0_5_8p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 0 h12 h13 h14 h15 h16)
    (cut8_3_z_up r 3 5 h17 h18)
    (cut8_0_z_up r 3 8 h19 h20)
    (cut8_5_z_up r 3 0 h21 h22)
    (cut0_3_8_5p r h23 h24 h25 h26)
    (cut0_8_z_up r 8 3 h27 h28 h29 h30 h31)
    (cut0_5_8_up r 0 h32 h33 h34 h35)
    (cut5_3_z_up r 0 5 h36 h37 h38 h39 h40)
    (cut5_8_z_up r 0 3 h41 h42 h43 h44)
    (cut5_0_z_8p r 0 h45 h46 h47 h48)

theorem seed15183 (r : Model) : Yes (asgn r) (seeds 15183) :=
  moveClause r 15183 (sparseMask 0x5100c800c900d000d800dc01600168016c01a601aa04040410041c042204a804aa04ac04ae04d604d806ea06f006fc0702073c073e074007420744078e07900868086c08700876087c08aa08ae08b008b208de08e008e20b0b0bc7) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq105 r) rfl
  let h10 := pos h (eq109 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq214 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq515 r) rfl
  let h24 := pos h (eq521 r) rfl
  let h25 := pos h (eq527 r) rfl
  let h26 := pos h (eq530 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1084 r) rfl
  let h31 := pos h (eq1087 r) rfl
  let h32 := pos h (eq886 r) rfl
  let h33 := pos h (eq889 r) rfl
  let h34 := pos h (eq895 r) rfl
  let h35 := pos h (eq898 r) rfl
  let h36 := pos h (eq597 r) rfl
  let h37 := pos h (eq598 r) rfl
  let h38 := pos h (eq599 r) rfl
  let h39 := pos h (eq600 r) rfl
  let h40 := pos h (eq1136 r) rfl
  let h41 := pos h (eq1137 r) rfl
  let h42 := pos h (eq1138 r) rfl
  let h43 := pos h (eq177 r) rfl
  let h44 := pos h (eq181 r) rfl
  let h45 := pos h (eq183 r) rfl
  fourTest r.q 3 8 0 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_6_up r 3 h4 h5 h6 h7)
    (cut3_0_6_8p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 0 h12 h13 h14 h15 h16)
    (cut8_3_z_up r 3 6 h17 h18)
    (cut8_0_z_up r 3 8 h19 h20)
    (cut8_6_z_up r 3 0 h21 h22)
    (cut0_3_8_6p r h23 h24 h25 h26)
    (cut0_8_z_up r 8 3 h27 h28 h29 h30 h31)
    (cut0_6_8_up r 0 h32 h33 h34 h35)
    (cut6_3_z_up r 0 6 h36 h37 h38 h39)
    (cut6_8_z_up r 0 3 h40 h41 h42)
    (cut6_0_z_8p r 0 h43 h44 h45)

theorem seed15184 (r : Model) : Yes (asgn r) (seeds 15184) :=
  moveClause r 15184 (sparseMask 0x5100c800cc00cd00d800dc018a018e01a601aa0404040a041c042204c004c204c404d604d807b407b807c407ca07fe08000802080408060848084a0868086c08700876087c08aa08ac08b008b208ec08ee0b0b0c0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq103 r) rfl
  let h10 := pos h (eq109 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq214 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq515 r) rfl
  let h24 := pos h (eq518 r) rfl
  let h25 := pos h (eq527 r) rfl
  let h26 := pos h (eq530 r) rfl
  let h27 := pos h (eq1077 r) rfl
  let h28 := pos h (eq1079 r) rfl
  let h29 := pos h (eq1081 r) rfl
  let h30 := pos h (eq1084 r) rfl
  let h31 := pos h (eq1087 r) rfl
  let h32 := pos h (eq987 r) rfl
  let h33 := pos h (eq989 r) rfl
  let h34 := pos h (eq995 r) rfl
  let h35 := pos h (eq998 r) rfl
  let h36 := pos h (eq609 r) rfl
  let h37 := pos h (eq610 r) rfl
  let h38 := pos h (eq611 r) rfl
  let h39 := pos h (eq1143 r) rfl
  let h40 := pos h (eq1144 r) rfl
  let h41 := pos h (eq198 r) rfl
  let h42 := pos h (eq200 r) rfl
  fourTest r.q 3 8 0 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_7_up r 3 h4 h5 h6 h7)
    (cut3_0_7_8p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 0 h12 h13 h14 h15 h16)
    (cut8_3_z_up r 3 7 h17 h18)
    (cut8_0_z_up r 3 8 h19 h20)
    (cut8_7_z_up r 3 0 h21 h22)
    (cut0_3_8_7p r h23 h24 h25 h26)
    (cut0_8_z_up r 8 3 h27 h28 h29 h30 h31)
    (cut0_7_8_up r 0 h32 h33 h34 h35)
    (cut7_3_z_up r 0 7 h36 h37 h38)
    (cut7_8_z_up r 0 3 h39 h40)
    (cut7_0_z_8p r 0 h41 h42)

theorem seed15185 (r : Model) : Yes (asgn r) (seeds 15185) :=
  moveClause r 15185 (sparseMask 0x5100c800cc00d000d500dc01a601aa01c00404040a0410042204d804ea0868086c08700876087c08aa08ac08ae08b208f60900090409080912093409360938093a093c096e0b0b0c8d) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq42 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1112 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq101 r) rfl
  let h9 := pos h (eq103 r) rfl
  let h10 := pos h (eq105 r) rfl
  let h11 := pos h (eq111 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq515 r) rfl
  let h22 := pos h (eq518 r) rfl
  let h23 := pos h (eq521 r) rfl
  let h24 := pos h (eq530 r) rfl
  let h25 := pos h (eq1077 r) rfl
  let h26 := pos h (eq1079 r) rfl
  let h27 := pos h (eq1081 r) rfl
  let h28 := pos h (eq1084 r) rfl
  let h29 := pos h (eq1087 r) rfl
  let h30 := pos h (eq1153 r) rfl
  let h31 := pos h (eq1155 r) rfl
  let h32 := pos h (eq1157 r) rfl
  let h33 := pos h (eq1162 r) rfl
  let h34 := pos h (eq630 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq225 r) rfl
  fourTest r.q 3 8 0 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_9_up r 3 h4 h5 h6 h7)
    (cut3_0_9_8p r h8 h9 h10 h11)
    (cut3_9_z_up r 9 0 h12 h13 h14 h15 h16)
    (cut8_3_z_9p r 3 h17)
    (cut8_0_z_up r 3 8 h18 h19)
    (cut8_9_z_up r 3 0 h20)
    (cut0_3_8_9p r h21 h22 h23 h24)
    (cut0_8_z_up r 8 3 h25 h26 h27 h28 h29)
    (cut0_9_8_up r 0 h30 h31 h32 h33)
    (cut9_3_z_up r 0 9 h34)
    (cut9_8_z_up r 0 3 h35)
    (cut9_0_z_up r 0 8 h36)

theorem seed15186 (r : Model) : Yes (asgn r) (seeds 15186) :=
  moveClause r 15186 (sparseMask 0xc501f1023c023e024202440278027a027e028002c002c204360438043c043e048e049004920494049604d604d806340636063a063c066406660668066a066c06be06c008860888088a088c088e08ac08ae08b008b208ce08d008d208d40a1d0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := pos h (eq1111 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq287 r) rfl
  let h9 := pos h (eq288 r) rfl
  let h10 := pos h (eq290 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq864 r) rfl
  let h22 := pos h (eq865 r) rfl
  let h23 := pos h (eq540 r) rfl
  let h24 := pos h (eq541 r) rfl
  let h25 := pos h (eq543 r) rfl
  let h26 := pos h (eq544 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1094 r) rfl
  let h30 := pos h (eq1095 r) rfl
  let h31 := pos h (eq1096 r) rfl
  let h32 := pos h (eq795 r) rfl
  let h33 := pos h (eq796 r) rfl
  let h34 := pos h (eq798 r) rfl
  let h35 := pos h (eq799 r) rfl
  let h36 := pos h (eq584 r) rfl
  let h37 := pos h (eq585 r) rfl
  let h38 := pos h (eq586 r) rfl
  let h39 := pos h (eq587 r) rfl
  let h40 := pos h (eq588 r) rfl
  let h41 := pos h (eq1128 r) rfl
  let h42 := pos h (eq1129 r) rfl
  let h43 := pos h (eq1130 r) rfl
  let h44 := pos h (eq1131 r) rfl
  let h45 := pos h (eq317 r) rfl
  let h46 := pos h (eq318 r) rfl
  let h47 := pos h (eq320 r) rfl
  let h48 := pos h (eq321 r) rfl
  fourTest r.q 3 8 1 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_5_up r 3 h4 h5 h6 h7)
    (cut3_1_5_8p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 1 h12 h13 h14 h15 h16)
    (cut8_3_z_up r 3 5 h17 h18)
    (cut8_1_z_up r 3 8 h19 h20)
    (cut8_5_z_up r 3 1 h21 h22)
    (cut1_3_8_5p r h23 h24 h25 h26)
    (cut1_8_z_up r 8 3 h27 h28 h29 h30 h31)
    (cut1_5_8_up r 1 h32 h33 h34 h35)
    (cut5_3_z_up r 1 5 h36 h37 h38 h39 h40)
    (cut5_8_z_up r 1 3 h41 h42 h43 h44)
    (cut5_1_z_8p r 1 h45 h46 h47 h48)

theorem seed15187 (r : Model) : Yes (asgn r) (seeds 15187) :=
  moveClause r 15187 (sparseMask 0xc901f1023a023e0242024402920296029802c002c204340438043c043e04a804aa04ac04ae04d604d80710071207160718073c073e074007420744078e079008860888088a088c088e08aa08ae08b008b208de08e008e20a2b0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq286 r) rfl
  let h9 := pos h (eq288 r) rfl
  let h10 := pos h (eq290 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq539 r) rfl
  let h24 := pos h (eq541 r) rfl
  let h25 := pos h (eq543 r) rfl
  let h26 := pos h (eq544 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1094 r) rfl
  let h30 := pos h (eq1095 r) rfl
  let h31 := pos h (eq1096 r) rfl
  let h32 := pos h (eq905 r) rfl
  let h33 := pos h (eq906 r) rfl
  let h34 := pos h (eq908 r) rfl
  let h35 := pos h (eq909 r) rfl
  let h36 := pos h (eq597 r) rfl
  let h37 := pos h (eq598 r) rfl
  let h38 := pos h (eq599 r) rfl
  let h39 := pos h (eq600 r) rfl
  let h40 := pos h (eq1136 r) rfl
  let h41 := pos h (eq1137 r) rfl
  let h42 := pos h (eq1138 r) rfl
  let h43 := pos h (eq330 r) rfl
  let h44 := pos h (eq332 r) rfl
  let h45 := pos h (eq333 r) rfl
  fourTest r.q 3 8 1 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_6_up r 3 h4 h5 h6 h7)
    (cut3_1_6_8p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 1 h12 h13 h14 h15 h16)
    (cut8_3_z_up r 3 6 h17 h18)
    (cut8_1_z_up r 3 8 h19 h20)
    (cut8_6_z_up r 3 1 h21 h22)
    (cut1_3_8_6p r h23 h24 h25 h26)
    (cut1_8_z_up r 8 3 h27 h28 h29 h30 h31)
    (cut1_6_8_up r 1 h32 h33 h34 h35)
    (cut6_3_z_up r 1 6 h36 h37 h38 h39)
    (cut6_8_z_up r 1 3 h40 h41 h42)
    (cut6_1_z_8p r 1 h43 h44 h45)

theorem seed15188 (r : Model) : Yes (asgn r) (seeds 15188) :=
  moveClause r 15188 (sparseMask 0xcd01f1023a023c0242024402ac02ae02c002c204340436043c043e04c004c204c404d604d807d607d807dc07de07fe08000802080408060848084a08860888088a088c088e08aa08ac08b008b208ec08ee0a370b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq250 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq286 r) rfl
  let h9 := pos h (eq287 r) rfl
  let h10 := pos h (eq290 r) rfl
  let h11 := pos h (eq291 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq539 r) rfl
  let h24 := pos h (eq540 r) rfl
  let h25 := pos h (eq543 r) rfl
  let h26 := pos h (eq544 r) rfl
  let h27 := pos h (eq1092 r) rfl
  let h28 := pos h (eq1093 r) rfl
  let h29 := pos h (eq1094 r) rfl
  let h30 := pos h (eq1095 r) rfl
  let h31 := pos h (eq1096 r) rfl
  let h32 := pos h (eq1004 r) rfl
  let h33 := pos h (eq1005 r) rfl
  let h34 := pos h (eq1007 r) rfl
  let h35 := pos h (eq1008 r) rfl
  let h36 := pos h (eq609 r) rfl
  let h37 := pos h (eq610 r) rfl
  let h38 := pos h (eq611 r) rfl
  let h39 := pos h (eq1143 r) rfl
  let h40 := pos h (eq1144 r) rfl
  let h41 := pos h (eq343 r) rfl
  let h42 := pos h (eq344 r) rfl
  fourTest r.q 3 8 1 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_7_up r 3 h4 h5 h6 h7)
    (cut3_1_7_8p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 1 h12 h13 h14 h15 h16)
    (cut8_3_z_up r 3 7 h17 h18)
    (cut8_1_z_up r 3 8 h19 h20)
    (cut8_7_z_up r 3 1 h21 h22)
    (cut1_3_8_7p r h23 h24 h25 h26)
    (cut1_8_z_up r 8 3 h27 h28 h29 h30 h31)
    (cut1_7_8_up r 1 h32 h33 h34 h35)
    (cut7_3_z_up r 1 7 h36 h37 h38)
    (cut7_8_z_up r 1 3 h39 h40)
    (cut7_1_z_8p r 1 h41 h42)

theorem seed15189 (r : Model) : Yes (asgn r) (seeds 15189) :=
  moveClause r 15189 (sparseMask 0xc50305034a034c0350035203860388038c038e03ce03d0045204540458045a048e049004920494049604d604d8064c064e06520654066406660668066a066c06be06c00898089a089c089e08a008ac08ae08b008b208ce08d008d208d40a8b0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := pos h (eq1111 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq422 r) rfl
  let h9 := pos h (eq423 r) rfl
  let h10 := pos h (eq425 r) rfl
  let h11 := pos h (eq426 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq864 r) rfl
  let h22 := pos h (eq865 r) rfl
  let h23 := pos h (eq554 r) rfl
  let h24 := pos h (eq555 r) rfl
  let h25 := pos h (eq557 r) rfl
  let h26 := pos h (eq558 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1103 r) rfl
  let h30 := pos h (eq1104 r) rfl
  let h31 := pos h (eq1105 r) rfl
  let h32 := pos h (eq807 r) rfl
  let h33 := pos h (eq808 r) rfl
  let h34 := pos h (eq810 r) rfl
  let h35 := pos h (eq811 r) rfl
  let h36 := pos h (eq584 r) rfl
  let h37 := pos h (eq585 r) rfl
  let h38 := pos h (eq586 r) rfl
  let h39 := pos h (eq587 r) rfl
  let h40 := pos h (eq588 r) rfl
  let h41 := pos h (eq1128 r) rfl
  let h42 := pos h (eq1129 r) rfl
  let h43 := pos h (eq1130 r) rfl
  let h44 := pos h (eq1131 r) rfl
  let h45 := pos h (eq452 r) rfl
  let h46 := pos h (eq453 r) rfl
  let h47 := pos h (eq455 r) rfl
  let h48 := pos h (eq456 r) rfl
  fourTest r.q 3 8 2 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_5_up r 3 h4 h5 h6 h7)
    (cut3_2_5_8p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 2 h12 h13 h14 h15 h16)
    (cut8_3_z_up r 3 5 h17 h18)
    (cut8_2_z_up r 3 8 h19 h20)
    (cut8_5_z_up r 3 2 h21 h22)
    (cut2_3_8_5p r h23 h24 h25 h26)
    (cut2_8_z_up r 8 3 h27 h28 h29 h30 h31)
    (cut2_5_8_up r 2 h32 h33 h34 h35)
    (cut5_3_z_up r 2 5 h36 h37 h38 h39 h40)
    (cut5_8_z_up r 2 3 h41 h42 h43 h44)
    (cut5_2_z_8p r 2 h45 h46 h47 h48)

theorem seed15190 (r : Model) : Yes (asgn r) (seeds 15190) :=
  moveClause r 15190 (sparseMask 0xc903050348034c0350035203a003a403a603ce03d0045004540458045a04a804aa04ac04ae04d604d807260728072c072e073c073e074007420744078e07900898089a089c089e08a008aa08ae08b008b208de08e008e20a970b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq421 r) rfl
  let h9 := pos h (eq423 r) rfl
  let h10 := pos h (eq425 r) rfl
  let h11 := pos h (eq426 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq553 r) rfl
  let h24 := pos h (eq555 r) rfl
  let h25 := pos h (eq557 r) rfl
  let h26 := pos h (eq558 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1103 r) rfl
  let h30 := pos h (eq1104 r) rfl
  let h31 := pos h (eq1105 r) rfl
  let h32 := pos h (eq916 r) rfl
  let h33 := pos h (eq917 r) rfl
  let h34 := pos h (eq919 r) rfl
  let h35 := pos h (eq920 r) rfl
  let h36 := pos h (eq597 r) rfl
  let h37 := pos h (eq598 r) rfl
  let h38 := pos h (eq599 r) rfl
  let h39 := pos h (eq600 r) rfl
  let h40 := pos h (eq1136 r) rfl
  let h41 := pos h (eq1137 r) rfl
  let h42 := pos h (eq1138 r) rfl
  let h43 := pos h (eq465 r) rfl
  let h44 := pos h (eq467 r) rfl
  let h45 := pos h (eq468 r) rfl
  fourTest r.q 3 8 2 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_6_up r 3 h4 h5 h6 h7)
    (cut3_2_6_8p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 2 h12 h13 h14 h15 h16)
    (cut8_3_z_up r 3 6 h17 h18)
    (cut8_2_z_up r 3 8 h19 h20)
    (cut8_6_z_up r 3 2 h21 h22)
    (cut2_3_8_6p r h23 h24 h25 h26)
    (cut2_8_z_up r 8 3 h27 h28 h29 h30 h31)
    (cut2_6_8_up r 2 h32 h33 h34 h35)
    (cut6_3_z_up r 2 6 h36 h37 h38 h39)
    (cut6_8_z_up r 2 3 h40 h41 h42)
    (cut6_2_z_8p r 2 h43 h44 h45)

theorem seed15191 (r : Model) : Yes (asgn r) (seeds 15191) :=
  moveClause r 15191 (sparseMask 0xcd03050348034a0350035203ba03bc03ce03d0045004520458045a04c004c204c404d604d807ea07ec07f007f207fe08000802080408060848084a0898089a089c089e08a008aa08ac08b008b208ec08ee0aa10b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq421 r) rfl
  let h9 := pos h (eq422 r) rfl
  let h10 := pos h (eq425 r) rfl
  let h11 := pos h (eq426 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq489 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq553 r) rfl
  let h24 := pos h (eq554 r) rfl
  let h25 := pos h (eq557 r) rfl
  let h26 := pos h (eq558 r) rfl
  let h27 := pos h (eq1101 r) rfl
  let h28 := pos h (eq1102 r) rfl
  let h29 := pos h (eq1103 r) rfl
  let h30 := pos h (eq1104 r) rfl
  let h31 := pos h (eq1105 r) rfl
  let h32 := pos h (eq1014 r) rfl
  let h33 := pos h (eq1015 r) rfl
  let h34 := pos h (eq1017 r) rfl
  let h35 := pos h (eq1018 r) rfl
  let h36 := pos h (eq609 r) rfl
  let h37 := pos h (eq610 r) rfl
  let h38 := pos h (eq611 r) rfl
  let h39 := pos h (eq1143 r) rfl
  let h40 := pos h (eq1144 r) rfl
  let h41 := pos h (eq478 r) rfl
  let h42 := pos h (eq479 r) rfl
  fourTest r.q 3 8 2 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_7_up r 3 h4 h5 h6 h7)
    (cut3_2_7_8p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 2 h12 h13 h14 h15 h16)
    (cut8_3_z_up r 3 7 h17 h18)
    (cut8_2_z_up r 3 8 h19 h20)
    (cut8_7_z_up r 3 2 h21 h22)
    (cut2_3_8_7p r h23 h24 h25 h26)
    (cut2_8_z_up r 8 3 h27 h28 h29 h30 h31)
    (cut2_7_8_up r 2 h32 h33 h34 h35)
    (cut7_3_z_up r 2 7 h36 h37 h38)
    (cut7_8_z_up r 2 3 h39 h40)
    (cut7_2_z_8p r 2 h41 h42)

theorem seed15192 (r : Model) : Yes (asgn r) (seeds 15192) :=
  moveClause r 15192 (sparseMask 0xd503050348034a034c035203ce03d003e2045004520454045a04d804ea0898089a089c089e08a008aa08ac08ae08b208f609260928092a092e093409360938093a093c096e0aaf0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1112 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq421 r) rfl
  let h9 := pos h (eq422 r) rfl
  let h10 := pos h (eq423 r) rfl
  let h11 := pos h (eq426 r) rfl
  let h12 := pos h (eq1179 r) rfl
  let h13 := pos h (eq1180 r) rfl
  let h14 := pos h (eq1181 r) rfl
  let h15 := pos h (eq1182 r) rfl
  let h16 := pos h (eq1183 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq1208 r) rfl
  let h21 := pos h (eq553 r) rfl
  let h22 := pos h (eq554 r) rfl
  let h23 := pos h (eq555 r) rfl
  let h24 := pos h (eq558 r) rfl
  let h25 := pos h (eq1101 r) rfl
  let h26 := pos h (eq1102 r) rfl
  let h27 := pos h (eq1103 r) rfl
  let h28 := pos h (eq1104 r) rfl
  let h29 := pos h (eq1105 r) rfl
  let h30 := pos h (eq1172 r) rfl
  let h31 := pos h (eq1173 r) rfl
  let h32 := pos h (eq1174 r) rfl
  let h33 := pos h (eq1176 r) rfl
  let h34 := pos h (eq630 r) rfl
  let h35 := pos h (eq1148 r) rfl
  let h36 := pos h (eq498 r) rfl
  fourTest r.q 3 8 2 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_9_up r 3 h4 h5 h6 h7)
    (cut3_2_9_8p r h8 h9 h10 h11)
    (cut3_9_z_up r 9 2 h12 h13 h14 h15 h16)
    (cut8_3_z_9p r 3 h17)
    (cut8_2_z_up r 3 8 h18 h19)
    (cut8_9_z_up r 3 2 h20)
    (cut2_3_8_9p r h21 h22 h23 h24)
    (cut2_8_z_up r 8 3 h25 h26 h27 h28 h29)
    (cut2_9_8_up r 2 h30 h31 h32 h33)
    (cut9_3_z_up r 2 9 h34)
    (cut9_8_z_up r 2 3 h35)
    (cut9_2_z_up r 2 8 h36)

theorem seed15193 (r : Model) : Yes (asgn r) (seeds 15193) :=
  moveClause r 15193 (sparseMask 0xd903050348034a034c035003ce03d0045004520454045804d60898089a089c089e08a008aa08ac08ae08b0099409960998099c09a009a209a409a609a809d00ab30b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq110 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1112 r) rfl
  let h7 := pos h (eq1113 r) rfl
  let h8 := pos h (eq421 r) rfl
  let h9 := pos h (eq422 r) rfl
  let h10 := pos h (eq423 r) rfl
  let h11 := pos h (eq425 r) rfl
  let h12 := pos h (eq1233 r) rfl
  let h13 := pos h (eq1234 r) rfl
  let h14 := pos h (eq1235 r) rfl
  let h15 := pos h (eq1236 r) rfl
  let h16 := pos h (eq1237 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq1257 r) rfl
  let h21 := pos h (eq553 r) rfl
  let h22 := pos h (eq554 r) rfl
  let h23 := pos h (eq555 r) rfl
  let h24 := pos h (eq557 r) rfl
  let h25 := pos h (eq1101 r) rfl
  let h26 := pos h (eq1102 r) rfl
  let h27 := pos h (eq1103 r) rfl
  let h28 := pos h (eq1104 r) rfl
  let h29 := pos h (eq1105 r) rfl
  let h30 := pos h (eq1227 r) rfl
  let h31 := pos h (eq1228 r) rfl
  let h32 := pos h (eq1229 r) rfl
  let h33 := pos h (eq1231 r) rfl
  fourTest r.q 3 8 2 10 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_10_up r 3 h4 h5 h6 h7)
    (cut3_2_10_8p r h8 h9 h10 h11)
    (cut3_10_z_up r 10 2 h12 h13 h14 h15 h16)
    (cut8_3_z_10p r 3 h17)
    (cut8_2_z_up r 3 8 h18 h19)
    (cut8_10_z_up r 3 2 h20)
    (cut2_3_8_10p r h21 h22 h23 h24)
    (cut2_8_z_up r 8 3 h25 h26 h27 h28 h29)
    (cut2_10_8_up r 2 h30 h31 h32 h33)
    (cut10_3_z_up r 2 10)
    (cut10_8_z_up r 2 3)
    (cut10_2_z_up r 2 8)

theorem seed15194 (r : Model) : Yes (asgn r) (seeds 15194) :=
  moveClause r 15194 (sparseMask 0xc504740476047a047c048e049004920494049604d604d8051b05760578057c057e059005920596059805d805da066406660668066a066c067c067e0682068406be06c008ac08ae08b008b208bc08be08c008c208c408ce08d008d208d40b0b0b4d) (by decide +kernel) fun h =>
  let h0 := neg h (eq100 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := pos h (eq1111 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq700 r) rfl
  let h9 := pos h (eq701 r) rfl
  let h10 := pos h (eq703 r) rfl
  let h11 := pos h (eq704 r) rfl
  let h12 := pos h (eq819 r) rfl
  let h13 := pos h (eq820 r) rfl
  let h14 := pos h (eq821 r) rfl
  let h15 := pos h (eq822 r) rfl
  let h16 := pos h (eq823 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq864 r) rfl
  let h22 := pos h (eq865 r) rfl
  let h23 := pos h (eq571 r) rfl
  let h24 := pos h (eq572 r) rfl
  let h25 := pos h (eq574 r) rfl
  let h26 := pos h (eq575 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1121 r) rfl
  let h30 := pos h (eq1122 r) rfl
  let h31 := pos h (eq1123 r) rfl
  let h32 := pos h (eq831 r) rfl
  let h33 := pos h (eq832 r) rfl
  let h34 := pos h (eq834 r) rfl
  let h35 := pos h (eq835 r) rfl
  let h36 := pos h (eq584 r) rfl
  let h37 := pos h (eq585 r) rfl
  let h38 := pos h (eq586 r) rfl
  let h39 := pos h (eq587 r) rfl
  let h40 := pos h (eq588 r) rfl
  let h41 := pos h (eq1128 r) rfl
  let h42 := pos h (eq1129 r) rfl
  let h43 := pos h (eq1130 r) rfl
  let h44 := pos h (eq1131 r) rfl
  let h45 := pos h (eq713 r) rfl
  let h46 := pos h (eq714 r) rfl
  let h47 := pos h (eq716 r) rfl
  let h48 := pos h (eq717 r) rfl
  fourTest r.q 3 8 4 5 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_5_up r 3 h4 h5 h6 h7)
    (cut3_4_5_8p r h8 h9 h10 h11)
    (cut3_5_z_up r 5 4 h12 h13 h14 h15 h16)
    (cut8_3_z_up r 3 5 h17 h18)
    (cut8_4_z_up r 3 8 h19 h20)
    (cut8_5_z_up r 3 4 h21 h22)
    (cut4_3_8_5p r h23 h24 h25 h26)
    (cut4_8_z_up r 8 3 h27 h28 h29 h30 h31)
    (cut4_5_8_up r 4 h32 h33 h34 h35)
    (cut5_3_z_up r 4 5 h36 h37 h38 h39 h40)
    (cut5_8_z_up r 4 3 h41 h42 h43 h44)
    (cut5_4_z_8p r 4 h45 h46 h47 h48)

theorem seed15195 (r : Model) : Yes (asgn r) (seeds 15195) :=
  moveClause r 15195 (sparseMask 0xc904720476047a047c04a804aa04ac04ae04d604d8051b05740578057c057e05aa05ae05b005d805da073c073e074007420744075207540758075a078e079008aa08ae08b008b208bc08be08c008c208c408de08e008e20b0b0b59) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq701 r) rfl
  let h10 := pos h (eq703 r) rfl
  let h11 := pos h (eq704 r) rfl
  let h12 := pos h (eq927 r) rfl
  let h13 := pos h (eq928 r) rfl
  let h14 := pos h (eq929 r) rfl
  let h15 := pos h (eq930 r) rfl
  let h16 := pos h (eq931 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq968 r) rfl
  let h22 := pos h (eq969 r) rfl
  let h23 := pos h (eq570 r) rfl
  let h24 := pos h (eq572 r) rfl
  let h25 := pos h (eq574 r) rfl
  let h26 := pos h (eq575 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1121 r) rfl
  let h30 := pos h (eq1122 r) rfl
  let h31 := pos h (eq1123 r) rfl
  let h32 := pos h (eq938 r) rfl
  let h33 := pos h (eq939 r) rfl
  let h34 := pos h (eq941 r) rfl
  let h35 := pos h (eq942 r) rfl
  let h36 := pos h (eq597 r) rfl
  let h37 := pos h (eq598 r) rfl
  let h38 := pos h (eq599 r) rfl
  let h39 := pos h (eq600 r) rfl
  let h40 := pos h (eq1136 r) rfl
  let h41 := pos h (eq1137 r) rfl
  let h42 := pos h (eq1138 r) rfl
  let h43 := pos h (eq726 r) rfl
  let h44 := pos h (eq728 r) rfl
  let h45 := pos h (eq729 r) rfl
  fourTest r.q 3 8 4 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_6_up r 3 h4 h5 h6 h7)
    (cut3_4_6_8p r h8 h9 h10 h11)
    (cut3_6_z_up r 6 4 h12 h13 h14 h15 h16)
    (cut8_3_z_up r 3 6 h17 h18)
    (cut8_4_z_up r 3 8 h19 h20)
    (cut8_6_z_up r 3 4 h21 h22)
    (cut4_3_8_6p r h23 h24 h25 h26)
    (cut4_8_z_up r 8 3 h27 h28 h29 h30 h31)
    (cut4_6_8_up r 4 h32 h33 h34 h35)
    (cut6_3_z_up r 4 6 h36 h37 h38 h39)
    (cut6_8_z_up r 4 3 h40 h41 h42)
    (cut6_4_z_8p r 4 h43 h44 h45)

theorem seed15196 (r : Model) : Yes (asgn r) (seeds 15196) :=
  moveClause r 15196 (sparseMask 0xcd04720474047a047c04c004c204c404d604d8051b05740576057c057e05c405c605d805da07fe0800080208040806081208140818081a0848084a08aa08ac08b008b208bc08be08c008c208c408ec08ee0b0b0b63) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq655 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq699 r) rfl
  let h9 := pos h (eq700 r) rfl
  let h10 := pos h (eq703 r) rfl
  let h11 := pos h (eq704 r) rfl
  let h12 := pos h (eq1024 r) rfl
  let h13 := pos h (eq1025 r) rfl
  let h14 := pos h (eq1026 r) rfl
  let h15 := pos h (eq1027 r) rfl
  let h16 := pos h (eq1028 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq1061 r) rfl
  let h22 := pos h (eq1062 r) rfl
  let h23 := pos h (eq570 r) rfl
  let h24 := pos h (eq571 r) rfl
  let h25 := pos h (eq574 r) rfl
  let h26 := pos h (eq575 r) rfl
  let h27 := pos h (eq1119 r) rfl
  let h28 := pos h (eq1120 r) rfl
  let h29 := pos h (eq1121 r) rfl
  let h30 := pos h (eq1122 r) rfl
  let h31 := pos h (eq1123 r) rfl
  let h32 := pos h (eq1034 r) rfl
  let h33 := pos h (eq1035 r) rfl
  let h34 := pos h (eq1037 r) rfl
  let h35 := pos h (eq1038 r) rfl
  let h36 := pos h (eq609 r) rfl
  let h37 := pos h (eq610 r) rfl
  let h38 := pos h (eq611 r) rfl
  let h39 := pos h (eq1143 r) rfl
  let h40 := pos h (eq1144 r) rfl
  let h41 := pos h (eq739 r) rfl
  let h42 := pos h (eq740 r) rfl
  fourTest r.q 3 8 4 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_7_up r 3 h4 h5 h6 h7)
    (cut3_4_7_8p r h8 h9 h10 h11)
    (cut3_7_z_up r 7 4 h12 h13 h14 h15 h16)
    (cut8_3_z_up r 3 7 h17 h18)
    (cut8_4_z_up r 3 8 h19 h20)
    (cut8_7_z_up r 3 4 h21 h22)
    (cut4_3_8_7p r h23 h24 h25 h26)
    (cut4_8_z_up r 8 3 h27 h28 h29 h30 h31)
    (cut4_7_8_up r 4 h32 h33 h34 h35)
    (cut7_3_z_up r 4 7 h36 h37 h38)
    (cut7_8_z_up r 4 3 h39 h40)
    (cut7_4_z_8p r 4 h41 h42)

theorem seed15197 (r : Model) : Yes (asgn r) (seeds 15197) :=
  moveClause r 15197 (sparseMask 0xc904900494049604a804aa04ac04ae04d604d806150666066a066c06940698069a06be06c006e7073e0740074207440768076c076e078e079008aa08ae08b008b208ce08d008d208d408de08e008e20b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq102 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1112 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq820 r) rfl
  let h9 := pos h (eq822 r) rfl
  let h10 := pos h (eq823 r) rfl
  let h11 := pos h (eq928 r) rfl
  let h12 := pos h (eq929 r) rfl
  let h13 := pos h (eq930 r) rfl
  let h14 := pos h (eq931 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq969 r) rfl
  let h21 := pos h (eq585 r) rfl
  let h22 := pos h (eq587 r) rfl
  let h23 := pos h (eq588 r) rfl
  let h24 := pos h (eq1128 r) rfl
  let h25 := pos h (eq1129 r) rfl
  let h26 := pos h (eq1130 r) rfl
  let h27 := pos h (eq1131 r) rfl
  let h28 := pos h (eq949 r) rfl
  let h29 := pos h (eq951 r) rfl
  let h30 := pos h (eq952 r) rfl
  let h31 := pos h (eq597 r) rfl
  let h32 := pos h (eq598 r) rfl
  let h33 := pos h (eq599 r) rfl
  let h34 := pos h (eq600 r) rfl
  let h35 := pos h (eq1136 r) rfl
  let h36 := pos h (eq1137 r) rfl
  let h37 := pos h (eq1138 r) rfl
  let h38 := pos h (eq843 r) rfl
  let h39 := pos h (eq845 r) rfl
  let h40 := pos h (eq846 r) rfl
  fourTest r.q 3 8 5 6 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_6_up r 3 h4 h5 h6 h7)
    (cut3_5_6_8p r h8 h9 h10)
    (cut3_6_z_5p r 6 h11 h12 h13 h14)
    (cut8_3_z_up r 3 6 h15 h16)
    (cut8_5_z_up r 3 8 h17 h18)
    (cut8_6_z_up r 3 5 h19 h20)
    (cut5_3_8_6p r h21 h22 h23)
    (cut5_8_z_up r 8 3 h24 h25 h26 h27)
    (cut5_6_8_up r 5 h28 h29 h30)
    (cut6_3_z_up r 5 6 h31 h32 h33 h34)
    (cut6_8_z_up r 5 3 h35 h36 h37)
    (cut6_5_z_8p r 5 h38 h39 h40)

theorem seed15198 (r : Model) : Yes (asgn r) (seeds 15198) :=
  moveClause r 15198 (sparseMask 0xcd048e0494049604c004c204c404d604d806150664066a066c06ac06ae06be06c007b108000802080408060826082a082c0848084a08aa08ac08b008b208ce08d008d208d408ec08ee0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq104 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1113 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq819 r) rfl
  let h9 := pos h (eq822 r) rfl
  let h10 := pos h (eq823 r) rfl
  let h11 := pos h (eq1025 r) rfl
  let h12 := pos h (eq1026 r) rfl
  let h13 := pos h (eq1027 r) rfl
  let h14 := pos h (eq1028 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq621 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq1061 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq584 r) rfl
  let h22 := pos h (eq587 r) rfl
  let h23 := pos h (eq588 r) rfl
  let h24 := pos h (eq1128 r) rfl
  let h25 := pos h (eq1129 r) rfl
  let h26 := pos h (eq1130 r) rfl
  let h27 := pos h (eq1131 r) rfl
  let h28 := pos h (eq1044 r) rfl
  let h29 := pos h (eq1046 r) rfl
  let h30 := pos h (eq1047 r) rfl
  let h31 := pos h (eq609 r) rfl
  let h32 := pos h (eq610 r) rfl
  let h33 := pos h (eq611 r) rfl
  let h34 := pos h (eq1143 r) rfl
  let h35 := pos h (eq1144 r) rfl
  let h36 := pos h (eq855 r) rfl
  let h37 := pos h (eq856 r) rfl
  fourTest r.q 3 8 5 7 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_7_up r 3 h4 h5 h6 h7)
    (cut3_5_7_8p r h8 h9 h10)
    (cut3_7_z_5p r 7 h11 h12 h13 h14)
    (cut8_3_z_up r 3 7 h15 h16)
    (cut8_5_z_up r 3 8 h17 h18)
    (cut8_7_z_up r 3 5 h19 h20)
    (cut5_3_8_7p r h21 h22 h23)
    (cut5_8_z_up r 8 3 h24 h25 h26 h27)
    (cut5_7_8_up r 5 h28 h29 h30)
    (cut7_3_z_up r 5 7 h31 h32 h33)
    (cut7_8_z_up r 5 3 h34 h35)
    (cut7_5_z_8p r 5 h36 h37)

theorem seed15199 (r : Model) : Yes (asgn r) (seeds 15199) :=
  moveClause r 15199 (sparseMask 0xd5048e0490049604d804ea061506640666066c06be06c006d008aa08ac08ae08b208ce08d008d208d408f608fd09360938093a093c095009520956096e0b0b) (by decide +kernel) fun h =>
  let h0 := neg h (eq108 r) rfl
  let h1 := neg h (eq1415 r) rfl
  let h2 := neg h (eq780 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := pos h (eq1110 r) rfl
  let h5 := pos h (eq1111 r) rfl
  let h6 := pos h (eq1112 r) rfl
  let h7 := pos h (eq1114 r) rfl
  let h8 := pos h (eq819 r) rfl
  let h9 := pos h (eq820 r) rfl
  let h10 := pos h (eq823 r) rfl
  let h11 := pos h (eq1180 r) rfl
  let h12 := pos h (eq1181 r) rfl
  let h13 := pos h (eq1182 r) rfl
  let h14 := pos h (eq1183 r) rfl
  let h15 := pos h (eq621 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq1208 r) rfl
  let h19 := pos h (eq584 r) rfl
  let h20 := pos h (eq585 r) rfl
  let h21 := pos h (eq588 r) rfl
  let h22 := pos h (eq1128 r) rfl
  let h23 := pos h (eq1129 r) rfl
  let h24 := pos h (eq1130 r) rfl
  let h25 := pos h (eq1131 r) rfl
  let h26 := pos h (eq1193 r) rfl
  let h27 := pos h (eq1194 r) rfl
  let h28 := pos h (eq1196 r) rfl
  let h29 := pos h (eq630 r) rfl
  let h30 := pos h (eq1148 r) rfl
  let h31 := pos h (eq873 r) rfl
  fourTest r.q 3 8 5 9 h0 ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩
    (cut3_8_9_up r 3 h4 h5 h6 h7)
    (cut3_5_9_8p r h8 h9 h10)
    (cut3_9_z_5p r 9 h11 h12 h13 h14)
    (cut8_3_z_9p r 3 h15)
    (cut8_5_z_up r 3 8 h16 h17)
    (cut8_9_z_up r 3 5 h18)
    (cut5_3_8_9p r h19 h20 h21)
    (cut5_8_z_up r 8 3 h22 h23 h24 h25)
    (cut5_9_8_up r 5 h26 h27 h28)
    (cut9_3_z_up r 5 9 h29)
    (cut9_8_z_up r 5 3 h30)
    (cut9_5_z_up r 5 8 h31)

end ElevenFiveSAT
