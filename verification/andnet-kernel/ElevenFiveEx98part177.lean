import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed28320 (r : Model) : Yes (asgn r) (seeds 28320) :=
  moveClause r 28320 (sparseMask 0xff018305db060906c106ed0791084b08ef0b6b32b332b932bb32cb32dd334533513353336b33df33eb33ed35d735e136fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq7196 r) rfl
  let h7 := neg h (eq7191 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6939 r) rfl
  let h11 := neg h (eq6881 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6862 r) rfl
  let h15 := neg h (eq6810 r) rfl
  let h16 := neg h (eq6801 r) rfl
  let h17 := neg h (eq6793 r) rfl
  let h18 := neg h (eq6792 r) rfl
  let h19 := neg h (eq6789 r) rfl
  let h20 := neg h (eq1145 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq866 r) rfl
  let h24 := neg h (eq751 r) rfl
  fiveTestAlt r.q 4 8 7 6 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h19)
    (cut4_7_5_8s r h6)
    (cut4_6_5_7s r h7)
    (cut4_5_z_6s r 5 h18)
    (cut8_4_z_us r 4 5 h24)
    (cut8_7_z_us r 4 8 h21)
    (cut8_6_z_us r 4 7 h22)
    (cut8_5_z_us r 4 6 h23)
    (cut7_4_8_us r 5 h15)
    (cut7_8_z_us r 8 4 h20)
    (cut7_6_8_us r 7 h8)
    (cut7_5_8_us r 6 h11)
    (cut6_4_7_us r 5 h16)
    (cut6_8_7_us r 4 h10)
    (cut6_7_z_8s r 7 h9)
    (cut6_5_7_us r 6 h12)
    (cut5_4_6_us r 5 h17)
    (cut5_8_6_us r 4 h14)
    (cut5_7_6_8s r h5)
    (cut5_6_z_7s r 6 h13)

theorem seed28321 (r : Model) : Yes (asgn r) (seeds 28321) :=
  moveClause r 28321 (sparseMask 0x52705c405d806ed079107bb084b08ef097509cc09d00b6b32c332ff33df33e733eb33ed37df37e1388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7452 r) rfl
  let h7 := neg h (eq7451 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6827 r) rfl
  let h13 := neg h (eq6797 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq739 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 7 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_10_us r 4 h12)
    (cut4_7_10_8s r h5)
    (cut4_6_10_7s r h7)
    (cut4_10_z_6s r 10 h13)
    (cut8_4_z_10p r 4 h18)
    (cut8_7_z_us r 4 8 h15)
    (cut8_6_z_us r 4 7 h16)
    (cut8_10_z_up r 4 6 h20)
    (cut7_4_8_10p r h17)
    (cut7_8_z_us r 8 4 h14)
    (cut7_6_8_us r 7 h8)
    (cut7_10_8_up r 6 h19)
    (cut6_4_7_10s r h6)
    (cut6_8_7_us r 4 h11)
    (cut6_7_z_8s r 7 h9)
    (cut6_10_7_us r 6 h10)
    (cut10_4_z_up r 6 10)
    (cut10_8_z_up r 6 4)
    (cut10_7_z_up r 6 8)
    (cut10_6_z_up r 6 7)

theorem seed28322 (r : Model) : Yes (asgn r) (seeds 28322) :=
  moveClause r 28322 (sparseMask 0xff018305db05ec061b06ae06c006d0084b085608ef08f609050968096e0b6b32b332dd32e332e5335b338335db35e13893) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7196 r) rfl
  let h7 := neg h (eq7193 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6810 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq856 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 8 7 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h13)
    (cut4_7_5_8s r h6)
    (cut4_9_5_7s r h7)
    (cut4_5_z_9s r 5 h11)
    (cut8_4_z_us r 4 5 h16)
    (cut8_7_z_us r 4 8 h15)
    (cut8_9_z_up r 4 7 h24)
    (cut8_5_z_9p r 4 h19)
    (cut7_4_8_us r 5 h12)
    (cut7_8_z_us r 8 4 h14)
    (cut7_9_8_up r 7 h23)
    (cut7_5_8_9p r h18)
    (cut9_4_z_up r 7 5 h17)
    (cut9_8_z_up r 7 4 h22)
    (cut9_7_z_up r 7 8 h21)
    (cut9_5_z_up r 7 9 h20)
    (cut5_4_9_us r 5 h10)
    (cut5_8_9_us r 4 h8)
    (cut5_7_9_8s r h5)
    (cut5_9_z_7s r 9 h9)

theorem seed28323 (r : Model) : Yes (asgn r) (seeds 28323) :=
  moveClause r 28323 (sparseMask 0x50f05db05ec06f907800790079e07bb083c084b085608ef08f609050968096e0b6b32bf32dd32e732e933e333ff36d536dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7322 r) rfl
  let h6 := neg h (eq7318 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6810 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 8 7 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_6_us r 4 h12)
    (cut4_7_6_8s r h5)
    (cut4_9_6_7s r h6)
    (cut4_6_z_9s r 6 h10)
    (cut8_4_z_us r 4 6 h15)
    (cut8_7_z_us r 4 8 h14)
    (cut8_9_z_up r 4 7 h24)
    (cut8_6_z_9p r 4 h18)
    (cut7_4_8_us r 6 h11)
    (cut7_8_z_us r 8 4 h13)
    (cut7_9_8_up r 7 h23)
    (cut7_6_8_9p r h17)
    (cut9_4_z_up r 7 6 h16)
    (cut9_8_z_up r 7 4 h22)
    (cut9_7_z_up r 7 8 h21)
    (cut9_6_z_up r 7 9 h19)
    (cut6_4_9_us r 6 h9)
    (cut6_8_9_us r 4 h7)
    (cut6_7_9_8p r h20)
    (cut6_9_z_7s r 9 h8)

theorem seed28324 (r : Model) : Yes (asgn r) (seeds 28324) :=
  moveClause r 28324 (sparseMask 0x103018305db05ec06f907800790079e083c084b085608ef08f609050968096e0b6b32bf32dd32e732e933e333ff36d536dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7322 r) rfl
  let h6 := neg h (eq7318 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6810 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 8 7 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_6_us r 4 h12)
    (cut4_7_6_8s r h5)
    (cut4_9_6_7s r h6)
    (cut4_6_z_9s r 6 h10)
    (cut8_4_z_us r 4 6 h15)
    (cut8_7_z_us r 4 8 h14)
    (cut8_9_z_up r 4 7 h24)
    (cut8_6_z_9p r 4 h18)
    (cut7_4_8_us r 6 h11)
    (cut7_8_z_us r 8 4 h13)
    (cut7_9_8_up r 7 h23)
    (cut7_6_8_9p r h17)
    (cut9_4_z_up r 7 6 h16)
    (cut9_8_z_up r 7 4 h22)
    (cut9_7_z_up r 7 8 h21)
    (cut9_6_z_up r 7 9 h19)
    (cut6_4_9_us r 6 h9)
    (cut6_8_9_us r 4 h7)
    (cut6_7_9_8p r h20)
    (cut6_9_z_7s r 9 h8)

theorem seed28325 (r : Model) : Yes (asgn r) (seeds 28325) :=
  moveClause r 28325 (sparseMask 0x52705c405d807bb084b085608ef08f609050968096e09810b6b32f132ff37e5388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7454 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq1145 r) rfl
  let h10 := neg h (eq1063 r) rfl
  let h11 := pos h (eq739 r) rfl
  let h12 := pos h (eq749 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 4 8 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_10_us r 4 h7)
    (cut4_7_10_8s r h5)
    (cut4_9_10_7s r h6)
    (cut4_10_z_9s r 10 h8)
    (cut8_4_z_10p r 4 h12)
    (cut8_7_z_us r 4 8 h10)
    (cut8_9_z_up r 4 7 h16)
    (cut8_10_z_9p r 4)
    (cut7_4_8_10p r h11)
    (cut7_8_z_us r 8 4 h9)
    (cut7_9_8_up r 7 h15)
    (cut7_10_8_9p r )
    (cut9_4_z_10p r 7)
    (cut9_8_z_up r 7 4 h14)
    (cut9_7_z_up r 7 8 h13)
    (cut9_10_z_up r 7 9)
    (cut10_4_z_up r 9 10)
    (cut10_8_z_up r 9 4)
    (cut10_7_z_up r 9 8)
    (cut10_9_z_up r 9 7)

theorem seed28326 (r : Model) : Yes (asgn r) (seeds 28326) :=
  moveClause r 28326 (sparseMask 0xff018305db062106ac06be084b08ef097909cc09d00b6b32b332dd32f332f5335f339735dd35e1389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq7196 r) rfl
  let h7 := neg h (eq7194 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6810 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq855 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 8 7 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_5_us r 4 h13)
    (cut4_7_5_8s r h6)
    (cut4_10_5_7s r h7)
    (cut4_5_z_10s r 5 h11)
    (cut8_4_z_us r 4 5 h16)
    (cut8_7_z_us r 4 8 h15)
    (cut8_10_z_up r 4 7 h20)
    (cut8_5_z_10p r 4 h18)
    (cut7_4_8_us r 5 h12)
    (cut7_8_z_us r 8 4 h14)
    (cut7_10_8_up r 7 h19)
    (cut7_5_8_10p r h17)
    (cut10_4_z_up r 7 5)
    (cut10_8_z_up r 7 4)
    (cut10_7_z_up r 7 8)
    (cut10_5_z_up r 7 10)
    (cut5_4_10_us r 5 h10)
    (cut5_8_10_us r 4 h8)
    (cut5_7_10_8s r h5)
    (cut5_10_z_7s r 10 h9)

theorem seed28327 (r : Model) : Yes (asgn r) (seeds 28327) :=
  moveClause r 28327 (sparseMask 0x50f05db06ff077e078e07bb083a084b08ef097909cc09d00b6b32bf32dd32f732f933e7340d36d736dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7322 r) rfl
  let h6 := neg h (eq7319 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6810 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_6_us r 4 h12)
    (cut4_7_6_8s r h5)
    (cut4_10_6_7s r h6)
    (cut4_6_z_10s r 6 h10)
    (cut8_4_z_us r 4 6 h15)
    (cut8_7_z_us r 4 8 h14)
    (cut8_10_z_up r 4 7 h20)
    (cut8_6_z_10p r 4 h17)
    (cut7_4_8_us r 6 h11)
    (cut7_8_z_us r 8 4 h13)
    (cut7_10_8_up r 7 h19)
    (cut7_6_8_10p r h16)
    (cut10_4_z_up r 7 6)
    (cut10_8_z_up r 7 4)
    (cut10_7_z_up r 7 8)
    (cut10_6_z_up r 7 10)
    (cut6_4_10_us r 6 h9)
    (cut6_8_10_us r 4 h7)
    (cut6_7_10_8p r h18)
    (cut6_10_z_7s r 10 h8)

theorem seed28328 (r : Model) : Yes (asgn r) (seeds 28328) :=
  moveClause r 28328 (sparseMask 0x52105c605da07bb084b08ef090f097909cc09d00b6b32ef330137d9387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq7448 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq1145 r) rfl
  let h10 := neg h (eq1063 r) rfl
  let h11 := pos h (eq740 r) rfl
  let h12 := pos h (eq750 r) rfl
  let h13 := pos h (eq1255 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_9_us r 4 h8)
    (cut4_7_9_8s r h5)
    (cut4_10_9_7s r h6)
    (cut4_9_z_10s r 9 h7)
    (cut8_4_z_9p r 4 h12)
    (cut8_7_z_us r 4 8 h10)
    (cut8_10_z_up r 4 7 h14)
    (cut8_9_z_10p r 4)
    (cut7_4_8_9p r h11)
    (cut7_8_z_us r 8 4 h9)
    (cut7_10_8_up r 7 h13)
    (cut7_9_8_10p r )
    (cut10_4_z_up r 7 9)
    (cut10_8_z_up r 7 4)
    (cut10_7_z_up r 7 8)
    (cut10_9_z_up r 7 10)
    (cut9_4_10_up r 9)
    (cut9_8_10_up r 4)
    (cut9_7_10_up r 8)
    (cut9_10_z_up r 10 7)

theorem seed28329 (r : Model) : Yes (asgn r) (seeds 28329) :=
  moveClause r 28329 (sparseMask 0x52705d8061b06c006d008f60909096e097109d00b6b32b732ff336f33833387388d38db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7538 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6827 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := pos h (eq749 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 9 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_10_us r 4 h11)
    (cut4_9_10_8s r h7)
    (cut4_5_10_9s r h6)
    (cut4_10_z_5s r 10 h12)
    (cut8_4_z_10p r 4 h13)
    (cut8_9_z_up r 4 8 h17)
    (cut8_5_z_9p r 4 h14)
    (cut8_10_z_up r 4 5 h18)
    (cut9_4_z_10p r 8)
    (cut9_8_z_up r 8 4 h16)
    (cut9_5_z_up r 8 9 h15)
    (cut9_10_z_up r 8 5)
    (cut5_4_9_10s r h5)
    (cut5_8_9_us r 4 h9)
    (cut5_9_z_8s r 9 h10)
    (cut5_10_9_us r 5 h8)
    (cut10_4_z_up r 5 10)
    (cut10_8_z_up r 5 4)
    (cut10_9_z_up r 5 8)
    (cut10_5_z_up r 5 9)

theorem seed28330 (r : Model) : Yes (asgn r) (seeds 28330) :=
  moveClause r 28330 (sparseMask 0x51505c705db05ec06f90790079e07b5084b085608ef08f609090968096e0b6b32bd32cd33f133f933fb33ff37cb37d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq7441 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6948 r) rfl
  let h12 := neg h (eq6802 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq969 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 8 9 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_7_us r 4 h12)
    (cut4_9_7_8s r h7)
    (cut4_6_7_9s r h6)
    (cut4_7_z_6s r 7 h13)
    (cut8_4_z_us r 4 7 h16)
    (cut8_9_z_up r 4 8 h24)
    (cut8_6_z_9p r 4 h19)
    (cut8_7_z_us r 4 6 h15)
    (cut9_4_z_up r 8 7 h18)
    (cut9_8_z_up r 8 4 h22)
    (cut9_6_z_up r 8 9 h20)
    (cut9_7_z_up r 8 6 h21)
    (cut6_4_9_7s r h5)
    (cut6_8_9_us r 4 h8)
    (cut6_9_z_8s r 9 h11)
    (cut6_7_9_us r 6 h10)
    (cut7_4_z_us r 6 7 h17)
    (cut7_8_z_us r 6 4 h14)
    (cut7_9_z_8p r 6 h23)
    (cut7_6_z_9s r 6 h9)

theorem seed28331 (r : Model) : Yes (asgn r) (seeds 28331) :=
  moveClause r 28331 (sparseMask 0x52705c205d807c1084a085608ee08f609090968096e097909ca09d00b6b32d132ff388d38e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7538 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := pos h (eq738 r) rfl
  let h10 := pos h (eq749 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_10_us r 4 h7)
    (cut4_9_10_8s r h6)
    (cut4_7_10_9s r h5)
    (cut4_10_z_7s r 10 h8)
    (cut8_4_z_10p r 4 h10)
    (cut8_9_z_up r 4 8 h16)
    (cut8_7_z_9p r 4 h11)
    (cut8_10_z_up r 4 7 h18)
    (cut9_4_z_10p r 8)
    (cut9_8_z_up r 8 4 h14)
    (cut9_7_z_up r 8 9 h12)
    (cut9_10_z_up r 8 7)
    (cut7_4_9_10p r h9)
    (cut7_8_9_up r 4 h13)
    (cut7_9_z_8p r 9 h15)
    (cut7_10_9_up r 7 h17)
    (cut10_4_z_up r 7 10)
    (cut10_8_z_up r 7 4)
    (cut10_9_z_up r 7 8)
    (cut10_7_z_up r 7 9)

theorem seed28332 (r : Model) : Yes (asgn r) (seeds 28332) :=
  moveClause r 28332 (sparseMask 0x51505db05ec07c7084808ec08f60909096e098109ca0b6b32cd32fb32fd37cb37d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7448 r) rfl
  let h6 := neg h (eq7441 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6802 r) rfl
  let h10 := neg h (eq751 r) rfl
  let h11 := pos h (eq759 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 4 8 9 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_7_us r 4 h9)
    (cut4_9_7_8s r h6)
    (cut4_10_7_9s r h5)
    (cut4_7_z_10s r 7 h8)
    (cut8_4_z_us r 4 7 h10)
    (cut8_9_z_up r 4 8 h15)
    (cut8_10_z_9p r 4)
    (cut8_7_z_10p r 4 h12)
    (cut9_4_z_up r 8 7 h11)
    (cut9_8_z_up r 8 4 h14)
    (cut9_10_z_up r 8 9)
    (cut9_7_z_10p r 8)
    (cut10_4_z_up r 9 7)
    (cut10_8_z_up r 9 4)
    (cut10_9_z_up r 9 8)
    (cut10_7_z_up r 9 10)
    (cut7_4_10_us r 7 h7)
    (cut7_8_10_up r 4 h13)
    (cut7_9_10_8p r )
    (cut7_10_z_9p r 10 h16)

theorem seed28333 (r : Model) : Yes (asgn r) (seeds 28333) :=
  moveClause r 28333 (sparseMask 0x50f05b105db062106be06e7079108e3097d09d00b6b32af32bf3373338b338d339733f536e136ed36ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7331 r) rfl
  let h6 := neg h (eq7330 r) rfl
  let h7 := neg h (eq7324 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6885 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq730 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 10 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_6_us r 4 h13)
    (cut4_10_6_8s r h7)
    (cut4_5_6_10s r h6)
    (cut4_6_z_5s r 6 h14)
    (cut8_4_z_us r 4 6 h17)
    (cut8_10_z_up r 4 8 h20)
    (cut8_5_z_10p r 4 h19)
    (cut8_6_z_us r 4 5 h16)
    (cut10_4_z_up r 8 6)
    (cut10_8_z_up r 8 4)
    (cut10_5_z_up r 8 10)
    (cut10_6_z_up r 8 5)
    (cut5_4_10_6s r h5)
    (cut5_8_10_us r 4 h9)
    (cut5_10_z_8s r 10 h12)
    (cut5_6_10_us r 5 h11)
    (cut6_4_z_us r 5 6 h18)
    (cut6_8_z_us r 5 4 h15)
    (cut6_10_z_8s r 5 h8)
    (cut6_5_z_10s r 5 h10)

theorem seed28334 (r : Model) : Yes (asgn r) (seeds 28334) :=
  moveClause r 28334 (sparseMask 0x51505c705db062106be07b1084b08ef097d09cc09d00b6b32b132cd337333913393339737cd37db37dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7450 r) rfl
  let h6 := neg h (eq7449 r) rfl
  let h7 := neg h (eq7442 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6885 r) rfl
  let h12 := neg h (eq6802 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 10 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_7_us r 4 h12)
    (cut4_10_7_8s r h7)
    (cut4_5_7_10s r h6)
    (cut4_7_z_5s r 7 h13)
    (cut8_4_z_us r 4 7 h16)
    (cut8_10_z_up r 4 8 h20)
    (cut8_5_z_10p r 4 h18)
    (cut8_7_z_us r 4 5 h15)
    (cut10_4_z_up r 8 7)
    (cut10_8_z_up r 8 4)
    (cut10_5_z_up r 8 10)
    (cut10_7_z_up r 8 5)
    (cut5_4_10_7s r h5)
    (cut5_8_10_us r 4 h8)
    (cut5_10_z_8s r 10 h11)
    (cut5_7_10_us r 5 h10)
    (cut7_4_z_us r 5 7 h17)
    (cut7_8_z_us r 5 4 h14)
    (cut7_10_z_8p r 5 h19)
    (cut7_5_z_10s r 5 h9)

theorem seed28335 (r : Model) : Yes (asgn r) (seeds 28335) :=
  moveClause r 28335 (sparseMask 0x51505c705db06ff078e07b5084b08ef097d09cc09d00b6b32bd32cd33f534073409340d37cd37df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq7442 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6950 r) rfl
  let h12 := neg h (eq6802 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 10 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_7_us r 4 h12)
    (cut4_10_7_8s r h7)
    (cut4_6_7_10s r h6)
    (cut4_7_z_6s r 7 h13)
    (cut8_4_z_us r 4 7 h16)
    (cut8_10_z_up r 4 8 h20)
    (cut8_6_z_10p r 4 h18)
    (cut8_7_z_us r 4 6 h15)
    (cut10_4_z_up r 8 7)
    (cut10_8_z_up r 8 4)
    (cut10_6_z_up r 8 10)
    (cut10_7_z_up r 8 6)
    (cut6_4_10_7s r h5)
    (cut6_8_10_us r 4 h8)
    (cut6_10_z_8s r 10 h11)
    (cut6_7_10_us r 6 h10)
    (cut7_4_z_us r 6 7 h17)
    (cut7_8_z_us r 6 4 h14)
    (cut7_10_z_8p r 6 h19)
    (cut7_6_z_10s r 6 h9)

theorem seed28336 (r : Model) : Yes (asgn r) (seeds 28336) :=
  moveClause r 28336 (sparseMask 0x52105da05ec06ff078e08f60901096e097d09d00b6b32c132ef33f5340d3411388138df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7532 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6950 r) rfl
  let h11 := neg h (eq6819 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq968 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_9_us r 4 h11)
    (cut4_10_9_8s r h7)
    (cut4_6_9_10s r h6)
    (cut4_9_z_6s r 9 h12)
    (cut8_4_z_9p r 4 h13)
    (cut8_10_z_up r 4 8 h18)
    (cut8_6_z_10p r 4 h15)
    (cut8_9_z_up r 4 6 h17)
    (cut10_4_z_up r 8 9)
    (cut10_8_z_up r 8 4)
    (cut10_6_z_up r 8 10)
    (cut10_9_z_up r 8 6)
    (cut6_4_10_9s r h5)
    (cut6_8_10_us r 4 h9)
    (cut6_10_z_8s r 10 h10)
    (cut6_9_10_us r 6 h8)
    (cut9_4_z_up r 6 9 h14)
    (cut9_8_z_up r 6 4 h16)
    (cut9_10_z_up r 6 8)
    (cut9_6_z_10p r 6)

theorem seed28337 (r : Model) : Yes (asgn r) (seeds 28337) :=
  moveClause r 28337 (sparseMask 0x50f05db06ed079107c7084808ec097d09c609cc09d00b6b32bf32c932cb32fd33df3407340936e136f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq7324 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1143 r) rfl
  let h18 := pos h (eq1252 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_6_us r 4 h13)
    (cut4_10_6_8s r h6)
    (cut4_7_6_10s r h5)
    (cut4_6_z_7s r 6 h12)
    (cut8_4_z_us r 4 6 h15)
    (cut8_10_z_up r 4 8 h20)
    (cut8_7_z_10p r 4 h16)
    (cut8_6_z_us r 4 7 h14)
    (cut10_4_z_up r 8 6)
    (cut10_8_z_up r 8 4)
    (cut10_7_z_up r 8 10)
    (cut10_6_z_up r 8 7)
    (cut7_4_10_us r 6 h10)
    (cut7_8_10_up r 4 h17)
    (cut7_10_z_8p r 10 h19)
    (cut7_6_10_us r 7 h7)
    (cut6_4_7_us r 6 h11)
    (cut6_8_7_us r 4 h9)
    (cut6_10_7_8p r h18)
    (cut6_7_z_10s r 7 h8)

theorem seed28338 (r : Model) : Yes (asgn r) (seeds 28338) :=
  moveClause r 28338 (sparseMask 0x52105c205da05ec07c7084808ec08f609050966096e097d09cc09d00b6b32cf32ef388138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7532 r) rfl
  let h7 := neg h (eq6819 r) rfl
  let h8 := neg h (eq6803 r) rfl
  let h9 := pos h (eq738 r) rfl
  let h10 := pos h (eq750 r) rfl
  let h11 := pos h (eq759 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_8_9_us r 4 h7)
    (cut4_10_9_8s r h6)
    (cut4_7_9_10s r h5)
    (cut4_9_z_7s r 9 h8)
    (cut8_4_z_9p r 4 h10)
    (cut8_10_z_up r 4 8 h18)
    (cut8_7_z_10p r 4 h12)
    (cut8_9_z_up r 4 7 h16)
    (cut10_4_z_up r 8 9)
    (cut10_8_z_up r 8 4)
    (cut10_7_z_up r 8 10)
    (cut10_9_z_up r 8 7)
    (cut7_4_10_9p r h9)
    (cut7_8_10_up r 4 h13)
    (cut7_10_z_8p r 10 h17)
    (cut7_9_10_up r 7 h15)
    (cut9_4_z_up r 7 9 h11)
    (cut9_8_z_up r 7 4 h14)
    (cut9_10_z_up r 7 8)
    (cut9_7_z_10p r 7)

theorem seed28339 (r : Model) : Yes (asgn r) (seeds 28339) :=
  moveClause r 28339 (sparseMask 0x50f05db06f90790090f097d09c209d00b6b32bf32e732e933ff341136e136f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7334 r) rfl
  let h6 := neg h (eq7324 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6816 r) rfl
  let h10 := neg h (eq6815 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq751 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1250 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 10 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_6_us r 4 h11)
    (cut4_10_6_8s r h6)
    (cut4_9_6_10s r h5)
    (cut4_6_z_9s r 6 h10)
    (cut8_4_z_us r 4 6 h12)
    (cut8_10_z_up r 4 8 h15)
    (cut8_9_z_10p r 4)
    (cut8_6_z_9p r 4 h13)
    (cut10_4_z_up r 8 6)
    (cut10_8_z_up r 8 4)
    (cut10_9_z_up r 8 10)
    (cut10_6_z_up r 8 9)
    (cut9_4_10_up r 6)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)
    (cut9_6_10_up r 9)
    (cut6_4_9_us r 6 h9)
    (cut6_8_9_us r 4 h8)
    (cut6_10_9_8p r h14)
    (cut6_9_z_10s r 9 h7)

theorem seed28340 (r : Model) : Yes (asgn r) (seeds 28340) :=
  moveClause r 28340 (sparseMask 0x51505db07c1084a08ee090f0966097d09d00b6b32cd32eb32ed37cd37e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1463 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7454 r) rfl
  let h6 := neg h (eq7442 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6802 r) rfl
  let h10 := neg h (eq751 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTest r.q 4 8 10 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_8_7_us r 4 h9)
    (cut4_10_7_8s r h6)
    (cut4_9_7_10s r h5)
    (cut4_7_z_9s r 7 h8)
    (cut8_4_z_us r 4 7 h10)
    (cut8_10_z_up r 4 8 h14)
    (cut8_9_z_10p r 4)
    (cut8_7_z_9p r 4 h11)
    (cut10_4_z_up r 8 7)
    (cut10_8_z_up r 8 4)
    (cut10_9_z_up r 8 10)
    (cut10_7_z_up r 8 9)
    (cut9_4_10_up r 7)
    (cut9_8_10_up r 4)
    (cut9_10_z_up r 10 8)
    (cut9_7_10_up r 9)
    (cut7_4_9_us r 7 h7)
    (cut7_8_9_up r 4 h12)
    (cut7_10_9_8p r )
    (cut7_9_z_10p r 9 h13)

theorem seed28341 (r : Model) : Yes (asgn r) (seeds 28341) :=
  moveClause r 28341 (sparseMask 0x1f00ff01c0028102d4059905ec063d068506d009130921095709e10a1d0b71309f30a530d730db30fd310532b533373339) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq6856 r) rfl
  let h6 := neg h (eq6855 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6574 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6553 r) rfl
  let h11 := neg h (eq6551 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 9 0 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h7)
    (cut4_0_5_9s r h5)
    (cut4_1_5_us r 0 h10)
    (cut4_5_z_us r 5 1 h17)
    (cut9_4_z_up r 4 5 h23)
    (cut9_0_z_up r 4 9 h21)
    (cut9_1_z_up r 4 0 h22)
    (cut9_5_z_up r 4 1 h24)
    (cut0_4_9_5s r h6)
    (cut0_9_z_us r 9 4 h16)
    (cut0_1_9_us r 0 h13)
    (cut0_5_9_us r 1 h9)
    (cut1_4_z_5s r 0 h11)
    (cut1_9_z_us r 0 4 h15)
    (cut1_0_z_9s r 0 h12)
    (cut1_5_z_us r 0 1 h18)
    (cut5_4_z_us r 1 5 h19)
    (cut5_9_z_us r 1 4 h14)
    (cut5_0_z_9s r 1 h8)
    (cut5_1_z_us r 1 0 h20)

theorem seed28342 (r : Model) : Yes (asgn r) (seeds 28342) :=
  moveClause r 28342 (sparseMask 0x1f00ff01c0038f03e2059905ec0655068506d00913092f09570a5d0a8b0b7130a130a730d930dd30fd310532b533373339) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq6856 r) rfl
  let h6 := neg h (eq6855 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6574 r) rfl
  let h9 := neg h (eq6570 r) rfl
  let h10 := neg h (eq6554 r) rfl
  let h11 := neg h (eq6552 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 9 0 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h7)
    (cut4_0_5_9s r h5)
    (cut4_2_5_us r 0 h10)
    (cut4_5_z_us r 5 2 h17)
    (cut9_4_z_up r 4 5 h23)
    (cut9_0_z_up r 4 9 h21)
    (cut9_2_z_up r 4 0 h22)
    (cut9_5_z_up r 4 2 h24)
    (cut0_4_9_5s r h6)
    (cut0_9_z_us r 9 4 h16)
    (cut0_2_9_us r 0 h13)
    (cut0_5_9_us r 2 h9)
    (cut2_4_z_5s r 0 h11)
    (cut2_9_z_us r 0 4 h15)
    (cut2_0_z_9s r 0 h12)
    (cut2_5_z_us r 0 2 h18)
    (cut5_4_z_us r 2 5 h19)
    (cut5_9_z_us r 2 4 h14)
    (cut5_0_z_9s r 2 h8)
    (cut5_2_z_us r 2 0 h20)

theorem seed28343 (r : Model) : Yes (asgn r) (seeds 28343) :=
  moveClause r 28343 (sparseMask 0x1f00ff01c0049704ea059905ec066d068506d00913093d09570ac10aed0b7130a330a930fd3105322f323132b533373339) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq6856 r) rfl
  let h6 := neg h (eq6855 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6574 r) rfl
  let h11 := neg h (eq6570 r) rfl
  let h12 := neg h (eq6528 r) rfl
  let h13 := neg h (eq6525 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 9 0 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h7)
    (cut4_0_5_9s r h5)
    (cut4_3_5_us r 0 h8)
    (cut4_5_z_us r 5 3 h17)
    (cut9_4_z_up r 4 5 h23)
    (cut9_0_z_up r 4 9 h21)
    (cut9_3_z_up r 4 0 h22)
    (cut9_5_z_up r 4 3 h24)
    (cut0_4_9_5s r h6)
    (cut0_9_z_us r 9 4 h16)
    (cut0_3_9_us r 0 h13)
    (cut0_5_9_us r 3 h11)
    (cut3_4_z_5s r 0 h9)
    (cut3_9_z_us r 0 4 h15)
    (cut3_0_z_9s r 0 h12)
    (cut3_5_z_us r 0 3 h18)
    (cut5_4_z_us r 3 5 h19)
    (cut5_9_z_us r 3 4 h14)
    (cut5_0_z_9s r 3 h10)
    (cut5_3_z_us r 3 0 h20)

theorem seed28344 (r : Model) : Yes (asgn r) (seeds 28344) :=
  moveClause r 28344 (sparseMask 0x1f010b01aa01c004d904ea05db05ec08b308c508f60913093d096e0ac10b0b0b7130a330a931b7326b326d32df346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6754 r) rfl
  let h9 := neg h (eq6753 r) rfl
  let h10 := neg h (eq6663 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 0 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_8_us r 4 h7)
    (cut4_0_8_9s r h5)
    (cut4_3_8_us r 0 h8)
    (cut4_8_z_us r 8 3 h15)
    (cut9_4_z_up r 4 8 h22)
    (cut9_0_z_up r 4 9 h20)
    (cut9_3_z_up r 4 0 h21)
    (cut9_8_z_up r 4 3 h23)
    (cut0_4_9_8s r h6)
    (cut0_9_z_us r 9 4 h14)
    (cut0_3_9_us r 0 h12)
    (cut0_8_9_us r 3 h10)
    (cut3_4_z_8s r 0 h9)
    (cut3_9_z_us r 0 4 h13)
    (cut3_0_z_9s r 0 h11)
    (cut3_8_z_us r 0 3 h16)
    (cut8_4_z_us r 3 8 h17)
    (cut8_9_z_up r 3 4 h24)
    (cut8_0_z_9p r 3 h19)
    (cut8_3_z_us r 3 0 h18)

theorem seed28345 (r : Model) : Yes (asgn r) (seeds 28345) :=
  moveClause r 28345 (sparseMask 0x1f011301c004ea0913093d09a909b50ac10b150b7130a330a931f5329b329d330134933495) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7030 r) rfl
  let h6 := neg h (eq7029 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6694 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 4 9 0 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h7)
    (cut4_0_10_9s r h5)
    (cut4_3_10_us r 0 h8)
    (cut4_10_z_us r 10 3 h13)
    (cut9_4_z_10p r 4)
    (cut9_0_z_up r 4 9 h17)
    (cut9_3_z_up r 4 0 h18)
    (cut9_10_z_up r 4 3)
    (cut0_4_9_10s r h6)
    (cut0_9_z_us r 9 4 h16)
    (cut0_3_9_us r 0 h12)
    (cut0_10_9_us r 3 h10)
    (cut3_4_z_10s r 0 h9)
    (cut3_9_z_us r 0 4 h15)
    (cut3_0_z_9s r 0 h11)
    (cut3_10_z_us r 0 3 h14)
    (cut10_4_z_up r 3 10)
    (cut10_9_z_up r 3 4)
    (cut10_0_z_up r 3 9)
    (cut10_3_z_up r 3 0)

theorem seed28346 (r : Model) : Yes (asgn r) (seeds 28346) :=
  moveClause r 28346 (sparseMask 0x1f010b01aa01c005db05ec06c106d0086508d508f609130957096e0b710b8130fd310532b332d332d532df336d346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6882 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6806 r) rfl
  let h10 := neg h (eq6805 r) rfl
  let h11 := neg h (eq6789 r) rfl
  let h12 := neg h (eq6574 r) rfl
  let h13 := neg h (eq6570 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 0 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_8_us r 4 h8)
    (cut4_0_8_9s r h5)
    (cut4_5_8_us r 0 h10)
    (cut4_8_z_5s r 8 h11)
    (cut9_4_z_up r 4 8 h21)
    (cut9_0_z_up r 4 9 h20)
    (cut9_5_z_up r 4 0 h22)
    (cut9_8_z_up r 4 5 h23)
    (cut0_4_9_8s r h6)
    (cut0_9_z_us r 9 4 h15)
    (cut0_5_9_us r 0 h13)
    (cut0_8_9_5s r h7)
    (cut5_4_z_8s r 0 h9)
    (cut5_9_z_us r 0 4 h14)
    (cut5_0_z_9s r 0 h12)
    (cut5_8_z_us r 0 5 h16)
    (cut8_4_z_us r 5 8 h18)
    (cut8_9_z_up r 5 4 h24)
    (cut8_0_z_9p r 5 h19)
    (cut8_5_z_us r 5 0 h17)

theorem seed28347 (r : Model) : Yes (asgn r) (seeds 28347) :=
  moveClause r 28347 (sparseMask 0x1f00ff01c005b105ec0609069b06d0076f079e091309610b710bc7313d314532af32b532b932bb33373339334933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6935 r) rfl
  let h6 := neg h (eq6934 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6856 r) rfl
  let h9 := neg h (eq6855 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6787 r) rfl
  let h14 := neg h (eq6606 r) rfl
  let h15 := neg h (eq6602 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1163 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 4 9 0 6 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h12)
    (cut4_0_5_9s r h8)
    (cut4_6_5_us r 0 h13)
    (cut4_5_z_6s r 5 h11)
    (cut9_4_z_up r 4 5 h22)
    (cut9_0_z_up r 4 9 h21)
    (cut9_6_z_up r 4 0 h24)
    (cut9_5_z_up r 4 6 h23)
    (cut0_4_9_5s r h9)
    (cut0_9_z_us r 9 4 h17)
    (cut0_6_9_us r 0 h15)
    (cut0_5_9_6s r h6)
    (cut6_4_z_us r 0 5 h20)
    (cut6_9_z_us r 0 4 h16)
    (cut6_0_z_9s r 0 h14)
    (cut6_5_z_us r 0 6 h19)
    (cut5_4_6_us r 5 h10)
    (cut5_9_6_us r 4 h7)
    (cut5_0_6_9s r h5)
    (cut5_6_z_us r 6 0 h18)

theorem seed28348 (r : Model) : Yes (asgn r) (seeds 28348) :=
  moveClause r 28348 (sparseMask 0x1f010b01aa01c005db05ec0791079e086908e308f609130961096e0b710bc7313d314532bf32d732d932df33ef346b346d) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7010 r) rfl
  let h6 := neg h (eq7009 r) rfl
  let h7 := neg h (eq6947 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6795 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 0 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_8_us r 4 h8)
    (cut4_0_8_9s r h5)
    (cut4_6_8_us r 0 h10)
    (cut4_8_z_6s r 8 h11)
    (cut9_4_z_up r 4 8 h21)
    (cut9_0_z_up r 4 9 h20)
    (cut9_6_z_up r 4 0 h22)
    (cut9_8_z_up r 4 6 h23)
    (cut0_4_9_8s r h6)
    (cut0_9_z_us r 9 4 h15)
    (cut0_6_9_us r 0 h13)
    (cut0_8_9_6s r h7)
    (cut6_4_z_8s r 0 h9)
    (cut6_9_z_us r 0 4 h14)
    (cut6_0_z_9s r 0 h12)
    (cut6_8_z_us r 0 6 h16)
    (cut8_4_z_us r 6 8 h18)
    (cut8_9_z_up r 6 4 h24)
    (cut8_0_z_9p r 6 h19)
    (cut8_6_z_us r 6 0 h17)

theorem seed28349 (r : Model) : Yes (asgn r) (seeds 28349) :=
  moveClause r 28349 (sparseMask 0x1f011301c0079e09130961097509c70b710bc7313d314532c332f732f93301340f34933495) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7030 r) rfl
  let h6 := neg h (eq7029 r) rfl
  let h7 := neg h (eq6963 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 4 9 0 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h8)
    (cut4_0_10_9s r h5)
    (cut4_6_10_us r 0 h10)
    (cut4_10_z_6s r 10 h11)
    (cut9_4_z_10p r 4)
    (cut9_0_z_up r 4 9 h17)
    (cut9_6_z_up r 4 0 h18)
    (cut9_10_z_up r 4 6)
    (cut0_4_9_10s r h6)
    (cut0_9_z_us r 9 4 h16)
    (cut0_6_9_us r 0 h13)
    (cut0_10_9_6s r h7)
    (cut6_4_z_10s r 0 h9)
    (cut6_9_z_us r 0 4 h15)
    (cut6_0_z_9s r 0 h12)
    (cut6_10_z_us r 0 6 h14)
    (cut10_4_z_up r 6 10)
    (cut10_9_z_up r 6 4)
    (cut10_0_z_up r 6 9)
    (cut10_6_z_up r 6 0)

theorem seed28350 (r : Model) : Yes (asgn r) (seeds 28350) :=
  moveClause r 28350 (sparseMask 0x1f00ff01c005c705ec060f06af06d0082d0856091309690b710c0b317b318332b132b532c532c733373339335b343b343d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6986 r) rfl
  let h6 := neg h (eq6985 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6856 r) rfl
  let h9 := neg h (eq6855 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq6637 r) rfl
  let h15 := neg h (eq6633 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1163 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 9 0 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h12)
    (cut4_0_5_9s r h8)
    (cut4_7_5_us r 0 h13)
    (cut4_5_z_7s r 5 h11)
    (cut9_4_z_up r 4 5 h22)
    (cut9_0_z_up r 4 9 h21)
    (cut9_7_z_up r 4 0 h24)
    (cut9_5_z_up r 4 7 h23)
    (cut0_4_9_5s r h9)
    (cut0_9_z_us r 9 4 h17)
    (cut0_7_9_us r 0 h15)
    (cut0_5_9_7s r h6)
    (cut7_4_z_us r 0 5 h20)
    (cut7_9_z_us r 0 4 h16)
    (cut7_0_z_9s r 0 h14)
    (cut7_5_z_us r 0 7 h19)
    (cut5_4_7_us r 5 h10)
    (cut5_9_7_us r 4 h7)
    (cut5_0_7_9s r h5)
    (cut5_7_z_us r 7 0 h18)

theorem seed28351 (r : Model) : Yes (asgn r) (seeds 28351) :=
  moveClause r 28351 (sparseMask 0x1f010301c005c705ec06ed0781079e083d0856091309690b710c0b317b318332bd32c132c932cb33c533c733e334473449) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6992 r) rfl
  let h6 := neg h (eq6991 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6927 r) rfl
  let h9 := neg h (eq6926 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq6637 r) rfl
  let h15 := neg h (eq6633 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1163 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 9 0 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_6_us r 4 h12)
    (cut4_0_6_9s r h8)
    (cut4_7_6_us r 0 h13)
    (cut4_6_z_7s r 6 h11)
    (cut9_4_z_up r 4 6 h22)
    (cut9_0_z_up r 4 9 h21)
    (cut9_7_z_up r 4 0 h24)
    (cut9_6_z_up r 4 7 h23)
    (cut0_4_9_6s r h9)
    (cut0_9_z_us r 9 4 h17)
    (cut0_7_9_us r 0 h15)
    (cut0_6_9_7s r h6)
    (cut7_4_z_us r 0 6 h20)
    (cut7_9_z_us r 0 4 h16)
    (cut7_0_z_9s r 0 h14)
    (cut7_6_z_us r 0 7 h19)
    (cut6_4_7_us r 6 h10)
    (cut6_9_7_us r 4 h7)
    (cut6_0_7_9s r h5)
    (cut6_7_z_us r 7 0 h18)

theorem seed28352 (r : Model) : Yes (asgn r) (seeds 28352) :=
  moveClause r 28352 (sparseMask 0x1f00ff01aa01c005db05ec061506c106d008d508f60913096e0b710c4d31b732b332b532d332d533373339336f34733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6856 r) rfl
  let h9 := neg h (eq6855 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6663 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 0 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h12)
    (cut4_0_5_9s r h8)
    (cut4_8_5_us r 0 h13)
    (cut4_5_z_8s r 5 h11)
    (cut9_4_z_up r 4 5 h21)
    (cut9_0_z_up r 4 9 h20)
    (cut9_8_z_up r 4 0 h23)
    (cut9_5_z_up r 4 8 h22)
    (cut0_4_9_5s r h9)
    (cut0_9_z_us r 9 4 h15)
    (cut0_8_9_us r 0 h14)
    (cut0_5_9_8s r h6)
    (cut8_4_z_us r 0 5 h18)
    (cut8_9_z_up r 0 4 h24)
    (cut8_0_z_9p r 0 h19)
    (cut8_5_z_us r 0 8 h17)
    (cut5_4_8_us r 5 h10)
    (cut5_9_8_us r 4 h7)
    (cut5_0_8_9s r h5)
    (cut5_8_z_us r 8 0 h16)

theorem seed28353 (r : Model) : Yes (asgn r) (seeds 28353) :=
  moveClause r 28353 (sparseMask 0x1f010301aa01c005db05ec06f30791079e08e308f60913096e0b710c4d31b732bf32c132d732d933c533c733f1347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6927 r) rfl
  let h9 := neg h (eq6926 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq6663 r) rfl
  let h15 := neg h (eq1163 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 0 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_6_us r 4 h12)
    (cut4_0_6_9s r h8)
    (cut4_8_6_us r 0 h13)
    (cut4_6_z_8s r 6 h11)
    (cut9_4_z_up r 4 6 h21)
    (cut9_0_z_up r 4 9 h20)
    (cut9_8_z_up r 4 0 h23)
    (cut9_6_z_up r 4 8 h22)
    (cut0_4_9_6s r h9)
    (cut0_9_z_us r 9 4 h15)
    (cut0_8_9_us r 0 h14)
    (cut0_6_9_8s r h6)
    (cut8_4_z_us r 0 6 h18)
    (cut8_9_z_up r 0 4 h24)
    (cut8_0_z_9p r 0 h19)
    (cut8_6_z_us r 0 8 h17)
    (cut6_4_8_us r 6 h10)
    (cut6_9_8_us r 4 h7)
    (cut6_0_8_9s r h5)
    (cut6_8_z_us r 8 0 h16)

theorem seed28354 (r : Model) : Yes (asgn r) (seeds 28354) :=
  moveClause r 28354 (sparseMask 0x1f0107018e01aa01c005db05ec07bb084b085608ef08f609130968096e0b710c4d31b732cd32cf32db32dd342f34313483) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6980 r) rfl
  let h7 := neg h (eq6979 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6803 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6663 r) rfl
  let h13 := neg h (eq1163 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 0 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_7_us r 4 h10)
    (cut4_0_7_9s r h6)
    (cut4_8_7_us r 0 h11)
    (cut4_7_z_8s r 7 h9)
    (cut9_4_z_up r 4 7 h20)
    (cut9_0_z_up r 4 9 h19)
    (cut9_8_z_up r 4 0 h22)
    (cut9_7_z_up r 4 8 h21)
    (cut0_4_9_7s r h7)
    (cut0_9_z_us r 9 4 h13)
    (cut0_8_9_us r 0 h12)
    (cut0_7_9_8s r h5)
    (cut8_4_z_us r 0 7 h16)
    (cut8_9_z_up r 0 4 h24)
    (cut8_0_z_9p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut7_4_8_us r 7 h8)
    (cut7_9_8_up r 4 h23)
    (cut7_0_8_9p r h17)
    (cut7_8_z_us r 8 0 h14)

theorem seed28355 (r : Model) : Yes (asgn r) (seeds 28355) :=
  moveClause r 28355 (sparseMask 0x5500ff014501c002d4059905ec0625068506d00913092109570a4f0b710b81309f30a530b730b931d731db32b535233525) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7102 r) rfl
  let h6 := neg h (eq7101 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6681 r) rfl
  let h9 := neg h (eq6679 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 9 1 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h7)
    (cut4_1_5_9s r h5)
    (cut4_0_5_us r 1 h10)
    (cut4_5_z_us r 5 0 h17)
    (cut9_4_z_up r 4 5 h23)
    (cut9_1_z_up r 4 9 h22)
    (cut9_0_z_up r 4 1 h21)
    (cut9_5_z_up r 4 0 h24)
    (cut1_4_9_5s r h6)
    (cut1_9_z_us r 9 4 h15)
    (cut1_0_9_us r 1 h12)
    (cut1_5_9_us r 0 h9)
    (cut0_4_z_5s r 1 h11)
    (cut0_9_z_us r 1 4 h16)
    (cut0_1_z_9s r 1 h13)
    (cut0_5_z_us r 1 0 h18)
    (cut5_4_z_us r 0 5 h19)
    (cut5_9_z_us r 0 4 h14)
    (cut5_1_z_9s r 0 h8)
    (cut5_0_z_us r 0 1 h20)

theorem seed28356 (r : Model) : Yes (asgn r) (seeds 28356) :=
  moveClause r 28356 (sparseMask 0x550103016d01c002d405b105ec0703075b079e0913092109610a4f0b710bc7309f30a530bb30bd31df31e332c1362b362d) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7234 r) rfl
  let h6 := neg h (eq7233 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6685 r) rfl
  let h9 := neg h (eq6683 r) rfl
  let h10 := neg h (eq6538 r) rfl
  let h11 := neg h (eq6537 r) rfl
  let h12 := neg h (eq6526 r) rfl
  let h13 := neg h (eq6523 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 4 9 1 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_6_us r 4 h7)
    (cut4_1_6_9s r h5)
    (cut4_0_6_us r 1 h10)
    (cut4_6_z_us r 6 0 h17)
    (cut9_4_z_up r 4 6 h23)
    (cut9_1_z_up r 4 9 h22)
    (cut9_0_z_up r 4 1 h21)
    (cut9_6_z_up r 4 0 h24)
    (cut1_4_9_6s r h6)
    (cut1_9_z_us r 9 4 h15)
    (cut1_0_9_us r 1 h12)
    (cut1_6_9_us r 0 h9)
    (cut0_4_z_6s r 1 h11)
    (cut0_9_z_us r 1 4 h16)
    (cut0_1_z_9s r 1 h13)
    (cut0_6_z_us r 1 0 h18)
    (cut6_4_z_us r 0 6 h19)
    (cut6_9_z_us r 0 4 h14)
    (cut6_1_z_9s r 0 h8)
    (cut6_0_z_us r 0 1 h20)

theorem seed28357 (r : Model) : Yes (asgn r) (seeds 28357) :=
  moveClause r 28357 (sparseMask 0x5500ff02d4038f03e2059905ec0655068506d00921092f095709e30a8b0b7130d930dd31d731db327f328132b535233525) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7102 r) rfl
  let h6 := neg h (eq7101 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 9 1 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h7)
    (cut4_1_5_9s r h5)
    (cut4_2_5_us r 1 h12)
    (cut4_5_z_us r 5 2 h17)
    (cut9_4_z_up r 4 5 h23)
    (cut9_1_z_up r 4 9 h21)
    (cut9_2_z_up r 4 1 h22)
    (cut9_5_z_up r 4 2 h24)
    (cut1_4_9_5s r h6)
    (cut1_9_z_us r 9 4 h16)
    (cut1_2_9_us r 1 h9)
    (cut1_5_9_us r 2 h11)
    (cut2_4_z_5s r 1 h13)
    (cut2_9_z_us r 1 4 h15)
    (cut2_1_z_9s r 1 h8)
    (cut2_5_z_us r 1 2 h18)
    (cut5_4_z_us r 2 5 h19)
    (cut5_9_z_us r 2 4 h14)
    (cut5_1_z_9s r 2 h10)
    (cut5_2_z_us r 2 1 h20)

theorem seed28358 (r : Model) : Yes (asgn r) (seeds 28358) :=
  moveClause r 28358 (sparseMask 0x55010302d403a703e205b105ec072f075b079e0921092f096109e30a970b71311b311f31df31e3327f328132c1362b362d) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7234 r) rfl
  let h6 := neg h (eq7233 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 4 9 1 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_6_us r 4 h7)
    (cut4_1_6_9s r h5)
    (cut4_2_6_us r 1 h12)
    (cut4_6_z_us r 6 2 h17)
    (cut9_4_z_up r 4 6 h23)
    (cut9_1_z_up r 4 9 h21)
    (cut9_2_z_up r 4 1 h22)
    (cut9_6_z_up r 4 2 h24)
    (cut1_4_9_6s r h6)
    (cut1_9_z_us r 9 4 h16)
    (cut1_2_9_us r 1 h9)
    (cut1_6_9_us r 2 h11)
    (cut2_4_z_6s r 1 h13)
    (cut2_9_z_us r 1 4 h15)
    (cut2_1_z_9s r 1 h8)
    (cut2_6_z_us r 1 2 h18)
    (cut6_4_z_us r 2 6 h19)
    (cut6_9_z_us r 2 4 h14)
    (cut6_1_z_9s r 2 h10)
    (cut6_2_z_us r 2 1 h20)

theorem seed28359 (r : Model) : Yes (asgn r) (seeds 28359) :=
  moveClause r 28359 (sparseMask 0x55011302d403e20921092f099d09b509e30ab30b7131f732053209327f3281330138a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6704 r) rfl
  let h11 := neg h (eq6702 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1232 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTestAlt r.q 4 9 1 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h7)
    (cut4_1_10_9s r h5)
    (cut4_2_10_us r 1 h10)
    (cut4_10_z_us r 10 2 h13)
    (cut9_4_z_10p r 4)
    (cut9_1_z_up r 4 9 h17)
    (cut9_2_z_up r 4 1 h18)
    (cut9_10_z_up r 4 2)
    (cut1_4_9_10s r h6)
    (cut1_9_z_us r 9 4 h16)
    (cut1_2_9_us r 1 h9)
    (cut1_10_9_us r 2 h12)
    (cut2_4_z_10s r 1 h11)
    (cut2_9_z_us r 1 4 h15)
    (cut2_1_z_9s r 1 h8)
    (cut2_10_z_us r 1 2 h14)
    (cut10_4_z_up r 2 10)
    (cut10_9_z_up r 2 4)
    (cut10_1_z_up r 2 9)
    (cut10_2_z_up r 2 1)

theorem seed28360 (r : Model) : Yes (asgn r) (seeds 28360) :=
  moveClause r 28360 (sparseMask 0x5500ff02d4049704ea059905ec066d068506d00921093d095709f90aed0b7131c731cb31d731db322f323132b535233525) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7102 r) rfl
  let h6 := neg h (eq7101 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 9 1 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h7)
    (cut4_1_5_9s r h5)
    (cut4_3_5_us r 1 h8)
    (cut4_5_z_us r 5 3 h17)
    (cut9_4_z_up r 4 5 h23)
    (cut9_1_z_up r 4 9 h21)
    (cut9_3_z_up r 4 1 h22)
    (cut9_5_z_up r 4 3 h24)
    (cut1_4_9_5s r h6)
    (cut1_9_z_us r 9 4 h16)
    (cut1_3_9_us r 1 h13)
    (cut1_5_9_us r 3 h11)
    (cut3_4_z_5s r 1 h9)
    (cut3_9_z_us r 1 4 h15)
    (cut3_1_z_9s r 1 h12)
    (cut3_5_z_us r 1 3 h18)
    (cut5_4_z_us r 3 5 h19)
    (cut5_9_z_us r 3 4 h14)
    (cut5_1_z_9s r 3 h10)
    (cut5_3_z_us r 3 1 h20)

theorem seed28361 (r : Model) : Yes (asgn r) (seeds 28361) :=
  moveClause r 28361 (sparseMask 0x55010302d404af04ea05b105ec0745075b079e0921093d096109f90af90b7131c731cb31df31e33241324332c1362b362d) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7234 r) rfl
  let h6 := neg h (eq7233 r) rfl
  let h7 := neg h (eq6796 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 4 9 1 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_6_us r 4 h7)
    (cut4_1_6_9s r h5)
    (cut4_3_6_us r 1 h8)
    (cut4_6_z_us r 6 3 h17)
    (cut9_4_z_up r 4 6 h23)
    (cut9_1_z_up r 4 9 h21)
    (cut9_3_z_up r 4 1 h22)
    (cut9_6_z_up r 4 3 h24)
    (cut1_4_9_6s r h6)
    (cut1_9_z_us r 9 4 h16)
    (cut1_3_9_us r 1 h13)
    (cut1_6_9_us r 3 h11)
    (cut3_4_z_6s r 1 h9)
    (cut3_9_z_us r 1 4 h15)
    (cut3_1_z_9s r 1 h12)
    (cut3_6_z_us r 1 3 h18)
    (cut6_4_z_us r 3 6 h19)
    (cut6_9_z_us r 3 4 h14)
    (cut6_1_z_9s r 3 h10)
    (cut6_3_z_us r 3 1 h20)

theorem seed28362 (r : Model) : Yes (asgn r) (seeds 28362) :=
  moveClause r 28362 (sparseMask 0x5500ff02d405b105ec0609069b06d0076f079e092109610a2b0b7131df31e332af32b532b932bb334935233525362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7236 r) rfl
  let h6 := neg h (eq7235 r) rfl
  let h7 := neg h (eq7102 r) rfl
  let h8 := neg h (eq7101 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6787 r) rfl
  let h14 := neg h (eq6685 r) rfl
  let h15 := neg h (eq6683 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 4 9 1 6 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h12)
    (cut4_1_5_9s r h7)
    (cut4_6_5_us r 1 h13)
    (cut4_5_z_6s r 5 h11)
    (cut9_4_z_up r 4 5 h22)
    (cut9_1_z_up r 4 9 h21)
    (cut9_6_z_up r 4 1 h24)
    (cut9_5_z_up r 4 6 h23)
    (cut1_4_9_5s r h8)
    (cut1_9_z_us r 9 4 h17)
    (cut1_6_9_us r 1 h15)
    (cut1_5_9_6s r h6)
    (cut6_4_z_us r 1 5 h20)
    (cut6_9_z_us r 1 4 h16)
    (cut6_1_z_9s r 1 h14)
    (cut6_5_z_us r 1 6 h19)
    (cut5_4_6_us r 5 h10)
    (cut5_9_6_us r 4 h9)
    (cut5_1_6_9s r h5)
    (cut5_6_z_us r 6 1 h18)

theorem seed28363 (r : Model) : Yes (asgn r) (seeds 28363) :=
  moveClause r 28363 (sparseMask 0x5500ff02d405c705ec060f06af06d0082d0856092109690a370b7131e731eb32b132b532c532c7335b3523352537333735) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7366 r) rfl
  let h6 := neg h (eq7365 r) rfl
  let h7 := neg h (eq7102 r) rfl
  let h8 := neg h (eq7101 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq6689 r) rfl
  let h15 := neg h (eq6687 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 9 1 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h12)
    (cut4_1_5_9s r h7)
    (cut4_7_5_us r 1 h13)
    (cut4_5_z_7s r 5 h11)
    (cut9_4_z_up r 4 5 h22)
    (cut9_1_z_up r 4 9 h21)
    (cut9_7_z_up r 4 1 h24)
    (cut9_5_z_up r 4 7 h23)
    (cut1_4_9_5s r h8)
    (cut1_9_z_us r 9 4 h17)
    (cut1_7_9_us r 1 h15)
    (cut1_5_9_7s r h6)
    (cut7_4_z_us r 1 5 h20)
    (cut7_9_z_us r 1 4 h16)
    (cut7_1_z_9s r 1 h14)
    (cut7_5_z_us r 1 7 h19)
    (cut5_4_7_us r 5 h10)
    (cut5_9_7_us r 4 h9)
    (cut5_1_7_9s r h5)
    (cut5_7_z_us r 7 1 h18)

theorem seed28364 (r : Model) : Yes (asgn r) (seeds 28364) :=
  moveClause r 28364 (sparseMask 0x55010302d405c705ec06ed0781079e083d0856092109690a370b7131e731eb32bd32c132c932cb33e3362b362d37373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq7234 r) rfl
  let h8 := neg h (eq7233 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq6689 r) rfl
  let h15 := neg h (eq6687 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 9 1 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_6_us r 4 h12)
    (cut4_1_6_9s r h7)
    (cut4_7_6_us r 1 h13)
    (cut4_6_z_7s r 6 h11)
    (cut9_4_z_up r 4 6 h22)
    (cut9_1_z_up r 4 9 h21)
    (cut9_7_z_up r 4 1 h24)
    (cut9_6_z_up r 4 7 h23)
    (cut1_4_9_6s r h8)
    (cut1_9_z_us r 9 4 h17)
    (cut1_7_9_us r 1 h15)
    (cut1_6_9_7s r h6)
    (cut7_4_z_us r 1 6 h20)
    (cut7_9_z_us r 1 4 h16)
    (cut7_1_z_9s r 1 h14)
    (cut7_6_z_us r 1 7 h19)
    (cut6_4_7_us r 6 h10)
    (cut6_9_7_us r 4 h9)
    (cut6_1_7_9s r h5)
    (cut6_7_z_us r 7 1 h18)

theorem seed28365 (r : Model) : Yes (asgn r) (seeds 28365) :=
  moveClause r 28365 (sparseMask 0x55011302d4085609210969097909cd0a370b7131e731eb32d132fb32fd3301373d38a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7370 r) rfl
  let h8 := neg h (eq6828 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 9 1 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h8)
    (cut4_1_10_9s r h5)
    (cut4_7_10_us r 1 h10)
    (cut4_10_z_7s r 10 h11)
    (cut9_4_z_10p r 4)
    (cut9_1_z_up r 4 9 h17)
    (cut9_7_z_up r 4 1 h18)
    (cut9_10_z_up r 4 7)
    (cut1_4_9_10s r h6)
    (cut1_9_z_us r 9 4 h16)
    (cut1_7_9_us r 1 h13)
    (cut1_10_9_7s r h7)
    (cut7_4_z_10s r 1 h9)
    (cut7_9_z_us r 1 4 h15)
    (cut7_1_z_9s r 1 h12)
    (cut7_10_z_us r 1 7 h14)
    (cut10_4_z_up r 7 10)
    (cut10_9_z_up r 7 4)
    (cut10_1_z_up r 7 9)
    (cut10_7_z_up r 7 1)

theorem seed28366 (r : Model) : Yes (asgn r) (seeds 28366) :=
  moveClause r 28366 (sparseMask 0x5500ff02c202d405db05ec061506c106d008d508f60921096e0a410b7131ef32b332b532d332d5336f35233525380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7474 r) rfl
  let h6 := neg h (eq7473 r) rfl
  let h7 := neg h (eq7102 r) rfl
  let h8 := neg h (eq7101 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6691 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 1 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h12)
    (cut4_1_5_9s r h7)
    (cut4_8_5_us r 1 h13)
    (cut4_5_z_8s r 5 h11)
    (cut9_4_z_up r 4 5 h21)
    (cut9_1_z_up r 4 9 h20)
    (cut9_8_z_up r 4 1 h23)
    (cut9_5_z_up r 4 8 h22)
    (cut1_4_9_5s r h8)
    (cut1_9_z_us r 9 4 h15)
    (cut1_8_9_us r 1 h14)
    (cut1_5_9_8s r h6)
    (cut8_4_z_us r 1 5 h18)
    (cut8_9_z_up r 1 4 h24)
    (cut8_1_z_9p r 1 h19)
    (cut8_5_z_us r 1 8 h17)
    (cut5_4_8_us r 5 h10)
    (cut5_9_8_us r 4 h9)
    (cut5_1_8_9s r h5)
    (cut5_8_z_us r 8 1 h16)

theorem seed28367 (r : Model) : Yes (asgn r) (seeds 28367) :=
  moveClause r 28367 (sparseMask 0x5500ff02d405ec0621092109bf0a4d0b7131f732b532b732f332f5339b3523352538ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq7102 r) rfl
  let h8 := neg h (eq7101 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 4 9 1 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h13)
    (cut4_1_5_9s r h7)
    (cut4_10_5_us r 1 h12)
    (cut4_5_z_10s r 5 h11)
    (cut9_4_z_up r 4 5 h18)
    (cut9_1_z_up r 4 9 h17)
    (cut9_10_z_up r 4 1)
    (cut9_5_z_10p r 4)
    (cut1_4_9_5s r h8)
    (cut1_9_z_us r 9 4 h16)
    (cut1_10_9_us r 1 h14)
    (cut1_5_9_10s r h6)
    (cut10_4_z_up r 1 5)
    (cut10_9_z_up r 1 4)
    (cut10_1_z_up r 1 9)
    (cut10_5_z_up r 1 10)
    (cut5_4_10_us r 5 h10)
    (cut5_9_10_us r 4 h9)
    (cut5_1_10_9s r h5)
    (cut5_10_z_us r 10 1 h15)

theorem seed28368 (r : Model) : Yes (asgn r) (seeds 28368) :=
  moveClause r 28368 (sparseMask 0x9b00ff014501c003e2059905ec0625068506d00913092f095709d10b710b8130a130a730b730b931d931dd32b535773579) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7144 r) rfl
  let h6 := neg h (eq7143 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6682 r) rfl
  let h9 := neg h (eq6680 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq164 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 9 2 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h7)
    (cut4_2_5_9s r h5)
    (cut4_0_5_us r 2 h10)
    (cut4_5_z_us r 5 0 h17)
    (cut9_4_z_up r 4 5 h23)
    (cut9_2_z_up r 4 9 h22)
    (cut9_0_z_up r 4 2 h21)
    (cut9_5_z_up r 4 0 h24)
    (cut2_4_9_5s r h6)
    (cut2_9_z_us r 9 4 h15)
    (cut2_0_9_us r 2 h12)
    (cut2_5_9_us r 0 h9)
    (cut0_4_z_5s r 2 h11)
    (cut0_9_z_us r 2 4 h16)
    (cut0_2_z_9s r 2 h13)
    (cut0_5_z_us r 2 0 h18)
    (cut5_4_z_us r 0 5 h19)
    (cut5_9_z_us r 0 4 h14)
    (cut5_2_z_9s r 0 h8)
    (cut5_0_z_us r 0 2 h20)

theorem seed28369 (r : Model) : Yes (asgn r) (seeds 28369) :=
  moveClause r 28369 (sparseMask 0x9b0107018f01c003e205c705ec07cb081b08560913092f096909d10b710c0b30a130a730bf30c131e931ed32cf376f3771) (by decide +kernel) fun h =>
  let h0 := neg h (eq133 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7396 r) rfl
  let h6 := neg h (eq7395 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6540 r) rfl
  let h11 := neg h (eq6539 r) rfl
  let h12 := neg h (eq6527 r) rfl
  let h13 := neg h (eq6524 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 9 2 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_7_us r 4 h7)
    (cut4_2_7_9s r h5)
    (cut4_0_7_us r 2 h10)
    (cut4_7_z_us r 7 0 h17)
    (cut9_4_z_up r 4 7 h23)
    (cut9_2_z_up r 4 9 h22)
    (cut9_0_z_up r 4 2 h21)
    (cut9_7_z_up r 4 0 h24)
    (cut2_4_9_7s r h6)
    (cut2_9_z_us r 9 4 h15)
    (cut2_0_9_us r 2 h12)
    (cut2_7_9_us r 0 h9)
    (cut0_4_z_7s r 2 h11)
    (cut0_9_z_us r 2 4 h16)
    (cut0_2_z_9s r 2 h13)
    (cut0_7_z_us r 2 0 h18)
    (cut7_4_z_us r 0 7 h19)
    (cut7_9_z_us r 0 4 h14)
    (cut7_2_z_9s r 0 h8)
    (cut7_0_z_us r 0 2 h20)

theorem seed28370 (r : Model) : Yes (asgn r) (seeds 28370) :=
  moveClause r 28370 (sparseMask 0x9b00ff028102d403e2059905ec063d068506d00921092f09570a1d0a5f0b7130d730db31d931dd327f328132b535773579) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7144 r) rfl
  let h6 := neg h (eq7143 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 9 2 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h7)
    (cut4_2_5_9s r h5)
    (cut4_1_5_us r 2 h12)
    (cut4_5_z_us r 5 1 h17)
    (cut9_4_z_up r 4 5 h23)
    (cut9_2_z_up r 4 9 h22)
    (cut9_1_z_up r 4 2 h21)
    (cut9_5_z_up r 4 1 h24)
    (cut2_4_9_5s r h6)
    (cut2_9_z_us r 9 4 h15)
    (cut2_1_9_us r 2 h8)
    (cut2_5_9_us r 1 h11)
    (cut1_4_z_5s r 2 h13)
    (cut1_9_z_us r 2 4 h16)
    (cut1_2_z_9s r 2 h9)
    (cut1_5_z_us r 2 1 h18)
    (cut5_4_z_us r 1 5 h19)
    (cut5_9_z_us r 1 4 h14)
    (cut5_2_z_9s r 1 h10)
    (cut5_1_z_us r 1 2 h20)

theorem seed28371 (r : Model) : Yes (asgn r) (seeds 28371) :=
  moveClause r 28371 (sparseMask 0x9b00ff03e2049704ea059905ec066d068506d0092f093d09570a6d0aed0b7131c931cd31d931dd322f323132b535773579) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7144 r) rfl
  let h6 := neg h (eq7143 r) rfl
  let h7 := neg h (eq6790 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6674 r) rfl
  let h13 := neg h (eq6672 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 9 2 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h7)
    (cut4_2_5_9s r h5)
    (cut4_3_5_us r 2 h8)
    (cut4_5_z_us r 5 3 h17)
    (cut9_4_z_up r 4 5 h23)
    (cut9_2_z_up r 4 9 h21)
    (cut9_3_z_up r 4 2 h22)
    (cut9_5_z_up r 4 3 h24)
    (cut2_4_9_5s r h6)
    (cut2_9_z_us r 9 4 h16)
    (cut2_3_9_us r 2 h13)
    (cut2_5_9_us r 3 h11)
    (cut3_4_z_5s r 2 h9)
    (cut3_9_z_us r 2 4 h15)
    (cut3_2_z_9s r 2 h12)
    (cut3_5_z_us r 2 3 h18)
    (cut5_4_z_us r 3 5 h19)
    (cut5_9_z_us r 3 4 h14)
    (cut5_2_z_9s r 3 h10)
    (cut5_3_z_us r 3 2 h20)

theorem seed28372 (r : Model) : Yes (asgn r) (seeds 28372) :=
  moveClause r 28372 (sparseMask 0x9b011303e204ea092f093d09a909b50a6d0b150b7131c931cd31f9329b329d330138bb38bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq139 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7562 r) rfl
  let h6 := neg h (eq7561 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1238 r) rfl
  let h15 := neg h (eq1184 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 4 9 2 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h7)
    (cut4_2_10_9s r h5)
    (cut4_3_10_us r 2 h8)
    (cut4_10_z_us r 10 3 h13)
    (cut9_4_z_10p r 4)
    (cut9_2_z_up r 4 9 h17)
    (cut9_3_z_up r 4 2 h18)
    (cut9_10_z_up r 4 3)
    (cut2_4_9_10s r h6)
    (cut2_9_z_us r 9 4 h16)
    (cut2_3_9_us r 2 h12)
    (cut2_10_9_us r 3 h10)
    (cut3_4_z_10s r 2 h9)
    (cut3_9_z_us r 2 4 h15)
    (cut3_2_z_9s r 2 h11)
    (cut3_10_z_us r 2 3 h14)
    (cut10_4_z_up r 3 10)
    (cut10_9_z_up r 3 4)
    (cut10_2_z_up r 3 9)
    (cut10_3_z_up r 3 2)

theorem seed28373 (r : Model) : Yes (asgn r) (seeds 28373) :=
  moveClause r 28373 (sparseMask 0x9b00ff03e205b105ec0609069b06d0076f079e092f09610a970b7131e131e532af32b532b932bb334935773579367b367d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7274 r) rfl
  let h6 := neg h (eq7273 r) rfl
  let h7 := neg h (eq7144 r) rfl
  let h8 := neg h (eq7143 r) rfl
  let h9 := neg h (eq6864 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6787 r) rfl
  let h14 := neg h (eq6686 r) rfl
  let h15 := neg h (eq6684 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 4 9 2 6 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h12)
    (cut4_2_5_9s r h7)
    (cut4_6_5_us r 2 h13)
    (cut4_5_z_6s r 5 h11)
    (cut9_4_z_up r 4 5 h22)
    (cut9_2_z_up r 4 9 h21)
    (cut9_6_z_up r 4 2 h24)
    (cut9_5_z_up r 4 6 h23)
    (cut2_4_9_5s r h8)
    (cut2_9_z_us r 9 4 h17)
    (cut2_6_9_us r 2 h15)
    (cut2_5_9_6s r h6)
    (cut6_4_z_us r 2 5 h20)
    (cut6_9_z_us r 2 4 h16)
    (cut6_2_z_9s r 2 h14)
    (cut6_5_z_us r 2 6 h19)
    (cut5_4_6_us r 5 h10)
    (cut5_9_6_us r 4 h9)
    (cut5_2_6_9s r h5)
    (cut5_6_z_us r 6 2 h18)

theorem seed28374 (r : Model) : Yes (asgn r) (seeds 28374) :=
  moveClause r 28374 (sparseMask 0x9b00ff03e205c705ec060f06af06d0082d0856092f09690aa10b7131e931ed32b132b532c532c7335b3577357937733775) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7398 r) rfl
  let h6 := neg h (eq7397 r) rfl
  let h7 := neg h (eq7144 r) rfl
  let h8 := neg h (eq7143 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq6690 r) rfl
  let h15 := neg h (eq6688 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 9 2 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h12)
    (cut4_2_5_9s r h7)
    (cut4_7_5_us r 2 h13)
    (cut4_5_z_7s r 5 h11)
    (cut9_4_z_up r 4 5 h22)
    (cut9_2_z_up r 4 9 h21)
    (cut9_7_z_up r 4 2 h24)
    (cut9_5_z_up r 4 7 h23)
    (cut2_4_9_5s r h8)
    (cut2_9_z_us r 9 4 h17)
    (cut2_7_9_us r 2 h15)
    (cut2_5_9_7s r h6)
    (cut7_4_z_us r 2 5 h20)
    (cut7_9_z_us r 2 4 h16)
    (cut7_2_z_9s r 2 h14)
    (cut7_5_z_us r 2 7 h19)
    (cut5_4_7_us r 5 h10)
    (cut5_9_7_us r 4 h9)
    (cut5_2_7_9s r h5)
    (cut5_7_z_us r 7 2 h18)

theorem seed28375 (r : Model) : Yes (asgn r) (seeds 28375) :=
  moveClause r 28375 (sparseMask 0x9b010303e205c705ec06ed0781079e083d0856092f09690aa10b7131e931ed32bd32c132c932cb33e33677367937773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq7272 r) rfl
  let h8 := neg h (eq7271 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq6690 r) rfl
  let h15 := neg h (eq6688 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1177 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 9 2 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_6_us r 4 h12)
    (cut4_2_6_9s r h7)
    (cut4_7_6_us r 2 h13)
    (cut4_6_z_7s r 6 h11)
    (cut9_4_z_up r 4 6 h22)
    (cut9_2_z_up r 4 9 h21)
    (cut9_7_z_up r 4 2 h24)
    (cut9_6_z_up r 4 7 h23)
    (cut2_4_9_6s r h8)
    (cut2_9_z_us r 9 4 h17)
    (cut2_7_9_us r 2 h15)
    (cut2_6_9_7s r h6)
    (cut7_4_z_us r 2 6 h20)
    (cut7_9_z_us r 2 4 h16)
    (cut7_2_z_9s r 2 h14)
    (cut7_6_z_us r 2 7 h19)
    (cut6_4_7_us r 6 h10)
    (cut6_9_7_us r 4 h9)
    (cut6_2_7_9s r h5)
    (cut6_7_z_us r 7 2 h18)

theorem seed28376 (r : Model) : Yes (asgn r) (seeds 28376) :=
  moveClause r 28376 (sparseMask 0x9b00ff03d003e205db05ec061506c106d008d508f6092f096e0aa90b7131f132b332b532d332d5336f3577357938373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq7144 r) rfl
  let h8 := neg h (eq7143 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6692 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq489 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 2 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h12)
    (cut4_2_5_9s r h7)
    (cut4_8_5_us r 2 h13)
    (cut4_5_z_8s r 5 h11)
    (cut9_4_z_up r 4 5 h21)
    (cut9_2_z_up r 4 9 h20)
    (cut9_8_z_up r 4 2 h23)
    (cut9_5_z_up r 4 8 h22)
    (cut2_4_9_5s r h8)
    (cut2_9_z_us r 9 4 h15)
    (cut2_8_9_us r 2 h14)
    (cut2_5_9_8s r h6)
    (cut8_4_z_us r 2 5 h18)
    (cut8_9_z_up r 2 4 h24)
    (cut8_2_z_9p r 2 h19)
    (cut8_5_z_us r 2 8 h17)
    (cut5_4_8_us r 5 h10)
    (cut5_9_8_us r 4 h9)
    (cut5_2_8_9s r h5)
    (cut5_8_z_us r 8 2 h16)

theorem seed28377 (r : Model) : Yes (asgn r) (seeds 28377) :=
  moveClause r 28377 (sparseMask 0x9b00ff03e205ec0621092f09bf0ab30b7131f932b532b732f332f5339b3577357938bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq7144 r) rfl
  let h8 := neg h (eq7143 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6696 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 4 9 2 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h13)
    (cut4_2_5_9s r h7)
    (cut4_10_5_us r 2 h12)
    (cut4_5_z_10s r 5 h11)
    (cut9_4_z_up r 4 5 h18)
    (cut9_2_z_up r 4 9 h17)
    (cut9_10_z_up r 4 2)
    (cut9_5_z_10p r 4)
    (cut2_4_9_5s r h8)
    (cut2_9_z_us r 9 4 h16)
    (cut2_10_9_us r 2 h14)
    (cut2_5_9_10s r h6)
    (cut10_4_z_up r 2 5)
    (cut10_9_z_up r 2 4)
    (cut10_2_z_up r 2 9)
    (cut10_5_z_up r 2 10)
    (cut5_4_10_us r 5 h10)
    (cut5_9_10_us r 4 h9)
    (cut5_2_10_9s r h5)
    (cut5_10_z_us r 10 2 h15)

theorem seed28378 (r : Model) : Yes (asgn r) (seeds 28378) :=
  moveClause r 28378 (sparseMask 0xd5010b01ab01c004d804ea05db05ec087d08c508f60913093d096e09e90b710c4d30a330a930c330c5329332df38573859) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq108 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7512 r) rfl
  let h6 := neg h (eq7511 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6773 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq6528 r) rfl
  let h12 := neg h (eq6525 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq621 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 3 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_8_us r 4 h7)
    (cut4_3_8_9s r h5)
    (cut4_0_8_us r 3 h9)
    (cut4_8_z_us r 8 0 h15)
    (cut9_4_z_up r 4 8 h22)
    (cut9_3_z_up r 4 9 h21)
    (cut9_0_z_up r 4 3 h19)
    (cut9_8_z_up r 4 0 h23)
    (cut3_4_9_8s r h6)
    (cut3_9_z_us r 9 4 h13)
    (cut3_0_9_us r 3 h11)
    (cut3_8_9_us r 0 h8)
    (cut0_4_z_8s r 3 h10)
    (cut0_9_z_us r 3 4 h14)
    (cut0_3_z_9s r 3 h12)
    (cut0_8_z_us r 3 0 h16)
    (cut8_4_z_us r 0 8 h17)
    (cut8_9_z_up r 0 4 h24)
    (cut8_3_z_9p r 0 h20)
    (cut8_0_z_us r 0 3 h18)

theorem seed28379 (r : Model) : Yes (asgn r) (seeds 28379) :=
  moveClause r 28379 (sparseMask 0xd500ff04ea05ec0621093d09bf0b150b71329532b532b732f332f5339b35b735b938cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq108 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7176 r) rfl
  let h8 := neg h (eq7175 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6774 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 4 9 3 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h13)
    (cut4_3_5_9s r h7)
    (cut4_10_5_us r 3 h12)
    (cut4_5_z_10s r 5 h11)
    (cut9_4_z_up r 4 5 h18)
    (cut9_3_z_up r 4 9 h17)
    (cut9_10_z_up r 4 3)
    (cut9_5_z_10p r 4)
    (cut3_4_9_5s r h8)
    (cut3_9_z_us r 9 4 h16)
    (cut3_10_9_us r 3 h14)
    (cut3_5_9_10s r h6)
    (cut10_4_z_up r 3 5)
    (cut10_9_z_up r 3 4)
    (cut10_3_z_up r 3 9)
    (cut10_5_z_up r 3 10)
    (cut5_4_10_us r 5 h10)
    (cut5_9_10_us r 4 h9)
    (cut5_3_10_9s r h5)
    (cut5_10_z_us r 10 3 h15)

theorem seed28380 (r : Model) : Yes (asgn r) (seeds 28380) :=
  moveClause r 28380 (sparseMask 0x527061b06d006e7079e09570961097509c70b7132c332f933013377337935ef370738db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7343 r) rfl
  let h8 := neg h (eq7203 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6828 r) rfl
  let h12 := neg h (eq6824 r) rfl
  let h13 := neg h (eq6797 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 4 9 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h11)
    (cut4_5_10_9s r h6)
    (cut4_6_10_5s r h8)
    (cut4_10_z_6s r 10 h13)
    (cut9_4_z_10p r 4)
    (cut9_5_z_up r 4 9 h17)
    (cut9_6_z_up r 4 5 h18)
    (cut9_10_z_up r 4 6)
    (cut5_4_9_10s r h5)
    (cut5_9_z_us r 9 4 h16)
    (cut5_6_9_us r 5 h10)
    (cut5_10_9_6s r h7)
    (cut6_4_z_10s r 5 h12)
    (cut6_9_z_us r 5 4 h15)
    (cut6_5_z_9s r 5 h9)
    (cut6_10_z_us r 5 6 h14)
    (cut10_4_z_up r 6 10)
    (cut10_9_z_up r 6 4)
    (cut10_5_z_up r 6 9)
    (cut10_6_z_up r 6 5)

theorem seed28381 (r : Model) : Yes (asgn r) (seeds 28381) :=
  moveClause r 28381 (sparseMask 0x527061b06d007b1085609570969097909cd0b7132d132fd3301337d337f35f137f538db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7462 r) rfl
  let h8 := neg h (eq7204 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6828 r) rfl
  let h12 := neg h (eq6826 r) rfl
  let h13 := neg h (eq6804 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 4 9 5 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h11)
    (cut4_5_10_9s r h6)
    (cut4_7_10_5s r h8)
    (cut4_10_z_7s r 10 h13)
    (cut9_4_z_10p r 4)
    (cut9_5_z_up r 4 9 h17)
    (cut9_7_z_up r 4 5 h18)
    (cut9_10_z_up r 4 7)
    (cut5_4_9_10s r h5)
    (cut5_9_z_us r 9 4 h16)
    (cut5_7_9_us r 5 h10)
    (cut5_10_9_7s r h7)
    (cut7_4_z_10s r 5 h12)
    (cut7_9_z_us r 5 4 h15)
    (cut7_5_z_9s r 5 h9)
    (cut7_10_z_us r 5 7 h14)
    (cut10_4_z_up r 7 10)
    (cut10_9_z_up r 7 4)
    (cut10_5_z_up r 7 9)
    (cut10_7_z_up r 7 5)

theorem seed28382 (r : Model) : Yes (asgn r) (seeds 28382) :=
  moveClause r 28382 (sparseMask 0x50f05db05ec061b06c006d006f30791079e086508e308f60957096e0b7132c132d732d9338333f135d136e336e5388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7326 r) rfl
  let h8 := neg h (eq7325 r) rfl
  let h9 := neg h (eq7188 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6893 r) rfl
  let h12 := neg h (eq6808 r) rfl
  let h13 := neg h (eq6807 r) rfl
  let h14 := neg h (eq6796 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 9 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_6_us r 4 h14)
    (cut4_5_6_9s r h8)
    (cut4_8_6_5s r h9)
    (cut4_6_z_8s r 6 h13)
    (cut9_4_z_up r 4 6 h19)
    (cut9_5_z_up r 4 9 h21)
    (cut9_8_z_up r 4 5 h23)
    (cut9_6_z_up r 4 8 h22)
    (cut5_4_9_6s r h7)
    (cut5_9_z_us r 9 4 h15)
    (cut5_8_9_us r 5 h11)
    (cut5_6_9_8s r h6)
    (cut8_4_z_us r 5 6 h18)
    (cut8_9_z_up r 5 4 h24)
    (cut8_5_z_9p r 5 h20)
    (cut8_6_z_us r 5 8 h17)
    (cut6_4_8_us r 6 h12)
    (cut6_9_8_us r 4 h10)
    (cut6_5_8_9s r h5)
    (cut6_8_z_us r 8 5 h16)

theorem seed28383 (r : Model) : Yes (asgn r) (seeds 28383) :=
  moveClause r 28383 (sparseMask 0x50f05ec061b06d006ff0957097109c70b7132c132f732f93387341135d536e336e538e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq783 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7326 r) rfl
  let h8 := neg h (eq7325 r) rfl
  let h9 := neg h (eq7190 r) rfl
  let h10 := neg h (eq6964 r) rfl
  let h11 := neg h (eq6895 r) rfl
  let h12 := neg h (eq6824 r) rfl
  let h13 := neg h (eq6823 r) rfl
  let h14 := neg h (eq6796 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTest r.q 4 9 5 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_6_us r 4 h14)
    (cut4_5_6_9s r h8)
    (cut4_10_6_5s r h9)
    (cut4_6_z_10s r 6 h13)
    (cut9_4_z_up r 4 6 h17)
    (cut9_5_z_up r 4 9 h18)
    (cut9_10_z_up r 4 5)
    (cut9_6_z_10p r 4)
    (cut5_4_9_6s r h7)
    (cut5_9_z_us r 9 4 h16)
    (cut5_10_9_us r 5 h11)
    (cut5_6_9_10s r h6)
    (cut10_4_z_up r 5 6)
    (cut10_9_z_up r 5 4)
    (cut10_5_z_up r 5 9)
    (cut10_6_z_up r 5 10)
    (cut6_4_10_us r 6 h12)
    (cut6_9_10_us r 4 h10)
    (cut6_5_10_9s r h5)
    (cut6_10_z_us r 10 5 h15)

theorem seed28384 (r : Model) : Yes (asgn r) (seeds 28384) :=
  moveClause r 28384 (sparseMask 0x3d00ff016501c0059905ec068506d0079e095709610b710b8130df30e7313d313f314532b532e9332b332d3377337935e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7199 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6850 r) rfl
  let h9 := neg h (eq6849 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6603 r) rfl
  let h14 := neg h (eq6602 r) rfl
  let h15 := neg h (eq6559 r) rfl
  let h16 := neg h (eq6555 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 4 9 6 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h11)
    (cut4_6_5_9s r h5)
    (cut4_0_5_6s r h8)
    (cut4_5_z_us r 5 0 h19)
    (cut9_4_z_up r 4 5 h22)
    (cut9_6_z_up r 4 9 h24)
    (cut9_0_z_up r 4 6 h21)
    (cut9_5_z_up r 4 0 h23)
    (cut6_4_9_us r 5 h10)
    (cut6_9_z_us r 9 4 h17)
    (cut6_0_9_us r 6 h12)
    (cut6_5_9_us r 0 h6)
    (cut0_4_6_5s r h9)
    (cut0_9_6_us r 4 h13)
    (cut0_6_z_9s r 6 h14)
    (cut0_5_6_us r 0 h16)
    (cut5_4_z_us r 0 5 h20)
    (cut5_9_z_us r 0 4 h18)
    (cut5_6_z_9s r 0 h7)
    (cut5_0_z_6s r 0 h15)

theorem seed28385 (r : Model) : Yes (asgn r) (seeds 28385) :=
  moveClause r 28385 (sparseMask 0xff016501e502d4059905ec068506d0079e095709610a1d0b7131213125314131df31e332b532e93377337934e734e935e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7199 r) rfl
  let h6 := neg h (eq7072 r) rfl
  let h7 := neg h (eq7071 r) rfl
  let h8 := neg h (eq6888 r) rfl
  let h9 := neg h (eq6887 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 4 9 6 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h11)
    (cut4_6_5_9s r h5)
    (cut4_1_5_6s r h6)
    (cut4_5_z_us r 5 1 h19)
    (cut9_4_z_up r 4 5 h22)
    (cut9_6_z_up r 4 9 h24)
    (cut9_1_z_up r 4 6 h21)
    (cut9_5_z_up r 4 1 h23)
    (cut6_4_9_us r 5 h10)
    (cut6_9_z_us r 9 4 h17)
    (cut6_1_9_us r 6 h12)
    (cut6_5_9_us r 1 h8)
    (cut1_4_6_5s r h7)
    (cut1_9_6_us r 4 h14)
    (cut1_6_z_9s r 6 h13)
    (cut1_5_6_us r 1 h16)
    (cut5_4_z_us r 1 5 h20)
    (cut5_9_z_us r 1 4 h18)
    (cut5_6_z_9s r 1 h9)
    (cut5_1_z_6s r 1 h15)

theorem seed28386 (r : Model) : Yes (asgn r) (seeds 28386) :=
  moveClause r 28386 (sparseMask 0xff016502f903e2059905ec068506d0079e095709610a8b0b7131233127314331e131e532b532e9337733793547354935e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7199 r) rfl
  let h6 := neg h (eq7120 r) rfl
  let h7 := neg h (eq7119 r) rfl
  let h8 := neg h (eq6888 r) rfl
  let h9 := neg h (eq6887 r) rfl
  let h10 := neg h (eq6816 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 4 9 6 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h11)
    (cut4_6_5_9s r h5)
    (cut4_2_5_6s r h6)
    (cut4_5_z_us r 5 2 h19)
    (cut9_4_z_up r 4 5 h22)
    (cut9_6_z_up r 4 9 h24)
    (cut9_2_z_up r 4 6 h21)
    (cut9_5_z_up r 4 2 h23)
    (cut6_4_9_us r 5 h10)
    (cut6_9_z_us r 9 4 h17)
    (cut6_2_9_us r 6 h12)
    (cut6_5_9_us r 2 h8)
    (cut2_4_6_5s r h7)
    (cut2_9_6_us r 4 h14)
    (cut2_6_z_9s r 6 h13)
    (cut2_5_6_us r 2 h16)
    (cut5_4_z_us r 2 5 h20)
    (cut5_9_z_us r 2 4 h18)
    (cut5_6_z_9s r 2 h9)
    (cut5_2_z_6s r 2 h15)

theorem seed28387 (r : Model) : Yes (asgn r) (seeds 28387) :=
  moveClause r 28387 (sparseMask 0x51505c705ec060906af06d006f9079e07b10856096109690b7132b132cf334133493377337933f933fb36cf36d137d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq7316 r) rfl
  let h8 := neg h (eq7315 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6888 r) rfl
  let h12 := neg h (eq6887 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := neg h (eq6860 r) rfl
  let h15 := neg h (eq6803 r) rfl
  let h16 := neg h (eq6788 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 4 9 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_7_us r 4 h15)
    (cut4_6_7_9s r h6)
    (cut4_5_7_6s r h8)
    (cut4_7_z_5s r 7 h16)
    (cut9_4_z_up r 4 7 h21)
    (cut9_6_z_up r 4 9 h23)
    (cut9_5_z_up r 4 6 h22)
    (cut9_7_z_up r 4 5 h24)
    (cut6_4_9_7s r h5)
    (cut6_9_z_us r 9 4 h18)
    (cut6_5_9_us r 6 h11)
    (cut6_7_9_us r 5 h10)
    (cut5_4_6_7s r h7)
    (cut5_9_6_us r 4 h13)
    (cut5_6_z_9s r 6 h12)
    (cut5_7_6_us r 5 h14)
    (cut7_4_z_us r 5 7 h20)
    (cut7_9_z_us r 5 4 h17)
    (cut7_6_z_9s r 5 h9)
    (cut7_5_z_us r 5 6 h19)

theorem seed28388 (r : Model) : Yes (asgn r) (seeds 28388) :=
  moveClause r 28388 (sparseMask 0x527060906d006f9079e096109710b7132b733013349334d33773379340336ed36ef38df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7331 r) rfl
  let h8 := neg h (eq7330 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := neg h (eq6828 r) rfl
  let h15 := neg h (eq6791 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 4 9 6 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h14)
    (cut4_6_10_9s r h6)
    (cut4_5_10_6s r h8)
    (cut4_10_z_5s r 10 h15)
    (cut9_4_z_10p r 4)
    (cut9_6_z_up r 4 9 h18)
    (cut9_5_z_up r 4 6 h17)
    (cut9_10_z_up r 4 5)
    (cut6_4_9_10s r h5)
    (cut6_9_z_us r 9 4 h16)
    (cut6_5_9_us r 6 h10)
    (cut6_10_9_us r 5 h9)
    (cut5_4_6_10s r h7)
    (cut5_9_6_us r 4 h13)
    (cut5_6_z_9s r 6 h11)
    (cut5_10_6_us r 5 h12)
    (cut10_4_z_up r 5 10)
    (cut10_9_z_up r 5 4)
    (cut10_6_z_up r 5 9)
    (cut10_5_z_up r 5 6)

theorem seed28389 (r : Model) : Yes (asgn r) (seeds 28389) :=
  moveClause r 28389 (sparseMask 0xff016505c705ec060f06af06d0079e07b50856096109690b7132b532c532c732e93341335b33f933fb35cf35e737ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq7199 r) rfl
  let h8 := neg h (eq7187 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq6816 r) rfl
  let h14 := neg h (eq6799 r) rfl
  let h15 := neg h (eq6798 r) rfl
  let h16 := neg h (eq6790 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 9 6 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h16)
    (cut4_6_5_9s r h7)
    (cut4_7_5_6s r h8)
    (cut4_5_z_7s r 5 h15)
    (cut9_4_z_up r 4 5 h21)
    (cut9_6_z_up r 4 9 h23)
    (cut9_7_z_up r 4 6 h24)
    (cut9_5_z_up r 4 7 h22)
    (cut6_4_9_us r 5 h13)
    (cut6_9_z_us r 9 4 h18)
    (cut6_7_9_us r 6 h10)
    (cut6_5_9_7s r h5)
    (cut7_4_z_us r 6 5 h20)
    (cut7_9_z_us r 6 4 h17)
    (cut7_6_z_9s r 6 h9)
    (cut7_5_z_us r 6 7 h19)
    (cut5_4_7_us r 5 h14)
    (cut5_9_7_us r 4 h11)
    (cut5_6_7_9s r h6)
    (cut5_7_z_6s r 7 h12)

theorem seed28390 (r : Model) : Yes (asgn r) (seeds 28390) :=
  moveClause r 28390 (sparseMask 0x51b05db05ec06f90790079e07b5084b0856086d08e208ef08f609610969096e0b7132cd32dd32df33f933fb36dd387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq7322 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6810 r) rfl
  let h12 := neg h (eq6802 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq969 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1138 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 9 6 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_8_us r 4 h10)
    (cut4_6_8_9s r h6)
    (cut4_7_8_6s r h7)
    (cut4_8_z_7s r 8 h12)
    (cut9_4_z_up r 4 8 h18)
    (cut9_6_z_up r 4 9 h20)
    (cut9_7_z_up r 4 6 h21)
    (cut9_8_z_up r 4 7 h23)
    (cut6_4_9_8s r h5)
    (cut6_9_z_us r 9 4 h14)
    (cut6_7_9_us r 6 h9)
    (cut6_8_9_7p r h22)
    (cut7_4_z_8s r 6 h11)
    (cut7_9_z_us r 6 4 h13)
    (cut7_6_z_9s r 6 h8)
    (cut7_8_z_us r 6 7 h15)
    (cut8_4_z_us r 7 8 h17)
    (cut8_9_z_up r 7 4 h24)
    (cut8_6_z_9p r 7 h19)
    (cut8_7_z_us r 7 6 h16)

theorem seed28391 (r : Model) : Yes (asgn r) (seeds 28391) :=
  moveClause r 28391 (sparseMask 0x52706f9079e07b5085609610969097909c409cd0b7132d132fd330133f933fb36f138df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7332 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6828 r) rfl
  let h11 := neg h (eq6826 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1251 r) rfl
  fiveTest r.q 4 9 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h10)
    (cut4_6_10_9s r h6)
    (cut4_7_10_6s r h7)
    (cut4_10_z_7s r 10 h12)
    (cut9_4_z_10p r 4)
    (cut9_6_z_up r 4 9 h16)
    (cut9_7_z_up r 4 6 h17)
    (cut9_10_z_up r 4 7)
    (cut6_4_9_10s r h5)
    (cut6_9_z_us r 9 4 h15)
    (cut6_7_9_us r 6 h9)
    (cut6_10_9_7p r h18)
    (cut7_4_z_10s r 6 h11)
    (cut7_9_z_us r 6 4 h14)
    (cut7_6_z_9s r 6 h8)
    (cut7_10_z_us r 6 7 h13)
    (cut10_4_z_up r 7 10)
    (cut10_9_z_up r 7 4)
    (cut10_6_z_up r 7 9)
    (cut10_7_z_up r 7 6)

theorem seed28392 (r : Model) : Yes (asgn r) (seeds 28392) :=
  moveClause r 28392 (sparseMask 0xff016505db05ec061506c106d00790079e086908f60961096e0b7132b532d332d532e93345336f33ff35d135e7388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7199 r) rfl
  let h8 := neg h (eq7188 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6816 r) rfl
  let h13 := neg h (eq6806 r) rfl
  let h14 := neg h (eq6805 r) rfl
  let h15 := neg h (eq6790 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 6 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h15)
    (cut4_6_5_9s r h7)
    (cut4_8_5_6s r h8)
    (cut4_5_z_8s r 5 h14)
    (cut9_4_z_up r 4 5 h19)
    (cut9_6_z_up r 4 9 h22)
    (cut9_8_z_up r 4 6 h23)
    (cut9_5_z_up r 4 8 h20)
    (cut6_4_9_us r 5 h12)
    (cut6_9_z_us r 9 4 h16)
    (cut6_8_9_us r 6 h9)
    (cut6_5_9_8s r h5)
    (cut8_4_z_us r 6 5 h18)
    (cut8_9_z_up r 6 4 h24)
    (cut8_6_z_9p r 6 h21)
    (cut8_5_z_us r 6 8 h17)
    (cut5_4_8_us r 5 h13)
    (cut5_9_8_us r 4 h10)
    (cut5_6_8_9s r h6)
    (cut5_8_z_6s r 8 h11)

theorem seed28393 (r : Model) : Yes (asgn r) (seeds 28393) :=
  moveClause r 28393 (sparseMask 0x51505db05ec06f907800790079e07bb083c084b0856086908ef08f609610968096e0b7132cf32db32dd33ff36d337d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq7317 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq1202 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 9 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_7_us r 4 h11)
    (cut4_6_7_9s r h6)
    (cut4_8_7_6s r h7)
    (cut4_7_z_8s r 7 h10)
    (cut9_4_z_up r 4 7 h16)
    (cut9_6_z_up r 4 9 h19)
    (cut9_8_z_up r 4 6 h22)
    (cut9_7_z_up r 4 8 h21)
    (cut6_4_9_7s r h5)
    (cut6_9_z_us r 9 4 h12)
    (cut6_8_9_us r 6 h8)
    (cut6_7_9_8p r h20)
    (cut8_4_z_us r 6 7 h15)
    (cut8_9_z_up r 6 4 h24)
    (cut8_6_z_9p r 6 h18)
    (cut8_7_z_us r 6 8 h14)
    (cut7_4_8_us r 7 h9)
    (cut7_9_8_up r 4 h23)
    (cut7_6_8_9p r h17)
    (cut7_8_z_us r 8 6 h13)

theorem seed28394 (r : Model) : Yes (asgn r) (seeds 28394) :=
  moveClause r 28394 (sparseMask 0x52705d806f90790079e086908f60961096e097d09c209d00b7132e1330133ff36f338df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7333 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6828 r) rfl
  let h10 := neg h (eq6812 r) rfl
  let h11 := neg h (eq1202 r) rfl
  let h12 := pos h (eq749 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1250 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 4 9 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h9)
    (cut4_6_10_9s r h6)
    (cut4_8_10_6s r h7)
    (cut4_10_z_8s r 10 h10)
    (cut9_4_z_10p r 4)
    (cut9_6_z_up r 4 9 h14)
    (cut9_8_z_up r 4 6 h15)
    (cut9_10_z_up r 4 8)
    (cut6_4_9_10s r h5)
    (cut6_9_z_us r 9 4 h11)
    (cut6_8_9_us r 6 h8)
    (cut6_10_9_8p r h17)
    (cut8_4_z_10p r 6 h12)
    (cut8_9_z_up r 6 4 h16)
    (cut8_6_z_9p r 6 h13)
    (cut8_10_z_up r 6 8 h18)
    (cut10_4_z_up r 8 10)
    (cut10_9_z_up r 8 4)
    (cut10_6_z_up r 8 9)
    (cut10_8_z_up r 8 6)

theorem seed28395 (r : Model) : Yes (asgn r) (seeds 28395) :=
  moveClause r 28395 (sparseMask 0xff016505ec0621079e096109750b7132b532e932f332f5334d339b340335d535e738e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq180 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7199 r) rfl
  let h8 := neg h (eq7190 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6905 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6822 r) rfl
  let h13 := neg h (eq6821 r) rfl
  let h14 := neg h (eq6816 r) rfl
  let h15 := neg h (eq6790 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 4 9 6 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h15)
    (cut4_6_5_9s r h7)
    (cut4_10_5_6s r h8)
    (cut4_5_z_10s r 5 h13)
    (cut9_4_z_up r 4 5 h17)
    (cut9_6_z_up r 4 9 h18)
    (cut9_10_z_up r 4 6)
    (cut9_5_z_10p r 4)
    (cut6_4_9_us r 5 h14)
    (cut6_9_z_us r 9 4 h16)
    (cut6_10_9_us r 6 h9)
    (cut6_5_9_10s r h5)
    (cut10_4_z_up r 6 5)
    (cut10_9_z_up r 6 4)
    (cut10_6_z_up r 6 9)
    (cut10_5_z_up r 6 10)
    (cut5_4_10_us r 5 h12)
    (cut5_9_10_us r 4 h10)
    (cut5_6_10_9s r h6)
    (cut5_10_z_6s r 10 h11)

theorem seed28396 (r : Model) : Yes (asgn r) (seeds 28396) :=
  moveClause r 28396 (sparseMask 0x51505ec06f9077c079e07c7083809610966097509cd0b7132cf32fb32fd340336d737d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq7319 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1202 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1053 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 4 9 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_7_us r 4 h11)
    (cut4_6_7_9s r h6)
    (cut4_10_7_6s r h7)
    (cut4_7_z_10s r 7 h10)
    (cut9_4_z_up r 4 7 h14)
    (cut9_6_z_up r 4 9 h16)
    (cut9_10_z_up r 4 6)
    (cut9_7_z_10p r 4)
    (cut6_4_9_7s r h5)
    (cut6_9_z_us r 9 4 h13)
    (cut6_10_9_us r 6 h8)
    (cut6_7_9_10p r h17)
    (cut10_4_z_up r 6 7)
    (cut10_9_z_up r 6 4)
    (cut10_6_z_up r 6 9)
    (cut10_7_z_up r 6 10)
    (cut7_4_10_us r 7 h9)
    (cut7_9_10_up r 4 h18)
    (cut7_6_10_9p r h15)
    (cut7_10_z_us r 10 6 h12)

theorem seed28397 (r : Model) : Yes (asgn r) (seeds 28397) :=
  moveClause r 28397 (sparseMask 0x51b05d805ec06f9079e087908de0961097509d00b7132df32ff340336e1387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq7324 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6827 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq1202 r) rfl
  let h12 := pos h (eq749 r) rfl
  let h13 := pos h (eq759 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1136 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 4 9 6 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_8_us r 4 h10)
    (cut4_6_8_9s r h6)
    (cut4_10_8_6s r h7)
    (cut4_8_z_10s r 8 h9)
    (cut9_4_z_up r 4 8 h13)
    (cut9_6_z_up r 4 9 h14)
    (cut9_10_z_up r 4 6)
    (cut9_8_z_10p r 4)
    (cut6_4_9_8s r h5)
    (cut6_9_z_us r 9 4 h11)
    (cut6_10_9_us r 6 h8)
    (cut6_8_9_10p r h15)
    (cut10_4_z_up r 6 8)
    (cut10_9_z_up r 6 4)
    (cut10_6_z_up r 6 9)
    (cut10_8_z_up r 6 10)
    (cut8_4_10_up r 8 h12)
    (cut8_9_10_up r 4)
    (cut8_6_10_9p r )
    (cut8_10_z_up r 10 6 h16)

theorem seed28398 (r : Model) : Yes (asgn r) (seeds 28398) :=
  moveClause r 28398 (sparseMask 0xff018702ff03e2059905ec068506d00856095709690a8b0b7131633167318131e931ed32b532ed337d337f3557355935e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7200 r) rfl
  let h6 := neg h (eq7128 r) rfl
  let h7 := neg h (eq7127 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6790 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq6636 r) rfl
  let h15 := neg h (eq6623 r) rfl
  let h16 := neg h (eq6621 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 9 7 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h11)
    (cut4_7_5_9s r h5)
    (cut4_2_5_7s r h6)
    (cut4_5_z_us r 5 2 h19)
    (cut9_4_z_up r 4 5 h22)
    (cut9_7_z_up r 4 9 h24)
    (cut9_2_z_up r 4 7 h21)
    (cut9_5_z_up r 4 2 h23)
    (cut7_4_9_us r 5 h10)
    (cut7_9_z_us r 9 4 h17)
    (cut7_2_9_us r 7 h12)
    (cut7_5_9_us r 2 h8)
    (cut2_4_7_5s r h7)
    (cut2_9_7_us r 4 h14)
    (cut2_7_z_9s r 7 h13)
    (cut2_5_7_us r 2 h16)
    (cut5_4_z_us r 2 5 h20)
    (cut5_9_z_us r 2 4 h18)
    (cut5_7_z_9s r 2 h9)
    (cut5_2_z_7s r 2 h15)

theorem seed28399 (r : Model) : Yes (asgn r) (seeds 28399) :=
  moveClause r 28399 (sparseMask 0x50f05b105ec060f06d006e7079e07c10856096109690b7132af32c132ed33513353335b337d337f33f933fb36cf36d136e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7327 r) rfl
  let h6 := neg h (eq7316 r) rfl
  let h7 := neg h (eq7315 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6873 r) rfl
  let h13 := neg h (eq6869 r) rfl
  let h14 := neg h (eq6868 r) rfl
  let h15 := neg h (eq6818 r) rfl
  let h16 := neg h (eq6796 r) rfl
  let h17 := neg h (eq6787 r) rfl
  let h18 := neg h (eq1206 r) rfl
  let h19 := neg h (eq1202 r) rfl
  let h20 := neg h (eq730 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 4 9 7 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_6_us r 4 h16)
    (cut4_7_6_9s r h5)
    (cut4_5_6_7s r h7)
    (cut4_6_z_5s r 6 h17)
    (cut9_4_z_up r 4 6 h21)
    (cut9_7_z_up r 4 9 h24)
    (cut9_5_z_up r 4 7 h22)
    (cut9_6_z_up r 4 5 h23)
    (cut7_4_9_us r 6 h15)
    (cut7_9_z_us r 9 4 h18)
    (cut7_5_9_us r 7 h10)
    (cut7_6_9_us r 5 h8)
    (cut5_4_7_6s r h6)
    (cut5_9_7_us r 4 h12)
    (cut5_7_z_9s r 7 h11)
    (cut5_6_7_us r 5 h14)
    (cut6_4_z_us r 5 6 h20)
    (cut6_9_z_us r 5 4 h19)
    (cut6_7_z_9s r 5 h9)
    (cut6_5_z_7s r 5 h13)

theorem seed28400 (r : Model) : Yes (asgn r) (seeds 28400) :=
  moveClause r 28400 (sparseMask 0x51b05c605db05ec060f06c106d007c1084a0856086508ee08f60969096e0b7132b332df3357335b337d337f37c337c5387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq7438 r) rfl
  let h7 := neg h (eq7437 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6873 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6811 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq740 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 9 7 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_8_us r 4 h12)
    (cut4_7_8_9s r h5)
    (cut4_5_8_7s r h7)
    (cut4_8_z_5s r 8 h13)
    (cut9_4_z_up r 4 8 h18)
    (cut9_7_z_up r 4 9 h21)
    (cut9_5_z_up r 4 7 h19)
    (cut9_8_z_up r 4 5 h23)
    (cut7_4_9_8p r h17)
    (cut7_9_z_us r 9 4 h14)
    (cut7_5_9_us r 7 h8)
    (cut7_8_9_up r 5 h22)
    (cut5_4_7_8s r h6)
    (cut5_9_7_us r 4 h10)
    (cut5_7_z_9s r 7 h9)
    (cut5_8_7_us r 5 h11)
    (cut8_4_z_us r 5 8 h16)
    (cut8_9_z_up r 5 4 h24)
    (cut8_7_z_9p r 5 h20)
    (cut8_5_z_us r 5 7 h15)

theorem seed28401 (r : Model) : Yes (asgn r) (seeds 28401) :=
  moveClause r 28401 (sparseMask 0x52705c2060f06d007c108560969097109ca0b7132b73301335b335f337d337f37db37dd38e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7450 r) rfl
  let h7 := neg h (eq7449 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6828 r) rfl
  let h13 := neg h (eq6791 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 4 9 7 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h12)
    (cut4_7_10_9s r h5)
    (cut4_5_10_7s r h7)
    (cut4_10_z_5s r 10 h13)
    (cut9_4_z_10p r 4)
    (cut9_7_z_up r 4 9 h17)
    (cut9_5_z_up r 4 7 h16)
    (cut9_10_z_up r 4 5)
    (cut7_4_9_10p r h15)
    (cut7_9_z_us r 9 4 h14)
    (cut7_5_9_us r 7 h8)
    (cut7_10_9_up r 5 h18)
    (cut5_4_7_10s r h6)
    (cut5_9_7_us r 4 h11)
    (cut5_7_z_9s r 7 h9)
    (cut5_10_7_us r 5 h10)
    (cut10_4_z_up r 5 10)
    (cut10_9_z_up r 5 4)
    (cut10_7_z_up r 5 9)
    (cut10_5_z_up r 5 7)

theorem seed28402 (r : Model) : Yes (asgn r) (seeds 28402) :=
  moveClause r 28402 (sparseMask 0xff018705ec060906d006ed079e085609690b7132b532b932bb32cb32ed334933513353337f33e333f933fb35d735e93703) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7341 r) rfl
  let h6 := neg h (eq7200 r) rfl
  let h7 := neg h (eq7191 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6891 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6864 r) rfl
  let h15 := neg h (eq6818 r) rfl
  let h16 := neg h (eq6801 r) rfl
  let h17 := neg h (eq6793 r) rfl
  let h18 := neg h (eq6792 r) rfl
  let h19 := neg h (eq6790 r) rfl
  let h20 := neg h (eq1206 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 4 9 7 6 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h19)
    (cut4_7_5_9s r h6)
    (cut4_6_5_7s r h7)
    (cut4_5_z_6s r 5 h18)
    (cut9_4_z_up r 4 5 h21)
    (cut9_7_z_up r 4 9 h24)
    (cut9_6_z_up r 4 7 h23)
    (cut9_5_z_up r 4 6 h22)
    (cut7_4_9_us r 5 h15)
    (cut7_9_z_us r 9 4 h20)
    (cut7_6_9_us r 7 h8)
    (cut7_5_9_us r 6 h11)
    (cut6_4_7_us r 5 h16)
    (cut6_9_7_us r 4 h10)
    (cut6_7_z_9s r 7 h9)
    (cut6_5_7_us r 6 h12)
    (cut5_4_6_us r 5 h17)
    (cut5_9_6_us r 4 h14)
    (cut5_7_6_9s r h5)
    (cut5_6_z_7s r 6 h13)

theorem seed28403 (r : Model) : Yes (asgn r) (seeds 28403) :=
  moveClause r 28403 (sparseMask 0x51b05c605db05ec06ed0791079e07c1084a0856086908ee08f60969096e0b7132bf32df33df33e333f933fb37c737c9387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq7440 r) rfl
  let h7 := neg h (eq7439 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6811 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq740 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 9 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_8_us r 4 h12)
    (cut4_7_8_9s r h5)
    (cut4_6_8_7s r h7)
    (cut4_8_z_6s r 8 h13)
    (cut9_4_z_up r 4 8 h18)
    (cut9_7_z_up r 4 9 h21)
    (cut9_6_z_up r 4 7 h19)
    (cut9_8_z_up r 4 6 h23)
    (cut7_4_9_8p r h17)
    (cut7_9_z_us r 9 4 h14)
    (cut7_6_9_us r 7 h8)
    (cut7_8_9_up r 6 h22)
    (cut6_4_7_8s r h6)
    (cut6_9_7_us r 4 h10)
    (cut6_7_z_9s r 7 h9)
    (cut6_8_7_us r 6 h11)
    (cut8_4_z_us r 6 8 h16)
    (cut8_9_z_up r 6 4 h24)
    (cut8_7_z_9p r 6 h20)
    (cut8_6_z_us r 6 7 h15)

theorem seed28404 (r : Model) : Yes (asgn r) (seeds 28404) :=
  moveClause r 28404 (sparseMask 0x52705c206ed079e07c108560969097509ca0b7132c3330133e333e733f933fb37df37e138e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7452 r) rfl
  let h7 := neg h (eq7451 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6828 r) rfl
  let h13 := neg h (eq6797 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq738 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 4 9 7 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h12)
    (cut4_7_10_9s r h5)
    (cut4_6_10_7s r h7)
    (cut4_10_z_6s r 10 h13)
    (cut9_4_z_10p r 4)
    (cut9_7_z_up r 4 9 h17)
    (cut9_6_z_up r 4 7 h16)
    (cut9_10_z_up r 4 6)
    (cut7_4_9_10p r h15)
    (cut7_9_z_us r 9 4 h14)
    (cut7_6_9_us r 7 h8)
    (cut7_10_9_up r 6 h18)
    (cut6_4_7_10s r h6)
    (cut6_9_7_us r 4 h11)
    (cut6_7_z_9s r 7 h9)
    (cut6_10_7_us r 6 h10)
    (cut10_4_z_up r 6 10)
    (cut10_9_z_up r 6 4)
    (cut10_7_z_up r 6 9)
    (cut10_6_z_up r 6 7)

theorem seed28405 (r : Model) : Yes (asgn r) (seeds 28405) :=
  moveClause r 28405 (sparseMask 0xff018705db05ec061506ae06c106d0084a0856086d08ee08f60969096e0b7132b532d332d532ed3357336f35d935e93893) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq197 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7200 r) rfl
  let h7 := neg h (eq7192 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6806 r) rfl
  let h12 := neg h (eq6805 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq856 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 7 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h13)
    (cut4_7_5_9s r h6)
    (cut4_8_5_7s r h7)
    (cut4_5_z_8s r 5 h12)
    (cut9_4_z_up r 4 5 h17)
    (cut9_7_z_up r 4 9 h21)
    (cut9_8_z_up r 4 7 h23)
    (cut9_5_z_up r 4 8 h19)
    (cut7_4_9_us r 5 h10)
    (cut7_9_z_us r 9 4 h14)
    (cut7_8_9_up r 7 h22)
    (cut7_5_9_8p r h18)
    (cut8_4_z_us r 7 5 h16)
    (cut8_9_z_up r 7 4 h24)
    (cut8_7_z_9p r 7 h20)
    (cut8_5_z_us r 7 8 h15)
    (cut5_4_8_us r 5 h11)
    (cut5_9_8_us r 4 h8)
    (cut5_7_8_9s r h5)
    (cut5_8_z_7s r 8 h9)

theorem seed28406 (r : Model) : Yes (asgn r) (seeds 28406) :=
  moveClause r 28406 (sparseMask 0x50f05db05ec06f307800791079e07c1083c084a0856086d08ee08f60969096e0b7132c132d732d932ed33df33f136d336e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7327 r) rfl
  let h6 := neg h (eq7317 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6808 r) rfl
  let h11 := neg h (eq6807 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1055 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 9 7 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_6_us r 4 h12)
    (cut4_7_6_9s r h5)
    (cut4_8_6_7s r h6)
    (cut4_6_z_8s r 6 h11)
    (cut9_4_z_up r 4 6 h16)
    (cut9_7_z_up r 4 9 h21)
    (cut9_8_z_up r 4 7 h23)
    (cut9_6_z_up r 4 8 h18)
    (cut7_4_9_us r 6 h9)
    (cut7_9_z_us r 9 4 h13)
    (cut7_8_9_up r 7 h22)
    (cut7_6_9_8p r h17)
    (cut8_4_z_us r 7 6 h15)
    (cut8_9_z_up r 7 4 h24)
    (cut8_7_z_9p r 7 h20)
    (cut8_6_z_us r 7 8 h14)
    (cut6_4_8_us r 6 h10)
    (cut6_9_8_us r 4 h7)
    (cut6_7_8_9p r h19)
    (cut6_8_z_7s r 8 h8)

theorem seed28407 (r : Model) : Yes (asgn r) (seeds 28407) :=
  moveClause r 28407 (sparseMask 0x52705c205d807c1084a0856086d08ee08f60969096e097d09d00b7132e1330137e338e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7581 r) rfl
  let h6 := neg h (eq7453 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq1206 r) rfl
  let h10 := pos h (eq738 r) rfl
  let h11 := pos h (eq749 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1144 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fiveTest r.q 4 9 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h7)
    (cut4_7_10_9s r h5)
    (cut4_8_10_7s r h6)
    (cut4_10_z_8s r 10 h8)
    (cut9_4_z_10p r 4)
    (cut9_7_z_up r 4 9 h13)
    (cut9_8_z_up r 4 7 h15)
    (cut9_10_z_up r 4 8)
    (cut7_4_9_10p r h10)
    (cut7_9_z_us r 9 4 h9)
    (cut7_8_9_up r 7 h14)
    (cut7_10_9_8p r )
    (cut8_4_z_10p r 7 h11)
    (cut8_9_z_up r 7 4 h16)
    (cut8_7_z_9p r 7 h12)
    (cut8_10_z_up r 7 8 h17)
    (cut10_4_z_up r 8 10)
    (cut10_9_z_up r 8 4)
    (cut10_7_z_up r 8 9)
    (cut10_8_z_up r 8 7)

theorem seed28408 (r : Model) : Yes (asgn r) (seeds 28408) :=
  moveClause r 28408 (sparseMask 0x50f05ec06ff077c07c1083808560969097909ca0b7132c132ed32f732f933e7341136d736e7) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7327 r) rfl
  let h6 := neg h (eq7319 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6818 r) rfl
  let h12 := neg h (eq6796 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 4 9 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_6_us r 4 h12)
    (cut4_7_6_9s r h5)
    (cut4_10_6_7s r h6)
    (cut4_6_z_10s r 6 h10)
    (cut9_4_z_up r 4 6 h14)
    (cut9_7_z_up r 4 9 h17)
    (cut9_10_z_up r 4 7)
    (cut9_6_z_10p r 4)
    (cut7_4_9_us r 6 h11)
    (cut7_9_z_us r 9 4 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_6_9_10p r h15)
    (cut10_4_z_up r 7 6)
    (cut10_9_z_up r 7 4)
    (cut10_7_z_up r 7 9)
    (cut10_6_z_up r 7 10)
    (cut6_4_10_us r 6 h9)
    (cut6_9_10_us r 4 h7)
    (cut6_7_10_9p r h16)
    (cut6_10_z_7s r 10 h8)

theorem seed28409 (r : Model) : Yes (asgn r) (seeds 28409) :=
  moveClause r 28409 (sparseMask 0x51b05c605d805ec07c1085608790969097909ca09d00b7132df32ff37cd387f) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7531 r) rfl
  let h6 := neg h (eq7442 r) rfl
  let h7 := neg h (eq6827 r) rfl
  let h8 := neg h (eq6811 r) rfl
  let h9 := neg h (eq1206 r) rfl
  let h10 := pos h (eq740 r) rfl
  let h11 := pos h (eq749 r) rfl
  let h12 := pos h (eq759 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 4 9 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_8_us r 4 h8)
    (cut4_7_8_9s r h5)
    (cut4_10_8_7s r h6)
    (cut4_8_z_10s r 8 h7)
    (cut9_4_z_up r 4 8 h12)
    (cut9_7_z_up r 4 9 h13)
    (cut9_10_z_up r 4 7)
    (cut9_8_z_10p r 4)
    (cut7_4_9_8p r h10)
    (cut7_9_z_us r 9 4 h9)
    (cut7_10_9_up r 7 h14)
    (cut7_8_9_10p r )
    (cut10_4_z_up r 7 8)
    (cut10_9_z_up r 7 4)
    (cut10_7_z_up r 7 9)
    (cut10_8_z_up r 7 10)
    (cut8_4_10_up r 8 h11)
    (cut8_9_10_up r 4)
    (cut8_7_10_9p r )
    (cut8_10_z_up r 10 7 h15)

theorem seed28410 (r : Model) : Yes (asgn r) (seeds 28410) :=
  moveClause r 28410 (sparseMask 0x5100ff01a301aa01c0059905da05ec068506c006d008f60957096e0b710b8130f330fb31b731b932b533333335338335eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq42 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7201 r) rfl
  let h6 := neg h (eq6893 r) rfl
  let h7 := neg h (eq6854 r) rfl
  let h8 := neg h (eq6853 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6664 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq214 r) rfl
  let h18 := pos h (eq225 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 8 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h9)
    (cut4_8_5_9s r h5)
    (cut4_0_5_8s r h7)
    (cut4_5_z_us r 5 0 h15)
    (cut9_4_z_up r 4 5 h20)
    (cut9_8_z_up r 4 9 h23)
    (cut9_0_z_up r 4 8 h18)
    (cut9_5_z_up r 4 0 h22)
    (cut8_4_9_up r 5 h19)
    (cut8_9_z_up r 9 4 h24)
    (cut8_0_9_up r 8 h17)
    (cut8_5_9_up r 0 h21)
    (cut0_4_8_5s r h8)
    (cut0_9_8_us r 4 h10)
    (cut0_8_z_9s r 8 h11)
    (cut0_5_8_us r 0 h13)
    (cut5_4_z_us r 0 5 h16)
    (cut5_9_z_us r 0 4 h14)
    (cut5_8_z_9s r 0 h6)
    (cut5_0_z_8s r 0 h12)

theorem seed28411 (r : Model) : Yes (asgn r) (seeds 28411) :=
  moveClause r 28411 (sparseMask 0xff01a301f102c202d4059905da05ec068506c006d008f60957096e0a1d0b71319f31a331bb31ef32b53383350f351135eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7201 r) rfl
  let h6 := neg h (eq7092 r) rfl
  let h7 := neg h (eq7091 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq6653 r) rfl
  let h13 := neg h (eq6651 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 8 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h9)
    (cut4_8_5_9s r h5)
    (cut4_1_5_8s r h6)
    (cut4_5_z_us r 5 1 h15)
    (cut9_4_z_up r 4 5 h20)
    (cut9_8_z_up r 4 9 h23)
    (cut9_1_z_up r 4 8 h18)
    (cut9_5_z_up r 4 1 h22)
    (cut8_4_9_up r 5 h19)
    (cut8_9_z_up r 9 4 h24)
    (cut8_1_9_up r 8 h17)
    (cut8_5_9_up r 1 h21)
    (cut1_4_8_5s r h7)
    (cut1_9_8_us r 4 h11)
    (cut1_8_z_9s r 8 h10)
    (cut1_5_8_us r 1 h13)
    (cut5_4_z_us r 1 5 h16)
    (cut5_9_z_us r 1 4 h14)
    (cut5_8_z_9s r 1 h8)
    (cut5_1_z_8s r 1 h12)

theorem seed28412 (r : Model) : Yes (asgn r) (seeds 28412) :=
  moveClause r 28412 (sparseMask 0xff01a3030503d003e2059905da05ec068506c006d008f60957096e0a8b0b7131a131a531bd31f132b533833567356935eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq388 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7201 r) rfl
  let h6 := neg h (eq7136 r) rfl
  let h7 := neg h (eq7135 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6692 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6654 r) rfl
  let h13 := neg h (eq6652 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq489 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 8 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h9)
    (cut4_8_5_9s r h5)
    (cut4_2_5_8s r h6)
    (cut4_5_z_us r 5 2 h15)
    (cut9_4_z_up r 4 5 h20)
    (cut9_8_z_up r 4 9 h23)
    (cut9_2_z_up r 4 8 h18)
    (cut9_5_z_up r 4 2 h22)
    (cut8_4_9_up r 5 h19)
    (cut8_9_z_up r 9 4 h24)
    (cut8_2_9_up r 8 h17)
    (cut8_5_9_up r 2 h21)
    (cut2_4_8_5s r h7)
    (cut2_9_8_us r 4 h11)
    (cut2_8_z_9s r 8 h10)
    (cut2_5_8_us r 2 h13)
    (cut5_4_z_us r 2 5 h16)
    (cut5_9_z_us r 2 4 h14)
    (cut5_8_z_9s r 2 h8)
    (cut5_2_z_8s r 2 h12)

theorem seed28413 (r : Model) : Yes (asgn r) (seeds 28413) :=
  moveClause r 28413 (sparseMask 0xff01a3041304d804ea059905da05ec068506c006d008f60957096e0aed0b71326f3271327b329332b5338335ab35ad35eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq523 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7201 r) rfl
  let h6 := neg h (eq7170 r) rfl
  let h7 := neg h (eq7169 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6790 r) rfl
  let h10 := neg h (eq6773 r) rfl
  let h11 := neg h (eq6761 r) rfl
  let h12 := neg h (eq6756 r) rfl
  let h13 := neg h (eq6755 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq836 r) rfl
  let h16 := neg h (eq718 r) rfl
  let h17 := pos h (eq621 r) rfl
  let h18 := pos h (eq630 r) rfl
  let h19 := pos h (eq750 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 8 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_5_us r 4 h9)
    (cut4_8_5_9s r h5)
    (cut4_3_5_8s r h6)
    (cut4_5_z_us r 5 3 h15)
    (cut9_4_z_up r 4 5 h20)
    (cut9_8_z_up r 4 9 h23)
    (cut9_3_z_up r 4 8 h18)
    (cut9_5_z_up r 4 3 h22)
    (cut8_4_9_up r 5 h19)
    (cut8_9_z_up r 9 4 h24)
    (cut8_3_9_up r 8 h17)
    (cut8_5_9_up r 3 h21)
    (cut3_4_8_5s r h7)
    (cut3_9_8_us r 4 h11)
    (cut3_8_z_9s r 8 h10)
    (cut3_5_8_us r 3 h13)
    (cut5_4_z_us r 3 5 h16)
    (cut5_9_z_us r 3 4 h14)
    (cut5_8_z_9s r 3 h8)
    (cut5_3_z_8s r 3 h12)

theorem seed28414 (r : Model) : Yes (asgn r) (seeds 28414) :=
  moveClause r 28414 (sparseMask 0x50f05b105da05ec061506c006d006e70790079e087308f60961096e0b7132af32c133633365336f338333ff36d936db36e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq7321 r) rfl
  let h7 := neg h (eq7320 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := neg h (eq6787 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq730 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 9 8 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_6_us r 4 h13)
    (cut4_8_6_9s r h5)
    (cut4_5_6_8s r h7)
    (cut4_6_z_5s r 6 h14)
    (cut9_4_z_up r 4 6 h18)
    (cut9_8_z_up r 4 9 h23)
    (cut9_5_z_up r 4 8 h20)
    (cut9_6_z_up r 4 5 h22)
    (cut8_4_9_up r 6 h17)
    (cut8_9_z_up r 9 4 h24)
    (cut8_5_9_up r 8 h19)
    (cut8_6_9_up r 5 h21)
    (cut5_4_8_6s r h6)
    (cut5_9_8_us r 4 h10)
    (cut5_8_z_9s r 8 h9)
    (cut5_6_8_us r 5 h12)
    (cut6_4_z_us r 5 6 h16)
    (cut6_9_z_us r 5 4 h15)
    (cut6_8_z_9s r 5 h8)
    (cut6_5_z_8s r 5 h11)

theorem seed28415 (r : Model) : Yes (asgn r) (seeds 28415) :=
  moveClause r 28415 (sparseMask 0x527061506c006d0087308f6096e09710b7132b73301336f337333833883388538e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7534 r) rfl
  let h7 := neg h (eq7533 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6828 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := pos h (eq865 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 4 9 8 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h11)
    (cut4_8_10_9s r h5)
    (cut4_5_10_8s r h7)
    (cut4_10_z_5s r 10 h12)
    (cut9_4_z_10p r 4)
    (cut9_8_z_up r 4 9 h15)
    (cut9_5_z_up r 4 8 h14)
    (cut9_10_z_up r 4 5)
    (cut8_4_9_10p r )
    (cut8_9_z_up r 9 4 h16)
    (cut8_5_9_up r 8 h13)
    (cut8_10_9_up r 5)
    (cut5_4_8_10s r h6)
    (cut5_9_8_us r 4 h10)
    (cut5_8_z_9s r 8 h8)
    (cut5_10_8_us r 5 h9)
    (cut10_4_z_up r 5 10)
    (cut10_9_z_up r 5 4)
    (cut10_8_z_up r 5 9)
    (cut10_5_z_up r 5 8)

theorem seed28416 (r : Model) : Yes (asgn r) (seeds 28416) :=
  moveClause r 28416 (sparseMask 0xff01a305da05ec060906c006d006f30790079e08f6096e0b7132b532b932bb32d933493363336533f133ff35df35eb3705) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7342 r) rfl
  let h6 := neg h (eq7201 r) rfl
  let h7 := neg h (eq7195 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6808 r) rfl
  let h14 := neg h (eq6793 r) rfl
  let h15 := neg h (eq6792 r) rfl
  let h16 := neg h (eq6790 r) rfl
  let h17 := pos h (eq750 r) rfl
  let h18 := pos h (eq759 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 8 6 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h16)
    (cut4_8_5_9s r h6)
    (cut4_6_5_8s r h7)
    (cut4_5_z_6s r 5 h15)
    (cut9_4_z_up r 4 5 h18)
    (cut9_8_z_up r 4 9 h23)
    (cut9_6_z_up r 4 8 h22)
    (cut9_5_z_up r 4 6 h20)
    (cut8_4_9_up r 5 h17)
    (cut8_9_z_up r 9 4 h24)
    (cut8_6_9_up r 8 h21)
    (cut8_5_9_up r 6 h19)
    (cut6_4_8_us r 5 h13)
    (cut6_9_8_us r 4 h9)
    (cut6_8_z_9s r 8 h8)
    (cut6_5_8_us r 6 h10)
    (cut5_4_6_us r 5 h14)
    (cut5_9_6_us r 4 h12)
    (cut5_8_6_9s r h5)
    (cut5_6_z_8s r 6 h11)

theorem seed28417 (r : Model) : Yes (asgn r) (seeds 28417) :=
  moveClause r 28417 (sparseMask 0x51505c705da05ec06f30790079e07b5084a0856087308ee08f60969096e0b7132bd32cf33eb33ed33f133ff37c737c937d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7447 r) rfl
  let h6 := neg h (eq7440 r) rfl
  let h7 := neg h (eq7439 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6946 r) rfl
  let h11 := neg h (eq6945 r) rfl
  let h12 := neg h (eq6803 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq750 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 9 8 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_7_us r 4 h12)
    (cut4_8_7_9s r h5)
    (cut4_6_7_8s r h7)
    (cut4_7_z_6s r 7 h13)
    (cut9_4_z_up r 4 7 h17)
    (cut9_8_z_up r 4 9 h23)
    (cut9_6_z_up r 4 8 h19)
    (cut9_7_z_up r 4 6 h21)
    (cut8_4_9_up r 7 h16)
    (cut8_9_z_up r 9 4 h24)
    (cut8_6_9_up r 8 h18)
    (cut8_7_9_up r 6 h20)
    (cut6_4_8_7s r h6)
    (cut6_9_8_us r 4 h9)
    (cut6_8_z_9s r 8 h8)
    (cut6_7_8_us r 6 h11)
    (cut7_4_z_us r 6 7 h15)
    (cut7_9_z_us r 6 4 h14)
    (cut7_8_z_9p r 6 h22)
    (cut7_6_z_8s r 6 h10)

theorem seed28418 (r : Model) : Yes (asgn r) (seeds 28418) :=
  moveClause r 28418 (sparseMask 0x52706f30790079e087308f6096e09750b7132c3330133f133f533ff3887388938e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7536 r) rfl
  let h7 := neg h (eq7535 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6828 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 4 9 8 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h11)
    (cut4_8_10_9s r h5)
    (cut4_6_10_8s r h7)
    (cut4_10_z_6s r 10 h12)
    (cut9_4_z_10p r 4)
    (cut9_8_z_up r 4 9 h15)
    (cut9_6_z_up r 4 8 h14)
    (cut9_10_z_up r 4 6)
    (cut8_4_9_10p r )
    (cut8_9_z_up r 9 4 h16)
    (cut8_6_9_up r 8 h13)
    (cut8_10_9_up r 6)
    (cut6_4_8_10s r h6)
    (cut6_9_8_us r 4 h10)
    (cut6_8_z_9s r 8 h8)
    (cut6_10_8_us r 6 h9)
    (cut10_4_z_up r 6 10)
    (cut10_9_z_up r 6 4)
    (cut10_8_z_up r 6 9)
    (cut10_6_z_up r 6 8)

theorem seed28419 (r : Model) : Yes (asgn r) (seeds 28419) :=
  moveClause r 28419 (sparseMask 0x50f05da05ec06ed0790079e07bb084a0856087308e208ee08f60968096e0b7132c132c932cb32dd33e333eb33ed36dd36e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq7322 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := pos h (eq750 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq969 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 4 9 8 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_6_us r 4 h13)
    (cut4_8_6_9s r h5)
    (cut4_7_6_8s r h6)
    (cut4_6_z_7s r 6 h12)
    (cut9_4_z_up r 4 6 h15)
    (cut9_8_z_up r 4 9 h22)
    (cut9_7_z_up r 4 8 h19)
    (cut9_6_z_up r 4 7 h17)
    (cut8_4_9_up r 6 h14)
    (cut8_9_z_up r 9 4 h24)
    (cut8_7_9_up r 8 h18)
    (cut8_6_9_up r 7 h16)
    (cut7_4_8_us r 6 h10)
    (cut7_9_8_up r 4 h23)
    (cut7_8_z_9p r 8 h21)
    (cut7_6_8_us r 7 h7)
    (cut6_4_7_us r 6 h11)
    (cut6_9_7_us r 4 h9)
    (cut6_8_7_9p r h20)
    (cut6_7_z_8s r 7 h8)

theorem seed28420 (r : Model) : Yes (asgn r) (seeds 28420) :=
  moveClause r 28420 (sparseMask 0x52705c407bb084a0856087308ee08f60968096e097909cc0b7132d13301388b38e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq661 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7582 r) rfl
  let h6 := neg h (eq7537 r) rfl
  let h7 := neg h (eq6828 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := pos h (eq739 r) rfl
  let h10 := pos h (eq1062 r) rfl
  let h11 := pos h (eq1068 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTest r.q 4 9 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_10_us r 4 h7)
    (cut4_8_10_9s r h5)
    (cut4_7_10_8s r h6)
    (cut4_10_z_7s r 10 h8)
    (cut9_4_z_10p r 4)
    (cut9_8_z_up r 4 9 h13)
    (cut9_7_z_up r 4 8 h11)
    (cut9_10_z_up r 4 7)
    (cut8_4_9_10p r )
    (cut8_9_z_up r 9 4 h15)
    (cut8_7_9_up r 8 h10)
    (cut8_10_9_up r 7)
    (cut7_4_8_10p r h9)
    (cut7_9_8_up r 4 h14)
    (cut7_8_z_9p r 8 h12)
    (cut7_10_8_up r 7 h16)
    (cut10_4_z_up r 7 10)
    (cut10_9_z_up r 7 4)
    (cut10_8_z_up r 7 9)
    (cut10_7_z_up r 7 8)

theorem seed28421 (r : Model) : Yes (asgn r) (seeds 28421) :=
  moveClause r 28421 (sparseMask 0xff01a305da05ec062108f6096e097d0b7132b532f332f53373339b35e535eb38ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7201 r) rfl
  let h7 := neg h (eq7198 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6822 r) rfl
  let h11 := neg h (eq6821 r) rfl
  let h12 := neg h (eq6790 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 8 10 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_5_us r 4 h12)
    (cut4_8_5_9s r h6)
    (cut4_10_5_8s r h7)
    (cut4_5_z_10s r 5 h11)
    (cut9_4_z_up r 4 5 h14)
    (cut9_8_z_up r 4 9 h15)
    (cut9_10_z_up r 4 8)
    (cut9_5_z_10p r 4)
    (cut8_4_9_up r 5 h13)
    (cut8_9_z_up r 9 4 h16)
    (cut8_10_9_up r 8)
    (cut8_5_9_10p r )
    (cut10_4_z_up r 8 5)
    (cut10_9_z_up r 8 4)
    (cut10_8_z_up r 8 9)
    (cut10_5_z_up r 8 10)
    (cut5_4_10_us r 5 h10)
    (cut5_9_10_us r 4 h8)
    (cut5_8_10_9s r h5)
    (cut5_10_z_8s r 10 h9)

theorem seed28422 (r : Model) : Yes (asgn r) (seeds 28422) :=
  moveClause r 28422 (sparseMask 0x10301a305da05ec06ff08de08f6096e097d0b7132c132f732f933f5341136e136e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq211 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7328 r) rfl
  let h6 := neg h (eq7324 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6824 r) rfl
  let h10 := neg h (eq6823 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := pos h (eq750 r) rfl
  let h13 := pos h (eq759 r) rfl
  let h14 := pos h (eq1136 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 9 8 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_6_us r 4 h11)
    (cut4_8_6_9s r h5)
    (cut4_10_6_8s r h6)
    (cut4_6_z_10s r 6 h10)
    (cut9_4_z_up r 4 6 h13)
    (cut9_8_z_up r 4 9 h15)
    (cut9_10_z_up r 4 8)
    (cut9_6_z_10p r 4)
    (cut8_4_9_up r 6 h12)
    (cut8_9_z_up r 9 4 h16)
    (cut8_10_9_up r 8)
    (cut8_6_9_10p r )
    (cut10_4_z_up r 8 6)
    (cut10_9_z_up r 8 4)
    (cut10_8_z_up r 8 9)
    (cut10_6_z_up r 8 10)
    (cut6_4_10_us r 6 h9)
    (cut6_9_10_us r 4 h7)
    (cut6_8_10_9p r h14)
    (cut6_10_z_8s r 10 h8)

theorem seed28423 (r : Model) : Yes (asgn r) (seeds 28423) :=
  moveClause r 28423 (sparseMask 0x51505da05ec07c7087308f60966096e097d09cc0b7132cf32fb32fd37cd37d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7447 r) rfl
  let h6 := neg h (eq7442 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := pos h (eq750 r) rfl
  let h11 := pos h (eq759 r) rfl
  let h12 := pos h (eq1148 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1208 r) rfl
  let h15 := pos h (eq1255 r) rfl
  fiveTest r.q 4 9 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_7_us r 4 h9)
    (cut4_8_7_9s r h5)
    (cut4_10_7_8s r h6)
    (cut4_7_z_10s r 7 h8)
    (cut9_4_z_up r 4 7 h11)
    (cut9_8_z_up r 4 9 h12)
    (cut9_10_z_up r 4 8)
    (cut9_7_z_10p r 4)
    (cut8_4_9_up r 7 h10)
    (cut8_9_z_up r 9 4 h14)
    (cut8_10_9_up r 8)
    (cut8_7_9_10p r )
    (cut10_4_z_up r 8 7)
    (cut10_9_z_up r 8 4)
    (cut10_8_z_up r 8 9)
    (cut10_7_z_up r 8 10)
    (cut7_4_10_us r 7 h7)
    (cut7_9_10_up r 4 h13)
    (cut7_8_10_9p r )
    (cut7_10_z_8p r 10 h15)

theorem seed28424 (r : Model) : Yes (asgn r) (seeds 28424) :=
  moveClause r 28424 (sparseMask 0x51b05db05ec062106be086508f6096e09810b7132b332df33873397339b388138833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq7532 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6811 r) rfl
  let h12 := neg h (eq6789 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 4 9 10 5 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_8_us r 4 h11)
    (cut4_10_8_9s r h7)
    (cut4_5_8_10s r h6)
    (cut4_8_z_5s r 8 h12)
    (cut9_4_z_up r 4 8 h14)
    (cut9_10_z_up r 4 9)
    (cut9_5_z_10p r 4)
    (cut9_8_z_up r 4 5 h16)
    (cut10_4_z_up r 9 8)
    (cut10_9_z_up r 9 4)
    (cut10_5_z_up r 9 10)
    (cut10_8_z_up r 9 5)
    (cut5_4_10_8s r h5)
    (cut5_9_10_us r 4 h8)
    (cut5_10_z_9s r 10 h10)
    (cut5_8_10_us r 5 h9)
    (cut8_4_z_us r 5 8 h13)
    (cut8_9_z_up r 5 4 h17)
    (cut8_10_z_9p r 5)
    (cut8_5_z_10p r 5 h15)

theorem seed28425 (r : Model) : Yes (asgn r) (seeds 28425) :=
  moveClause r 28425 (sparseMask 0x51505c705ec06ff07b508560969098109ca0b7132bd32cf340334073409341137d937df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq7448 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6957 r) rfl
  let h12 := neg h (eq6803 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 4 9 10 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_7_us r 4 h12)
    (cut4_10_7_9s r h7)
    (cut4_6_7_10s r h6)
    (cut4_7_z_6s r 7 h13)
    (cut9_4_z_up r 4 7 h16)
    (cut9_10_z_up r 4 9)
    (cut9_6_z_10p r 4)
    (cut9_7_z_up r 4 6 h17)
    (cut10_4_z_up r 9 7)
    (cut10_9_z_up r 9 4)
    (cut10_6_z_up r 9 10)
    (cut10_7_z_up r 9 6)
    (cut6_4_10_7s r h5)
    (cut6_9_10_us r 4 h8)
    (cut6_10_z_9s r 10 h11)
    (cut6_7_10_us r 6 h10)
    (cut7_4_z_us r 6 7 h15)
    (cut7_9_z_us r 6 4 h14)
    (cut7_10_z_9p r 6 h18)
    (cut7_6_z_10s r 6 h9)

theorem seed28426 (r : Model) : Yes (asgn r) (seeds 28426) :=
  moveClause r 28426 (sparseMask 0x51b05db05ec06ff078e086908f6096e09810b7132bf32df3403340d3411388138873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq7532 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6957 r) rfl
  let h11 := neg h (eq6811 r) rfl
  let h12 := neg h (eq6795 r) rfl
  let h13 := neg h (eq751 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq968 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 4 9 10 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_8_us r 4 h11)
    (cut4_10_8_9s r h7)
    (cut4_6_8_10s r h6)
    (cut4_8_z_6s r 8 h12)
    (cut9_4_z_up r 4 8 h14)
    (cut9_10_z_up r 4 9)
    (cut9_6_z_10p r 4)
    (cut9_8_z_up r 4 6 h16)
    (cut10_4_z_up r 9 8)
    (cut10_9_z_up r 9 4)
    (cut10_6_z_up r 9 10)
    (cut10_8_z_up r 9 6)
    (cut6_4_10_8s r h5)
    (cut6_9_10_us r 4 h8)
    (cut6_10_z_9s r 10 h10)
    (cut6_8_10_us r 6 h9)
    (cut8_4_z_us r 6 8 h13)
    (cut8_9_z_up r 6 4 h17)
    (cut8_10_z_9p r 6)
    (cut8_6_z_10p r 6 h15)

theorem seed28427 (r : Model) : Yes (asgn r) (seeds 28427) :=
  moveClause r 28427 (sparseMask 0x50f05ec06ed079e07c70966098109c409ca0b7132c132c932cb32fd33e33407340936eb36f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq7329 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1204 r) rfl
  let h17 := pos h (eq1251 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 4 9 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_6_us r 4 h13)
    (cut4_10_6_9s r h6)
    (cut4_7_6_10s r h5)
    (cut4_6_z_7s r 6 h12)
    (cut9_4_z_up r 4 6 h14)
    (cut9_10_z_up r 4 9)
    (cut9_7_z_10p r 4)
    (cut9_6_z_up r 4 7 h15)
    (cut10_4_z_up r 9 6)
    (cut10_9_z_up r 9 4)
    (cut10_7_z_up r 9 10)
    (cut10_6_z_up r 9 7)
    (cut7_4_10_us r 6 h10)
    (cut7_9_10_up r 4 h16)
    (cut7_10_z_9p r 10 h18)
    (cut7_6_10_us r 7 h7)
    (cut6_4_7_us r 6 h11)
    (cut6_9_7_us r 4 h9)
    (cut6_10_7_9p r h17)
    (cut6_7_z_10s r 7 h8)

theorem seed28428 (r : Model) : Yes (asgn r) (seeds 28428) :=
  moveClause r 28428 (sparseMask 0x51b05c405db05ec07c70848086d08ec08f60966096e098109ca0b7132cd32df3881388b) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7537 r) rfl
  let h6 := neg h (eq7532 r) rfl
  let h7 := neg h (eq6811 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq751 r) rfl
  let h10 := pos h (eq739 r) rfl
  let h11 := pos h (eq759 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  fiveTest r.q 4 9 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_9_8_us r 4 h7)
    (cut4_10_8_9s r h6)
    (cut4_7_8_10s r h5)
    (cut4_8_z_7s r 8 h8)
    (cut9_4_z_up r 4 8 h11)
    (cut9_10_z_up r 4 9)
    (cut9_7_z_10p r 4)
    (cut9_8_z_up r 4 7 h14)
    (cut10_4_z_up r 9 8)
    (cut10_9_z_up r 9 4)
    (cut10_7_z_up r 9 10)
    (cut10_8_z_up r 9 7)
    (cut7_4_10_8p r h10)
    (cut7_9_10_up r 4 h15)
    (cut7_10_z_9p r 10 h17)
    (cut7_8_10_up r 7 h13)
    (cut8_4_z_us r 7 8 h9)
    (cut8_9_z_up r 7 4 h16)
    (cut8_10_z_9p r 7)
    (cut8_7_z_10p r 7 h12)

theorem seed28429 (r : Model) : Yes (asgn r) (seeds 28429) :=
  moveClause r 28429 (sparseMask 0x50f05d805ec06f3078e079e0879098109c20b7132c132d732d933f1340d36eb36f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7333 r) rfl
  let h6 := neg h (eq7329 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6796 r) rfl
  let h12 := pos h (eq749 r) rfl
  let h13 := pos h (eq759 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1250 r) rfl
  fiveTest r.q 4 9 10 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_6_us r 4 h11)
    (cut4_10_6_9s r h6)
    (cut4_8_6_10s r h5)
    (cut4_6_z_8s r 6 h10)
    (cut9_4_z_up r 4 6 h13)
    (cut9_10_z_up r 4 9)
    (cut9_8_z_10p r 4)
    (cut9_6_z_up r 4 8 h15)
    (cut10_4_z_up r 9 6)
    (cut10_9_z_up r 9 4)
    (cut10_8_z_up r 9 10)
    (cut10_6_z_up r 9 8)
    (cut8_4_10_up r 6 h12)
    (cut8_9_10_up r 4)
    (cut8_10_z_9p r 10)
    (cut8_6_10_up r 8 h14)
    (cut6_4_8_us r 6 h9)
    (cut6_9_8_us r 4 h8)
    (cut6_10_8_9p r h16)
    (cut6_8_z_10s r 8 h7)

theorem seed28430 (r : Model) : Yes (asgn r) (seeds 28430) :=
  moveClause r 28430 (sparseMask 0x51505d805ec07bb08480856087908ec096809810b7132cf32db32dd37d937e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1466 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq7448 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6803 r) rfl
  let h10 := pos h (eq749 r) rfl
  let h11 := pos h (eq759 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  fiveTest r.q 4 9 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_9_7_us r 4 h9)
    (cut4_10_7_9s r h6)
    (cut4_8_7_10s r h5)
    (cut4_7_z_8s r 7 h8)
    (cut9_4_z_up r 4 7 h11)
    (cut9_10_z_up r 4 9)
    (cut9_8_z_10p r 4)
    (cut9_7_z_up r 4 8 h13)
    (cut10_4_z_up r 9 7)
    (cut10_9_z_up r 9 4)
    (cut10_8_z_up r 9 10)
    (cut10_7_z_up r 9 8)
    (cut8_4_10_up r 7 h10)
    (cut8_9_10_up r 4)
    (cut8_10_z_9p r 10)
    (cut8_7_10_up r 8 h12)
    (cut7_4_8_us r 7 h7)
    (cut7_9_8_up r 4 h15)
    (cut7_10_8_9p r )
    (cut7_8_z_10p r 8 h14)

theorem seed28431 (r : Model) : Yes (asgn r) (seeds 28431) :=
  moveClause r 28431 (sparseMask 0x2500ff02810599063d06850985099109bf09e10a1d0b7530ab30b130d730db3107310f32b7333b333d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq6858 r) rfl
  let h6 := neg h (eq6857 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6579 r) rfl
  let h9 := neg h (eq6575 r) rfl
  let h10 := neg h (eq6553 r) rfl
  let h11 := neg h (eq6551 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTestAlt r.q 4 10 0 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h7)
    (cut4_0_5_10s r h5)
    (cut4_1_5_us r 0 h10)
    (cut4_5_z_us r 5 1 h17)
    (cut10_4_z_up r 4 5)
    (cut10_0_z_up r 4 10)
    (cut10_1_z_up r 4 0)
    (cut10_5_z_up r 4 1)
    (cut0_4_10_5s r h6)
    (cut0_10_z_us r 10 4 h16)
    (cut0_1_10_us r 0 h13)
    (cut0_5_10_us r 1 h9)
    (cut1_4_z_5s r 0 h11)
    (cut1_10_z_us r 0 4 h15)
    (cut1_0_z_10s r 0 h12)
    (cut1_5_z_us r 0 1 h18)
    (cut5_4_z_us r 1 5 h19)
    (cut5_10_z_us r 1 4 h14)
    (cut5_0_z_10s r 1 h8)
    (cut5_1_z_us r 1 0 h20)

theorem seed28432 (r : Model) : Yes (asgn r) (seeds 28432) :=
  moveClause r 28432 (sparseMask 0x250103029905b10719075b0985099109c709e10a2b0b7530ab30b13119311d3147314f32c333c933cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq6929 r) rfl
  let h6 := neg h (eq6928 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6611 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6586 r) rfl
  let h11 := neg h (eq6584 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 4 10 0 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_6_us r 4 h7)
    (cut4_0_6_10s r h5)
    (cut4_1_6_us r 0 h10)
    (cut4_6_z_us r 6 1 h17)
    (cut10_4_z_up r 4 6)
    (cut10_0_z_up r 4 10)
    (cut10_1_z_up r 4 0)
    (cut10_6_z_up r 4 1)
    (cut0_4_10_6s r h6)
    (cut0_10_z_us r 10 4 h16)
    (cut0_1_10_us r 0 h13)
    (cut0_6_10_us r 1 h9)
    (cut1_4_z_6s r 0 h11)
    (cut1_10_z_us r 0 4 h15)
    (cut1_0_z_10s r 0 h12)
    (cut1_6_z_us r 0 1 h18)
    (cut6_4_z_us r 1 6 h19)
    (cut6_10_z_us r 1 4 h14)
    (cut6_0_z_10s r 1 h8)
    (cut6_1_z_us r 1 0 h20)

theorem seed28433 (r : Model) : Yes (asgn r) (seeds 28433) :=
  moveClause r 28433 (sparseMask 0x2500ff038f0599065506850985099d09bf0a5d0a8b0b7530ad30b330d930dd3107310f32b7333b333d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq6858 r) rfl
  let h6 := neg h (eq6857 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6579 r) rfl
  let h9 := neg h (eq6575 r) rfl
  let h10 := neg h (eq6554 r) rfl
  let h11 := neg h (eq6552 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTestAlt r.q 4 10 0 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h7)
    (cut4_0_5_10s r h5)
    (cut4_2_5_us r 0 h10)
    (cut4_5_z_us r 5 2 h17)
    (cut10_4_z_up r 4 5)
    (cut10_0_z_up r 4 10)
    (cut10_2_z_up r 4 0)
    (cut10_5_z_up r 4 2)
    (cut0_4_10_5s r h6)
    (cut0_10_z_us r 10 4 h16)
    (cut0_2_10_us r 0 h13)
    (cut0_5_10_us r 2 h9)
    (cut2_4_z_5s r 0 h11)
    (cut2_10_z_us r 0 4 h15)
    (cut2_0_z_10s r 0 h12)
    (cut2_5_z_us r 0 2 h18)
    (cut5_4_z_us r 2 5 h19)
    (cut5_10_z_us r 2 4 h14)
    (cut5_0_z_10s r 2 h8)
    (cut5_2_z_us r 2 0 h20)

theorem seed28434 (r : Model) : Yes (asgn r) (seeds 28434) :=
  moveClause r 28434 (sparseMask 0x25010303a705b1072f075b0985099d09c70a5d0a970b7530ad30b3311b311f3147314f32c333c933cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6929 r) rfl
  let h6 := neg h (eq6928 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6611 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6587 r) rfl
  let h11 := neg h (eq6585 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 4 10 0 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_6_us r 4 h7)
    (cut4_0_6_10s r h5)
    (cut4_2_6_us r 0 h10)
    (cut4_6_z_us r 6 2 h17)
    (cut10_4_z_up r 4 6)
    (cut10_0_z_up r 4 10)
    (cut10_2_z_up r 4 0)
    (cut10_6_z_up r 4 2)
    (cut0_4_10_6s r h6)
    (cut0_10_z_us r 10 4 h16)
    (cut0_2_10_us r 0 h13)
    (cut0_6_10_us r 2 h9)
    (cut2_4_z_6s r 0 h11)
    (cut2_10_z_us r 0 4 h15)
    (cut2_0_z_10s r 0 h12)
    (cut2_6_z_us r 0 2 h18)
    (cut6_4_z_us r 2 6 h19)
    (cut6_10_z_us r 2 4 h14)
    (cut6_0_z_10s r 2 h8)
    (cut6_2_z_us r 2 0 h20)

theorem seed28435 (r : Model) : Yes (asgn r) (seeds 28435) :=
  moveClause r 28435 (sparseMask 0x25010b01a603d105db08a108c50985099d09d00a5d0aa90b7530ad30b33199319d31bf32e1346f3471) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7012 r) rfl
  let h6 := neg h (eq7011 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6650 r) rfl
  let h10 := neg h (eq6648 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 10 0 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_8_us r 4 h7)
    (cut4_0_8_10s r h5)
    (cut4_2_8_us r 0 h9)
    (cut4_8_z_us r 8 2 h15)
    (cut10_4_z_up r 4 8)
    (cut10_0_z_up r 4 10)
    (cut10_2_z_up r 4 0)
    (cut10_8_z_up r 4 2)
    (cut0_4_10_8s r h6)
    (cut0_10_z_us r 10 4 h14)
    (cut0_2_10_us r 0 h12)
    (cut0_8_10_us r 2 h8)
    (cut2_4_z_8s r 0 h10)
    (cut2_10_z_us r 0 4 h13)
    (cut2_0_z_10s r 0 h11)
    (cut2_8_z_us r 0 2 h16)
    (cut8_4_z_us r 2 8 h17)
    (cut8_10_z_up r 2 4 h20)
    (cut8_0_z_10p r 2 h19)
    (cut8_2_z_us r 2 0 h18)

theorem seed28436 (r : Model) : Yes (asgn r) (seeds 28436) :=
  moveClause r 28436 (sparseMask 0x25010f03e205ec092f094b0985099d0a5d0aaf0b7530ad30b331d131d531f332f134933495) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7030 r) rfl
  let h6 := neg h (eq7029 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6678 r) rfl
  let h10 := neg h (eq6676 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 4 10 0 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_9_us r 4 h7)
    (cut4_0_9_10s r h5)
    (cut4_2_9_us r 0 h9)
    (cut4_9_z_us r 9 2 h15)
    (cut10_4_z_up r 4 9)
    (cut10_0_z_up r 4 10)
    (cut10_2_z_up r 4 0)
    (cut10_9_z_up r 4 2)
    (cut0_4_10_9s r h6)
    (cut0_10_z_us r 10 4 h14)
    (cut0_2_10_us r 0 h12)
    (cut0_9_10_us r 2 h8)
    (cut2_4_z_9s r 0 h10)
    (cut2_10_z_us r 0 4 h13)
    (cut2_0_z_10s r 0 h11)
    (cut2_9_z_us r 0 2 h16)
    (cut9_4_z_up r 2 9 h18)
    (cut9_10_z_up r 2 4)
    (cut9_0_z_10p r 2)
    (cut9_2_z_up r 2 0 h17)

theorem seed28437 (r : Model) : Yes (asgn r) (seeds 28437) :=
  moveClause r 28437 (sparseMask 0x2500ff04970599066d0685098509a909bf0ac10aed0b7530af30b53107310f322f323132b7333b333d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq6858 r) rfl
  let h6 := neg h (eq6857 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6579 r) rfl
  let h11 := neg h (eq6575 r) rfl
  let h12 := neg h (eq6534 r) rfl
  let h13 := neg h (eq6531 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAlt r.q 4 10 0 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h7)
    (cut4_0_5_10s r h5)
    (cut4_3_5_us r 0 h8)
    (cut4_5_z_us r 5 3 h17)
    (cut10_4_z_up r 4 5)
    (cut10_0_z_up r 4 10)
    (cut10_3_z_up r 4 0)
    (cut10_5_z_up r 4 3)
    (cut0_4_10_5s r h6)
    (cut0_10_z_us r 10 4 h16)
    (cut0_3_10_us r 0 h13)
    (cut0_5_10_us r 3 h11)
    (cut3_4_z_5s r 0 h9)
    (cut3_10_z_us r 0 4 h15)
    (cut3_0_z_10s r 0 h12)
    (cut3_5_z_us r 0 3 h18)
    (cut5_4_z_us r 3 5 h19)
    (cut5_10_z_us r 3 4 h14)
    (cut5_0_z_10s r 3 h10)
    (cut5_3_z_us r 3 0 h20)

theorem seed28438 (r : Model) : Yes (asgn r) (seeds 28438) :=
  moveClause r 28438 (sparseMask 0x2500ff05b10609069b076f098509c70b750bc73147314f32af32b732b932bb333b333d334d33d933db) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq6937 r) rfl
  let h6 := neg h (eq6936 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6858 r) rfl
  let h9 := neg h (eq6857 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6787 r) rfl
  let h14 := neg h (eq6611 r) rfl
  let h15 := neg h (eq6607 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1220 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTestAlt r.q 4 10 0 6 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_5_us r 4 h12)
    (cut4_0_5_10s r h8)
    (cut4_6_5_us r 0 h13)
    (cut4_5_z_6s r 5 h11)
    (cut10_4_z_up r 4 5)
    (cut10_0_z_up r 4 10)
    (cut10_6_z_up r 4 0)
    (cut10_5_z_up r 4 6)
    (cut0_4_10_5s r h9)
    (cut0_10_z_us r 10 4 h17)
    (cut0_6_10_us r 0 h15)
    (cut0_5_10_6s r h6)
    (cut6_4_z_us r 0 5 h20)
    (cut6_10_z_us r 0 4 h16)
    (cut6_0_z_10s r 0 h14)
    (cut6_5_z_us r 0 6 h19)
    (cut5_4_6_us r 5 h10)
    (cut5_10_6_us r 4 h7)
    (cut5_0_6_10s r h5)
    (cut5_6_z_us r 6 0 h18)

theorem seed28439 (r : Model) : Yes (asgn r) (seeds 28439) :=
  moveClause r 28439 (sparseMask 0x2500ff05c7060f06af082d098509cd0b750c0b3185318d32b132b732c532c7333b333d335f343f3441) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq6988 r) rfl
  let h6 := neg h (eq6987 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6858 r) rfl
  let h9 := neg h (eq6857 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq6642 r) rfl
  let h15 := neg h (eq6638 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1220 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTestAlt r.q 4 10 0 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_5_us r 4 h12)
    (cut4_0_5_10s r h8)
    (cut4_7_5_us r 0 h13)
    (cut4_5_z_7s r 5 h11)
    (cut10_4_z_up r 4 5)
    (cut10_0_z_up r 4 10)
    (cut10_7_z_up r 4 0)
    (cut10_5_z_up r 4 7)
    (cut0_4_10_5s r h9)
    (cut0_10_z_us r 10 4 h17)
    (cut0_7_10_us r 0 h15)
    (cut0_5_10_7s r h6)
    (cut7_4_z_us r 0 5 h20)
    (cut7_10_z_us r 0 4 h16)
    (cut7_0_z_10s r 0 h14)
    (cut7_5_z_us r 0 7 h19)
    (cut5_4_7_us r 5 h10)
    (cut5_10_7_us r 4 h7)
    (cut5_0_7_10s r h5)
    (cut5_7_z_us r 7 0 h18)

theorem seed28440 (r : Model) : Yes (asgn r) (seeds 28440) :=
  moveClause r 28440 (sparseMask 0x2500ff01a605db061506c108d5098509d00b750c4d31bf32b332b732d332d5333b333d337334773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7016 r) rfl
  let h6 := neg h (eq7015 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6858 r) rfl
  let h9 := neg h (eq6857 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6667 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 10 0 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_5_us r 4 h12)
    (cut4_0_5_10s r h8)
    (cut4_8_5_us r 0 h13)
    (cut4_5_z_8s r 5 h11)
    (cut10_4_z_up r 4 5)
    (cut10_0_z_up r 4 10)
    (cut10_8_z_up r 4 0)
    (cut10_5_z_up r 4 8)
    (cut0_4_10_5s r h9)
    (cut0_10_z_us r 10 4 h15)
    (cut0_8_10_us r 0 h14)
    (cut0_5_10_8s r h6)
    (cut8_4_z_us r 0 5 h18)
    (cut8_10_z_up r 0 4 h20)
    (cut8_0_z_10p r 0 h19)
    (cut8_5_z_us r 0 8 h17)
    (cut5_4_8_us r 5 h10)
    (cut5_10_8_us r 4 h7)
    (cut5_0_8_10s r h5)
    (cut5_8_z_us r 8 0 h16)

theorem seed28441 (r : Model) : Yes (asgn r) (seeds 28441) :=
  moveClause r 28441 (sparseMask 0x2500ff05ec061b06d0095709850b750c8d31f332b532b732e332e5333b333d338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6858 r) rfl
  let h9 := neg h (eq6857 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6693 r) rfl
  let h15 := neg h (eq1220 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 10 0 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_5_us r 4 h12)
    (cut4_0_5_10s r h8)
    (cut4_9_5_us r 0 h13)
    (cut4_5_z_9s r 5 h11)
    (cut10_4_z_up r 4 5)
    (cut10_0_z_up r 4 10)
    (cut10_9_z_up r 4 0)
    (cut10_5_z_up r 4 9)
    (cut0_4_10_5s r h9)
    (cut0_10_z_us r 10 4 h15)
    (cut0_9_10_us r 0 h14)
    (cut0_5_10_9s r h6)
    (cut9_4_z_up r 0 5 h17)
    (cut9_10_z_up r 0 4)
    (cut9_0_z_10p r 0)
    (cut9_5_z_up r 0 9 h18)
    (cut5_4_9_us r 5 h10)
    (cut5_10_9_us r 4 h7)
    (cut5_0_9_10s r h5)
    (cut5_9_z_us r 9 0 h16)

theorem seed28442 (r : Model) : Yes (asgn r) (seeds 28442) :=
  moveClause r 28442 (sparseMask 0x25010b05da05ec087308f6096e09850b750c8d31f332df32e132ef346f347134a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7036 r) rfl
  let h6 := neg h (eq7012 r) rfl
  let h7 := neg h (eq7011 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6812 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq1220 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 4 10 0 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_8_us r 4 h9)
    (cut4_0_8_10s r h6)
    (cut4_9_8_us r 0 h10)
    (cut4_8_z_9s r 8 h8)
    (cut10_4_z_up r 4 8)
    (cut10_0_z_up r 4 10)
    (cut10_9_z_up r 4 0)
    (cut10_8_z_up r 4 9)
    (cut0_4_10_8s r h7)
    (cut0_10_z_us r 10 4 h12)
    (cut0_9_10_us r 0 h11)
    (cut0_8_10_9s r h5)
    (cut9_4_z_up r 0 8 h14)
    (cut9_10_z_up r 0 4)
    (cut9_0_z_10p r 0)
    (cut9_8_z_up r 0 9 h15)
    (cut8_4_9_up r 8 h13)
    (cut8_10_9_up r 4)
    (cut8_0_9_10p r )
    (cut8_9_z_up r 9 0 h16)

theorem seed28443 (r : Model) : Yes (asgn r) (seeds 28443) :=
  moveClause r 28443 (sparseMask 0x5f00ff01450599062506850985099109bf0a4f0b750b8130ab30b130b730b9320b320f32b735373539) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7112 r) rfl
  let h6 := neg h (eq7111 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6707 r) rfl
  let h9 := neg h (eq6705 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6532 r) rfl
  let h13 := neg h (eq6529 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTestAlt r.q 4 10 1 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h7)
    (cut4_1_5_10s r h5)
    (cut4_0_5_us r 1 h10)
    (cut4_5_z_us r 5 0 h17)
    (cut10_4_z_up r 4 5)
    (cut10_1_z_up r 4 10)
    (cut10_0_z_up r 4 1)
    (cut10_5_z_up r 4 0)
    (cut1_4_10_5s r h6)
    (cut1_10_z_us r 10 4 h15)
    (cut1_0_10_us r 1 h12)
    (cut1_5_10_us r 0 h9)
    (cut0_4_z_5s r 1 h11)
    (cut0_10_z_us r 1 4 h16)
    (cut0_1_z_10s r 1 h13)
    (cut0_5_z_us r 1 0 h18)
    (cut5_4_z_us r 0 5 h19)
    (cut5_10_z_us r 0 4 h14)
    (cut5_1_z_10s r 0 h8)
    (cut5_0_z_us r 0 1 h20)

theorem seed28444 (r : Model) : Yes (asgn r) (seeds 28444) :=
  moveClause r 28444 (sparseMask 0x5f010f01c005ec0913094b098509910a4f0b750c8d30ab30b130c730c9322732f138a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq137 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq6820 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6544 r) rfl
  let h10 := neg h (eq6543 r) rfl
  let h11 := neg h (eq6532 r) rfl
  let h12 := neg h (eq6529 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAlt r.q 4 10 1 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_9_us r 4 h7)
    (cut4_1_9_10s r h5)
    (cut4_0_9_us r 1 h9)
    (cut4_9_z_us r 9 0 h15)
    (cut10_4_z_up r 4 9)
    (cut10_1_z_up r 4 10)
    (cut10_0_z_up r 4 1)
    (cut10_9_z_up r 4 0)
    (cut1_4_10_9s r h6)
    (cut1_10_z_us r 10 4 h13)
    (cut1_0_10_us r 1 h11)
    (cut1_9_10_us r 0 h8)
    (cut0_4_z_9s r 1 h10)
    (cut0_10_z_us r 1 4 h14)
    (cut0_1_z_10s r 1 h12)
    (cut0_9_z_us r 1 0 h16)
    (cut9_4_z_up r 0 9 h18)
    (cut9_10_z_up r 0 4)
    (cut9_1_z_10p r 0)
    (cut9_0_z_up r 0 1 h17)

theorem seed28445 (r : Model) : Yes (asgn r) (seeds 28445) :=
  moveClause r 28445 (sparseMask 0x5f00ff038f0599065506850991099d09bf09e30a8b0b7530d930dd320b320f3297329932b735373539) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7112 r) rfl
  let h6 := neg h (eq7111 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTestAlt r.q 4 10 1 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h7)
    (cut4_1_5_10s r h5)
    (cut4_2_5_us r 1 h12)
    (cut4_5_z_us r 5 2 h17)
    (cut10_4_z_up r 4 5)
    (cut10_1_z_up r 4 10)
    (cut10_2_z_up r 4 1)
    (cut10_5_z_up r 4 2)
    (cut1_4_10_5s r h6)
    (cut1_10_z_us r 10 4 h16)
    (cut1_2_10_us r 1 h9)
    (cut1_5_10_us r 2 h11)
    (cut2_4_z_5s r 1 h13)
    (cut2_10_z_us r 1 4 h15)
    (cut2_1_z_10s r 1 h8)
    (cut2_5_z_us r 1 2 h18)
    (cut5_4_z_us r 2 5 h19)
    (cut5_10_z_us r 2 4 h14)
    (cut5_1_z_10s r 2 h10)
    (cut5_2_z_us r 2 1 h20)

theorem seed28446 (r : Model) : Yes (asgn r) (seeds 28446) :=
  moveClause r 28446 (sparseMask 0x5f00ff04970599066d0685099109a909bf09f90aed0b7531fb31ff320b320f322f323132b735373539) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7112 r) rfl
  let h6 := neg h (eq7111 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAlt r.q 4 10 1 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h7)
    (cut4_1_5_10s r h5)
    (cut4_3_5_us r 1 h8)
    (cut4_5_z_us r 5 3 h17)
    (cut10_4_z_up r 4 5)
    (cut10_1_z_up r 4 10)
    (cut10_3_z_up r 4 1)
    (cut10_5_z_up r 4 3)
    (cut1_4_10_5s r h6)
    (cut1_10_z_us r 10 4 h16)
    (cut1_3_10_us r 1 h13)
    (cut1_5_10_us r 3 h11)
    (cut3_4_z_5s r 1 h9)
    (cut3_10_z_us r 1 4 h15)
    (cut3_1_z_10s r 1 h12)
    (cut3_5_z_us r 1 3 h18)
    (cut5_4_z_us r 3 5 h19)
    (cut5_10_z_us r 3 4 h14)
    (cut5_1_z_10s r 3 h10)
    (cut5_3_z_us r 3 1 h20)

theorem seed28447 (r : Model) : Yes (asgn r) (seeds 28447) :=
  moveClause r 28447 (sparseMask 0x5f010304af05b10745075b099109a909c709f90af90b7531fb31ff321332173241324332c336413643) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7245 r) rfl
  let h6 := neg h (eq7244 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 4 10 1 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_6_us r 4 h7)
    (cut4_1_6_10s r h5)
    (cut4_3_6_us r 1 h8)
    (cut4_6_z_us r 6 3 h17)
    (cut10_4_z_up r 4 6)
    (cut10_1_z_up r 4 10)
    (cut10_3_z_up r 4 1)
    (cut10_6_z_up r 4 3)
    (cut1_4_10_6s r h6)
    (cut1_10_z_us r 10 4 h16)
    (cut1_3_10_us r 1 h13)
    (cut1_6_10_us r 3 h11)
    (cut3_4_z_6s r 1 h9)
    (cut3_10_z_us r 1 4 h15)
    (cut3_1_z_10s r 1 h12)
    (cut3_6_z_us r 1 3 h18)
    (cut6_4_z_us r 3 6 h19)
    (cut6_10_z_us r 3 4 h14)
    (cut6_1_z_10s r 3 h10)
    (cut6_3_z_us r 3 1 h20)

theorem seed28448 (r : Model) : Yes (asgn r) (seeds 28448) :=
  moveClause r 28448 (sparseMask 0x5f00ff05b10609069b076f099109c70a2b0b753213321732af32b732b932bb334d3537353936453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq7112 r) rfl
  let h8 := neg h (eq7111 r) rfl
  let h9 := neg h (eq6866 r) rfl
  let h10 := neg h (eq6793 r) rfl
  let h11 := neg h (eq6792 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6787 r) rfl
  let h14 := neg h (eq6711 r) rfl
  let h15 := neg h (eq6709 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTestAlt r.q 4 10 1 6 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_5_us r 4 h12)
    (cut4_1_5_10s r h7)
    (cut4_6_5_us r 1 h13)
    (cut4_5_z_6s r 5 h11)
    (cut10_4_z_up r 4 5)
    (cut10_1_z_up r 4 10)
    (cut10_6_z_up r 4 1)
    (cut10_5_z_up r 4 6)
    (cut1_4_10_5s r h8)
    (cut1_10_z_us r 10 4 h17)
    (cut1_6_10_us r 1 h15)
    (cut1_5_10_6s r h6)
    (cut6_4_z_us r 1 5 h20)
    (cut6_10_z_us r 1 4 h16)
    (cut6_1_z_10s r 1 h14)
    (cut6_5_z_us r 1 6 h19)
    (cut5_4_6_us r 5 h10)
    (cut5_10_6_us r 4 h9)
    (cut5_1_6_10s r h5)
    (cut5_6_z_us r 6 1 h18)

theorem seed28449 (r : Model) : Yes (asgn r) (seeds 28449) :=
  moveClause r 28449 (sparseMask 0x5f00ff05c7060f06af082d099109cd0a370b75321b321f32b132b732c532c7335f35373539374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq777 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq7112 r) rfl
  let h8 := neg h (eq7111 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6799 r) rfl
  let h11 := neg h (eq6798 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6788 r) rfl
  let h14 := neg h (eq6715 r) rfl
  let h15 := neg h (eq6713 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTestAlt r.q 4 10 1 7 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_5_us r 4 h12)
    (cut4_1_5_10s r h7)
    (cut4_7_5_us r 1 h13)
    (cut4_5_z_7s r 5 h11)
    (cut10_4_z_up r 4 5)
    (cut10_1_z_up r 4 10)
    (cut10_7_z_up r 4 1)
    (cut10_5_z_up r 4 7)
    (cut1_4_10_5s r h8)
    (cut1_10_z_us r 10 4 h17)
    (cut1_7_10_us r 1 h15)
    (cut1_5_10_7s r h6)
    (cut7_4_z_us r 1 5 h20)
    (cut7_10_z_us r 1 4 h16)
    (cut7_1_z_10s r 1 h14)
    (cut7_5_z_us r 1 7 h19)
    (cut5_4_7_us r 5 h10)
    (cut5_10_7_us r 4 h9)
    (cut5_1_7_10s r h5)
    (cut5_7_z_us r 7 1 h18)

theorem seed28450 (r : Model) : Yes (asgn r) (seeds 28450) :=
  moveClause r 28450 (sparseMask 0x5f010305c706ed0781083d099109cd0a370b75321b321f32bd32c332c932cb33e736413643374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7245 r) rfl
  let h8 := neg h (eq7244 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6801 r) rfl
  let h11 := neg h (eq6800 r) rfl
  let h12 := neg h (eq6797 r) rfl
  let h13 := neg h (eq6794 r) rfl
  let h14 := neg h (eq6715 r) rfl
  let h15 := neg h (eq6713 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTestAlt r.q 4 10 1 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_6_us r 4 h12)
    (cut4_1_6_10s r h7)
    (cut4_7_6_us r 1 h13)
    (cut4_6_z_7s r 6 h11)
    (cut10_4_z_up r 4 6)
    (cut10_1_z_up r 4 10)
    (cut10_7_z_up r 4 1)
    (cut10_6_z_up r 4 7)
    (cut1_4_10_6s r h8)
    (cut1_10_z_us r 10 4 h17)
    (cut1_7_10_us r 1 h15)
    (cut1_6_10_7s r h6)
    (cut7_4_z_us r 1 6 h20)
    (cut7_10_z_us r 1 4 h16)
    (cut7_1_z_10s r 1 h14)
    (cut7_6_z_us r 1 7 h19)
    (cut6_4_7_us r 6 h10)
    (cut6_10_7_us r 4 h9)
    (cut6_1_7_10s r h5)
    (cut6_7_z_us r 7 1 h18)

theorem seed28451 (r : Model) : Yes (asgn r) (seeds 28451) :=
  moveClause r 28451 (sparseMask 0x5f00ff02c005db061506c108d5099109d00a410b75322332b332b732d332d533733537353938233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7112 r) rfl
  let h8 := neg h (eq7111 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6806 r) rfl
  let h11 := neg h (eq6805 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6789 r) rfl
  let h14 := neg h (eq6717 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 10 1 8 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_5_us r 4 h12)
    (cut4_1_5_10s r h7)
    (cut4_8_5_us r 1 h13)
    (cut4_5_z_8s r 5 h11)
    (cut10_4_z_up r 4 5)
    (cut10_1_z_up r 4 10)
    (cut10_8_z_up r 4 1)
    (cut10_5_z_up r 4 8)
    (cut1_4_10_5s r h8)
    (cut1_10_z_us r 10 4 h15)
    (cut1_8_10_us r 1 h14)
    (cut1_5_10_8s r h6)
    (cut8_4_z_us r 1 5 h18)
    (cut8_10_z_up r 1 4 h20)
    (cut8_1_z_10p r 1 h19)
    (cut8_5_z_us r 1 8 h17)
    (cut5_4_8_us r 5 h10)
    (cut5_10_8_us r 4 h9)
    (cut5_1_8_10s r h5)
    (cut5_8_z_us r 8 1 h16)

theorem seed28452 (r : Model) : Yes (asgn r) (seeds 28452) :=
  moveClause r 28452 (sparseMask 0x5f00ff05ec061b06d0095709910a490b75322732b532b732e332e533873537353938ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq7112 r) rfl
  let h8 := neg h (eq7111 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6719 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 10 1 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_5_us r 4 h12)
    (cut4_1_5_10s r h7)
    (cut4_9_5_us r 1 h13)
    (cut4_5_z_9s r 5 h11)
    (cut10_4_z_up r 4 5)
    (cut10_1_z_up r 4 10)
    (cut10_9_z_up r 4 1)
    (cut10_5_z_up r 4 9)
    (cut1_4_10_5s r h8)
    (cut1_10_z_us r 10 4 h15)
    (cut1_9_10_us r 1 h14)
    (cut1_5_10_9s r h6)
    (cut9_4_z_up r 1 5 h17)
    (cut9_10_z_up r 1 4)
    (cut9_1_z_10p r 1)
    (cut9_5_z_up r 1 9 h18)
    (cut5_4_9_us r 5 h10)
    (cut5_10_9_us r 4 h9)
    (cut5_1_9_10s r h5)
    (cut5_9_z_us r 9 1 h16)

theorem seed28453 (r : Model) : Yes (asgn r) (seeds 28453) :=
  moveClause r 28453 (sparseMask 0x9f00ff01450599062506850985099d09bf09d10b750b8130ad30b330b730b9320d321132b735873589) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1474 r) rfl
  let h5 := neg h (eq7152 r) rfl
  let h6 := neg h (eq7151 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6708 r) rfl
  let h9 := neg h (eq6706 r) rfl
  let h10 := neg h (eq6536 r) rfl
  let h11 := neg h (eq6535 r) rfl
  let h12 := neg h (eq6533 r) rfl
  let h13 := neg h (eq6530 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq788 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTestAlt r.q 4 10 2 0 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h7)
    (cut4_2_5_10s r h5)
    (cut4_0_5_us r 2 h10)
    (cut4_5_z_us r 5 0 h17)
    (cut10_4_z_up r 4 5)
    (cut10_2_z_up r 4 10)
    (cut10_0_z_up r 4 2)
    (cut10_5_z_up r 4 0)
    (cut2_4_10_5s r h6)
    (cut2_10_z_us r 10 4 h15)
    (cut2_0_10_us r 2 h12)
    (cut2_5_10_us r 0 h9)
    (cut0_4_z_5s r 2 h11)
    (cut0_10_z_us r 2 4 h16)
    (cut0_2_z_10s r 2 h13)
    (cut0_5_z_us r 2 0 h18)
    (cut5_4_z_us r 0 5 h19)
    (cut5_10_z_us r 0 4 h14)
    (cut5_2_z_10s r 0 h8)
    (cut5_0_z_us r 0 2 h20)

theorem seed28454 (r : Model) : Yes (asgn r) (seeds 28454) :=
  moveClause r 28454 (sparseMask 0x9f010b01ab03ce05db087d08c50985099d09d009d10b750c4d30ad30b330c330c5322532e138473849) (by decide +kernel) fun h =>
  let h0 := neg h (eq135 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7504 r) rfl
  let h6 := neg h (eq7503 r) rfl
  let h7 := neg h (eq6812 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6542 r) rfl
  let h10 := neg h (eq6541 r) rfl
  let h11 := neg h (eq6533 r) rfl
  let h12 := neg h (eq6530 r) rfl
  let h13 := neg h (eq1232 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq488 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 4 10 2 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_8_us r 4 h7)
    (cut4_2_8_10s r h5)
    (cut4_0_8_us r 2 h9)
    (cut4_8_z_us r 8 0 h15)
    (cut10_4_z_up r 4 8)
    (cut10_2_z_up r 4 10)
    (cut10_0_z_up r 4 2)
    (cut10_8_z_up r 4 0)
    (cut2_4_10_8s r h6)
    (cut2_10_z_us r 10 4 h13)
    (cut2_0_10_us r 2 h11)
    (cut2_8_10_us r 0 h8)
    (cut0_4_z_8s r 2 h10)
    (cut0_10_z_us r 2 4 h14)
    (cut0_2_z_10s r 2 h12)
    (cut0_8_z_us r 2 0 h16)
    (cut8_4_z_us r 0 8 h17)
    (cut8_10_z_up r 0 4 h20)
    (cut8_2_z_10p r 0 h19)
    (cut8_0_z_us r 0 2 h18)

theorem seed28455 (r : Model) : Yes (asgn r) (seeds 28455) :=
  moveClause r 28455 (sparseMask 0x9f00ff02810599063d06850991099d09bf0a1d0a5f0b7530d730db320d32113297329932b735873589) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7152 r) rfl
  let h6 := neg h (eq7151 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTestAlt r.q 4 10 2 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h7)
    (cut4_2_5_10s r h5)
    (cut4_1_5_us r 2 h12)
    (cut4_5_z_us r 5 1 h17)
    (cut10_4_z_up r 4 5)
    (cut10_2_z_up r 4 10)
    (cut10_1_z_up r 4 2)
    (cut10_5_z_up r 4 1)
    (cut2_4_10_5s r h6)
    (cut2_10_z_us r 10 4 h15)
    (cut2_1_10_us r 2 h8)
    (cut2_5_10_us r 1 h11)
    (cut1_4_z_5s r 2 h13)
    (cut1_10_z_us r 2 4 h16)
    (cut1_2_z_10s r 2 h9)
    (cut1_5_z_us r 2 1 h18)
    (cut5_4_z_us r 1 5 h19)
    (cut5_10_z_us r 1 4 h14)
    (cut5_2_z_10s r 1 h10)
    (cut5_1_z_us r 1 2 h20)

theorem seed28456 (r : Model) : Yes (asgn r) (seeds 28456) :=
  moveClause r 28456 (sparseMask 0x9f0103029905b10719075b0991099d09c70a2b0a5f0b753119311d321532193297329932c33689368b) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7281 r) rfl
  let h6 := neg h (eq7280 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 4 10 2 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_6_us r 4 h7)
    (cut4_2_6_10s r h5)
    (cut4_1_6_us r 2 h12)
    (cut4_6_z_us r 6 1 h17)
    (cut10_4_z_up r 4 6)
    (cut10_2_z_up r 4 10)
    (cut10_1_z_up r 4 2)
    (cut10_6_z_up r 4 1)
    (cut2_4_10_6s r h6)
    (cut2_10_z_us r 10 4 h15)
    (cut2_1_10_us r 2 h8)
    (cut2_6_10_us r 1 h11)
    (cut1_4_z_6s r 2 h13)
    (cut1_10_z_us r 2 4 h16)
    (cut1_2_z_10s r 2 h9)
    (cut1_6_z_us r 2 1 h18)
    (cut6_4_z_us r 1 6 h19)
    (cut6_10_z_us r 1 4 h14)
    (cut6_2_z_10s r 1 h10)
    (cut6_1_z_us r 1 2 h20)

theorem seed28457 (r : Model) : Yes (asgn r) (seeds 28457) :=
  moveClause r 28457 (sparseMask 0x9f00ff04970599066d0685099d09a909bf0a6d0aed0b7531fd3201320d3211322f323132b735873589) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7152 r) rfl
  let h6 := neg h (eq7151 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6724 r) rfl
  let h9 := neg h (eq6723 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6700 r) rfl
  let h13 := neg h (eq6698 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq589 r) rfl
  fiveTestAlt r.q 4 10 2 3 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h7)
    (cut4_2_5_10s r h5)
    (cut4_3_5_us r 2 h8)
    (cut4_5_z_us r 5 3 h17)
    (cut10_4_z_up r 4 5)
    (cut10_2_z_up r 4 10)
    (cut10_3_z_up r 4 2)
    (cut10_5_z_up r 4 3)
    (cut2_4_10_5s r h6)
    (cut2_10_z_us r 10 4 h16)
    (cut2_3_10_us r 2 h13)
    (cut2_5_10_us r 3 h11)
    (cut3_4_z_5s r 2 h9)
    (cut3_10_z_us r 2 4 h15)
    (cut3_2_z_10s r 2 h12)
    (cut3_5_z_us r 2 3 h18)
    (cut5_4_z_us r 3 5 h19)
    (cut5_10_z_us r 3 4 h14)
    (cut5_2_z_10s r 3 h10)
    (cut5_3_z_us r 3 2 h20)

theorem seed28458 (r : Model) : Yes (asgn r) (seeds 28458) :=
  moveClause r 28458 (sparseMask 0x9f010304af05b10745075b099d09a909c70a6d0af90b7531fd3201321532193241324332c33689368b) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7281 r) rfl
  let h6 := neg h (eq7280 r) rfl
  let h7 := neg h (eq6797 r) rfl
  let h8 := neg h (eq6733 r) rfl
  let h9 := neg h (eq6732 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6700 r) rfl
  let h13 := neg h (eq6698 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq943 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq730 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 4 10 2 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_6_us r 4 h7)
    (cut4_2_6_10s r h5)
    (cut4_3_6_us r 2 h8)
    (cut4_6_z_us r 6 3 h17)
    (cut10_4_z_up r 4 6)
    (cut10_2_z_up r 4 10)
    (cut10_3_z_up r 4 2)
    (cut10_6_z_up r 4 3)
    (cut2_4_10_6s r h6)
    (cut2_10_z_us r 10 4 h16)
    (cut2_3_10_us r 2 h13)
    (cut2_6_10_us r 3 h11)
    (cut3_4_z_6s r 2 h9)
    (cut3_10_z_us r 2 4 h15)
    (cut3_2_z_10s r 2 h12)
    (cut3_6_z_us r 2 3 h18)
    (cut6_4_z_us r 3 6 h19)
    (cut6_10_z_us r 3 4 h14)
    (cut6_2_z_10s r 3 h10)
    (cut6_3_z_us r 3 2 h20)

theorem seed28459 (r : Model) : Yes (asgn r) (seeds 28459) :=
  moveClause r 28459 (sparseMask 0xd900ff02810599063d0685099109a909bf0a1d0ac30b7530d730db31fb31ff329f32a132b735c335c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7182 r) rfl
  let h6 := neg h (eq7181 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTestAlt r.q 4 10 3 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h7)
    (cut4_3_5_10s r h5)
    (cut4_1_5_us r 3 h12)
    (cut4_5_z_us r 5 1 h17)
    (cut10_4_z_up r 4 5)
    (cut10_3_z_up r 4 10)
    (cut10_1_z_up r 4 3)
    (cut10_5_z_up r 4 1)
    (cut3_4_10_5s r h6)
    (cut3_10_z_us r 10 4 h15)
    (cut3_1_10_us r 3 h10)
    (cut3_5_10_us r 1 h9)
    (cut1_4_z_5s r 3 h13)
    (cut1_10_z_us r 3 4 h16)
    (cut1_3_z_10s r 3 h11)
    (cut1_5_z_us r 3 1 h18)
    (cut5_4_z_us r 1 5 h19)
    (cut5_10_z_us r 1 4 h14)
    (cut5_3_z_10s r 1 h8)
    (cut5_1_z_us r 1 3 h20)

theorem seed28460 (r : Model) : Yes (asgn r) (seeds 28460) :=
  moveClause r 28460 (sparseMask 0xd900ff038f059906550685099d09a909bf0a8b0ad10b7530d930dd31fd3201329f32a132b735c335c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7182 r) rfl
  let h6 := neg h (eq7181 r) rfl
  let h7 := neg h (eq6791 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6700 r) rfl
  let h11 := neg h (eq6698 r) rfl
  let h12 := neg h (eq6554 r) rfl
  let h13 := neg h (eq6552 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq836 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq718 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTestAlt r.q 4 10 3 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h7)
    (cut4_3_5_10s r h5)
    (cut4_2_5_us r 3 h12)
    (cut4_5_z_us r 5 2 h17)
    (cut10_4_z_up r 4 5)
    (cut10_3_z_up r 4 10)
    (cut10_2_z_up r 4 3)
    (cut10_5_z_up r 4 2)
    (cut3_4_10_5s r h6)
    (cut3_10_z_us r 10 4 h15)
    (cut3_2_10_us r 3 h10)
    (cut3_5_10_us r 2 h9)
    (cut2_4_z_5s r 3 h13)
    (cut2_10_z_us r 3 4 h16)
    (cut2_3_z_10s r 3 h11)
    (cut2_5_z_us r 3 2 h18)
    (cut5_4_z_us r 2 5 h19)
    (cut5_10_z_us r 2 4 h14)
    (cut5_3_z_10s r 2 h8)
    (cut5_2_z_us r 2 3 h20)

theorem seed28461 (r : Model) : Yes (asgn r) (seeds 28461) :=
  moveClause r 28461 (sparseMask 0xd900ff05ec061b06d0095709a90b110b7532ad32b532b732e332e5338735c335c538cf38d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq110 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7572 r) rfl
  let h6 := neg h (eq7571 r) rfl
  let h7 := neg h (eq7182 r) rfl
  let h8 := neg h (eq7181 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6814 r) rfl
  let h11 := neg h (eq6813 r) rfl
  let h12 := neg h (eq6791 r) rfl
  let h13 := neg h (eq6790 r) rfl
  let h14 := neg h (eq6786 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 10 3 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_5_us r 4 h12)
    (cut4_3_5_10s r h7)
    (cut4_9_5_us r 3 h13)
    (cut4_5_z_9s r 5 h11)
    (cut10_4_z_up r 4 5)
    (cut10_3_z_up r 4 10)
    (cut10_9_z_up r 4 3)
    (cut10_5_z_up r 4 9)
    (cut3_4_10_5s r h8)
    (cut3_10_z_us r 10 4 h15)
    (cut3_9_10_us r 3 h14)
    (cut3_5_10_9s r h6)
    (cut9_4_z_up r 3 5 h17)
    (cut9_10_z_up r 3 4)
    (cut9_3_z_10p r 3)
    (cut9_5_z_up r 3 9 h18)
    (cut5_4_9_us r 5 h10)
    (cut5_10_9_us r 4 h9)
    (cut5_3_9_10s r h5)
    (cut5_9_z_us r 9 3 h16)

theorem seed28462 (r : Model) : Yes (asgn r) (seeds 28462) :=
  moveClause r 28462 (sparseMask 0x51b05db062106be06e70791086908e309bf09c709d00b7532bf32d932e1338b338d35df370b38833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq7345 r) rfl
  let h8 := neg h (eq7195 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6812 r) rfl
  let h12 := neg h (eq6808 r) rfl
  let h13 := neg h (eq6795 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 5 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_8_us r 4 h11)
    (cut4_5_8_10s r h6)
    (cut4_6_8_5s r h8)
    (cut4_8_z_6s r 8 h13)
    (cut10_4_z_up r 4 8)
    (cut10_5_z_up r 4 10)
    (cut10_6_z_up r 4 5)
    (cut10_8_z_up r 4 6)
    (cut5_4_10_8s r h5)
    (cut5_10_z_us r 10 4 h15)
    (cut5_6_10_us r 5 h10)
    (cut5_8_10_6s r h7)
    (cut6_4_z_8s r 5 h12)
    (cut6_10_z_us r 5 4 h14)
    (cut6_5_z_10s r 5 h9)
    (cut6_8_z_us r 5 6 h16)
    (cut8_4_z_us r 6 8 h18)
    (cut8_10_z_up r 6 4 h20)
    (cut8_5_z_10p r 6 h19)
    (cut8_6_z_us r 6 5 h17)

theorem seed28463 (r : Model) : Yes (asgn r) (seeds 28463) :=
  moveClause r 28463 (sparseMask 0x52105ec062106e7079e0901096109bf09c70b7532c132e932f1338b338d35e7370d38db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7346 r) rfl
  let h8 := neg h (eq7199 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6816 r) rfl
  let h13 := neg h (eq6796 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTest r.q 4 10 5 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_9_us r 4 h11)
    (cut4_5_9_10s r h6)
    (cut4_6_9_5s r h8)
    (cut4_9_z_6s r 9 h13)
    (cut10_4_z_up r 4 9)
    (cut10_5_z_up r 4 10)
    (cut10_6_z_up r 4 5)
    (cut10_9_z_up r 4 6)
    (cut5_4_10_9s r h5)
    (cut5_10_z_us r 10 4 h15)
    (cut5_6_10_us r 5 h10)
    (cut5_9_10_6s r h7)
    (cut6_4_z_9s r 5 h12)
    (cut6_10_z_us r 5 4 h14)
    (cut6_5_z_10s r 5 h9)
    (cut6_9_z_us r 5 6 h16)
    (cut9_4_z_up r 6 9 h17)
    (cut9_10_z_up r 6 4)
    (cut9_5_z_10p r 6)
    (cut9_6_z_up r 6 5 h18)

theorem seed28464 (r : Model) : Yes (asgn r) (seeds 28464) :=
  moveClause r 28464 (sparseMask 0x51b05db062106be07b1084b086d08ef09bf09cd09d00b7532cd32dd32e13391339335e137fb38833885) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7534 r) rfl
  let h6 := neg h (eq7533 r) rfl
  let h7 := neg h (eq7465 r) rfl
  let h8 := neg h (eq7196 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6812 r) rfl
  let h12 := neg h (eq6810 r) rfl
  let h13 := neg h (eq6802 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 5 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_8_us r 4 h11)
    (cut4_5_8_10s r h6)
    (cut4_7_8_5s r h8)
    (cut4_8_z_7s r 8 h13)
    (cut10_4_z_up r 4 8)
    (cut10_5_z_up r 4 10)
    (cut10_7_z_up r 4 5)
    (cut10_8_z_up r 4 7)
    (cut5_4_10_8s r h5)
    (cut5_10_z_us r 10 4 h15)
    (cut5_7_10_us r 5 h10)
    (cut5_8_10_7s r h7)
    (cut7_4_z_8s r 5 h12)
    (cut7_10_z_us r 5 4 h14)
    (cut7_5_z_10s r 5 h9)
    (cut7_8_z_us r 5 7 h16)
    (cut8_4_z_us r 7 8 h18)
    (cut8_10_z_up r 7 4 h20)
    (cut8_5_z_10p r 7 h19)
    (cut8_7_z_us r 7 5 h17)

theorem seed28465 (r : Model) : Yes (asgn r) (seeds 28465) :=
  moveClause r 28465 (sparseMask 0x52105ec062107b108560905096909bf09cd0b7532cf32ed32f13391339335e937fd38db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7466 r) rfl
  let h8 := neg h (eq7200 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6820 r) rfl
  let h12 := neg h (eq6818 r) rfl
  let h13 := neg h (eq6803 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 4 10 5 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_9_us r 4 h11)
    (cut4_5_9_10s r h6)
    (cut4_7_9_5s r h8)
    (cut4_9_z_7s r 9 h13)
    (cut10_4_z_up r 4 9)
    (cut10_5_z_up r 4 10)
    (cut10_7_z_up r 4 5)
    (cut10_9_z_up r 4 7)
    (cut5_4_10_9s r h5)
    (cut5_10_z_us r 10 4 h15)
    (cut5_7_10_us r 5 h10)
    (cut5_9_10_7s r h7)
    (cut7_4_z_9s r 5 h12)
    (cut7_10_z_us r 5 4 h14)
    (cut7_5_z_10s r 5 h9)
    (cut7_9_z_us r 5 7 h16)
    (cut9_4_z_up r 7 9 h17)
    (cut9_10_z_up r 7 4)
    (cut9_5_z_10p r 7)
    (cut9_7_z_up r 7 5 h18)

theorem seed28466 (r : Model) : Yes (asgn r) (seeds 28466) :=
  moveClause r 28466 (sparseMask 0x50f05db062106be06f30791086508e309bf09d00b7532c332d732d9339733f535d136ed36ef38973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq649 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq7331 r) rfl
  let h8 := neg h (eq7330 r) rfl
  let h9 := neg h (eq7188 r) rfl
  let h10 := neg h (eq6950 r) rfl
  let h11 := neg h (eq6903 r) rfl
  let h12 := neg h (eq6808 r) rfl
  let h13 := neg h (eq6807 r) rfl
  let h14 := neg h (eq6797 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq751 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_6_us r 4 h14)
    (cut4_5_6_10s r h8)
    (cut4_8_6_5s r h9)
    (cut4_6_z_8s r 6 h13)
    (cut10_4_z_up r 4 6)
    (cut10_5_z_up r 4 10)
    (cut10_8_z_up r 4 5)
    (cut10_6_z_up r 4 8)
    (cut5_4_10_6s r h7)
    (cut5_10_z_us r 10 4 h15)
    (cut5_8_10_us r 5 h11)
    (cut5_6_10_8s r h6)
    (cut8_4_z_us r 5 6 h18)
    (cut8_10_z_up r 5 4 h20)
    (cut8_5_z_10p r 5 h19)
    (cut8_6_z_us r 5 8 h17)
    (cut6_4_8_us r 6 h12)
    (cut6_10_8_us r 4 h10)
    (cut6_5_8_10s r h5)
    (cut6_8_z_us r 8 5 h16)

theorem seed28467 (r : Model) : Yes (asgn r) (seeds 28467) :=
  moveClause r 28467 (sparseMask 0x52105da05ec062106be086508f60909096e09bf09d00b7532df32f1339735eb389d38db38dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7578 r) rfl
  let h6 := neg h (eq7577 r) rfl
  let h7 := neg h (eq7546 r) rfl
  let h8 := neg h (eq7201 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6811 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 5 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_9_us r 4 h10)
    (cut4_5_9_10s r h6)
    (cut4_8_9_5s r h8)
    (cut4_9_z_8s r 9 h11)
    (cut10_4_z_up r 4 9)
    (cut10_5_z_up r 4 10)
    (cut10_8_z_up r 4 5)
    (cut10_9_z_up r 4 8)
    (cut5_4_10_9s r h5)
    (cut5_10_z_us r 10 4 h12)
    (cut5_8_10_us r 5 h9)
    (cut5_9_10_8s r h7)
    (cut8_4_z_9p r 5 h13)
    (cut8_10_z_up r 5 4 h18)
    (cut8_5_z_10p r 5 h15)
    (cut8_9_z_up r 5 8 h17)
    (cut9_4_z_up r 8 9 h14)
    (cut9_10_z_up r 8 4)
    (cut9_5_z_10p r 8)
    (cut9_8_z_up r 8 5 h16)

theorem seed28468 (r : Model) : Yes (asgn r) (seeds 28468) :=
  moveClause r 28468 (sparseMask 0x51505ec062106aa07c1085608fd096909bf09ca0b7532d132eb32ed339b35db37db37dd38eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7450 r) rfl
  let h7 := neg h (eq7449 r) rfl
  let h8 := neg h (eq7193 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6817 r) rfl
  let h12 := neg h (eq6804 r) rfl
  let h13 := neg h (eq1249 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq759 r) rfl
  let h16 := pos h (eq854 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 4 10 5 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_7_us r 4 h12)
    (cut4_5_7_10s r h7)
    (cut4_9_7_5s r h8)
    (cut4_7_z_9s r 7 h11)
    (cut10_4_z_up r 4 7)
    (cut10_5_z_up r 4 10)
    (cut10_9_z_up r 4 5)
    (cut10_7_z_up r 4 9)
    (cut5_4_10_7s r h6)
    (cut5_10_z_us r 10 4 h13)
    (cut5_9_10_us r 5 h9)
    (cut5_7_10_9s r h5)
    (cut9_4_z_up r 5 7 h15)
    (cut9_10_z_up r 5 4)
    (cut9_5_z_10p r 5)
    (cut9_7_z_up r 5 9 h17)
    (cut7_4_9_us r 7 h10)
    (cut7_10_9_up r 4 h18)
    (cut7_5_9_10p r h16)
    (cut7_9_z_us r 9 5 h14)

theorem seed28469 (r : Model) : Yes (asgn r) (seeds 28469) :=
  moveClause r 28469 (sparseMask 0x51b05da05ec0621087308f608fd096e09bf0b7532e132ef339b35e33883388538ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq786 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7534 r) rfl
  let h7 := neg h (eq7533 r) rfl
  let h8 := neg h (eq7197 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6819 r) rfl
  let h11 := neg h (eq6812 r) rfl
  let h12 := neg h (eq1249 r) rfl
  let h13 := pos h (eq750 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 4 10 5 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_8_us r 4 h11)
    (cut4_5_8_10s r h7)
    (cut4_9_8_5s r h8)
    (cut4_8_z_9s r 8 h10)
    (cut10_4_z_up r 4 8)
    (cut10_5_z_up r 4 10)
    (cut10_9_z_up r 4 5)
    (cut10_8_z_up r 4 9)
    (cut5_4_10_8s r h6)
    (cut5_10_z_us r 10 4 h12)
    (cut5_9_10_us r 5 h9)
    (cut5_8_10_9s r h5)
    (cut9_4_z_up r 5 8 h14)
    (cut9_10_z_up r 5 4)
    (cut9_5_z_10p r 5)
    (cut9_8_z_up r 5 9 h15)
    (cut8_4_9_up r 8 h13)
    (cut8_10_9_up r 4)
    (cut8_5_9_10p r )
    (cut8_9_z_up r 9 5 h16)

theorem seed28470 (r : Model) : Yes (asgn r) (seeds 28470) :=
  moveClause r 28470 (sparseMask 0xff016902f90599068509bf09c70a8b0b7531233127314d3215321932b732f9338b338d3547354935ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq382 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7203 r) rfl
  let h6 := neg h (eq7120 r) rfl
  let h7 := neg h (eq7119 r) rfl
  let h8 := neg h (eq6898 r) rfl
  let h9 := neg h (eq6897 r) rfl
  let h10 := neg h (eq6824 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq6591 r) rfl
  let h16 := neg h (eq6589 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTestAlt r.q 4 10 6 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h11)
    (cut4_6_5_10s r h5)
    (cut4_2_5_6s r h6)
    (cut4_5_z_us r 5 2 h19)
    (cut10_4_z_up r 4 5)
    (cut10_6_z_up r 4 10)
    (cut10_2_z_up r 4 6)
    (cut10_5_z_up r 4 2)
    (cut6_4_10_us r 5 h10)
    (cut6_10_z_us r 10 4 h17)
    (cut6_2_10_us r 6 h12)
    (cut6_5_10_us r 2 h8)
    (cut2_4_6_5s r h7)
    (cut2_10_6_us r 4 h14)
    (cut2_6_z_10s r 6 h13)
    (cut2_5_6_us r 2 h16)
    (cut5_4_z_us r 2 5 h20)
    (cut5_10_z_us r 2 4 h18)
    (cut5_6_z_10s r 2 h9)
    (cut5_2_z_6s r 2 h15)

theorem seed28471 (r : Model) : Yes (asgn r) (seeds 28471) :=
  moveClause r 28471 (sparseMask 0x51505c7060906af06ff07b109c709cd0b7532b132d13341334d338b338d3407340936cf36d137df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq7316 r) rfl
  let h8 := neg h (eq7315 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6898 r) rfl
  let h12 := neg h (eq6897 r) rfl
  let h13 := neg h (eq6866 r) rfl
  let h14 := neg h (eq6860 r) rfl
  let h15 := neg h (eq6804 r) rfl
  let h16 := neg h (eq6788 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 4 10 6 5 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_7_us r 4 h15)
    (cut4_6_7_10s r h6)
    (cut4_5_7_6s r h8)
    (cut4_7_z_5s r 7 h16)
    (cut10_4_z_up r 4 7)
    (cut10_6_z_up r 4 10)
    (cut10_5_z_up r 4 6)
    (cut10_7_z_up r 4 5)
    (cut6_4_10_7s r h5)
    (cut6_10_z_us r 10 4 h18)
    (cut6_5_10_us r 6 h11)
    (cut6_7_10_us r 5 h10)
    (cut5_4_6_7s r h7)
    (cut5_10_6_us r 4 h13)
    (cut5_6_z_10s r 6 h12)
    (cut5_7_6_us r 5 h14)
    (cut7_4_z_us r 5 7 h20)
    (cut7_10_z_us r 5 4 h17)
    (cut7_6_z_10s r 5 h9)
    (cut7_5_z_us r 5 6 h19)

theorem seed28472 (r : Model) : Yes (asgn r) (seeds 28472) :=
  moveClause r 28472 (sparseMask 0x51b05db06ff078e07b5084b086d08e008ef09c709cd09d00b7532cd32dd32e13407340936dd38873889) (by decide +kernel) fun h =>
  let h0 := neg h (eq655 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7536 r) rfl
  let h6 := neg h (eq7535 r) rfl
  let h7 := neg h (eq7322 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6812 r) rfl
  let h11 := neg h (eq6810 r) rfl
  let h12 := neg h (eq6802 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 6 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_8_us r 4 h10)
    (cut4_6_8_10s r h6)
    (cut4_7_8_6s r h7)
    (cut4_8_z_7s r 8 h12)
    (cut10_4_z_up r 4 8)
    (cut10_6_z_up r 4 10)
    (cut10_7_z_up r 4 6)
    (cut10_8_z_up r 4 7)
    (cut6_4_10_8s r h5)
    (cut6_10_z_us r 10 4 h14)
    (cut6_7_10_us r 6 h9)
    (cut6_8_10_7p r h19)
    (cut7_4_z_8s r 6 h11)
    (cut7_10_z_us r 6 4 h13)
    (cut7_6_z_10s r 6 h8)
    (cut7_8_z_us r 6 7 h15)
    (cut8_4_z_us r 7 8 h17)
    (cut8_10_z_up r 7 4 h20)
    (cut8_6_z_10p r 7 h18)
    (cut8_7_z_us r 7 6 h16)

theorem seed28473 (r : Model) : Yes (asgn r) (seeds 28473) :=
  moveClause r 28473 (sparseMask 0x52105ec06ff07b508560905095e096909c709cd0b7532cf32ed32f13407340936e738df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7327 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6818 r) rfl
  let h12 := neg h (eq6803 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := pos h (eq759 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1200 r) rfl
  fiveTest r.q 4 10 6 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_9_us r 4 h10)
    (cut4_6_9_10s r h6)
    (cut4_7_9_6s r h7)
    (cut4_9_z_7s r 9 h12)
    (cut10_4_z_up r 4 9)
    (cut10_6_z_up r 4 10)
    (cut10_7_z_up r 4 6)
    (cut10_9_z_up r 4 7)
    (cut6_4_10_9s r h5)
    (cut6_10_z_us r 10 4 h14)
    (cut6_7_10_us r 6 h9)
    (cut6_9_10_7p r h18)
    (cut7_4_z_9s r 6 h11)
    (cut7_10_z_us r 6 4 h13)
    (cut7_6_z_10s r 6 h8)
    (cut7_9_z_us r 6 7 h15)
    (cut9_4_z_up r 7 9 h16)
    (cut9_10_z_up r 7 4)
    (cut9_6_z_10p r 7)
    (cut9_7_z_up r 7 6 h17)

theorem seed28474 (r : Model) : Yes (asgn r) (seeds 28474) :=
  moveClause r 28474 (sparseMask 0x51505db06ff077e078e07bb083a084b086908ef09c709cc09d00b7532d132db32dd340d36d337df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq7317 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_7_us r 4 h11)
    (cut4_6_7_10s r h6)
    (cut4_8_7_6s r h7)
    (cut4_7_z_8s r 7 h10)
    (cut10_4_z_up r 4 7)
    (cut10_6_z_up r 4 10)
    (cut10_8_z_up r 4 6)
    (cut10_7_z_up r 4 8)
    (cut6_4_10_7s r h5)
    (cut6_10_z_us r 10 4 h12)
    (cut6_8_10_us r 6 h8)
    (cut6_7_10_8p r h18)
    (cut8_4_z_us r 6 7 h15)
    (cut8_10_z_up r 6 4 h20)
    (cut8_6_z_10p r 6 h17)
    (cut8_7_z_us r 6 8 h14)
    (cut7_4_8_us r 7 h9)
    (cut7_10_8_up r 4 h19)
    (cut7_6_8_10p r h16)
    (cut7_8_z_us r 8 6 h13)

theorem seed28475 (r : Model) : Yes (asgn r) (seeds 28475) :=
  moveClause r 28475 (sparseMask 0x52105da05ec06ff078e086908f60909095c096e09c709d00b7532df32f1340d36e938df38e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq658 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7580 r) rfl
  let h6 := neg h (eq7579 r) rfl
  let h7 := neg h (eq7328 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6820 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq1253 r) rfl
  let h12 := pos h (eq750 r) rfl
  let h13 := pos h (eq759 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1199 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 4 10 6 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_9_us r 4 h9)
    (cut4_6_9_10s r h6)
    (cut4_8_9_6s r h7)
    (cut4_9_z_8s r 9 h10)
    (cut10_4_z_up r 4 9)
    (cut10_6_z_up r 4 10)
    (cut10_8_z_up r 4 6)
    (cut10_9_z_up r 4 8)
    (cut6_4_10_9s r h5)
    (cut6_10_z_us r 10 4 h11)
    (cut6_8_10_us r 6 h8)
    (cut6_9_10_8p r h16)
    (cut8_4_z_9p r 6 h12)
    (cut8_10_z_up r 6 4 h18)
    (cut8_6_z_10p r 6 h14)
    (cut8_9_z_up r 6 8 h17)
    (cut9_4_z_up r 8 9 h13)
    (cut9_10_z_up r 8 4)
    (cut9_6_z_10p r 8)
    (cut9_8_z_up r 8 6 h15)

theorem seed28476 (r : Model) : Yes (asgn r) (seeds 28476) :=
  moveClause r 28476 (sparseMask 0xff016905ec061b06d0090109c70b7532b732e332e532f933493387341135d335ef38e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7203 r) rfl
  let h8 := neg h (eq7189 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6824 r) rfl
  let h13 := neg h (eq6814 r) rfl
  let h14 := neg h (eq6813 r) rfl
  let h15 := neg h (eq6791 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 4 10 6 9 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_5_us r 4 h15)
    (cut4_6_5_10s r h7)
    (cut4_9_5_6s r h8)
    (cut4_5_z_9s r 5 h14)
    (cut10_4_z_up r 4 5)
    (cut10_6_z_up r 4 10)
    (cut10_9_z_up r 4 6)
    (cut10_5_z_up r 4 9)
    (cut6_4_10_us r 5 h12)
    (cut6_10_z_us r 10 4 h16)
    (cut6_9_10_us r 6 h9)
    (cut6_5_10_9s r h5)
    (cut9_4_z_up r 6 5 h17)
    (cut9_10_z_up r 6 4)
    (cut9_6_z_10p r 6)
    (cut9_5_z_up r 6 9 h18)
    (cut5_4_9_us r 5 h13)
    (cut5_10_9_us r 4 h10)
    (cut5_6_9_10s r h6)
    (cut5_9_z_6s r 9 h11)

theorem seed28477 (r : Model) : Yes (asgn r) (seeds 28477) :=
  moveClause r 28477 (sparseMask 0x51505ec06ff077c07c1083808560901096909c709ca0b7532d132eb32ed341136d537df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq652 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq7318 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq759 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 4 10 6 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut4_10_7_us r 4 h11)
    (cut4_6_7_10s r h6)
    (cut4_9_7_6s r h7)
    (cut4_7_z_9s r 7 h10)
    (cut10_4_z_up r 4 7)
    (cut10_6_z_up r 4 10)
    (cut10_9_z_up r 4 6)
    (cut10_7_z_up r 4 9)
    (cut6_4_10_7s r h5)
    (cut6_10_z_us r 10 4 h12)
    (cut6_9_10_us r 6 h8)
    (cut6_7_10_9p r h16)
    (cut9_4_z_up r 6 7 h14)
    (cut9_10_z_up r 6 4)
    (cut9_6_z_10p r 6)
    (cut9_7_z_up r 6 9 h17)
    (cut7_4_9_us r 7 h9)
    (cut7_10_9_up r 4 h18)
    (cut7_6_9_10p r h15)
    (cut7_9_z_us r 9 6 h13)

theorem seed28478 (r : Model) : Yes (asgn r) (seeds 28478) :=
  moveClause r 28478 (sparseMask 0xff018b01eb0599068509bf09cd0a1d0b75316131653189321b321f32b732fd3391339334fb34fd35f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq129 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1296 r) rfl
  let h5 := neg h (eq7204 r) rfl
  let h6 := neg h (eq7082 r) rfl
  let h7 := neg h (eq7081 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6791 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq6622 r) rfl
  let h16 := neg h (eq6620 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq836 r) rfl
  let h20 := neg h (eq718 r) rfl
  fiveTestAlt r.q 4 10 7 1 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_5_us r 4 h11)
    (cut4_7_5_10s r h5)
    (cut4_1_5_7s r h6)
    (cut4_5_z_us r 5 1 h19)
    (cut10_4_z_up r 4 5)
    (cut10_7_z_up r 4 10)
    (cut10_1_z_up r 4 7)
    (cut10_5_z_up r 4 1)
    (cut7_4_10_us r 5 h10)
    (cut7_10_z_us r 10 4 h17)
    (cut7_1_10_us r 7 h12)
    (cut7_5_10_us r 1 h8)
    (cut1_4_7_5s r h7)
    (cut1_10_7_us r 4 h14)
    (cut1_7_z_10s r 7 h13)
    (cut1_5_7_us r 1 h16)
    (cut5_4_z_us r 1 5 h20)
    (cut5_10_z_us r 1 4 h18)
    (cut5_7_z_10s r 1 h9)
    (cut5_1_z_7s r 1 h15)

theorem seed28479 (r : Model) : Yes (asgn r) (seeds 28479) :=
  moveClause r 28479 (sparseMask 0x103018b01eb05b1075b09c709cd0a2b0b753169316d3189321b321f32c332fd3407340935ff360136f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq131 r) rfl
  let h1 := neg h (eq1468 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7332 r) rfl
  let h6 := neg h (eq7212 r) rfl
  let h7 := neg h (eq7211 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6797 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq943 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTestAlt r.q 4 10 7 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut4_10_6_us r 4 h11)
    (cut4_7_6_10s r h5)
    (cut4_1_6_7s r h6)
    (cut4_6_z_us r 6 1 h19)
    (cut10_4_z_up r 4 6)
    (cut10_7_z_up r 4 10)
    (cut10_1_z_up r 4 7)
    (cut10_6_z_up r 4 1)
    (cut7_4_10_us r 6 h10)
    (cut7_10_z_us r 10 4 h17)
    (cut7_1_10_us r 7 h12)
    (cut7_6_10_us r 1 h8)
    (cut1_4_7_6s r h7)
    (cut1_10_7_us r 4 h14)
    (cut1_7_z_10s r 7 h13)
    (cut1_6_7_us r 1 h16)
    (cut6_4_z_us r 1 6 h20)
    (cut6_10_z_us r 1 4 h18)
    (cut6_7_z_10s r 1 h9)
    (cut6_1_z_7s r 1 h15)

end ElevenFiveSAT
