import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed28800 (r : Model) : Yes (asgn r) (seeds 28800) :=
  moveClause r 28800 (sparseMask 0x61506ae06c106d006ed0791079e07c1084a0856086908ee08f608fd0969096e3345336f33df33e333f933fb37e737e93893) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7456 r) rfl
  let h7 := neg h (eq7455 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6883 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq856 r) rfl
  let h18 := pos h (eq873 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 9 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_8_us r 5 h12)
    (cut5_7_8_9s r h5)
    (cut5_6_8_7s r h7)
    (cut5_8_z_6s r 8 h13)
    (cut9_5_z_up r 5 8 h18)
    (cut9_7_z_up r 5 9 h21)
    (cut9_6_z_up r 5 7 h19)
    (cut9_8_z_up r 5 6 h23)
    (cut7_5_9_8p r h17)
    (cut7_9_z_us r 9 5 h14)
    (cut7_6_9_us r 7 h8)
    (cut7_8_9_up r 6 h22)
    (cut6_5_7_8s r h6)
    (cut6_9_7_us r 5 h10)
    (cut6_7_z_9s r 7 h9)
    (cut6_8_7_us r 6 h11)
    (cut8_5_z_us r 6 8 h16)
    (cut8_9_z_up r 6 5 h24)
    (cut8_7_z_9p r 6 h20)
    (cut8_6_z_us r 6 7 h15)

theorem seed28801 (r : Model) : Yes (asgn r) (seeds 28801) :=
  moveClause r 28801 (sparseMask 0x62106aa06ed079e07c1085608fd0969097509ca334d339b33e333e733f933fb37f737f938eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7464 r) rfl
  let h7 := neg h (eq7463 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6905 r) rfl
  let h13 := neg h (eq6866 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq854 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 5 9 7 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_10_us r 5 h12)
    (cut5_7_10_9s r h5)
    (cut5_6_10_7s r h7)
    (cut5_10_z_6s r 10 h13)
    (cut9_5_z_10p r 5)
    (cut9_7_z_up r 5 9 h17)
    (cut9_6_z_up r 5 7 h16)
    (cut9_10_z_up r 5 6)
    (cut7_5_9_10p r h15)
    (cut7_9_z_us r 9 5 h14)
    (cut7_6_9_us r 7 h8)
    (cut7_10_9_up r 6 h18)
    (cut6_5_7_10s r h6)
    (cut6_9_7_us r 5 h11)
    (cut6_7_z_9s r 7 h9)
    (cut6_10_7_us r 6 h10)
    (cut10_5_z_up r 6 10)
    (cut10_9_z_up r 6 5)
    (cut10_7_z_up r 6 9)
    (cut10_6_z_up r 6 7)

theorem seed28802 (r : Model) : Yes (asgn r) (seeds 28802) :=
  moveClause r 28802 (sparseMask 0x60906c106d006f307800791079e07c1083c084a0856086d08ee08f608fd0969096e334933633365337f33df33f136f73703) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7341 r) rfl
  let h6 := neg h (eq7335 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1055 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 9 7 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_6_us r 5 h12)
    (cut5_7_6_9s r h5)
    (cut5_8_6_7s r h6)
    (cut5_6_z_8s r 6 h11)
    (cut9_5_z_up r 5 6 h16)
    (cut9_7_z_up r 5 9 h21)
    (cut9_8_z_up r 5 7 h23)
    (cut9_6_z_up r 5 8 h18)
    (cut7_5_9_us r 6 h9)
    (cut7_9_z_us r 9 5 h13)
    (cut7_8_9_up r 7 h22)
    (cut7_6_9_8p r h17)
    (cut8_5_z_us r 7 6 h15)
    (cut8_9_z_up r 7 5 h24)
    (cut8_7_z_9p r 7 h20)
    (cut8_6_z_us r 7 8 h14)
    (cut6_5_8_us r 6 h10)
    (cut6_9_8_us r 5 h7)
    (cut6_7_8_9p r h19)
    (cut6_8_z_7s r 8 h8)

theorem seed28803 (r : Model) : Yes (asgn r) (seeds 28803) :=
  moveClause r 28803 (sparseMask 0x62106aa06be07c1084a0856086d08ee08f608fd0969096e097d09d03373339b37fb38eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7465 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq1206 r) rfl
  let h10 := pos h (eq854 r) rfl
  let h11 := pos h (eq864 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1144 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fiveTest r.q 5 9 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_10_us r 5 h7)
    (cut5_7_10_9s r h5)
    (cut5_8_10_7s r h6)
    (cut5_10_z_8s r 10 h8)
    (cut9_5_z_10p r 5)
    (cut9_7_z_up r 5 9 h13)
    (cut9_8_z_up r 5 7 h15)
    (cut9_10_z_up r 5 8)
    (cut7_5_9_10p r h10)
    (cut7_9_z_us r 9 5 h9)
    (cut7_8_9_up r 7 h14)
    (cut7_10_9_8p r )
    (cut8_5_z_10p r 7 h11)
    (cut8_9_z_up r 7 5 h16)
    (cut8_7_z_9p r 7 h12)
    (cut8_10_z_up r 7 8 h17)
    (cut10_5_z_up r 8 10)
    (cut10_9_z_up r 8 5)
    (cut10_7_z_up r 8 9)
    (cut10_8_z_up r 8 7)

theorem seed28804 (r : Model) : Yes (asgn r) (seeds 28804) :=
  moveClause r 28804 (sparseMask 0x60906d006ff077c07c10838085608fd0969097909ca3349337f338b338d33e7341136fb3703) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7341 r) rfl
  let h6 := neg h (eq7337 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6891 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 5 9 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_6_us r 5 h12)
    (cut5_7_6_9s r h5)
    (cut5_10_6_7s r h6)
    (cut5_6_z_10s r 6 h10)
    (cut9_5_z_up r 5 6 h14)
    (cut9_7_z_up r 5 9 h17)
    (cut9_10_z_up r 5 7)
    (cut9_6_z_10p r 5)
    (cut7_5_9_us r 6 h11)
    (cut7_9_z_us r 9 5 h13)
    (cut7_10_9_up r 7 h18)
    (cut7_6_9_10p r h15)
    (cut10_5_z_up r 7 6)
    (cut10_9_z_up r 7 5)
    (cut10_7_z_up r 7 9)
    (cut10_6_z_up r 7 10)
    (cut6_5_10_us r 6 h9)
    (cut6_9_10_us r 5 h7)
    (cut6_7_10_9p r h16)
    (cut6_10_z_7s r 10 h8)

theorem seed28805 (r : Model) : Yes (asgn r) (seeds 28805) :=
  moveClause r 28805 (sparseMask 0x61506ae06be06d007c10856087908fd0969097909ca09d0336f339737ed3893) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq994 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7458 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq1206 r) rfl
  let h10 := pos h (eq856 r) rfl
  let h11 := pos h (eq864 r) rfl
  let h12 := pos h (eq873 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 5 9 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_8_us r 5 h8)
    (cut5_7_8_9s r h5)
    (cut5_10_8_7s r h6)
    (cut5_8_z_10s r 8 h7)
    (cut9_5_z_up r 5 8 h12)
    (cut9_7_z_up r 5 9 h13)
    (cut9_10_z_up r 5 7)
    (cut9_8_z_10p r 5)
    (cut7_5_9_8p r h10)
    (cut7_9_z_us r 9 5 h9)
    (cut7_10_9_up r 7 h14)
    (cut7_8_9_10p r )
    (cut10_5_z_up r 7 8)
    (cut10_9_z_up r 7 5)
    (cut10_7_z_up r 7 9)
    (cut10_8_z_up r 7 10)
    (cut8_5_10_up r 8 h11)
    (cut8_9_10_up r 5)
    (cut8_7_10_9p r )
    (cut8_10_z_up r 10 7 h15)

theorem seed28806 (r : Model) : Yes (asgn r) (seeds 28806) :=
  moveClause r 28806 (sparseMask 0x60f06af06c006d006f30790079e07b5084a0856087308ee08f608fd0969096e3341335b33eb33ed33f133ff37e737e937f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7461 r) rfl
  let h6 := neg h (eq7456 r) rfl
  let h7 := neg h (eq7455 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6946 r) rfl
  let h11 := neg h (eq6945 r) rfl
  let h12 := neg h (eq6873 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq865 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 9 8 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_7_us r 5 h12)
    (cut5_8_7_9s r h5)
    (cut5_6_7_8s r h7)
    (cut5_7_z_6s r 7 h13)
    (cut9_5_z_up r 5 7 h17)
    (cut9_8_z_up r 5 9 h23)
    (cut9_6_z_up r 5 8 h19)
    (cut9_7_z_up r 5 6 h21)
    (cut8_5_9_up r 7 h16)
    (cut8_9_z_up r 9 5 h24)
    (cut8_6_9_up r 8 h18)
    (cut8_7_9_up r 6 h20)
    (cut6_5_8_7s r h6)
    (cut6_9_8_us r 5 h9)
    (cut6_8_z_9s r 8 h8)
    (cut6_7_8_us r 6 h11)
    (cut7_5_z_us r 6 7 h15)
    (cut7_9_z_us r 6 5 h14)
    (cut7_8_z_9p r 6 h22)
    (cut7_6_z_8s r 6 h10)

theorem seed28807 (r : Model) : Yes (asgn r) (seeds 28807) :=
  moveClause r 28807 (sparseMask 0x62106f30790079e087308f608fd096e0975334d339b33f133f533ff3897389938ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7544 r) rfl
  let h7 := neg h (eq7543 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6905 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 5 9 8 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_10_us r 5 h11)
    (cut5_8_10_9s r h5)
    (cut5_6_10_8s r h7)
    (cut5_10_z_6s r 10 h12)
    (cut9_5_z_10p r 5)
    (cut9_8_z_up r 5 9 h15)
    (cut9_6_z_up r 5 8 h14)
    (cut9_10_z_up r 5 6)
    (cut8_5_9_10p r )
    (cut8_9_z_up r 9 5 h16)
    (cut8_6_9_up r 8 h13)
    (cut8_10_9_up r 6)
    (cut6_5_8_10s r h6)
    (cut6_9_8_us r 5 h10)
    (cut6_8_z_9s r 8 h8)
    (cut6_10_8_us r 6 h9)
    (cut10_5_z_up r 6 10)
    (cut10_9_z_up r 6 5)
    (cut10_8_z_up r 6 9)
    (cut10_6_z_up r 6 8)

theorem seed28808 (r : Model) : Yes (asgn r) (seeds 28808) :=
  moveClause r 28808 (sparseMask 0x60906c006d006ed0790079e07bb084a0856087308e208ee08f608fd0968096e334933513353336b33e333eb33ed36fd3705) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7342 r) rfl
  let h6 := neg h (eq7338 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6869 r) rfl
  let h12 := neg h (eq6868 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq969 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1062 r) rfl
  let h19 := pos h (eq1068 r) rfl
  let h20 := pos h (eq1138 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 9 8 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_6_us r 5 h13)
    (cut5_8_6_9s r h5)
    (cut5_7_6_8s r h6)
    (cut5_6_z_7s r 6 h12)
    (cut9_5_z_up r 5 6 h15)
    (cut9_8_z_up r 5 9 h22)
    (cut9_7_z_up r 5 8 h19)
    (cut9_6_z_up r 5 7 h17)
    (cut8_5_9_up r 6 h14)
    (cut8_9_z_up r 9 5 h24)
    (cut8_7_9_up r 8 h18)
    (cut8_6_9_up r 7 h16)
    (cut7_5_8_us r 6 h10)
    (cut7_9_8_up r 5 h23)
    (cut7_8_z_9p r 8 h21)
    (cut7_6_8_us r 7 h7)
    (cut6_5_7_us r 6 h11)
    (cut6_9_7_us r 5 h9)
    (cut6_8_7_9p r h20)
    (cut6_7_z_8s r 7 h8)

theorem seed28809 (r : Model) : Yes (asgn r) (seeds 28809) :=
  moveClause r 28809 (sparseMask 0x62106ac07bb084a0856087308ee08f608fd0968096e097909cc335f339b389b38ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7545 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := pos h (eq855 r) rfl
  let h10 := pos h (eq1062 r) rfl
  let h11 := pos h (eq1068 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTest r.q 5 9 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_10_us r 5 h7)
    (cut5_8_10_9s r h5)
    (cut5_7_10_8s r h6)
    (cut5_10_z_7s r 10 h8)
    (cut9_5_z_10p r 5)
    (cut9_8_z_up r 5 9 h13)
    (cut9_7_z_up r 5 8 h11)
    (cut9_10_z_up r 5 7)
    (cut8_5_9_10p r )
    (cut8_9_z_up r 9 5 h15)
    (cut8_7_9_up r 8 h10)
    (cut8_10_9_up r 7)
    (cut7_5_8_10p r h9)
    (cut7_9_8_up r 5 h14)
    (cut7_8_z_9p r 8 h12)
    (cut7_10_8_up r 7 h16)
    (cut10_5_z_up r 7 10)
    (cut10_9_z_up r 7 5)
    (cut10_8_z_up r 7 9)
    (cut10_7_z_up r 7 8)

theorem seed28810 (r : Model) : Yes (asgn r) (seeds 28810) :=
  moveClause r 28810 (sparseMask 0x60f06c006d007c7087308f608fd0966096e097d09cc335b3391339337ed37f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1083 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7461 r) rfl
  let h6 := neg h (eq7458 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := pos h (eq865 r) rfl
  let h11 := pos h (eq873 r) rfl
  let h12 := pos h (eq1148 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1208 r) rfl
  let h15 := pos h (eq1255 r) rfl
  fiveTest r.q 5 9 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_7_us r 5 h9)
    (cut5_8_7_9s r h5)
    (cut5_10_7_8s r h6)
    (cut5_7_z_10s r 7 h8)
    (cut9_5_z_up r 5 7 h11)
    (cut9_8_z_up r 5 9 h12)
    (cut9_10_z_up r 5 8)
    (cut9_7_z_10p r 5)
    (cut8_5_9_up r 7 h10)
    (cut8_9_z_up r 9 5 h14)
    (cut8_10_9_up r 8)
    (cut8_7_9_10p r )
    (cut10_5_z_up r 8 7)
    (cut10_9_z_up r 8 5)
    (cut10_8_z_up r 8 9)
    (cut10_7_z_up r 8 10)
    (cut7_5_10_us r 7 h7)
    (cut7_9_10_up r 5 h13)
    (cut7_8_10_9p r )
    (cut7_10_z_8p r 10 h15)

theorem seed28811 (r : Model) : Yes (asgn r) (seeds 28811) :=
  moveClause r 28811 (sparseMask 0x60f06af06d006ff07b5085608fd0969098109ca3341335b340334073409341137f537f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7462 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6957 r) rfl
  let h12 := neg h (eq6873 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 5 9 10 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_7_us r 5 h12)
    (cut5_10_7_9s r h7)
    (cut5_6_7_10s r h6)
    (cut5_7_z_6s r 7 h13)
    (cut9_5_z_up r 5 7 h16)
    (cut9_10_z_up r 5 9)
    (cut9_6_z_10p r 5)
    (cut9_7_z_up r 5 6 h17)
    (cut10_5_z_up r 9 7)
    (cut10_9_z_up r 9 5)
    (cut10_6_z_up r 9 10)
    (cut10_7_z_up r 9 6)
    (cut6_5_10_7s r h5)
    (cut6_9_10_us r 5 h8)
    (cut6_10_z_9s r 10 h11)
    (cut6_7_10_us r 6 h10)
    (cut7_5_z_us r 6 7 h15)
    (cut7_9_z_us r 6 5 h14)
    (cut7_10_z_9p r 6 h18)
    (cut7_6_z_10s r 6 h9)

theorem seed28812 (r : Model) : Yes (asgn r) (seeds 28812) :=
  moveClause r 28812 (sparseMask 0x61506c106d006ff078e086908f608fd096e09813345336f3403340d3411389538973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq7542 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6957 r) rfl
  let h11 := neg h (eq6883 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq968 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 5 9 10 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_8_us r 5 h11)
    (cut5_10_8_9s r h7)
    (cut5_6_8_10s r h6)
    (cut5_8_z_6s r 8 h12)
    (cut9_5_z_up r 5 8 h14)
    (cut9_10_z_up r 5 9)
    (cut9_6_z_10p r 5)
    (cut9_8_z_up r 5 6 h16)
    (cut10_5_z_up r 9 8)
    (cut10_9_z_up r 9 5)
    (cut10_6_z_up r 9 10)
    (cut10_8_z_up r 9 6)
    (cut6_5_10_8s r h5)
    (cut6_9_10_us r 5 h8)
    (cut6_10_z_9s r 10 h10)
    (cut6_8_10_us r 6 h9)
    (cut8_5_z_us r 6 8 h13)
    (cut8_9_z_up r 6 5 h17)
    (cut8_10_z_9p r 6)
    (cut8_6_z_10p r 6 h15)

theorem seed28813 (r : Model) : Yes (asgn r) (seeds 28813) :=
  moveClause r 28813 (sparseMask 0x60906d006ed079e07c708fd0966098109c409ca334933513353339333e33407340937073709) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7344 r) rfl
  let h6 := neg h (eq7343 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6869 r) rfl
  let h12 := neg h (eq6868 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1204 r) rfl
  let h17 := pos h (eq1251 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 5 9 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_6_us r 5 h13)
    (cut5_10_6_9s r h6)
    (cut5_7_6_10s r h5)
    (cut5_6_z_7s r 6 h12)
    (cut9_5_z_up r 5 6 h14)
    (cut9_10_z_up r 5 9)
    (cut9_7_z_10p r 5)
    (cut9_6_z_up r 5 7 h15)
    (cut10_5_z_up r 9 6)
    (cut10_9_z_up r 9 5)
    (cut10_7_z_up r 9 10)
    (cut10_6_z_up r 9 7)
    (cut7_5_10_us r 6 h10)
    (cut7_9_10_up r 5 h16)
    (cut7_10_z_9p r 10 h18)
    (cut7_6_10_us r 7 h7)
    (cut6_5_7_us r 6 h11)
    (cut6_9_7_us r 5 h9)
    (cut6_10_7_9p r h17)
    (cut6_7_z_10s r 7 h8)

theorem seed28814 (r : Model) : Yes (asgn r) (seeds 28814) :=
  moveClause r 28814 (sparseMask 0x61506ac06c106d007c70848086d08ec08f608fd0966096e098109ca3357336f3895389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq7542 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq866 r) rfl
  let h10 := pos h (eq855 r) rfl
  let h11 := pos h (eq873 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  fiveTest r.q 5 9 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_8_us r 5 h7)
    (cut5_10_8_9s r h6)
    (cut5_7_8_10s r h5)
    (cut5_8_z_7s r 8 h8)
    (cut9_5_z_up r 5 8 h11)
    (cut9_10_z_up r 5 9)
    (cut9_7_z_10p r 5)
    (cut9_8_z_up r 5 7 h14)
    (cut10_5_z_up r 9 8)
    (cut10_9_z_up r 9 5)
    (cut10_7_z_up r 9 10)
    (cut10_8_z_up r 9 7)
    (cut7_5_10_8p r h10)
    (cut7_9_10_up r 5 h15)
    (cut7_10_z_9p r 10 h17)
    (cut7_8_10_up r 7 h13)
    (cut8_5_z_us r 7 8 h9)
    (cut8_9_z_up r 7 5 h16)
    (cut8_10_z_9p r 7)
    (cut8_7_z_10p r 7 h12)

theorem seed28815 (r : Model) : Yes (asgn r) (seeds 28815) :=
  moveClause r 28815 (sparseMask 0x60906be06d006f3078e079e087908fd098109c233493363336533f1340d3707370b) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7345 r) rfl
  let h6 := neg h (eq7343 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := pos h (eq864 r) rfl
  let h13 := pos h (eq873 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1250 r) rfl
  fiveTest r.q 5 9 10 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_6_us r 5 h11)
    (cut5_10_6_9s r h6)
    (cut5_8_6_10s r h5)
    (cut5_6_z_8s r 6 h10)
    (cut9_5_z_up r 5 6 h13)
    (cut9_10_z_up r 5 9)
    (cut9_8_z_10p r 5)
    (cut9_6_z_up r 5 8 h15)
    (cut10_5_z_up r 9 6)
    (cut10_9_z_up r 9 5)
    (cut10_8_z_up r 9 10)
    (cut10_6_z_up r 9 8)
    (cut8_5_10_up r 6 h12)
    (cut8_9_10_up r 5)
    (cut8_10_z_9p r 10)
    (cut8_6_10_up r 8 h14)
    (cut6_5_8_us r 6 h9)
    (cut6_9_8_us r 5 h8)
    (cut6_10_8_9p r h16)
    (cut6_8_z_10s r 8 h7)

theorem seed28816 (r : Model) : Yes (asgn r) (seeds 28816) :=
  moveClause r 28816 (sparseMask 0x60f06be06d007bb08480856087908ec08fd09680981335b3369336b37f537fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq1218 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7465 r) rfl
  let h6 := neg h (eq7462 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := pos h (eq864 r) rfl
  let h11 := pos h (eq873 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  fiveTest r.q 5 9 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_7_us r 5 h9)
    (cut5_10_7_9s r h6)
    (cut5_8_7_10s r h5)
    (cut5_7_z_8s r 7 h8)
    (cut9_5_z_up r 5 7 h11)
    (cut9_10_z_up r 5 9)
    (cut9_8_z_10p r 5)
    (cut9_7_z_up r 5 8 h13)
    (cut10_5_z_up r 9 7)
    (cut10_9_z_up r 9 5)
    (cut10_8_z_up r 9 10)
    (cut10_7_z_up r 9 8)
    (cut8_5_10_up r 7 h10)
    (cut8_9_10_up r 5)
    (cut8_10_z_9p r 10)
    (cut8_7_10_up r 8 h12)
    (cut7_5_8_us r 7 h7)
    (cut7_9_8_up r 5 h15)
    (cut7_10_8_9p r )
    (cut7_8_z_10p r 8 h14)

theorem seed28817 (r : Model) : Yes (asgn r) (seeds 28817) :=
  moveClause r 28817 (sparseMask 0x2501310299069b0719076f097109c709e10a2b30ab30b13109310b312131253147314f334d33d933db) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq6937 r) rfl
  let h6 := neg h (eq6936 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6611 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6588 r) rfl
  let h12 := neg h (eq6577 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6532 r) rfl
  let h15 := neg h (eq6529 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 5 10 0 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_6_us r 5 h7)
    (cut5_0_6_10s r h5)
    (cut5_1_6_us r 0 h10)
    (cut5_6_z_us r 6 1 h17)
    (cut10_5_z_up r 5 6)
    (cut10_0_z_up r 5 10)
    (cut10_1_z_up r 5 0)
    (cut10_6_z_up r 5 1)
    (cut0_5_10_6s r h6)
    (cut0_10_z_5s r 10 h13)
    (cut0_1_10_us r 0 h15)
    (cut0_6_10_us r 1 h9)
    (cut1_5_z_6s r 0 h11)
    (cut1_10_z_5s r 0 h12)
    (cut1_0_z_10s r 0 h14)
    (cut1_6_z_us r 0 1 h18)
    (cut6_5_z_us r 1 6 h19)
    (cut6_10_z_us r 1 5 h16)
    (cut6_0_z_10s r 1 h8)
    (cut6_1_z_us r 1 0 h20)

theorem seed28818 (r : Model) : Yes (asgn r) (seeds 28818) :=
  moveClause r 28818 (sparseMask 0x25013502af06af07df082d097109cd09e10a3730ab30b13109310b316131653185318d335f343f3441) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq6988 r) rfl
  let h6 := neg h (eq6987 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6642 r) rfl
  let h9 := neg h (eq6638 r) rfl
  let h10 := neg h (eq6622 r) rfl
  let h11 := neg h (eq6620 r) rfl
  let h12 := neg h (eq6577 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6532 r) rfl
  let h15 := neg h (eq6529 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 5 10 0 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_7_us r 5 h7)
    (cut5_0_7_10s r h5)
    (cut5_1_7_us r 0 h10)
    (cut5_7_z_us r 7 1 h17)
    (cut10_5_z_up r 5 7)
    (cut10_0_z_up r 5 10)
    (cut10_1_z_up r 5 0)
    (cut10_7_z_up r 5 1)
    (cut0_5_10_7s r h6)
    (cut0_10_z_5s r 10 h13)
    (cut0_1_10_us r 0 h15)
    (cut0_7_10_us r 1 h9)
    (cut1_5_z_7s r 0 h11)
    (cut1_10_z_5s r 0 h12)
    (cut1_0_z_10s r 0 h14)
    (cut1_7_z_us r 0 1 h18)
    (cut7_5_z_us r 1 7 h19)
    (cut7_10_z_us r 1 5 h16)
    (cut7_0_z_10s r 1 h8)
    (cut7_1_z_us r 1 0 h20)

theorem seed28819 (r : Model) : Yes (asgn r) (seeds 28819) :=
  moveClause r 28819 (sparseMask 0x25013901a602c306c1088f08d5097109d009e10a4130ab30b13109310b319f31a331bf337334773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1314 r) rfl
  let h5 := neg h (eq7016 r) rfl
  let h6 := neg h (eq7015 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6653 r) rfl
  let h10 := neg h (eq6651 r) rfl
  let h11 := neg h (eq6577 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6532 r) rfl
  let h14 := neg h (eq6529 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 10 0 1 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_8_us r 5 h7)
    (cut5_0_8_10s r h5)
    (cut5_1_8_us r 0 h9)
    (cut5_8_z_us r 8 1 h15)
    (cut10_5_z_up r 5 8)
    (cut10_0_z_up r 5 10)
    (cut10_1_z_up r 5 0)
    (cut10_8_z_up r 5 1)
    (cut0_5_10_8s r h6)
    (cut0_10_z_5s r 10 h12)
    (cut0_1_10_us r 0 h14)
    (cut0_8_10_us r 1 h8)
    (cut1_5_z_8s r 0 h10)
    (cut1_10_z_5s r 0 h11)
    (cut1_0_z_10s r 0 h13)
    (cut1_8_z_us r 0 1 h16)
    (cut8_5_z_us r 1 8 h17)
    (cut8_10_z_up r 1 5 h20)
    (cut8_0_z_10p r 1 h19)
    (cut8_1_z_us r 1 0 h18)

theorem seed28820 (r : Model) : Yes (asgn r) (seeds 28820) :=
  moveClause r 28820 (sparseMask 0x25013103a7069b072f076f097109c70a5d0a9730ad30b33109310d312331273147314f334d33d933db) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6937 r) rfl
  let h6 := neg h (eq6936 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6611 r) rfl
  let h9 := neg h (eq6607 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6578 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6533 r) rfl
  let h15 := neg h (eq6530 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 5 10 0 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_6_us r 5 h7)
    (cut5_0_6_10s r h5)
    (cut5_2_6_us r 0 h10)
    (cut5_6_z_us r 6 2 h17)
    (cut10_5_z_up r 5 6)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_6_z_up r 5 2)
    (cut0_5_10_6s r h6)
    (cut0_10_z_5s r 10 h13)
    (cut0_2_10_us r 0 h15)
    (cut0_6_10_us r 2 h9)
    (cut2_5_z_6s r 0 h11)
    (cut2_10_z_5s r 0 h12)
    (cut2_0_z_10s r 0 h14)
    (cut2_6_z_us r 0 2 h18)
    (cut6_5_z_us r 2 6 h19)
    (cut6_10_z_us r 2 5 h16)
    (cut6_0_z_10s r 2 h8)
    (cut6_2_z_us r 2 0 h20)

theorem seed28821 (r : Model) : Yes (asgn r) (seeds 28821) :=
  moveClause r 28821 (sparseMask 0x25013901a603d106c108a108d5097109d00a5d0aa930ad30b33109310d31a131a531bf337334773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7016 r) rfl
  let h6 := neg h (eq7015 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6667 r) rfl
  let h9 := neg h (eq6654 r) rfl
  let h10 := neg h (eq6652 r) rfl
  let h11 := neg h (eq6578 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6533 r) rfl
  let h14 := neg h (eq6530 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 10 0 2 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_8_us r 5 h7)
    (cut5_0_8_10s r h5)
    (cut5_2_8_us r 0 h9)
    (cut5_8_z_us r 8 2 h15)
    (cut10_5_z_up r 5 8)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_8_z_up r 5 2)
    (cut0_5_10_8s r h6)
    (cut0_10_z_5s r 10 h12)
    (cut0_2_10_us r 0 h14)
    (cut0_8_10_us r 2 h8)
    (cut2_5_z_8s r 0 h10)
    (cut2_10_z_5s r 0 h11)
    (cut2_0_z_10s r 0 h13)
    (cut2_8_z_us r 0 2 h16)
    (cut8_5_z_us r 2 8 h17)
    (cut8_10_z_up r 2 5 h20)
    (cut8_0_z_10p r 2 h19)
    (cut8_2_z_us r 2 0 h18)

theorem seed28822 (r : Model) : Yes (asgn r) (seeds 28822) :=
  moveClause r 28822 (sparseMask 0x25013d03e206d0092f095709710a5d0aaf30ad30b33109310d31d931dd31f3338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6693 r) rfl
  let h9 := neg h (eq6682 r) rfl
  let h10 := neg h (eq6680 r) rfl
  let h11 := neg h (eq6578 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6533 r) rfl
  let h14 := neg h (eq6530 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 5 10 0 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_9_us r 5 h7)
    (cut5_0_9_10s r h5)
    (cut5_2_9_us r 0 h9)
    (cut5_9_z_us r 9 2 h15)
    (cut10_5_z_up r 5 9)
    (cut10_0_z_up r 5 10)
    (cut10_2_z_up r 5 0)
    (cut10_9_z_up r 5 2)
    (cut0_5_10_9s r h6)
    (cut0_10_z_5s r 10 h12)
    (cut0_2_10_us r 0 h14)
    (cut0_9_10_us r 2 h8)
    (cut2_5_z_9s r 0 h10)
    (cut2_10_z_5s r 0 h11)
    (cut2_0_z_10s r 0 h13)
    (cut2_9_z_us r 0 2 h16)
    (cut9_5_z_up r 2 9 h18)
    (cut9_10_z_up r 2 5)
    (cut9_0_z_10p r 2)
    (cut9_2_z_up r 2 0 h17)

theorem seed28823 (r : Model) : Yes (asgn r) (seeds 28823) :=
  moveClause r 28823 (sparseMask 0x25013104af069b0745076f097109c70ac10af930af30b531093147314f323b32453247334d33d933db) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq6937 r) rfl
  let h6 := neg h (eq6936 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6534 r) rfl
  let h15 := neg h (eq6531 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 5 10 0 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_6_us r 5 h7)
    (cut5_0_6_10s r h5)
    (cut5_3_6_us r 0 h8)
    (cut5_6_z_us r 6 3 h17)
    (cut10_5_z_up r 5 6)
    (cut10_0_z_up r 5 10)
    (cut10_3_z_up r 5 0)
    (cut10_6_z_up r 5 3)
    (cut0_5_10_6s r h6)
    (cut0_10_z_5s r 10 h13)
    (cut0_3_10_us r 0 h15)
    (cut0_6_10_us r 3 h12)
    (cut3_5_z_6s r 0 h9)
    (cut3_10_z_5s r 0 h10)
    (cut3_0_z_10s r 0 h14)
    (cut3_6_z_us r 0 3 h18)
    (cut6_5_z_us r 3 6 h19)
    (cut6_10_z_us r 3 5 h16)
    (cut6_0_z_10s r 3 h11)
    (cut6_3_z_us r 3 0 h20)

theorem seed28824 (r : Model) : Yes (asgn r) (seeds 28824) :=
  moveClause r 28824 (sparseMask 0x25013504c506af0807082d097109cd0ac10b0330af30b531093185318d323b3259325b335f343f3441) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6988 r) rfl
  let h6 := neg h (eq6987 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6642 r) rfl
  let h12 := neg h (eq6638 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6534 r) rfl
  let h15 := neg h (eq6531 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 5 10 0 3 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_7_us r 5 h7)
    (cut5_0_7_10s r h5)
    (cut5_3_7_us r 0 h8)
    (cut5_7_z_us r 7 3 h17)
    (cut10_5_z_up r 5 7)
    (cut10_0_z_up r 5 10)
    (cut10_3_z_up r 5 0)
    (cut10_7_z_up r 5 3)
    (cut0_5_10_7s r h6)
    (cut0_10_z_5s r 10 h13)
    (cut0_3_10_us r 0 h15)
    (cut0_7_10_us r 3 h12)
    (cut3_5_z_7s r 0 h9)
    (cut3_10_z_5s r 0 h10)
    (cut3_0_z_10s r 0 h14)
    (cut3_7_z_us r 0 3 h18)
    (cut7_5_z_us r 3 7 h19)
    (cut7_10_z_us r 3 5 h16)
    (cut7_0_z_10s r 3 h11)
    (cut7_3_z_us r 3 0 h20)

theorem seed28825 (r : Model) : Yes (asgn r) (seeds 28825) :=
  moveClause r 28825 (sparseMask 0x25013d04ea06d0093d095709710ac10b1130af30b5310931f3323b32873289338734973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6693 r) rfl
  let h12 := neg h (eq6576 r) rfl
  let h13 := neg h (eq6534 r) rfl
  let h14 := neg h (eq6531 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 5 10 0 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_9_us r 5 h7)
    (cut5_0_9_10s r h5)
    (cut5_3_9_us r 0 h8)
    (cut5_9_z_us r 9 3 h15)
    (cut10_5_z_up r 5 9)
    (cut10_0_z_up r 5 10)
    (cut10_3_z_up r 5 0)
    (cut10_9_z_up r 5 3)
    (cut0_5_10_9s r h6)
    (cut0_10_z_5s r 10 h12)
    (cut0_3_10_us r 0 h14)
    (cut0_9_10_us r 3 h11)
    (cut3_5_z_9s r 0 h9)
    (cut3_10_z_5s r 0 h10)
    (cut3_0_z_10s r 0 h13)
    (cut3_9_z_us r 0 3 h16)
    (cut9_5_z_up r 3 9 h18)
    (cut9_10_z_up r 3 5)
    (cut9_0_z_10p r 3)
    (cut9_3_z_up r 3 0 h17)

theorem seed28826 (r : Model) : Yes (asgn r) (seeds 28826) :=
  moveClause r 28826 (sparseMask 0x25013105b1069b075b076f097109c70b230b5930cb30cd31093147314f32b732b932bb334d33d933db) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq6937 r) rfl
  let h6 := neg h (eq6936 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6793 r) rfl
  let h9 := neg h (eq6792 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6611 r) rfl
  let h12 := neg h (eq6607 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq6546 r) rfl
  let h15 := neg h (eq6545 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq730 r) rfl
  fiveTestAlt r.q 5 10 0 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_6_us r 5 h7)
    (cut5_0_6_10s r h5)
    (cut5_4_6_us r 0 h8)
    (cut5_6_z_us r 6 4 h17)
    (cut10_5_z_up r 5 6)
    (cut10_0_z_up r 5 10)
    (cut10_4_z_up r 5 0)
    (cut10_6_z_up r 5 4)
    (cut0_5_10_6s r h6)
    (cut0_10_z_5s r 10 h13)
    (cut0_4_10_us r 0 h15)
    (cut0_6_10_us r 4 h12)
    (cut4_5_z_6s r 0 h9)
    (cut4_10_z_5s r 0 h10)
    (cut4_0_z_10s r 0 h14)
    (cut4_6_z_us r 0 4 h18)
    (cut6_5_z_us r 4 6 h19)
    (cut6_10_z_us r 4 5 h16)
    (cut6_0_z_10s r 4 h11)
    (cut6_4_z_us r 4 0 h20)

theorem seed28827 (r : Model) : Yes (asgn r) (seeds 28827) :=
  moveClause r 28827 (sparseMask 0x25013d06d0079e09010961097109c70bc731093147314f3349337733793387340134973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6956 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6576 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 10 0 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_9_us r 5 h8)
    (cut5_0_9_10s r h5)
    (cut5_6_9_us r 0 h10)
    (cut5_9_z_6s r 9 h11)
    (cut10_5_z_up r 5 9)
    (cut10_0_z_up r 5 10)
    (cut10_6_z_up r 5 0)
    (cut10_9_z_up r 5 6)
    (cut0_5_10_9s r h6)
    (cut0_10_z_5s r 10 h14)
    (cut0_6_10_us r 0 h13)
    (cut0_9_10_6s r h7)
    (cut6_5_z_9s r 0 h9)
    (cut6_10_z_us r 0 5 h15)
    (cut6_0_z_10s r 0 h12)
    (cut6_9_z_us r 0 6 h16)
    (cut9_5_z_up r 6 9 h17)
    (cut9_10_z_up r 6 5)
    (cut9_0_z_10p r 6)
    (cut9_6_z_up r 6 0 h18)

theorem seed28828 (r : Model) : Yes (asgn r) (seeds 28828) :=
  moveClause r 28828 (sparseMask 0x25013106af06ed0781083d097109cd0c0b31093185318d3341334d3351335333d933db33e7344b344d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq6994 r) rfl
  let h6 := neg h (eq6993 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6937 r) rfl
  let h9 := neg h (eq6936 r) rfl
  let h10 := neg h (eq6869 r) rfl
  let h11 := neg h (eq6868 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6642 r) rfl
  let h15 := neg h (eq6638 r) rfl
  let h16 := neg h (eq6576 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTestAlt r.q 5 10 0 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_6_us r 5 h12)
    (cut5_0_6_10s r h8)
    (cut5_7_6_us r 0 h13)
    (cut5_6_z_7s r 6 h11)
    (cut10_5_z_up r 5 6)
    (cut10_0_z_up r 5 10)
    (cut10_7_z_up r 5 0)
    (cut10_6_z_up r 5 7)
    (cut0_5_10_6s r h9)
    (cut0_10_z_5s r 10 h16)
    (cut0_7_10_us r 0 h15)
    (cut0_6_10_7s r h6)
    (cut7_5_z_us r 0 6 h20)
    (cut7_10_z_us r 0 5 h17)
    (cut7_0_z_10s r 0 h14)
    (cut7_6_z_us r 0 7 h19)
    (cut6_5_7_us r 6 h10)
    (cut6_10_7_us r 5 h7)
    (cut6_0_7_10s r h5)
    (cut6_7_z_us r 7 0 h18)

theorem seed28829 (r : Model) : Yes (asgn r) (seeds 28829) :=
  moveClause r 28829 (sparseMask 0x25013901a606c1084b086d08ef097109cd09d00c0b31093185318d33573369336b3373345134773479) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7016 r) rfl
  let h6 := neg h (eq7015 r) rfl
  let h7 := neg h (eq6996 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6576 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 10 0 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_8_us r 5 h8)
    (cut5_0_8_10s r h5)
    (cut5_7_8_us r 0 h10)
    (cut5_8_z_7s r 8 h11)
    (cut10_5_z_up r 5 8)
    (cut10_0_z_up r 5 10)
    (cut10_7_z_up r 5 0)
    (cut10_8_z_up r 5 7)
    (cut0_5_10_8s r h6)
    (cut0_10_z_5s r 10 h14)
    (cut0_7_10_us r 0 h13)
    (cut0_8_10_7s r h7)
    (cut7_5_z_8s r 0 h9)
    (cut7_10_z_us r 0 5 h15)
    (cut7_0_z_10s r 0 h12)
    (cut7_8_z_us r 0 7 h16)
    (cut8_5_z_us r 7 8 h18)
    (cut8_10_z_up r 7 5 h20)
    (cut8_0_z_10p r 7 h19)
    (cut8_7_z_us r 7 0 h17)

theorem seed28830 (r : Model) : Yes (asgn r) (seeds 28830) :=
  moveClause r 28830 (sparseMask 0x25013d06d0085609050969097109cd0c0b31093185318d335b337d337f3387345534973499) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1543 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7032 r) rfl
  let h6 := neg h (eq7031 r) rfl
  let h7 := neg h (eq6998 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6642 r) rfl
  let h13 := neg h (eq6638 r) rfl
  let h14 := neg h (eq6576 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 5 10 0 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_9_us r 5 h8)
    (cut5_0_9_10s r h5)
    (cut5_7_9_us r 0 h10)
    (cut5_9_z_7s r 9 h11)
    (cut10_5_z_up r 5 9)
    (cut10_0_z_up r 5 10)
    (cut10_7_z_up r 5 0)
    (cut10_9_z_up r 5 7)
    (cut0_5_10_9s r h6)
    (cut0_10_z_5s r 10 h14)
    (cut0_7_10_us r 0 h13)
    (cut0_9_10_7s r h7)
    (cut7_5_z_9s r 0 h9)
    (cut7_10_z_us r 0 5 h15)
    (cut7_0_z_10s r 0 h12)
    (cut7_9_z_us r 0 7 h16)
    (cut9_5_z_up r 7 9 h17)
    (cut9_10_z_up r 7 5)
    (cut9_0_z_10p r 7)
    (cut9_7_z_up r 7 0 h18)

theorem seed28831 (r : Model) : Yes (asgn r) (seeds 28831) :=
  moveClause r 28831 (sparseMask 0x25013101a606c106f3079108e3097109d00c4d310931bf3345334d3363336533d933db33f5347f3481) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7020 r) rfl
  let h6 := neg h (eq7019 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6937 r) rfl
  let h9 := neg h (eq6936 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6667 r) rfl
  let h15 := neg h (eq6576 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq212 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 10 0 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_6_us r 5 h12)
    (cut5_0_6_10s r h8)
    (cut5_8_6_us r 0 h13)
    (cut5_6_z_8s r 6 h11)
    (cut10_5_z_up r 5 6)
    (cut10_0_z_up r 5 10)
    (cut10_8_z_up r 5 0)
    (cut10_6_z_up r 5 8)
    (cut0_5_10_6s r h9)
    (cut0_10_z_5s r 10 h15)
    (cut0_8_10_us r 0 h14)
    (cut0_6_10_8s r h6)
    (cut8_5_z_us r 0 6 h18)
    (cut8_10_z_up r 0 5 h20)
    (cut8_0_z_10p r 0 h19)
    (cut8_6_z_us r 0 8 h17)
    (cut6_5_8_us r 6 h10)
    (cut6_10_8_us r 5 h7)
    (cut6_0_8_10s r h5)
    (cut6_8_z_us r 8 0 h16)

theorem seed28832 (r : Model) : Yes (asgn r) (seeds 28832) :=
  moveClause r 28832 (sparseMask 0x250135018a01a606c107bb084b08ef097109cc09d00c4d310931bf3357335f3369336b343f34413485) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7022 r) rfl
  let h6 := neg h (eq6988 r) rfl
  let h7 := neg h (eq6987 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6667 r) rfl
  let h13 := neg h (eq6576 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq198 r) rfl
  let h18 := pos h (eq212 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 10 0 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_7_us r 5 h10)
    (cut5_0_7_10s r h6)
    (cut5_8_7_us r 0 h11)
    (cut5_7_z_8s r 7 h9)
    (cut10_5_z_up r 5 7)
    (cut10_0_z_up r 5 10)
    (cut10_8_z_up r 5 0)
    (cut10_7_z_up r 5 8)
    (cut0_5_10_7s r h7)
    (cut0_10_z_5s r 10 h13)
    (cut0_8_10_us r 0 h12)
    (cut0_7_10_8s r h5)
    (cut8_5_z_us r 0 7 h16)
    (cut8_10_z_up r 0 5 h20)
    (cut8_0_z_10p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut7_5_8_us r 7 h8)
    (cut7_10_8_up r 5 h19)
    (cut7_0_8_10p r h17)
    (cut7_8_z_us r 8 0 h14)

theorem seed28833 (r : Model) : Yes (asgn r) (seeds 28833) :=
  moveClause r 28833 (sparseMask 0x25013106d006f9079e096109710c8d310931f33349334d3377337933d933db3403349b349d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq20 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7034 r) rfl
  let h6 := neg h (eq7033 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6937 r) rfl
  let h9 := neg h (eq6936 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := neg h (eq6693 r) rfl
  let h15 := neg h (eq6576 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 10 0 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_6_us r 5 h12)
    (cut5_0_6_10s r h8)
    (cut5_9_6_us r 0 h13)
    (cut5_6_z_9s r 6 h11)
    (cut10_5_z_up r 5 6)
    (cut10_0_z_up r 5 10)
    (cut10_9_z_up r 5 0)
    (cut10_6_z_up r 5 9)
    (cut0_5_10_6s r h9)
    (cut0_10_z_5s r 10 h15)
    (cut0_9_10_us r 0 h14)
    (cut0_6_10_9s r h6)
    (cut9_5_z_up r 0 6 h17)
    (cut9_10_z_up r 0 5)
    (cut9_0_z_10p r 0)
    (cut9_6_z_up r 0 9 h18)
    (cut6_5_9_us r 6 h10)
    (cut6_10_9_us r 5 h7)
    (cut6_0_9_10s r h5)
    (cut6_9_z_us r 9 0 h16)

theorem seed28834 (r : Model) : Yes (asgn r) (seeds 28834) :=
  moveClause r 28834 (sparseMask 0x5f0135018f06af07cb082d097109cd0a4f0c0b30ab30b130e930f13109310b321b321f335f374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6577 r) rfl
  let h11 := neg h (eq6576 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6532 r) rfl
  let h15 := neg h (eq6529 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTestAlt r.q 5 10 1 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_7_us r 5 h7)
    (cut5_1_7_10s r h5)
    (cut5_0_7_us r 1 h12)
    (cut5_7_z_us r 7 0 h17)
    (cut10_5_z_up r 5 7)
    (cut10_1_z_up r 5 10)
    (cut10_0_z_up r 5 1)
    (cut10_7_z_up r 5 0)
    (cut1_5_10_7s r h6)
    (cut1_10_z_5s r 10 h10)
    (cut1_0_10_us r 1 h14)
    (cut1_7_10_us r 0 h9)
    (cut0_5_z_7s r 1 h13)
    (cut0_10_z_5s r 1 h11)
    (cut0_1_z_10s r 1 h15)
    (cut0_7_z_us r 1 0 h18)
    (cut7_5_z_us r 0 7 h19)
    (cut7_10_z_us r 0 5 h16)
    (cut7_1_z_10s r 0 h8)
    (cut7_0_z_us r 0 1 h20)

theorem seed28835 (r : Model) : Yes (asgn r) (seeds 28835) :=
  moveClause r 28835 (sparseMask 0x5f013d01c006d00913095709710a4f0c8d30ab30b130fd31053109310b3227338738ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6577 r) rfl
  let h10 := neg h (eq6576 r) rfl
  let h11 := neg h (eq6574 r) rfl
  let h12 := neg h (eq6570 r) rfl
  let h13 := neg h (eq6532 r) rfl
  let h14 := neg h (eq6529 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 5 10 1 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_9_us r 5 h7)
    (cut5_1_9_10s r h5)
    (cut5_0_9_us r 1 h11)
    (cut5_9_z_us r 9 0 h15)
    (cut10_5_z_up r 5 9)
    (cut10_1_z_up r 5 10)
    (cut10_0_z_up r 5 1)
    (cut10_9_z_up r 5 0)
    (cut1_5_10_9s r h6)
    (cut1_10_z_5s r 10 h9)
    (cut1_0_10_us r 1 h13)
    (cut1_9_10_us r 0 h8)
    (cut0_5_z_9s r 1 h12)
    (cut0_10_z_5s r 1 h10)
    (cut0_1_z_10s r 1 h14)
    (cut0_9_z_us r 1 0 h16)
    (cut9_5_z_up r 0 9 h18)
    (cut9_10_z_up r 0 5)
    (cut9_1_z_10p r 0)
    (cut9_0_z_up r 0 1 h17)

theorem seed28836 (r : Model) : Yes (asgn r) (seeds 28836) :=
  moveClause r 28836 (sparseMask 0x5f013103a7069b072f076f097109c709e30a97310b310d312331273213321732973299334d36453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  fiveTestAlt r.q 5 10 1 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_6_us r 5 h7)
    (cut5_1_6_10s r h5)
    (cut5_2_6_us r 1 h12)
    (cut5_6_z_us r 6 2 h17)
    (cut10_5_z_up r 5 6)
    (cut10_1_z_up r 5 10)
    (cut10_2_z_up r 5 1)
    (cut10_6_z_up r 5 2)
    (cut1_5_10_6s r h6)
    (cut1_10_z_5s r 10 h15)
    (cut1_2_10_us r 1 h9)
    (cut1_6_10_us r 2 h11)
    (cut2_5_z_6s r 1 h13)
    (cut2_10_z_5s r 1 h14)
    (cut2_1_z_10s r 1 h8)
    (cut2_6_z_us r 1 2 h18)
    (cut6_5_z_us r 2 6 h19)
    (cut6_10_z_us r 2 5 h16)
    (cut6_1_z_10s r 2 h10)
    (cut6_2_z_us r 2 1 h20)

theorem seed28837 (r : Model) : Yes (asgn r) (seeds 28837) :=
  moveClause r 28837 (sparseMask 0x5f013104af069b0745076f097109c709f90af9310b31fb31ff32133217323b32453247334d36453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6711 r) rfl
  let h12 := neg h (eq6709 r) rfl
  let h13 := neg h (eq6699 r) rfl
  let h14 := neg h (eq6697 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  fiveTestAlt r.q 5 10 1 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_6_us r 5 h7)
    (cut5_1_6_10s r h5)
    (cut5_3_6_us r 1 h8)
    (cut5_6_z_us r 6 3 h17)
    (cut10_5_z_up r 5 6)
    (cut10_1_z_up r 5 10)
    (cut10_3_z_up r 5 1)
    (cut10_6_z_up r 5 3)
    (cut1_5_10_6s r h6)
    (cut1_10_z_5s r 10 h15)
    (cut1_3_10_us r 1 h14)
    (cut1_6_10_us r 3 h12)
    (cut3_5_z_6s r 1 h9)
    (cut3_10_z_5s r 1 h10)
    (cut3_1_z_10s r 1 h13)
    (cut3_6_z_us r 1 3 h18)
    (cut6_5_z_us r 3 6 h19)
    (cut6_10_z_us r 3 5 h16)
    (cut6_1_z_10s r 3 h11)
    (cut6_3_z_us r 3 1 h20)

theorem seed28838 (r : Model) : Yes (asgn r) (seeds 28838) :=
  moveClause r 28838 (sparseMask 0x5f013902c004d906c108b308d5097109d009f90b0b310b31fb31ff3223323b326f3271337338233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 10 1 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_8_us r 5 h7)
    (cut5_1_8_10s r h5)
    (cut5_3_8_us r 1 h8)
    (cut5_8_z_us r 8 3 h15)
    (cut10_5_z_up r 5 8)
    (cut10_1_z_up r 5 10)
    (cut10_3_z_up r 5 1)
    (cut10_8_z_up r 5 3)
    (cut1_5_10_8s r h6)
    (cut1_10_z_5s r 10 h14)
    (cut1_3_10_us r 1 h13)
    (cut1_8_10_us r 3 h11)
    (cut3_5_z_8s r 1 h9)
    (cut3_10_z_5s r 1 h10)
    (cut3_1_z_10s r 1 h12)
    (cut3_8_z_us r 1 3 h16)
    (cut8_5_z_us r 3 8 h17)
    (cut8_10_z_up r 3 5 h20)
    (cut8_1_z_10p r 3 h19)
    (cut8_3_z_us r 3 1 h18)

theorem seed28839 (r : Model) : Yes (asgn r) (seeds 28839) :=
  moveClause r 28839 (sparseMask 0x5f013d04ea06d0093d0957097109f90b11310b31fb31ff3227323b32873289338738ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 5 10 1 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_9_us r 5 h7)
    (cut5_1_9_10s r h5)
    (cut5_3_9_us r 1 h8)
    (cut5_9_z_us r 9 3 h15)
    (cut10_5_z_up r 5 9)
    (cut10_1_z_up r 5 10)
    (cut10_3_z_up r 5 1)
    (cut10_9_z_up r 5 3)
    (cut1_5_10_9s r h6)
    (cut1_10_z_5s r 10 h14)
    (cut1_3_10_us r 1 h13)
    (cut1_9_10_us r 3 h11)
    (cut3_5_z_9s r 1 h9)
    (cut3_10_z_5s r 1 h10)
    (cut3_1_z_10s r 1 h12)
    (cut3_9_z_us r 1 3 h16)
    (cut9_5_z_up r 3 9 h18)
    (cut9_10_z_up r 3 5)
    (cut9_1_z_10p r 3)
    (cut9_3_z_up r 3 1 h17)

theorem seed28840 (r : Model) : Yes (asgn r) (seeds 28840) :=
  moveClause r 28840 (sparseMask 0x5f013506af078107b5083d097109c709cd0a2b310b32133217321f334133513353335f3649374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq7248 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6860 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6711 r) rfl
  let h14 := neg h (eq6709 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTestAlt r.q 5 10 1 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_7_us r 5 h8)
    (cut5_1_7_10s r h5)
    (cut5_6_7_us r 1 h10)
    (cut5_7_z_6s r 7 h11)
    (cut10_5_z_up r 5 7)
    (cut10_1_z_up r 5 10)
    (cut10_6_z_up r 5 1)
    (cut10_7_z_up r 5 6)
    (cut1_5_10_7s r h6)
    (cut1_10_z_5s r 10 h15)
    (cut1_6_10_us r 1 h14)
    (cut1_7_10_6s r h7)
    (cut6_5_z_7s r 1 h9)
    (cut6_10_z_us r 1 5 h17)
    (cut6_1_z_10s r 1 h13)
    (cut6_7_z_us r 1 6 h18)
    (cut7_5_z_us r 6 7 h20)
    (cut7_10_z_us r 6 5 h16)
    (cut7_1_z_10s r 6 h12)
    (cut7_6_z_us r 6 1 h19)

theorem seed28841 (r : Model) : Yes (asgn r) (seeds 28841) :=
  moveClause r 28841 (sparseMask 0x5f013d06d0079e09010961097109c70a2b310b321332173349337733793387364d38ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq7250 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 10 1 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_9_us r 5 h8)
    (cut5_1_9_10s r h5)
    (cut5_6_9_us r 1 h10)
    (cut5_9_z_6s r 9 h11)
    (cut10_5_z_up r 5 9)
    (cut10_1_z_up r 5 10)
    (cut10_6_z_up r 5 1)
    (cut10_9_z_up r 5 6)
    (cut1_5_10_9s r h6)
    (cut1_10_z_5s r 10 h14)
    (cut1_6_10_us r 1 h13)
    (cut1_9_10_6s r h7)
    (cut6_5_z_9s r 1 h9)
    (cut6_10_z_us r 1 5 h15)
    (cut6_1_z_10s r 1 h12)
    (cut6_9_z_us r 1 6 h16)
    (cut9_5_z_up r 6 9 h17)
    (cut9_10_z_up r 6 5)
    (cut9_1_z_10p r 6)
    (cut9_6_z_up r 6 1 h18)

theorem seed28842 (r : Model) : Yes (asgn r) (seeds 28842) :=
  moveClause r 28842 (sparseMask 0x5f013902c006c1084b086d08ef097109cd09d00a37310b321b321f33573369336b3373375338233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7381 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 10 1 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_8_us r 5 h8)
    (cut5_1_8_10s r h5)
    (cut5_7_8_us r 1 h10)
    (cut5_8_z_7s r 8 h11)
    (cut10_5_z_up r 5 8)
    (cut10_1_z_up r 5 10)
    (cut10_7_z_up r 5 1)
    (cut10_8_z_up r 5 7)
    (cut1_5_10_8s r h6)
    (cut1_10_z_5s r 10 h14)
    (cut1_7_10_us r 1 h13)
    (cut1_8_10_7s r h7)
    (cut7_5_z_8s r 1 h9)
    (cut7_10_z_us r 1 5 h15)
    (cut7_1_z_10s r 1 h12)
    (cut7_8_z_us r 1 7 h16)
    (cut8_5_z_us r 7 8 h18)
    (cut8_10_z_up r 7 5 h20)
    (cut8_1_z_10p r 7 h19)
    (cut8_7_z_us r 7 1 h17)

theorem seed28843 (r : Model) : Yes (asgn r) (seeds 28843) :=
  moveClause r 28843 (sparseMask 0x5f013502ac02c006c107bb084b08ef097109cc09d00a41310b32233357335f3369336b374b374d382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7378 r) rfl
  let h7 := neg h (eq7377 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6717 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 10 1 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_7_us r 5 h10)
    (cut5_1_7_10s r h6)
    (cut5_8_7_us r 1 h11)
    (cut5_7_z_8s r 7 h9)
    (cut10_5_z_up r 5 7)
    (cut10_1_z_up r 5 10)
    (cut10_8_z_up r 5 1)
    (cut10_7_z_up r 5 8)
    (cut1_5_10_7s r h7)
    (cut1_10_z_5s r 10 h13)
    (cut1_8_10_us r 1 h12)
    (cut1_7_10_8s r h5)
    (cut8_5_z_us r 1 7 h16)
    (cut8_10_z_up r 1 5 h20)
    (cut8_1_z_10p r 1 h18)
    (cut8_7_z_us r 1 8 h15)
    (cut7_5_8_us r 7 h8)
    (cut7_10_8_up r 5 h19)
    (cut7_1_8_10p r h17)
    (cut7_8_z_us r 8 1 h14)

theorem seed28844 (r : Model) : Yes (asgn r) (seeds 28844) :=
  moveClause r 28844 (sparseMask 0x5f013106d006f9079e096109710a49310b32273349334d3377337934033645364738af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq7247 r) rfl
  let h8 := neg h (eq7246 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := neg h (eq6719 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 10 1 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_6_us r 5 h12)
    (cut5_1_6_10s r h7)
    (cut5_9_6_us r 1 h13)
    (cut5_6_z_9s r 6 h11)
    (cut10_5_z_up r 5 6)
    (cut10_1_z_up r 5 10)
    (cut10_9_z_up r 5 1)
    (cut10_6_z_up r 5 9)
    (cut1_5_10_6s r h8)
    (cut1_10_z_5s r 10 h15)
    (cut1_9_10_us r 1 h14)
    (cut1_6_10_9s r h6)
    (cut9_5_z_up r 1 6 h17)
    (cut9_10_z_up r 1 5)
    (cut9_1_z_10p r 1)
    (cut9_6_z_up r 1 9 h18)
    (cut6_5_9_us r 6 h10)
    (cut6_10_9_us r 5 h9)
    (cut6_1_9_10s r h5)
    (cut6_9_z_us r 9 1 h16)

theorem seed28845 (r : Model) : Yes (asgn r) (seeds 28845) :=
  moveClause r 28845 (sparseMask 0x5f013502aa06d007c108560969097109ca0a49310b3227335b335f337d337f374b374d38b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq49 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7378 r) rfl
  let h7 := neg h (eq7377 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6719 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 5 10 1 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_7_us r 5 h10)
    (cut5_1_7_10s r h6)
    (cut5_9_7_us r 1 h11)
    (cut5_7_z_9s r 7 h9)
    (cut10_5_z_up r 5 7)
    (cut10_1_z_up r 5 10)
    (cut10_9_z_up r 5 1)
    (cut10_7_z_up r 5 9)
    (cut1_5_10_7s r h7)
    (cut1_10_z_5s r 10 h13)
    (cut1_9_10_us r 1 h12)
    (cut1_7_10_9s r h5)
    (cut9_5_z_up r 1 7 h16)
    (cut9_10_z_up r 1 5)
    (cut9_1_z_10p r 1)
    (cut9_7_z_up r 1 9 h17)
    (cut7_5_9_us r 7 h8)
    (cut7_10_9_up r 5 h18)
    (cut7_1_9_10p r h15)
    (cut7_9_z_us r 9 1 h14)

theorem seed28846 (r : Model) : Yes (asgn r) (seeds 28846) :=
  moveClause r 28846 (sparseMask 0x9f01310299069b0719076f097109c70a2b0a5f310b310d312131253215321932973299334d368d368f) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7283 r) rfl
  let h6 := neg h (eq7282 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6712 r) rfl
  let h11 := neg h (eq6710 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 5 10 2 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_6_us r 5 h7)
    (cut5_2_6_10s r h5)
    (cut5_1_6_us r 2 h12)
    (cut5_6_z_us r 6 1 h17)
    (cut10_5_z_up r 5 6)
    (cut10_2_z_up r 5 10)
    (cut10_1_z_up r 5 2)
    (cut10_6_z_up r 5 1)
    (cut2_5_10_6s r h6)
    (cut2_10_z_5s r 10 h14)
    (cut2_1_10_us r 2 h8)
    (cut2_6_10_us r 1 h11)
    (cut1_5_z_6s r 2 h13)
    (cut1_10_z_5s r 2 h15)
    (cut1_2_z_10s r 2 h9)
    (cut1_6_z_us r 2 1 h18)
    (cut6_5_z_us r 1 6 h19)
    (cut6_10_z_us r 1 5 h16)
    (cut6_2_z_10s r 1 h10)
    (cut6_1_z_us r 1 2 h20)

theorem seed28847 (r : Model) : Yes (asgn r) (seeds 28847) :=
  moveClause r 28847 (sparseMask 0x9f013502af06af07df082d097109cd0a370a5f310b310d31613165321d322132973299335f37873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq81 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7408 r) rfl
  let h6 := neg h (eq7407 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6578 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 5 10 2 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_7_us r 5 h7)
    (cut5_2_7_10s r h5)
    (cut5_1_7_us r 2 h12)
    (cut5_7_z_us r 7 1 h17)
    (cut10_5_z_up r 5 7)
    (cut10_2_z_up r 5 10)
    (cut10_1_z_up r 5 2)
    (cut10_7_z_up r 5 1)
    (cut2_5_10_7s r h6)
    (cut2_10_z_5s r 10 h14)
    (cut2_1_10_us r 2 h8)
    (cut2_7_10_us r 1 h11)
    (cut1_5_z_7s r 2 h13)
    (cut1_10_z_5s r 2 h15)
    (cut1_2_z_10s r 2 h9)
    (cut1_7_z_us r 2 1 h18)
    (cut7_5_z_us r 1 7 h19)
    (cut7_10_z_us r 1 5 h16)
    (cut7_2_z_10s r 1 h10)
    (cut7_1_z_us r 1 2 h20)

theorem seed28848 (r : Model) : Yes (asgn r) (seeds 28848) :=
  moveClause r 28848 (sparseMask 0x11301310299069b0719076f097109c70a2b0b25310b312131253203320732b732f732f9334d36ed36ef) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq139 r) rfl
  let h3 := neg h (eq1428 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7331 r) rfl
  let h6 := neg h (eq7330 r) rfl
  let h7 := neg h (eq6866 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6791 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTestAlt r.q 5 10 4 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_6_us r 5 h7)
    (cut5_4_6_10s r h5)
    (cut5_1_6_us r 4 h13)
    (cut5_6_z_us r 6 1 h17)
    (cut10_5_z_up r 5 6)
    (cut10_4_z_up r 5 10)
    (cut10_1_z_up r 5 4)
    (cut10_6_z_up r 5 1)
    (cut4_5_10_6s r h6)
    (cut4_10_z_5s r 10 h10)
    (cut4_1_10_us r 4 h11)
    (cut4_6_10_us r 1 h9)
    (cut1_5_z_6s r 4 h14)
    (cut1_10_z_5s r 4 h15)
    (cut1_4_z_10s r 4 h12)
    (cut1_6_z_us r 4 1 h18)
    (cut6_5_z_us r 1 6 h19)
    (cut6_10_z_us r 1 5 h16)
    (cut6_4_z_10s r 1 h8)
    (cut6_1_z_us r 1 4 h20)

theorem seed28849 (r : Model) : Yes (asgn r) (seeds 28849) :=
  moveClause r 28849 (sparseMask 0x61506c106ff078e07b5084b086d08e008ef097109c709cd09d03357336b33733407340936fd38973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq7338 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq6881 r) rfl
  let h12 := neg h (eq6871 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq1137 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 10 6 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_8_us r 5 h10)
    (cut5_6_8_10s r h6)
    (cut5_7_8_6s r h7)
    (cut5_8_z_7s r 8 h12)
    (cut10_5_z_up r 5 8)
    (cut10_6_z_up r 5 10)
    (cut10_7_z_up r 5 6)
    (cut10_8_z_up r 5 7)
    (cut6_5_10_8s r h5)
    (cut6_10_z_us r 10 5 h14)
    (cut6_7_10_us r 6 h9)
    (cut6_8_10_7p r h19)
    (cut7_5_z_8s r 6 h11)
    (cut7_10_z_us r 6 5 h13)
    (cut7_6_z_10s r 6 h8)
    (cut7_8_z_us r 6 7 h15)
    (cut8_5_z_us r 7 8 h17)
    (cut8_10_z_up r 7 5 h20)
    (cut8_6_z_10p r 7 h18)
    (cut8_7_z_us r 7 6 h16)

theorem seed28850 (r : Model) : Yes (asgn r) (seeds 28850) :=
  moveClause r 28850 (sparseMask 0x61b06d006ff07b508560905095e0969097109c709cd335b337f338734073409370338e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7341 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6891 r) rfl
  let h12 := neg h (eq6873 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1200 r) rfl
  fiveTest r.q 5 10 6 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_9_us r 5 h10)
    (cut5_6_9_10s r h6)
    (cut5_7_9_6s r h7)
    (cut5_9_z_7s r 9 h12)
    (cut10_5_z_up r 5 9)
    (cut10_6_z_up r 5 10)
    (cut10_7_z_up r 5 6)
    (cut10_9_z_up r 5 7)
    (cut6_5_10_9s r h5)
    (cut6_10_z_us r 10 5 h14)
    (cut6_7_10_us r 6 h9)
    (cut6_9_10_7p r h18)
    (cut7_5_z_9s r 6 h11)
    (cut7_10_z_us r 6 5 h13)
    (cut7_6_z_10s r 6 h8)
    (cut7_9_z_us r 6 7 h15)
    (cut9_5_z_up r 7 9 h16)
    (cut9_10_z_up r 7 5)
    (cut9_6_z_10p r 7)
    (cut9_7_z_up r 7 6 h17)

theorem seed28851 (r : Model) : Yes (asgn r) (seeds 28851) :=
  moveClause r 28851 (sparseMask 0x13d016906d007b508560905095e0969097109c709cd335b337f338734073409370338e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq182 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7341 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6891 r) rfl
  let h12 := neg h (eq6873 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1200 r) rfl
  fiveTestAlt r.q 5 10 6 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_9_us r 5 h10)
    (cut5_6_9_10s r h6)
    (cut5_7_9_6s r h7)
    (cut5_9_z_7s r 9 h12)
    (cut10_5_z_up r 5 9)
    (cut10_6_z_up r 5 10)
    (cut10_7_z_up r 5 6)
    (cut10_9_z_up r 5 7)
    (cut6_5_10_9s r h5)
    (cut6_10_z_us r 10 5 h14)
    (cut6_7_10_us r 6 h9)
    (cut6_9_10_7p r h18)
    (cut7_5_z_9s r 6 h11)
    (cut7_10_z_us r 6 5 h13)
    (cut7_6_z_10s r 6 h8)
    (cut7_9_z_us r 6 7 h15)
    (cut9_5_z_up r 7 9 h16)
    (cut9_10_z_up r 7 5)
    (cut9_6_z_10p r 7)
    (cut9_7_z_up r 7 6 h17)

theorem seed28852 (r : Model) : Yes (asgn r) (seeds 28852) :=
  moveClause r 28852 (sparseMask 0x60f06c106ff077e078e07bb083a084b086908ef097109c709cc09d0335f3369336b340d36f737f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7335 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6875 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 10 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_7_us r 5 h11)
    (cut5_6_7_10s r h6)
    (cut5_8_7_6s r h7)
    (cut5_7_z_8s r 7 h10)
    (cut10_5_z_up r 5 7)
    (cut10_6_z_up r 5 10)
    (cut10_8_z_up r 5 6)
    (cut10_7_z_up r 5 8)
    (cut6_5_10_7s r h5)
    (cut6_10_z_us r 10 5 h12)
    (cut6_8_10_us r 6 h8)
    (cut6_7_10_8p r h18)
    (cut8_5_z_us r 6 7 h15)
    (cut8_10_z_up r 6 5 h20)
    (cut8_6_z_10p r 6 h17)
    (cut8_7_z_us r 6 8 h14)
    (cut7_5_8_us r 7 h9)
    (cut7_10_8_up r 5 h19)
    (cut7_6_8_10p r h16)
    (cut7_8_z_us r 8 6 h13)

theorem seed28853 (r : Model) : Yes (asgn r) (seeds 28853) :=
  moveClause r 28853 (sparseMask 0x61b06c006d006ff078e086908f60909095c096e097109c709d0336f3387340d370538e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7342 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq1253 r) rfl
  let h12 := pos h (eq865 r) rfl
  let h13 := pos h (eq873 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1199 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 5 10 6 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_9_us r 5 h9)
    (cut5_6_9_10s r h6)
    (cut5_8_9_6s r h7)
    (cut5_9_z_8s r 9 h10)
    (cut10_5_z_up r 5 9)
    (cut10_6_z_up r 5 10)
    (cut10_8_z_up r 5 6)
    (cut10_9_z_up r 5 8)
    (cut6_5_10_9s r h5)
    (cut6_10_z_us r 10 5 h11)
    (cut6_8_10_us r 6 h8)
    (cut6_9_10_8p r h16)
    (cut8_5_z_9p r 6 h12)
    (cut8_10_z_up r 6 5 h18)
    (cut8_6_z_10p r 6 h14)
    (cut8_9_z_up r 6 8 h17)
    (cut9_5_z_up r 8 9 h13)
    (cut9_10_z_up r 8 5)
    (cut9_6_z_10p r 8)
    (cut9_8_z_up r 8 6 h15)

theorem seed28854 (r : Model) : Yes (asgn r) (seeds 28854) :=
  moveClause r 28854 (sparseMask 0x60f06d006ff077c07c10838085609010969097109c709ca335f337d337f341136f937f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7336 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6875 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq1053 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 5 10 6 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_7_us r 5 h11)
    (cut5_6_7_10s r h6)
    (cut5_9_7_6s r h7)
    (cut5_7_z_9s r 7 h10)
    (cut10_5_z_up r 5 7)
    (cut10_6_z_up r 5 10)
    (cut10_9_z_up r 5 6)
    (cut10_7_z_up r 5 9)
    (cut6_5_10_7s r h5)
    (cut6_10_z_us r 10 5 h12)
    (cut6_9_10_us r 6 h8)
    (cut6_7_10_9p r h16)
    (cut9_5_z_up r 6 7 h14)
    (cut9_10_z_up r 6 5)
    (cut9_6_z_10p r 6)
    (cut9_7_z_up r 6 9 h17)
    (cut7_5_9_us r 7 h9)
    (cut7_10_9_up r 5 h18)
    (cut7_6_9_10p r h15)
    (cut7_9_z_us r 9 6 h13)

theorem seed28855 (r : Model) : Yes (asgn r) (seeds 28855) :=
  moveClause r 28855 (sparseMask 0x61506c006d006ff087308de08f60901096e097109c733733383341136ff38973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq897 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq7339 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq1253 r) rfl
  let h12 := pos h (eq865 r) rfl
  let h13 := pos h (eq873 r) rfl
  let h14 := pos h (eq1136 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 5 10 6 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_8_us r 5 h10)
    (cut5_6_8_10s r h6)
    (cut5_9_8_6s r h7)
    (cut5_8_z_9s r 8 h9)
    (cut10_5_z_up r 5 8)
    (cut10_6_z_up r 5 10)
    (cut10_9_z_up r 5 6)
    (cut10_8_z_up r 5 9)
    (cut6_5_10_8s r h5)
    (cut6_10_z_us r 10 5 h11)
    (cut6_9_10_us r 6 h8)
    (cut6_8_10_9p r h14)
    (cut9_5_z_up r 6 8 h13)
    (cut9_10_z_up r 6 5)
    (cut9_6_z_10p r 6)
    (cut9_8_z_up r 6 9 h15)
    (cut8_5_9_up r 8 h12)
    (cut8_10_9_up r 5)
    (cut8_6_9_10p r )
    (cut8_9_z_up r 9 6 h16)

theorem seed28856 (r : Model) : Yes (asgn r) (seeds 28856) :=
  moveClause r 28856 (sparseMask 0x131018b02ff069b076f097109c709cd0a97316b316f321d3221334d3393340734093561365736593709) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq199 r) rfl
  let h3 := neg h (eq385 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7344 r) rfl
  let h6 := neg h (eq7256 r) rfl
  let h7 := neg h (eq7255 r) rfl
  let h8 := neg h (eq7132 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6901 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6716 r) rfl
  let h14 := neg h (eq6714 r) rfl
  let h15 := neg h (eq6627 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq847 r) rfl
  fiveTestAlt r.q 5 10 7 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_6_us r 5 h12)
    (cut5_7_6_10s r h5)
    (cut5_2_6_7s r h6)
    (cut5_6_z_us r 6 2 h19)
    (cut10_5_z_up r 5 6)
    (cut10_7_z_up r 5 10)
    (cut10_2_z_up r 5 7)
    (cut10_6_z_up r 5 2)
    (cut7_5_10_us r 6 h11)
    (cut7_10_z_us r 10 5 h17)
    (cut7_2_10_us r 7 h13)
    (cut7_6_10_us r 2 h9)
    (cut2_5_7_6s r h7)
    (cut2_10_7_5s r h8)
    (cut2_7_z_10s r 7 h14)
    (cut2_6_7_us r 2 h16)
    (cut6_5_z_us r 2 6 h20)
    (cut6_10_z_us r 2 5 h18)
    (cut6_7_z_10s r 2 h10)
    (cut6_2_z_7s r 2 h15)

theorem seed28857 (r : Model) : Yes (asgn r) (seeds 28857) :=
  moveClause r 28857 (sparseMask 0x61506ac06c106ed079107c70848086908ec097109cd09d03345337333df33e73407340937e737e9389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq7456 r) rfl
  let h7 := neg h (eq7455 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6885 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq855 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 10 7 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_8_us r 5 h12)
    (cut5_7_8_10s r h5)
    (cut5_6_8_7s r h7)
    (cut5_8_z_6s r 8 h13)
    (cut10_5_z_up r 5 8)
    (cut10_7_z_up r 5 10)
    (cut10_6_z_up r 5 7)
    (cut10_8_z_up r 5 6)
    (cut7_5_10_8p r h17)
    (cut7_10_z_us r 10 5 h14)
    (cut7_6_10_us r 7 h8)
    (cut7_8_10_up r 6 h19)
    (cut6_5_7_8s r h6)
    (cut6_10_7_us r 5 h10)
    (cut6_7_z_10s r 7 h9)
    (cut6_8_7_us r 6 h11)
    (cut8_5_z_us r 6 8 h16)
    (cut8_10_z_up r 6 5 h20)
    (cut8_7_z_10p r 6 h18)
    (cut8_6_z_us r 6 7 h15)

theorem seed28858 (r : Model) : Yes (asgn r) (seeds 28858) :=
  moveClause r 28858 (sparseMask 0x61b06aa06d006ed079e07c709010966097109cd3349338733e333e73407340937ef37f138eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7460 r) rfl
  let h7 := neg h (eq7459 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6895 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := pos h (eq854 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 5 10 7 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_9_us r 5 h12)
    (cut5_7_9_10s r h5)
    (cut5_6_9_7s r h7)
    (cut5_9_z_6s r 9 h13)
    (cut10_5_z_up r 5 9)
    (cut10_7_z_up r 5 10)
    (cut10_6_z_up r 5 7)
    (cut10_9_z_up r 5 6)
    (cut7_5_10_9p r h15)
    (cut7_10_z_us r 10 5 h14)
    (cut7_6_10_us r 7 h8)
    (cut7_9_10_up r 6 h18)
    (cut6_5_7_9s r h6)
    (cut6_10_7_us r 5 h10)
    (cut6_7_z_10s r 7 h9)
    (cut6_9_7_us r 6 h11)
    (cut9_5_z_up r 6 9 h16)
    (cut9_10_z_up r 6 5)
    (cut9_7_z_10p r 6)
    (cut9_6_z_up r 6 7 h17)

theorem seed28859 (r : Model) : Yes (asgn r) (seeds 28859) :=
  moveClause r 28859 (sparseMask 0x60906c106f3077e079107c7083a0848086d08ec097109cd09d0334d33633365339333df33f536f73709) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7344 r) rfl
  let h6 := neg h (eq7335 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq1054 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 10 7 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_6_us r 5 h12)
    (cut5_7_6_10s r h5)
    (cut5_8_6_7s r h6)
    (cut5_6_z_8s r 6 h11)
    (cut10_5_z_up r 5 6)
    (cut10_7_z_up r 5 10)
    (cut10_8_z_up r 5 7)
    (cut10_6_z_up r 5 8)
    (cut7_5_10_us r 6 h9)
    (cut7_10_z_us r 10 5 h13)
    (cut7_8_10_up r 7 h19)
    (cut7_6_10_8p r h16)
    (cut8_5_z_us r 7 6 h15)
    (cut8_10_z_up r 7 5 h20)
    (cut8_7_z_10p r 7 h18)
    (cut8_6_z_us r 7 8 h14)
    (cut6_5_8_us r 6 h10)
    (cut6_10_8_us r 5 h7)
    (cut6_7_8_10p r h17)
    (cut6_8_z_7s r 8 h8)

theorem seed28860 (r : Model) : Yes (asgn r) (seeds 28860) :=
  moveClause r 28860 (sparseMask 0x61b06aa06c006d007c70848086d08ec08f60909096e097109cd09d0336f338737f338eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7461 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq1256 r) rfl
  let h10 := pos h (eq854 r) rfl
  let h11 := pos h (eq865 r) rfl
  let h12 := pos h (eq873 r) rfl
  let h13 := pos h (eq1061 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1257 r) rfl
  fiveTest r.q 5 10 7 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_9_us r 5 h7)
    (cut5_7_9_10s r h5)
    (cut5_8_9_7s r h6)
    (cut5_9_z_8s r 9 h8)
    (cut10_5_z_up r 5 9)
    (cut10_7_z_up r 5 10)
    (cut10_8_z_up r 5 7)
    (cut10_9_z_up r 5 8)
    (cut7_5_10_9p r h10)
    (cut7_10_z_us r 10 5 h9)
    (cut7_8_10_up r 7 h14)
    (cut7_9_10_8p r )
    (cut8_5_z_9p r 7 h11)
    (cut8_10_z_up r 7 5 h17)
    (cut8_7_z_10p r 7 h13)
    (cut8_9_z_up r 7 8 h16)
    (cut9_5_z_up r 8 9 h12)
    (cut9_10_z_up r 8 5)
    (cut9_7_z_10p r 8)
    (cut9_8_z_up r 8 7 h15)

theorem seed28861 (r : Model) : Yes (asgn r) (seeds 28861) :=
  moveClause r 28861 (sparseMask 0x60906d006f9077c079e07c7083809050966097109cd334d33773379339333e3340336f93709) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7344 r) rfl
  let h6 := neg h (eq7336 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1053 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 5 10 7 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_6_us r 5 h12)
    (cut5_7_6_10s r h5)
    (cut5_9_6_7s r h6)
    (cut5_6_z_9s r 6 h11)
    (cut10_5_z_up r 5 6)
    (cut10_7_z_up r 5 10)
    (cut10_9_z_up r 5 7)
    (cut10_6_z_up r 5 9)
    (cut7_5_10_us r 6 h9)
    (cut7_10_z_us r 10 5 h13)
    (cut7_9_10_up r 7 h18)
    (cut7_6_10_9p r h15)
    (cut9_5_z_up r 7 6 h14)
    (cut9_10_z_up r 7 5)
    (cut9_7_z_10p r 7)
    (cut9_6_z_up r 7 9 h16)
    (cut6_5_9_us r 6 h10)
    (cut6_10_9_us r 5 h7)
    (cut6_7_9_10p r h17)
    (cut6_9_z_7s r 9 h8)

theorem seed28862 (r : Model) : Yes (asgn r) (seeds 28862) :=
  moveClause r 28862 (sparseMask 0x61506ac06c006d007c7087308f609050966096e097109cd3373338337eb389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq997 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq7457 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6885 r) rfl
  let h9 := neg h (eq1256 r) rfl
  let h10 := pos h (eq855 r) rfl
  let h11 := pos h (eq865 r) rfl
  let h12 := pos h (eq873 r) rfl
  let h13 := pos h (eq1148 r) rfl
  let h14 := pos h (eq1204 r) rfl
  let h15 := pos h (eq1208 r) rfl
  fiveTest r.q 5 10 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_8_us r 5 h8)
    (cut5_7_8_10s r h5)
    (cut5_9_8_7s r h6)
    (cut5_8_z_9s r 8 h7)
    (cut10_5_z_up r 5 8)
    (cut10_7_z_up r 5 10)
    (cut10_9_z_up r 5 7)
    (cut10_8_z_up r 5 9)
    (cut7_5_10_8p r h10)
    (cut7_10_z_us r 10 5 h9)
    (cut7_9_10_up r 7 h14)
    (cut7_8_10_9p r )
    (cut9_5_z_up r 7 8 h12)
    (cut9_10_z_up r 7 5)
    (cut9_7_z_10p r 7)
    (cut9_8_z_up r 7 9 h13)
    (cut8_5_9_up r 8 h11)
    (cut8_10_9_up r 5)
    (cut8_7_9_10p r )
    (cut8_9_z_up r 9 7 h15)

theorem seed28863 (r : Model) : Yes (asgn r) (seeds 28863) :=
  moveClause r 28863 (sparseMask 0x60f06af06be06f3078e07b50848087908ec097109cd09d03341335f33eb33ed33f5340d37e737e937fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7465 r) rfl
  let h6 := neg h (eq7456 r) rfl
  let h7 := neg h (eq7455 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6946 r) rfl
  let h11 := neg h (eq6945 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 10 8 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_7_us r 5 h12)
    (cut5_8_7_10s r h5)
    (cut5_6_7_8s r h7)
    (cut5_7_z_6s r 7 h13)
    (cut10_5_z_up r 5 7)
    (cut10_8_z_up r 5 10)
    (cut10_6_z_up r 5 8)
    (cut10_7_z_up r 5 6)
    (cut8_5_10_up r 7 h16)
    (cut8_10_z_up r 10 5 h20)
    (cut8_6_10_up r 8 h17)
    (cut8_7_10_up r 6 h18)
    (cut6_5_8_7s r h6)
    (cut6_10_8_us r 5 h9)
    (cut6_8_z_10s r 8 h8)
    (cut6_7_8_us r 6 h11)
    (cut7_5_z_us r 6 7 h15)
    (cut7_10_z_us r 6 5 h14)
    (cut7_8_z_10p r 6 h19)
    (cut7_6_z_8s r 6 h10)

theorem seed28864 (r : Model) : Yes (asgn r) (seeds 28864) :=
  moveClause r 28864 (sparseMask 0x61b06d006f3078e079e08790901097109d03349338733f133f5340d388f389138ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7540 r) rfl
  let h7 := neg h (eq7539 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6895 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := pos h (eq873 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 5 10 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_9_us r 5 h11)
    (cut5_8_9_10s r h5)
    (cut5_6_9_8s r h7)
    (cut5_9_z_6s r 9 h12)
    (cut10_5_z_up r 5 9)
    (cut10_8_z_up r 5 10)
    (cut10_6_z_up r 5 8)
    (cut10_9_z_up r 5 6)
    (cut8_5_10_9p r )
    (cut8_10_z_up r 10 5 h16)
    (cut8_6_10_up r 8 h14)
    (cut8_9_10_up r 6)
    (cut6_5_8_9s r h6)
    (cut6_10_8_us r 5 h9)
    (cut6_8_z_10s r 8 h8)
    (cut6_9_8_us r 6 h10)
    (cut9_5_z_up r 6 9 h13)
    (cut9_10_z_up r 6 5)
    (cut9_8_z_10p r 6)
    (cut9_6_z_up r 6 8 h15)

theorem seed28865 (r : Model) : Yes (asgn r) (seeds 28865) :=
  moveClause r 28865 (sparseMask 0x60906be06ed078e07bb0848087908e008ec097109cc09d0334d33513353336b33e733eb33ed36fd370b) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7345 r) rfl
  let h6 := neg h (eq7338 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6869 r) rfl
  let h12 := neg h (eq6868 r) rfl
  let h13 := neg h (eq6866 r) rfl
  let h14 := pos h (eq864 r) rfl
  let h15 := pos h (eq968 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1137 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 10 8 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_6_us r 5 h13)
    (cut5_8_6_10s r h5)
    (cut5_7_6_8s r h6)
    (cut5_6_z_7s r 6 h12)
    (cut10_5_z_up r 5 6)
    (cut10_8_z_up r 5 10)
    (cut10_7_z_up r 5 8)
    (cut10_6_z_up r 5 7)
    (cut8_5_10_up r 6 h14)
    (cut8_10_z_up r 10 5 h20)
    (cut8_7_10_up r 8 h16)
    (cut8_6_10_up r 7 h15)
    (cut7_5_8_us r 6 h10)
    (cut7_10_8_up r 5 h19)
    (cut7_8_z_10p r 8 h18)
    (cut7_6_8_us r 7 h7)
    (cut6_5_7_us r 6 h11)
    (cut6_10_7_us r 5 h9)
    (cut6_8_7_10p r h17)
    (cut6_7_z_8s r 7 h8)

theorem seed28866 (r : Model) : Yes (asgn r) (seeds 28866) :=
  moveClause r 28866 (sparseMask 0x61b06ae06d007bb08480856087908ec09050968097109cc09d0335b3387389338ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7541 r) rfl
  let h7 := neg h (eq6895 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := pos h (eq856 r) rfl
  let h10 := pos h (eq873 r) rfl
  let h11 := pos h (eq1061 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1205 r) rfl
  let h15 := pos h (eq1255 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 5 10 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_9_us r 5 h7)
    (cut5_8_9_10s r h5)
    (cut5_7_9_8s r h6)
    (cut5_9_z_7s r 9 h8)
    (cut10_5_z_up r 5 9)
    (cut10_8_z_up r 5 10)
    (cut10_7_z_up r 5 8)
    (cut10_9_z_up r 5 7)
    (cut8_5_10_9p r )
    (cut8_10_z_up r 10 5 h16)
    (cut8_7_10_up r 8 h11)
    (cut8_9_10_up r 7)
    (cut7_5_8_9p r h9)
    (cut7_10_8_up r 5 h15)
    (cut7_8_z_10p r 8 h13)
    (cut7_9_8_up r 7 h14)
    (cut9_5_z_up r 7 9 h10)
    (cut9_10_z_up r 7 5)
    (cut9_8_z_10p r 7)
    (cut9_7_z_up r 7 8 h12)

theorem seed28867 (r : Model) : Yes (asgn r) (seeds 28867) :=
  moveClause r 28867 (sparseMask 0x60906be06d006f9079e087908de0909097109d0334d3377337933f1340336ff370b) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7345 r) rfl
  let h6 := neg h (eq7339 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := pos h (eq864 r) rfl
  let h13 := pos h (eq873 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1136 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 5 10 8 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_6_us r 5 h11)
    (cut5_8_6_10s r h5)
    (cut5_9_6_8s r h6)
    (cut5_6_z_9s r 6 h10)
    (cut10_5_z_up r 5 6)
    (cut10_8_z_up r 5 10)
    (cut10_9_z_up r 5 8)
    (cut10_6_z_up r 5 9)
    (cut8_5_10_up r 6 h12)
    (cut8_10_z_up r 10 5 h16)
    (cut8_9_10_up r 8)
    (cut8_6_10_9p r )
    (cut9_5_z_up r 8 6 h13)
    (cut9_10_z_up r 8 5)
    (cut9_8_z_10p r 8)
    (cut9_6_z_up r 8 9 h14)
    (cut6_5_9_us r 6 h9)
    (cut6_10_9_us r 5 h7)
    (cut6_8_9_10p r h15)
    (cut6_9_z_8s r 9 h8)

theorem seed28868 (r : Model) : Yes (asgn r) (seeds 28868) :=
  moveClause r 28868 (sparseMask 0x60f06be06d007c10856087909090968097109ca09d0335f337d337f37eb37fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1086 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7465 r) rfl
  let h6 := neg h (eq7457 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := pos h (eq864 r) rfl
  let h11 := pos h (eq873 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1205 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 5 10 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_7_us r 5 h9)
    (cut5_8_7_10s r h5)
    (cut5_9_7_8s r h6)
    (cut5_7_z_9s r 7 h8)
    (cut10_5_z_up r 5 7)
    (cut10_8_z_up r 5 10)
    (cut10_9_z_up r 5 8)
    (cut10_7_z_up r 5 9)
    (cut8_5_10_up r 7 h10)
    (cut8_10_z_up r 10 5 h15)
    (cut8_9_10_up r 8)
    (cut8_7_10_9p r )
    (cut9_5_z_up r 8 7 h11)
    (cut9_10_z_up r 8 5)
    (cut9_8_z_10p r 8)
    (cut9_7_z_up r 8 9 h12)
    (cut7_5_9_us r 7 h7)
    (cut7_10_9_up r 5 h14)
    (cut7_8_9_10p r )
    (cut7_9_z_8p r 9 h13)

theorem seed28869 (r : Model) : Yes (asgn r) (seeds 28869) :=
  moveClause r 28869 (sparseMask 0x5b013901aa01bd06c108d5097109d00c4d31b731f33373339934733475389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq47 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7014 r) rfl
  let h7 := neg h (eq7013 r) rfl
  let h8 := neg h (eq6904 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6693 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq1132 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq214 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 10 9 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_8_us r 5 h9)
    (cut5_9_8_10s r h5)
    (cut5_0_8_9s r h6)
    (cut5_8_z_us r 8 0 h12)
    (cut10_5_z_up r 5 8)
    (cut10_9_z_up r 5 10)
    (cut10_0_z_up r 5 9)
    (cut10_8_z_up r 5 0)
    (cut9_5_10_up r 8)
    (cut9_10_z_up r 10 5)
    (cut9_0_10_up r 9)
    (cut9_8_10_up r 0)
    (cut0_5_9_8s r h7)
    (cut0_10_9_5s r h8)
    (cut0_9_z_10s r 9 h10)
    (cut0_8_9_us r 0 h11)
    (cut8_5_z_us r 0 8 h13)
    (cut8_10_z_up r 0 5 h15)
    (cut8_9_z_10p r 0)
    (cut8_0_z_9p r 0 h14)

theorem seed28870 (r : Model) : Yes (asgn r) (seeds 28870) :=
  moveClause r 28870 (sparseMask 0x13101bd01f7069b076f097109c70a2b31df31e33227334d3411352d362f3631370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7236 r) rfl
  let h7 := neg h (eq7235 r) rfl
  let h8 := neg h (eq7106 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6719 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  fiveTestAlt r.q 5 10 9 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_6_us r 5 h10)
    (cut5_9_6_10s r h5)
    (cut5_1_6_9s r h6)
    (cut5_6_z_us r 6 1 h15)
    (cut10_5_z_up r 5 6)
    (cut10_9_z_up r 5 10)
    (cut10_1_z_up r 5 9)
    (cut10_6_z_up r 5 1)
    (cut9_5_10_up r 6)
    (cut9_10_z_up r 10 5)
    (cut9_1_10_up r 9)
    (cut9_6_10_up r 1)
    (cut1_5_9_6s r h7)
    (cut1_10_9_5s r h8)
    (cut1_9_z_10s r 9 h11)
    (cut1_6_9_us r 1 h13)
    (cut6_5_z_us r 1 6 h16)
    (cut6_10_z_us r 1 5 h14)
    (cut6_9_z_10s r 1 h9)
    (cut6_1_z_9s r 1 h12)

theorem seed28871 (r : Model) : Yes (asgn r) (seeds 28871) :=
  moveClause r 28871 (sparseMask 0x13101bd0419069b076f097109c70af9328b328d32ad334d341135c136b736b9370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq224 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7304 r) rfl
  let h7 := neg h (eq7303 r) rfl
  let h8 := neg h (eq7180 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6866 r) rfl
  let h11 := neg h (eq6786 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq953 r) rfl
  let h16 := neg h (eq847 r) rfl
  fiveTestAlt r.q 5 10 9 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_6_us r 5 h10)
    (cut5_9_6_10s r h5)
    (cut5_3_6_9s r h6)
    (cut5_6_z_us r 6 3 h15)
    (cut10_5_z_up r 5 6)
    (cut10_9_z_up r 5 10)
    (cut10_3_z_up r 5 9)
    (cut10_6_z_up r 5 3)
    (cut9_5_10_up r 6)
    (cut9_10_z_up r 10 5)
    (cut9_3_10_up r 9)
    (cut9_6_10_up r 3)
    (cut3_5_9_6s r h7)
    (cut3_10_9_5s r h8)
    (cut3_9_z_10s r 9 h11)
    (cut3_6_9_us r 3 h13)
    (cut6_5_z_us r 3 6 h16)
    (cut6_10_z_us r 3 5 h14)
    (cut6_9_z_10s r 3 h9)
    (cut6_3_z_9s r 3 h12)

theorem seed28872 (r : Model) : Yes (asgn r) (seeds 28872) :=
  moveClause r 28872 (sparseMask 0x60f06af06f907b5090f0966097109cd3341335f33f933fb3403341137ef37f137fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq7460 r) rfl
  let h7 := neg h (eq7459 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6953 r) rfl
  let h11 := neg h (eq6952 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 5 10 9 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_7_us r 5 h12)
    (cut5_9_7_10s r h5)
    (cut5_6_7_9s r h7)
    (cut5_7_z_6s r 7 h13)
    (cut10_5_z_up r 5 7)
    (cut10_9_z_up r 5 10)
    (cut10_6_z_up r 5 9)
    (cut10_7_z_up r 5 6)
    (cut9_5_10_up r 7)
    (cut9_10_z_up r 10 5)
    (cut9_6_10_up r 9)
    (cut9_7_10_up r 6)
    (cut6_5_9_7s r h6)
    (cut6_10_9_us r 5 h9)
    (cut6_9_z_10s r 9 h8)
    (cut6_7_9_us r 6 h11)
    (cut7_5_z_us r 6 7 h15)
    (cut7_10_z_us r 6 5 h14)
    (cut7_9_z_10p r 6 h16)
    (cut7_6_z_9s r 6 h10)

theorem seed28873 (r : Model) : Yes (asgn r) (seeds 28873) :=
  moveClause r 28873 (sparseMask 0x61506c106f907900869090f097109d03345337333ff34033411388f3891389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7540 r) rfl
  let h7 := neg h (eq7539 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6955 r) rfl
  let h11 := neg h (eq6885 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq866 r) rfl
  let h14 := pos h (eq969 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 5 10 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_8_us r 5 h11)
    (cut5_9_8_10s r h5)
    (cut5_6_8_9s r h7)
    (cut5_8_z_6s r 8 h12)
    (cut10_5_z_up r 5 8)
    (cut10_9_z_up r 5 10)
    (cut10_6_z_up r 5 9)
    (cut10_8_z_up r 5 6)
    (cut9_5_10_up r 8)
    (cut9_10_z_up r 10 5)
    (cut9_6_10_up r 9)
    (cut9_8_10_up r 6)
    (cut6_5_9_8s r h6)
    (cut6_10_9_us r 5 h9)
    (cut6_9_z_10s r 9 h8)
    (cut6_8_9_us r 6 h10)
    (cut8_5_z_us r 6 8 h13)
    (cut8_10_z_up r 6 5 h15)
    (cut8_9_z_10p r 6)
    (cut8_6_z_9p r 6 h14)

theorem seed28874 (r : Model) : Yes (asgn r) (seeds 28874) :=
  moveClause r 28874 (sparseMask 0x60906ed07c1090f095e0966097109ca334d33513353337f33e733f933fb3703370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7341 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6869 r) rfl
  let h12 := neg h (eq6868 r) rfl
  let h13 := neg h (eq6866 r) rfl
  let h14 := pos h (eq1200 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 5 10 9 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_6_us r 5 h13)
    (cut5_9_6_10s r h5)
    (cut5_7_6_9s r h6)
    (cut5_6_z_7s r 6 h12)
    (cut10_5_z_up r 5 6)
    (cut10_9_z_up r 5 10)
    (cut10_7_z_up r 5 9)
    (cut10_6_z_up r 5 7)
    (cut9_5_10_up r 6)
    (cut9_10_z_up r 10 5)
    (cut9_7_10_up r 9)
    (cut9_6_10_up r 7)
    (cut7_5_9_us r 6 h10)
    (cut7_10_9_up r 5 h16)
    (cut7_9_z_10p r 9 h15)
    (cut7_6_9_us r 7 h7)
    (cut6_5_7_us r 6 h11)
    (cut6_10_7_us r 5 h9)
    (cut6_9_7_10p r h14)
    (cut6_7_z_9s r 7 h8)

theorem seed28875 (r : Model) : Yes (asgn r) (seeds 28875) :=
  moveClause r 28875 (sparseMask 0x61506ae06c107c1084a086d08ee090f0966097109ca09d0335733733893389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7541 r) rfl
  let h7 := neg h (eq6885 r) rfl
  let h8 := neg h (eq6871 r) rfl
  let h9 := neg h (eq866 r) rfl
  let h10 := pos h (eq856 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1254 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 5 10 9 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_10_8_us r 5 h7)
    (cut5_9_8_10s r h5)
    (cut5_7_8_9s r h6)
    (cut5_8_z_7s r 8 h8)
    (cut10_5_z_up r 5 8)
    (cut10_9_z_up r 5 10)
    (cut10_7_z_up r 5 9)
    (cut10_8_z_up r 5 7)
    (cut9_5_10_up r 8)
    (cut9_10_z_up r 10 5)
    (cut9_7_10_up r 9)
    (cut9_8_10_up r 7)
    (cut7_5_9_8p r h10)
    (cut7_10_9_up r 5 h14)
    (cut7_9_z_10p r 9 h13)
    (cut7_8_9_up r 7 h12)
    (cut8_5_z_us r 7 8 h9)
    (cut8_10_z_up r 7 5 h15)
    (cut8_9_z_10p r 7)
    (cut8_7_z_9p r 7 h11)

theorem seed28876 (r : Model) : Yes (asgn r) (seeds 28876) :=
  moveClause r 28876 (sparseMask 0x60906c006f307900873090f095c0971334d3363336533f533ff3705370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7342 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := pos h (eq865 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1199 r) rfl
  fiveTest r.q 5 10 9 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_6_us r 5 h11)
    (cut5_9_6_10s r h5)
    (cut5_8_6_9s r h6)
    (cut5_6_z_8s r 6 h10)
    (cut10_5_z_up r 5 6)
    (cut10_9_z_up r 5 10)
    (cut10_8_z_up r 5 9)
    (cut10_6_z_up r 5 8)
    (cut9_5_10_up r 6)
    (cut9_10_z_up r 10 5)
    (cut9_8_10_up r 9)
    (cut9_6_10_up r 8)
    (cut8_5_9_up r 6 h12)
    (cut8_10_9_up r 5)
    (cut8_9_z_10p r 9)
    (cut8_6_9_up r 8 h13)
    (cut6_5_8_us r 6 h9)
    (cut6_10_8_us r 5 h8)
    (cut6_9_8_10p r h14)
    (cut6_8_z_9s r 8 h7)

theorem seed28877 (r : Model) : Yes (asgn r) (seeds 28877) :=
  moveClause r 28877 (sparseMask 0x60f06c007bb084a087308ee090f097109cc335f3369336b37f337fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1210 r) rfl
  let h2 := neg h (eq1161 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq7461 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := pos h (eq865 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1255 r) rfl
  fiveTest r.q 5 10 9 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_10_7_us r 5 h9)
    (cut5_9_7_10s r h5)
    (cut5_8_7_9s r h6)
    (cut5_7_z_8s r 7 h8)
    (cut10_5_z_up r 5 7)
    (cut10_9_z_up r 5 10)
    (cut10_8_z_up r 5 9)
    (cut10_7_z_up r 5 8)
    (cut9_5_10_up r 7)
    (cut9_10_z_up r 10 5)
    (cut9_8_10_up r 9)
    (cut9_7_10_up r 8)
    (cut8_5_9_up r 7 h10)
    (cut8_10_9_up r 5)
    (cut8_9_z_10p r 9)
    (cut8_7_9_up r 8 h11)
    (cut7_5_8_us r 7 h7)
    (cut7_10_8_up r 5 h13)
    (cut7_9_8_10p r )
    (cut7_8_z_9p r 8 h12)

theorem seed28878 (r : Model) : Yes (asgn r) (seeds 28878) :=
  moveClause r 28878 (sparseMask 0x3700dd015d018f02af042304c5078107cb0807083d0a4f0ac10b03307b3081311131153129312d31313169316d325d325f) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq6747 r) rfl
  let h6 := neg h (eq6746 r) rfl
  let h7 := neg h (eq6626 r) rfl
  let h8 := neg h (eq6624 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6594 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq531 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq112 r) rfl
  fiveTestAdj r.q 6 1 0 3 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_1_7_us r 6 h7)
    (cut6_0_7_us r 1 h9)
    (cut6_3_7_us r 0 h5)
    (cut6_7_z_us r 7 3 h16)
    (cut1_6_z_7s r 6 h8)
    (cut1_0_6_us r 1 h14)
    (cut1_3_6_us r 0 h13)
    (cut1_7_6_us r 3 h10)
    (cut0_6_z_7s r 1 h11)
    (cut0_1_z_6s r 1 h15)
    (cut0_3_z_us r 1 0 h21)
    (cut0_7_z_us r 1 3 h18)
    (cut3_6_z_7s r 0 h6)
    (cut3_1_z_6s r 0 h12)
    (cut3_0_z_us r 0 1 h24)
    (cut3_7_z_us r 0 3 h17)
    (cut7_6_z_us r 3 7 h19)
    (cut7_1_z_us r 3 6 h22)
    (cut7_0_z_us r 3 1 h23)
    (cut7_3_z_us r 3 0 h20)

theorem seed28879 (r : Model) : Yes (asgn r) (seeds 28879) :=
  moveClause r 28879 (sparseMask 0x370117015d018f02af052b05c7078107cb081b083d0a4f0b230b63307b30813119311d3129312d31313169316d32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6626 r) rfl
  let h8 := neg h (eq6624 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6594 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6586 r) rfl
  let h13 := neg h (eq6584 r) rfl
  let h14 := neg h (eq6508 r) rfl
  let h15 := neg h (eq6505 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTestAdj r.q 6 1 0 4 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_1_7_us r 6 h7)
    (cut6_0_7_us r 1 h9)
    (cut6_4_7_us r 0 h5)
    (cut6_7_z_us r 7 4 h16)
    (cut1_6_z_7s r 6 h8)
    (cut1_0_6_us r 1 h14)
    (cut1_4_6_us r 0 h13)
    (cut1_7_6_us r 4 h10)
    (cut0_6_z_7s r 1 h11)
    (cut0_1_z_6s r 1 h15)
    (cut0_4_z_us r 1 0 h21)
    (cut0_7_z_us r 1 4 h18)
    (cut4_6_z_7s r 0 h6)
    (cut4_1_z_6s r 0 h12)
    (cut4_0_z_us r 0 1 h24)
    (cut4_7_z_us r 0 4 h17)
    (cut7_6_z_us r 4 7 h19)
    (cut7_1_z_us r 4 6 h22)
    (cut7_0_z_us r 4 1 h23)
    (cut7_4_z_us r 4 0 h20)

theorem seed28880 (r : Model) : Yes (asgn r) (seeds 28880) :=
  moveClause r 28880 (sparseMask 0x370145015d018f02af062506af078107b1082d083d0a4f0b81307b308130eb31213125312931313169316d3351335334eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq1321 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7073 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6624 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6508 r) rfl
  let h16 := neg h (eq6505 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAdj r.q 6 1 0 5 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_1_7_us r 6 h8)
    (cut6_0_7_us r 1 h10)
    (cut6_5_7_us r 0 h6)
    (cut6_7_z_us r 7 5 h17)
    (cut1_6_z_7s r 6 h9)
    (cut1_0_6_us r 1 h15)
    (cut1_5_6_us r 0 h13)
    (cut1_7_6_5s r h5)
    (cut0_6_z_7s r 1 h11)
    (cut0_1_z_6s r 1 h16)
    (cut0_5_z_us r 1 0 h21)
    (cut0_7_z_5s r 1 h14)
    (cut5_6_z_7s r 0 h7)
    (cut5_1_z_6s r 0 h12)
    (cut5_0_z_us r 0 1 h24)
    (cut5_7_z_us r 0 5 h18)
    (cut7_6_z_us r 5 7 h19)
    (cut7_1_z_us r 5 6 h22)
    (cut7_0_z_us r 5 1 h23)
    (cut7_5_z_us r 5 0 h20)

theorem seed28881 (r : Model) : Yes (asgn r) (seeds 28881) :=
  moveClause r 28881 (sparseMask 0x37015d02af049704c5066d06af078107b1082d083d09f90aed31113115312131253169316d3235325d325f3351335334eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq1278 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7073 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6626 r) rfl
  let h12 := neg h (eq6624 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6582 r) rfl
  let h16 := neg h (eq6580 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq824 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq589 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAdj r.q 6 1 3 5 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_1_7_us r 6 h11)
    (cut6_3_7_us r 1 h8)
    (cut6_5_7_us r 3 h6)
    (cut6_7_z_us r 7 5 h17)
    (cut1_6_z_7s r 6 h12)
    (cut1_3_6_us r 1 h16)
    (cut1_5_6_us r 3 h14)
    (cut1_7_6_5s r h5)
    (cut3_6_z_7s r 1 h9)
    (cut3_1_z_6s r 1 h15)
    (cut3_5_z_us r 1 3 h21)
    (cut3_7_z_5s r 1 h10)
    (cut5_6_z_7s r 3 h7)
    (cut5_1_z_6s r 3 h13)
    (cut5_3_z_us r 3 1 h23)
    (cut5_7_z_us r 3 5 h18)
    (cut7_6_z_us r 5 7 h19)
    (cut7_1_z_us r 5 6 h24)
    (cut7_3_z_us r 5 1 h22)
    (cut7_5_z_us r 5 3 h20)

theorem seed28882 (r : Model) : Yes (asgn r) (seeds 28882) :=
  moveClause r 28882 (sparseMask 0x37015d02af059905c7068506af078107b1082d083d0a0d0b4d3119311d312131253169316d32b132c932cb3351335334eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq1288 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7073 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6788 r) rfl
  let h11 := neg h (eq6626 r) rfl
  let h12 := neg h (eq6624 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6586 r) rfl
  let h16 := neg h (eq6584 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq836 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq718 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAdj r.q 6 1 4 5 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_1_7_us r 6 h11)
    (cut6_4_7_us r 1 h8)
    (cut6_5_7_us r 4 h6)
    (cut6_7_z_us r 7 5 h17)
    (cut1_6_z_7s r 6 h12)
    (cut1_4_6_us r 1 h16)
    (cut1_5_6_us r 4 h14)
    (cut1_7_6_5s r h5)
    (cut4_6_z_7s r 1 h9)
    (cut4_1_z_6s r 1 h15)
    (cut4_5_z_us r 1 4 h21)
    (cut4_7_z_5s r 1 h10)
    (cut5_6_z_7s r 4 h7)
    (cut5_1_z_6s r 4 h13)
    (cut5_4_z_us r 4 1 h23)
    (cut5_7_z_us r 4 5 h18)
    (cut7_6_z_us r 5 7 h19)
    (cut7_1_z_us r 5 6 h24)
    (cut7_4_z_us r 5 1 h22)
    (cut7_5_z_us r 5 4 h20)

theorem seed28883 (r : Model) : Yes (asgn r) (seeds 28883) :=
  moveClause r 28883 (sparseMask 0x37015d02af02c3051b05db07810791083d084b08c508ef0a410b63312d31373169316d32db32dd33df3615361737c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq1314 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq7223 r) rfl
  let h8 := neg h (eq7222 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6810 r) rfl
  let h11 := neg h (eq6809 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTestAdj r.q 6 1 8 4 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_1_7_us r 6 h12)
    (cut6_8_7_us r 1 h9)
    (cut6_4_7_8s r h5)
    (cut6_7_z_us r 7 4 h19)
    (cut1_6_z_7s r 6 h13)
    (cut1_8_6_us r 1 h14)
    (cut1_4_6_8s r h8)
    (cut1_7_6_us r 4 h15)
    (cut8_6_z_us r 1 7 h20)
    (cut8_1_z_us r 1 6 h23)
    (cut8_4_z_us r 1 8 h22)
    (cut8_7_z_us r 1 4 h18)
    (cut4_6_8_7s r h6)
    (cut4_1_8_6s r h7)
    (cut4_8_z_us r 8 1 h17)
    (cut4_7_8_us r 4 h11)
    (cut7_6_z_us r 4 7 h21)
    (cut7_1_z_us r 4 6 h24)
    (cut7_8_z_us r 4 1 h16)
    (cut7_4_z_8s r 4 h10)

theorem seed28884 (r : Model) : Yes (asgn r) (seeds 28884) :=
  moveClause r 28884 (sparseMask 0x37015d02af02d4041904ea0781079e083d0856093d09690a490b03312d31413169316d328f329133e33627362937ab37ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1411 r) rfl
  let h5 := neg h (eq7426 r) rfl
  let h6 := neg h (eq7425 r) rfl
  let h7 := neg h (eq7232 r) rfl
  let h8 := neg h (eq7231 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6772 r) rfl
  let h11 := neg h (eq6771 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1184 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 6 1 9 3 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_1_7_us r 6 h12)
    (cut6_9_7_us r 1 h9)
    (cut6_3_7_9s r h5)
    (cut6_7_z_us r 7 3 h18)
    (cut1_6_z_7s r 6 h13)
    (cut1_9_6_us r 1 h14)
    (cut1_3_6_9s r h8)
    (cut1_7_6_us r 3 h15)
    (cut9_6_z_up r 1 7 h23)
    (cut9_1_z_up r 1 6 h21)
    (cut9_3_z_up r 1 9 h22)
    (cut9_7_z_up r 1 3 h24)
    (cut3_6_9_7s r h6)
    (cut3_1_9_6s r h7)
    (cut3_9_z_us r 9 1 h17)
    (cut3_7_9_us r 3 h11)
    (cut7_6_z_us r 3 7 h19)
    (cut7_1_z_us r 3 6 h20)
    (cut7_9_z_us r 3 1 h16)
    (cut7_3_z_9s r 3 h10)

theorem seed28885 (r : Model) : Yes (asgn r) (seeds 28885) :=
  moveClause r 28885 (sparseMask 0x37015d02af02d4052105ec0781079e083d0856094b09690a490b63312d31413169316d32eb32ed33e3362b362d37d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq1318 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq7234 r) rfl
  let h8 := neg h (eq7233 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6818 r) rfl
  let h11 := neg h (eq6817 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 6 1 9 4 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_1_7_us r 6 h12)
    (cut6_9_7_us r 1 h9)
    (cut6_4_7_9s r h5)
    (cut6_7_z_us r 7 4 h18)
    (cut1_6_z_7s r 6 h13)
    (cut1_9_6_us r 1 h14)
    (cut1_4_6_9s r h8)
    (cut1_7_6_us r 4 h15)
    (cut9_6_z_up r 1 7 h23)
    (cut9_1_z_up r 1 6 h21)
    (cut9_4_z_up r 1 9 h22)
    (cut9_7_z_up r 1 4 h24)
    (cut4_6_9_7s r h6)
    (cut4_1_9_6s r h7)
    (cut4_9_z_us r 9 1 h17)
    (cut4_7_9_us r 4 h11)
    (cut7_6_z_us r 4 7 h19)
    (cut7_1_z_us r 4 6 h20)
    (cut7_9_z_us r 4 1 h16)
    (cut7_4_z_9s r 4 h10)

theorem seed28886 (r : Model) : Yes (asgn r) (seeds 28886) :=
  moveClause r 28886 (sparseMask 0x37015d02af03110781083d099d09cd0a4d0aa1312d314b3169316d321d322133e73639363b378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq394 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7241 r) rfl
  let h8 := neg h (eq7240 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1232 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAdj r.q 6 1 10 2 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_1_7_us r 6 h12)
    (cut6_10_7_us r 1 h9)
    (cut6_2_7_10s r h5)
    (cut6_7_z_us r 7 2 h18)
    (cut1_6_z_7s r 6 h13)
    (cut1_10_6_us r 1 h14)
    (cut1_2_6_10s r h8)
    (cut1_7_6_us r 2 h15)
    (cut10_6_z_up r 1 7)
    (cut10_1_z_up r 1 6)
    (cut10_2_z_up r 1 10)
    (cut10_7_z_up r 1 2)
    (cut2_6_10_7s r h6)
    (cut2_1_10_6s r h7)
    (cut2_10_z_us r 10 1 h17)
    (cut2_7_10_us r 2 h11)
    (cut7_6_z_us r 2 7 h19)
    (cut7_1_z_us r 2 6 h20)
    (cut7_10_z_us r 2 1 h16)
    (cut7_2_z_10s r 2 h10)

theorem seed28887 (r : Model) : Yes (asgn r) (seeds 28887) :=
  moveClause r 28887 (sparseMask 0x37015d02af0621078107b1083d09bf09cd0a4d314b3169316d3391339333e734eb3645364737f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq29 r) rfl
  let h2 := neg h (eq1320 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7247 r) rfl
  let h8 := neg h (eq7246 r) rfl
  let h9 := neg h (eq7073 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6901 r) rfl
  let h12 := neg h (eq6900 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAdj r.q 6 1 10 5 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_1_7_us r 6 h13)
    (cut6_10_7_us r 1 h10)
    (cut6_5_7_10s r h5)
    (cut6_7_z_us r 7 5 h18)
    (cut1_6_z_7s r 6 h14)
    (cut1_10_6_us r 1 h15)
    (cut1_5_6_10s r h8)
    (cut1_7_6_5s r h9)
    (cut10_6_z_up r 1 7)
    (cut10_1_z_up r 1 6)
    (cut10_5_z_up r 1 10)
    (cut10_7_z_up r 1 5)
    (cut5_6_10_7s r h6)
    (cut5_1_10_6s r h7)
    (cut5_10_z_us r 10 1 h17)
    (cut5_7_10_us r 5 h12)
    (cut7_6_z_us r 5 7 h19)
    (cut7_1_z_us r 5 6 h20)
    (cut7_10_z_us r 5 1 h16)
    (cut7_5_z_10s r 5 h11)

theorem seed28888 (r : Model) : Yes (asgn r) (seeds 28888) :=
  moveClause r 28888 (sparseMask 0x69008f015d018f020102af03bd078107cb07df083d09d109e10a37307d30833129312f31313169316b316d316f323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6627 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6624 r) rfl
  let h11 := neg h (eq6596 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTestAdj r.q 6 2 0 1 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_2_7_us r 6 h7)
    (cut6_0_7_us r 2 h11)
    (cut6_1_7_us r 0 h8)
    (cut6_7_z_us r 7 1 h16)
    (cut2_6_z_7s r 6 h9)
    (cut2_0_6_us r 2 h14)
    (cut2_1_6_us r 0 h5)
    (cut2_7_6_us r 1 h12)
    (cut0_6_z_7s r 2 h13)
    (cut0_2_z_6s r 2 h15)
    (cut0_1_z_us r 2 0 h22)
    (cut0_7_z_us r 2 1 h18)
    (cut1_6_z_7s r 0 h10)
    (cut1_2_z_6s r 0 h6)
    (cut1_0_z_us r 0 2 h24)
    (cut1_7_z_us r 0 1 h17)
    (cut7_6_z_us r 1 7 h19)
    (cut7_2_z_us r 1 6 h20)
    (cut7_0_z_us r 1 2 h23)
    (cut7_1_z_us r 1 0 h21)

theorem seed28889 (r : Model) : Yes (asgn r) (seeds 28889) :=
  moveClause r 28889 (sparseMask 0x8f0117015d018f03bd052b05c7078107cb081b083d09d10b230b63307d3083311b311f3129312f3131316b316f32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6627 r) rfl
  let h8 := neg h (eq6625 r) rfl
  let h9 := neg h (eq6596 r) rfl
  let h10 := neg h (eq6595 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6587 r) rfl
  let h13 := neg h (eq6585 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTestAdj r.q 6 2 0 4 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_2_7_us r 6 h7)
    (cut6_0_7_us r 2 h9)
    (cut6_4_7_us r 0 h5)
    (cut6_7_z_us r 7 4 h16)
    (cut2_6_z_7s r 6 h8)
    (cut2_0_6_us r 2 h14)
    (cut2_4_6_us r 0 h13)
    (cut2_7_6_us r 4 h10)
    (cut0_6_z_7s r 2 h11)
    (cut0_2_z_6s r 2 h15)
    (cut0_4_z_us r 2 0 h21)
    (cut0_7_z_us r 2 4 h18)
    (cut4_6_z_7s r 0 h6)
    (cut4_2_z_6s r 0 h12)
    (cut4_0_z_us r 0 2 h24)
    (cut4_7_z_us r 0 4 h17)
    (cut7_6_z_us r 4 7 h19)
    (cut7_2_z_us r 4 6 h22)
    (cut7_0_z_us r 4 2 h23)
    (cut7_4_z_us r 4 0 h20)

theorem seed28890 (r : Model) : Yes (asgn r) (seeds 28890) :=
  moveClause r 28890 (sparseMask 0x8f0145015d018f03bd062506af078107b1082d083d09d10b81307d308330eb3123312731293131316b316f33513353354b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7121 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6509 r) rfl
  let h16 := neg h (eq6506 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAdj r.q 6 2 0 5 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_2_7_us r 6 h8)
    (cut6_0_7_us r 2 h10)
    (cut6_5_7_us r 0 h6)
    (cut6_7_z_us r 7 5 h17)
    (cut2_6_z_7s r 6 h9)
    (cut2_0_6_us r 2 h15)
    (cut2_5_6_us r 0 h13)
    (cut2_7_6_5s r h5)
    (cut0_6_z_7s r 2 h11)
    (cut0_2_z_6s r 2 h16)
    (cut0_5_z_us r 2 0 h21)
    (cut0_7_z_5s r 2 h14)
    (cut5_6_z_7s r 0 h7)
    (cut5_2_z_6s r 0 h12)
    (cut5_0_z_us r 0 2 h24)
    (cut5_7_z_us r 0 5 h18)
    (cut7_6_z_us r 5 7 h19)
    (cut7_2_z_us r 5 6 h22)
    (cut7_0_z_us r 5 2 h23)
    (cut7_5_z_us r 5 0 h20)

theorem seed28891 (r : Model) : Yes (asgn r) (seeds 28891) :=
  moveClause r 28891 (sparseMask 0x8f0145016101ab03d1062506c10791086508d508e309d10b81307d308330f5312331273133313b31a931ad33633365354d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1258 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7122 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6658 r) rfl
  let h9 := neg h (eq6656 r) rfl
  let h10 := neg h (eq6601 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6566 r) rfl
  let h15 := neg h (eq6509 r) rfl
  let h16 := neg h (eq6506 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAdj r.q 6 2 0 5 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_2_8_us r 6 h8)
    (cut6_0_8_us r 2 h10)
    (cut6_5_8_us r 0 h6)
    (cut6_8_z_us r 8 5 h17)
    (cut2_6_z_8s r 6 h9)
    (cut2_0_6_us r 2 h15)
    (cut2_5_6_us r 0 h13)
    (cut2_8_6_5s r h5)
    (cut0_6_z_8s r 2 h11)
    (cut0_2_z_6s r 2 h16)
    (cut0_5_z_us r 2 0 h21)
    (cut0_8_z_5s r 2 h14)
    (cut5_6_z_8s r 0 h7)
    (cut5_2_z_6s r 0 h12)
    (cut5_0_z_us r 0 2 h24)
    (cut5_8_z_us r 0 5 h18)
    (cut8_6_z_us r 5 8 h19)
    (cut8_2_z_us r 5 6 h22)
    (cut8_0_z_us r 5 2 h23)
    (cut8_5_z_us r 5 0 h20)

theorem seed28892 (r : Model) : Yes (asgn r) (seeds 28892) :=
  moveClause r 28892 (sparseMask 0x69008f015d018f020102af03bd078107cb07df083d0a4f0a5f0c0b307d30833129312f31313169316b316d316f323d323f) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq6731 r) rfl
  let h6 := neg h (eq6730 r) rfl
  let h7 := neg h (eq6627 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6624 r) rfl
  let h11 := neg h (eq6596 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6509 r) rfl
  let h15 := neg h (eq6506 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTestAdj r.q 6 2 1 0 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_2_7_us r 6 h7)
    (cut6_1_7_us r 2 h8)
    (cut6_0_7_us r 1 h11)
    (cut6_7_z_us r 7 0 h16)
    (cut2_6_z_7s r 6 h9)
    (cut2_1_6_us r 2 h5)
    (cut2_0_6_us r 1 h14)
    (cut2_7_6_us r 0 h12)
    (cut1_6_z_7s r 2 h10)
    (cut1_2_z_6s r 2 h6)
    (cut1_0_z_us r 2 1 h24)
    (cut1_7_z_us r 2 0 h17)
    (cut0_6_z_7s r 1 h13)
    (cut0_2_z_6s r 1 h15)
    (cut0_1_z_us r 1 2 h22)
    (cut0_7_z_us r 1 0 h18)
    (cut7_6_z_us r 0 7 h19)
    (cut7_2_z_us r 0 6 h20)
    (cut7_1_z_us r 0 2 h21)
    (cut7_0_z_us r 0 1 h23)

theorem seed28893 (r : Model) : Yes (asgn r) (seeds 28893) :=
  moveClause r 28893 (sparseMask 0x8f015d028102af03bd063d06af078107b1082d083d0a1d0a5f30ed312331273169316b316d316f323d323f33513353354b) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7121 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6626 r) rfl
  let h12 := neg h (eq6625 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6562 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq800 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAdj r.q 6 2 1 5 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_2_7_us r 6 h10)
    (cut6_1_7_us r 2 h11)
    (cut6_5_7_us r 1 h6)
    (cut6_7_z_us r 7 5 h17)
    (cut2_6_z_7s r 6 h12)
    (cut2_1_6_us r 2 h8)
    (cut2_5_6_us r 1 h15)
    (cut2_7_6_5s r h5)
    (cut1_6_z_7s r 2 h13)
    (cut1_2_z_6s r 2 h9)
    (cut1_5_z_us r 2 1 h21)
    (cut1_7_z_5s r 2 h16)
    (cut5_6_z_7s r 1 h7)
    (cut5_2_z_6s r 1 h14)
    (cut5_1_z_us r 1 2 h24)
    (cut5_7_z_us r 1 5 h18)
    (cut7_6_z_us r 5 7 h19)
    (cut7_2_z_us r 5 6 h22)
    (cut7_1_z_us r 5 2 h23)
    (cut7_5_z_us r 5 1 h20)

theorem seed28894 (r : Model) : Yes (asgn r) (seeds 28894) :=
  moveClause r 28894 (sparseMask 0x8f0161028102c303d1063d06c10791086508d508e30a1d0a5f30f73123312731a731a931ab31ad323d323f33633365354d) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7122 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6731 r) rfl
  let h9 := neg h (eq6730 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6591 r) rfl
  let h15 := neg h (eq6589 r) rfl
  let h16 := neg h (eq6567 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq800 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAdj r.q 6 2 1 5 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_2_8_us r 6 h10)
    (cut6_1_8_us r 2 h11)
    (cut6_5_8_us r 1 h6)
    (cut6_8_z_us r 8 5 h17)
    (cut2_6_z_8s r 6 h12)
    (cut2_1_6_us r 2 h8)
    (cut2_5_6_us r 1 h15)
    (cut2_8_6_5s r h5)
    (cut1_6_z_8s r 2 h13)
    (cut1_2_z_6s r 2 h9)
    (cut1_5_z_us r 2 1 h21)
    (cut1_8_z_5s r 2 h16)
    (cut5_6_z_8s r 1 h7)
    (cut5_2_z_6s r 1 h14)
    (cut5_1_z_us r 1 2 h24)
    (cut5_8_z_us r 1 5 h18)
    (cut8_6_z_us r 5 8 h19)
    (cut8_2_z_us r 5 6 h22)
    (cut8_1_z_us r 5 2 h23)
    (cut8_5_z_us r 5 1 h20)

theorem seed28895 (r : Model) : Yes (asgn r) (seeds 28895) :=
  moveClause r 28895 (sparseMask 0x8f015d02d403e2079e07c10856092109690a490a5f31433169316b316d316f31e731eb31ed323d323f33e333f933fb367f) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1329 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7275 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6690 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq6624 r) rfl
  let h18 := neg h (eq6605 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1170 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 6 2 1 9 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_2_7_us r 6 h14)
    (cut6_1_7_us r 2 h15)
    (cut6_9_7_us r 1 h8)
    (cut6_7_z_9s r 7 h7)
    (cut2_6_z_7s r 6 h16)
    (cut2_1_6_us r 2 h9)
    (cut2_9_6_us r 1 h18)
    (cut2_7_6_9s r h5)
    (cut1_6_z_7s r 2 h17)
    (cut1_2_z_6s r 2 h10)
    (cut1_9_z_us r 2 1 h20)
    (cut1_7_z_9s r 2 h13)
    (cut9_6_z_up r 1 7 h23)
    (cut9_2_z_up r 1 6 h22)
    (cut9_1_z_up r 1 2 h21)
    (cut9_7_z_up r 1 9 h24)
    (cut7_6_9_us r 7 h6)
    (cut7_2_9_us r 6 h11)
    (cut7_1_9_us r 2 h12)
    (cut7_9_z_us r 9 1 h19)

theorem seed28896 (r : Model) : Yes (asgn r) (seeds 28896) :=
  moveClause r 28896 (sparseMask 0x8f015d03d104d9079107bb084b08b308ef0a6d0b0b311331173139316b316f31b5325d325f3277327933df33eb33ed366d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7266 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6759 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6662 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6600 r) rfl
  let h17 := neg h (eq6583 r) rfl
  let h18 := neg h (eq6581 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1115 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAdj r.q 6 2 3 8 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_2_7_us r 6 h14)
    (cut6_3_7_us r 2 h11)
    (cut6_8_7_us r 3 h8)
    (cut6_7_z_8s r 7 h7)
    (cut2_6_z_7s r 6 h15)
    (cut2_3_6_us r 2 h18)
    (cut2_8_6_us r 3 h16)
    (cut2_7_6_8s r h5)
    (cut3_6_z_7s r 2 h12)
    (cut3_2_z_6s r 2 h17)
    (cut3_8_z_us r 2 3 h20)
    (cut3_7_z_8s r 2 h10)
    (cut8_6_z_us r 3 7 h22)
    (cut8_2_z_us r 3 6 h24)
    (cut8_3_z_us r 3 2 h23)
    (cut8_7_z_us r 3 8 h21)
    (cut7_6_8_us r 7 h6)
    (cut7_2_8_us r 6 h13)
    (cut7_3_8_us r 2 h9)
    (cut7_8_z_us r 8 3 h19)

theorem seed28897 (r : Model) : Yes (asgn r) (seeds 28897) :=
  moveClause r 28897 (sparseMask 0x8f015d03e204ea079e07c10856093d09690a6d0b11311331173143316b316f31ed325d325f328f329133e333f933fb367f) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7275 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6690 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6605 r) rfl
  let h17 := neg h (eq6583 r) rfl
  let h18 := neg h (eq6581 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1184 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 6 2 3 9 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_2_7_us r 6 h14)
    (cut6_3_7_us r 2 h11)
    (cut6_9_7_us r 3 h8)
    (cut6_7_z_9s r 7 h7)
    (cut2_6_z_7s r 6 h15)
    (cut2_3_6_us r 2 h18)
    (cut2_9_6_us r 3 h16)
    (cut2_7_6_9s r h5)
    (cut3_6_z_7s r 2 h12)
    (cut3_2_z_6s r 2 h17)
    (cut3_9_z_us r 2 3 h20)
    (cut3_7_z_9s r 2 h10)
    (cut9_6_z_up r 3 7 h23)
    (cut9_2_z_up r 3 6 h21)
    (cut9_3_z_up r 3 2 h22)
    (cut9_7_z_up r 3 9 h24)
    (cut7_6_9_us r 7 h6)
    (cut7_2_9_us r 6 h13)
    (cut7_3_9_us r 2 h9)
    (cut7_9_z_us r 9 3 h19)

theorem seed28898 (r : Model) : Yes (asgn r) (seeds 28898) :=
  moveClause r 28898 (sparseMask 0x8f015d07c709a909cd0a6d0b1531133117314d316b316f3221325d325f32a732a933e7340734093691) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1336 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7284 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6747 r) rfl
  let h12 := neg h (eq6746 r) rfl
  let h13 := neg h (eq6716 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6610 r) rfl
  let h17 := neg h (eq6583 r) rfl
  let h18 := neg h (eq6581 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1238 r) rfl
  fiveTestAdj r.q 6 2 3 10 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_2_7_us r 6 h14)
    (cut6_3_7_us r 2 h11)
    (cut6_10_7_us r 3 h8)
    (cut6_7_z_10s r 7 h7)
    (cut2_6_z_7s r 6 h15)
    (cut2_3_6_us r 2 h18)
    (cut2_10_6_us r 3 h16)
    (cut2_7_6_10s r h5)
    (cut3_6_z_7s r 2 h12)
    (cut3_2_z_6s r 2 h17)
    (cut3_10_z_us r 2 3 h20)
    (cut3_7_z_10s r 2 h10)
    (cut10_6_z_up r 3 7)
    (cut10_2_z_up r 3 6)
    (cut10_3_z_up r 3 2)
    (cut10_7_z_up r 3 10)
    (cut7_6_10_us r 7 h6)
    (cut7_2_10_us r 6 h13)
    (cut7_3_10_us r 2 h9)
    (cut7_10_z_us r 10 3 h19)

theorem seed28899 (r : Model) : Yes (asgn r) (seeds 28899) :=
  moveClause r 28899 (sparseMask 0x8f015d03d105db079107bb084b08c508ef0a7d0b6b311b311f3139316b316f31b532c932cb32db32dd33df33eb33ed366d) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7266 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6662 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6600 r) rfl
  let h17 := neg h (eq6587 r) rfl
  let h18 := neg h (eq6585 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAdj r.q 6 2 4 8 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_2_7_us r 6 h14)
    (cut6_4_7_us r 2 h11)
    (cut6_8_7_us r 4 h8)
    (cut6_7_z_8s r 7 h7)
    (cut2_6_z_7s r 6 h15)
    (cut2_4_6_us r 2 h18)
    (cut2_8_6_us r 4 h16)
    (cut2_7_6_8s r h5)
    (cut4_6_z_7s r 2 h12)
    (cut4_2_z_6s r 2 h17)
    (cut4_8_z_us r 2 4 h20)
    (cut4_7_z_8s r 2 h10)
    (cut8_6_z_us r 4 7 h22)
    (cut8_2_z_us r 4 6 h24)
    (cut8_4_z_us r 4 2 h23)
    (cut8_7_z_us r 4 8 h21)
    (cut7_6_8_us r 7 h6)
    (cut7_2_8_us r 6 h13)
    (cut7_4_8_us r 2 h9)
    (cut7_8_z_us r 8 4 h19)

theorem seed28900 (r : Model) : Yes (asgn r) (seeds 28900) :=
  moveClause r 28900 (sparseMask 0x8f015d03e205ec079e07c10856094b09690a7d0b71311b311f3143316b316f31ed32c932cb32eb32ed33e333f933fb367f) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7275 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6690 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6605 r) rfl
  let h17 := neg h (eq6587 r) rfl
  let h18 := neg h (eq6585 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 6 2 4 9 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_2_7_us r 6 h14)
    (cut6_4_7_us r 2 h11)
    (cut6_9_7_us r 4 h8)
    (cut6_7_z_9s r 7 h7)
    (cut2_6_z_7s r 6 h15)
    (cut2_4_6_us r 2 h18)
    (cut2_9_6_us r 4 h16)
    (cut2_7_6_9s r h5)
    (cut4_6_z_7s r 2 h12)
    (cut4_2_z_6s r 2 h17)
    (cut4_9_z_us r 2 4 h20)
    (cut4_7_z_9s r 2 h10)
    (cut9_6_z_up r 4 7 h23)
    (cut9_2_z_up r 4 6 h21)
    (cut9_4_z_up r 4 2 h22)
    (cut9_7_z_up r 4 9 h24)
    (cut7_6_9_us r 7 h6)
    (cut7_2_9_us r 6 h13)
    (cut7_4_9_us r 2 h9)
    (cut7_9_z_us r 9 4 h19)

theorem seed28901 (r : Model) : Yes (asgn r) (seeds 28901) :=
  moveClause r 28901 (sparseMask 0x8f015d07c709b509cd0a7d0b75311b311f314d316b316f322132c932cb32fb32fd33e7340734093691) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1344 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7284 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6716 r) rfl
  let h14 := neg h (eq6627 r) rfl
  let h15 := neg h (eq6625 r) rfl
  let h16 := neg h (eq6610 r) rfl
  let h17 := neg h (eq6587 r) rfl
  let h18 := neg h (eq6585 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1244 r) rfl
  fiveTestAdj r.q 6 2 4 10 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_2_7_us r 6 h14)
    (cut6_4_7_us r 2 h11)
    (cut6_10_7_us r 4 h8)
    (cut6_7_z_10s r 7 h7)
    (cut2_6_z_7s r 6 h15)
    (cut2_4_6_us r 2 h18)
    (cut2_10_6_us r 4 h16)
    (cut2_7_6_10s r h5)
    (cut4_6_z_7s r 2 h12)
    (cut4_2_z_6s r 2 h17)
    (cut4_10_z_us r 2 4 h20)
    (cut4_7_z_10s r 2 h10)
    (cut10_6_z_up r 4 7)
    (cut10_2_z_up r 4 6)
    (cut10_4_z_up r 4 2)
    (cut10_7_z_up r 4 10)
    (cut7_6_10_us r 7 h6)
    (cut7_2_10_us r 6 h13)
    (cut7_4_10_us r 2 h9)
    (cut7_10_z_us r 10 4 h19)

theorem seed28902 (r : Model) : Yes (asgn r) (seeds 28902) :=
  moveClause r 28902 (sparseMask 0x8f015d07c7097109bf09cd0a8b31233127316b316f3221335133533391339333e73407340935513691) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1351 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7284 r) rfl
  let h6 := neg h (eq7124 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6716 r) rfl
  let h15 := neg h (eq6627 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq6591 r) rfl
  let h18 := neg h (eq6589 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1249 r) rfl
  fiveTestAdj r.q 6 2 5 10 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_2_7_us r 6 h15)
    (cut6_5_7_us r 2 h12)
    (cut6_10_7_us r 5 h9)
    (cut6_7_z_10s r 7 h8)
    (cut2_6_z_7s r 6 h16)
    (cut2_5_6_us r 2 h18)
    (cut2_10_6_5s r h6)
    (cut2_7_6_10s r h5)
    (cut5_6_z_7s r 2 h13)
    (cut5_2_z_6s r 2 h17)
    (cut5_10_z_us r 2 5 h20)
    (cut5_7_z_10s r 2 h11)
    (cut10_6_z_up r 5 7)
    (cut10_2_z_up r 5 6)
    (cut10_5_z_up r 5 2)
    (cut10_7_z_up r 5 10)
    (cut7_6_10_us r 7 h7)
    (cut7_2_10_us r 6 h14)
    (cut7_5_10_us r 2 h10)
    (cut7_10_z_us r 10 5 h19)

theorem seed28903 (r : Model) : Yes (asgn r) (seeds 28903) :=
  moveClause r 28903 (sparseMask 0x8f016103bd03d1060f06af06c10791082d084b086508e308ef0aa1312f31a931ad335733eb33ed354d3657365937e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq7256 r) rfl
  let h8 := neg h (eq7255 r) rfl
  let h9 := neg h (eq7122 r) rfl
  let h10 := neg h (eq6946 r) rfl
  let h11 := neg h (eq6945 r) rfl
  let h12 := neg h (eq6871 r) rfl
  let h13 := neg h (eq6658 r) rfl
  let h14 := neg h (eq6656 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAdj r.q 6 2 7 5 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_2_8_us r 6 h13)
    (cut6_7_8_us r 2 h11)
    (cut6_5_8_7s r h5)
    (cut6_8_z_us r 8 5 h17)
    (cut2_6_z_8s r 6 h14)
    (cut2_7_6_us r 2 h15)
    (cut2_5_6_7s r h8)
    (cut2_8_6_5s r h9)
    (cut7_6_z_8s r 2 h10)
    (cut7_2_z_us r 2 6 h24)
    (cut7_5_z_us r 2 7 h22)
    (cut7_8_z_us r 2 5 h16)
    (cut5_6_7_8s r h6)
    (cut5_2_7_6s r h7)
    (cut5_7_z_us r 7 2 h19)
    (cut5_8_7_us r 5 h12)
    (cut8_6_z_us r 5 8 h20)
    (cut8_2_z_us r 5 6 h23)
    (cut8_7_z_us r 5 2 h18)
    (cut8_5_z_us r 5 7 h21)

theorem seed28904 (r : Model) : Yes (asgn r) (seeds 28904) :=
  moveClause r 28904 (sparseMask 0x8f016103bd03ce078e0848087908ec097909c609cd09d00aa1312f31a931ad33eb33ed340d365f3693) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1362 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7285 r) rfl
  let h6 := neg h (eq7259 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6595 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq480 r) rfl
  let h15 := pos h (eq488 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 6 2 7 10 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_2_8_us r 6 h10)
    (cut6_7_8_us r 2 h9)
    (cut6_10_8_7p r h19)
    (cut6_8_z_10s r 8 h7)
    (cut2_6_z_8s r 6 h11)
    (cut2_7_6_us r 2 h12)
    (cut2_10_6_7s r h6)
    (cut2_8_6_10s r h5)
    (cut7_6_z_8s r 2 h8)
    (cut7_2_z_us r 2 6 h14)
    (cut7_10_z_us r 2 7 h13)
    (cut7_8_z_10p r 2 h18)
    (cut10_6_z_up r 7 8)
    (cut10_2_z_up r 7 6)
    (cut10_7_z_up r 7 2)
    (cut10_8_z_up r 7 10)
    (cut8_6_10_up r 8 h16)
    (cut8_2_10_up r 6 h15)
    (cut8_7_10_up r 2 h17)
    (cut8_10_z_up r 10 7 h20)

theorem seed28905 (r : Model) : Yes (asgn r) (seeds 28905) :=
  moveClause r 28905 (sparseMask 0x8f016503d103e2061506c106d00790079e08d508f608fd0961096e0aa9313931e131e5336f33ff354f3669366b388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7265 r) rfl
  let h8 := neg h (eq7264 r) rfl
  let h9 := neg h (eq7123 r) rfl
  let h10 := neg h (eq6955 r) rfl
  let h11 := neg h (eq6883 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 6 2 8 5 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_2_9_us r 6 h12)
    (cut6_8_9_us r 2 h10)
    (cut6_5_9_8s r h5)
    (cut6_9_z_us r 9 5 h15)
    (cut2_6_z_9s r 6 h13)
    (cut2_8_6_us r 2 h14)
    (cut2_5_6_8s r h8)
    (cut2_9_6_5s r h9)
    (cut8_6_z_9p r 2 h21)
    (cut8_2_z_us r 2 6 h18)
    (cut8_5_z_us r 2 8 h17)
    (cut8_9_z_up r 2 5 h24)
    (cut5_6_8_9s r h6)
    (cut5_2_8_6s r h7)
    (cut5_8_z_us r 8 2 h16)
    (cut5_9_8_us r 5 h11)
    (cut9_6_z_up r 5 9 h22)
    (cut9_2_z_up r 5 6 h19)
    (cut9_8_z_up r 5 2 h23)
    (cut9_5_z_up r 5 8 h20)

theorem seed28906 (r : Model) : Yes (asgn r) (seeds 28906) :=
  moveClause r 28906 (sparseMask 0x8f016903d1061506c1078e08d5097109c709d00aa93139321532193373340d35513669366b38973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1366 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq7265 r) rfl
  let h8 := neg h (eq7264 r) rfl
  let h9 := neg h (eq7124 r) rfl
  let h10 := neg h (eq6962 r) rfl
  let h11 := neg h (eq6885 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6600 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 6 2 8 5 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_2_10_us r 6 h12)
    (cut6_8_10_us r 2 h10)
    (cut6_5_10_8s r h5)
    (cut6_10_z_us r 10 5 h15)
    (cut2_6_z_10s r 6 h13)
    (cut2_8_6_us r 2 h14)
    (cut2_5_6_8s r h8)
    (cut2_10_6_5s r h9)
    (cut8_6_z_10p r 2 h19)
    (cut8_2_z_us r 2 6 h18)
    (cut8_5_z_us r 2 8 h17)
    (cut8_10_z_up r 2 5 h20)
    (cut5_6_8_10s r h6)
    (cut5_2_8_6s r h7)
    (cut5_8_z_us r 8 2 h16)
    (cut5_10_8_us r 5 h11)
    (cut10_6_z_up r 5 10)
    (cut10_2_z_up r 5 6)
    (cut10_8_z_up r 5 2)
    (cut10_5_z_up r 5 8)

theorem seed28907 (r : Model) : Yes (asgn r) (seeds 28907) :=
  moveClause r 28907 (sparseMask 0x8f015d01f702d403bd03e20781079e083d0856092109690a370aaf312f3143316b316f31e731eb33e33623362537373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq253 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq7230 r) rfl
  let h8 := neg h (eq7229 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6605 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 6 2 9 1 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_2_7_us r 6 h12)
    (cut6_9_7_us r 2 h9)
    (cut6_1_7_9s r h5)
    (cut6_7_z_us r 7 1 h18)
    (cut2_6_z_7s r 6 h13)
    (cut2_9_6_us r 2 h14)
    (cut2_1_6_9s r h7)
    (cut2_7_6_us r 1 h15)
    (cut9_6_z_up r 2 7 h23)
    (cut9_2_z_up r 2 6 h22)
    (cut9_1_z_up r 2 9 h21)
    (cut9_7_z_up r 2 1 h24)
    (cut1_6_9_7s r h6)
    (cut1_2_9_6s r h8)
    (cut1_9_z_us r 9 2 h17)
    (cut1_7_9_us r 1 h11)
    (cut7_6_z_us r 1 7 h19)
    (cut7_2_z_us r 1 6 h20)
    (cut7_9_z_us r 1 2 h16)
    (cut7_1_z_9s r 1 h10)

theorem seed28908 (r : Model) : Yes (asgn r) (seeds 28908) :=
  moveClause r 28908 (sparseMask 0x8f015d03bd03e2061b06d00781079e07b1083d0856095709690aaf3143316b316f337d337f33e3354b367b367d37ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1369 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq7274 r) rfl
  let h8 := neg h (eq7273 r) rfl
  let h9 := neg h (eq7121 r) rfl
  let h10 := neg h (eq6941 r) rfl
  let h11 := neg h (eq6891 r) rfl
  let h12 := neg h (eq6890 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6605 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 6 2 9 5 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_2_7_us r 6 h13)
    (cut6_9_7_us r 2 h10)
    (cut6_5_7_9s r h5)
    (cut6_7_z_us r 7 5 h18)
    (cut2_6_z_7s r 6 h14)
    (cut2_9_6_us r 2 h15)
    (cut2_5_6_9s r h8)
    (cut2_7_6_5s r h9)
    (cut9_6_z_up r 2 7 h23)
    (cut9_2_z_up r 2 6 h21)
    (cut9_5_z_up r 2 9 h22)
    (cut9_7_z_up r 2 5 h24)
    (cut5_6_9_7s r h6)
    (cut5_2_9_6s r h7)
    (cut5_9_z_us r 9 2 h17)
    (cut5_7_9_us r 5 h12)
    (cut7_6_z_us r 5 7 h19)
    (cut7_2_z_us r 5 6 h20)
    (cut7_9_z_us r 5 2 h16)
    (cut7_5_z_9s r 5 h11)

theorem seed28909 (r : Model) : Yes (asgn r) (seeds 28909) :=
  moveClause r 28909 (sparseMask 0x8f015d03bd05270781083d09b509cd0ab30b63312f314d316b316f32fb32fd33e73689368b37df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq73 r) rfl
  let h2 := neg h (eq1371 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq7281 r) rfl
  let h8 := neg h (eq7280 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6826 r) rfl
  let h11 := neg h (eq6825 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq6595 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1244 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAdj r.q 6 2 10 4 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_2_7_us r 6 h12)
    (cut6_10_7_us r 2 h9)
    (cut6_4_7_10s r h5)
    (cut6_7_z_us r 7 4 h18)
    (cut2_6_z_7s r 6 h13)
    (cut2_10_6_us r 2 h14)
    (cut2_4_6_10s r h8)
    (cut2_7_6_us r 4 h15)
    (cut10_6_z_up r 2 7)
    (cut10_2_z_up r 2 6)
    (cut10_4_z_up r 2 10)
    (cut10_7_z_up r 2 4)
    (cut4_6_10_7s r h6)
    (cut4_2_10_6s r h7)
    (cut4_10_z_us r 10 2 h17)
    (cut4_7_10_us r 4 h11)
    (cut7_6_z_us r 4 7 h19)
    (cut7_2_z_us r 4 6 h20)
    (cut7_10_z_us r 4 2 h16)
    (cut7_4_z_10s r 4 h10)

theorem seed28910 (r : Model) : Yes (asgn r) (seeds 28910) :=
  moveClause r 28910 (sparseMask 0x6900c9015d018f020102af04c5078107cb07df083d09e109e90a37307f308531113115312931313169316d3249325d325f) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq6747 r) rfl
  let h6 := neg h (eq6746 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6624 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6582 r) rfl
  let h13 := neg h (eq6580 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1009 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq345 r) rfl
  let h22 := neg h (eq258 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq54 r) rfl
  fiveTestAdj r.q 6 3 0 1 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_7_us r 6 h5)
    (cut6_0_7_us r 3 h10)
    (cut6_1_7_us r 0 h8)
    (cut6_7_z_us r 7 1 h16)
    (cut3_6_z_7s r 6 h6)
    (cut3_0_6_us r 3 h14)
    (cut3_1_6_us r 0 h12)
    (cut3_7_6_us r 1 h7)
    (cut0_6_z_7s r 3 h11)
    (cut0_3_z_6s r 3 h15)
    (cut0_1_z_us r 3 0 h22)
    (cut0_7_z_us r 3 1 h18)
    (cut1_6_z_7s r 0 h9)
    (cut1_3_z_6s r 0 h13)
    (cut1_0_z_us r 0 3 h24)
    (cut1_7_z_us r 0 1 h17)
    (cut7_6_z_us r 1 7 h19)
    (cut7_3_z_us r 1 6 h20)
    (cut7_0_z_us r 1 3 h23)
    (cut7_1_z_us r 1 0 h21)

theorem seed28911 (r : Model) : Yes (asgn r) (seeds 28911) :=
  moveClause r 28911 (sparseMask 0xa300c9015d018f031503bd04c5078107cb07f3083d09e90a5d0aa1307f30853113311731293131316b316f3249325d325f) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq6747 r) rfl
  let h6 := neg h (eq6746 r) rfl
  let h7 := neg h (eq6736 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6596 r) rfl
  let h11 := neg h (eq6592 r) rfl
  let h12 := neg h (eq6583 r) rfl
  let h13 := neg h (eq6581 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1019 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq396 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq83 r) rfl
  fiveTestAdj r.q 6 3 0 2 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_7_us r 6 h5)
    (cut6_0_7_us r 3 h10)
    (cut6_2_7_us r 0 h8)
    (cut6_7_z_us r 7 2 h16)
    (cut3_6_z_7s r 6 h6)
    (cut3_0_6_us r 3 h14)
    (cut3_2_6_us r 0 h12)
    (cut3_7_6_us r 2 h7)
    (cut0_6_z_7s r 3 h11)
    (cut0_3_z_6s r 3 h15)
    (cut0_2_z_us r 3 0 h22)
    (cut0_7_z_us r 3 2 h18)
    (cut2_6_z_7s r 0 h9)
    (cut2_3_z_6s r 0 h13)
    (cut2_0_z_us r 0 3 h24)
    (cut2_7_z_us r 0 2 h17)
    (cut7_6_z_us r 2 7 h19)
    (cut7_3_z_us r 2 6 h20)
    (cut7_0_z_us r 2 3 h23)
    (cut7_2_z_us r 2 0 h21)

theorem seed28912 (r : Model) : Yes (asgn r) (seeds 28912) :=
  moveClause r 28912 (sparseMask 0xc90117016101ab04d9052b05db0791087d08c508e309e90b230b6b307f30853133313b32413243324b3273327532d732d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq6808 r) rfl
  let h6 := neg h (eq6807 r) rfl
  let h7 := neg h (eq6758 r) rfl
  let h8 := neg h (eq6757 r) rfl
  let h9 := neg h (eq6737 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1124 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq663 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq141 r) rfl
  fiveTestAdj r.q 6 3 0 4 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_8_us r 6 h7)
    (cut6_0_8_us r 3 h12)
    (cut6_4_8_us r 0 h5)
    (cut6_8_z_us r 8 4 h16)
    (cut3_6_z_8s r 6 h8)
    (cut3_0_6_us r 3 h14)
    (cut3_4_6_us r 0 h11)
    (cut3_8_6_us r 4 h9)
    (cut0_6_z_8s r 3 h13)
    (cut0_3_z_6s r 3 h15)
    (cut0_4_z_us r 3 0 h21)
    (cut0_8_z_us r 3 4 h18)
    (cut4_6_z_8s r 0 h6)
    (cut4_3_z_6s r 0 h10)
    (cut4_0_z_us r 0 3 h24)
    (cut4_8_z_us r 0 4 h17)
    (cut8_6_z_us r 4 8 h19)
    (cut8_3_z_us r 4 6 h22)
    (cut8_0_z_us r 4 3 h23)
    (cut8_4_z_us r 4 0 h20)

theorem seed28913 (r : Model) : Yes (asgn r) (seeds 28913) :=
  moveClause r 28913 (sparseMask 0xc90117016501c004ea052b05ec079e0913094b096109e90b230b71307f3085313d314532413243324d328b328d32e732e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq6816 r) rfl
  let h6 := neg h (eq6815 r) rfl
  let h7 := neg h (eq6770 r) rfl
  let h8 := neg h (eq6769 r) rfl
  let h9 := neg h (eq6738 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1191 r) rfl
  let h18 := neg h (eq1163 r) rfl
  let h19 := neg h (eq663 r) rfl
  let h20 := neg h (eq141 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAdj r.q 6 3 0 4 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_9_us r 6 h7)
    (cut6_0_9_us r 3 h12)
    (cut6_4_9_us r 0 h5)
    (cut6_9_z_us r 9 4 h16)
    (cut3_6_z_9s r 6 h8)
    (cut3_0_6_us r 3 h14)
    (cut3_4_6_us r 0 h11)
    (cut3_9_6_us r 4 h9)
    (cut0_6_z_9s r 3 h13)
    (cut0_3_z_6s r 3 h15)
    (cut0_4_z_us r 3 0 h19)
    (cut0_9_z_us r 3 4 h18)
    (cut4_6_z_9s r 0 h6)
    (cut4_3_z_6s r 0 h10)
    (cut4_0_z_us r 0 3 h20)
    (cut4_9_z_us r 0 4 h17)
    (cut9_6_z_up r 4 9 h24)
    (cut9_3_z_up r 4 6 h22)
    (cut9_0_z_up r 4 3 h21)
    (cut9_4_z_up r 4 0 h23)

theorem seed28914 (r : Model) : Yes (asgn r) (seeds 28914) :=
  moveClause r 28914 (sparseMask 0xc90145015d018f04c5062506af078107b1082d083d09e90b81307f308530eb3129313132453247325d325f335133533597) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7159 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6596 r) rfl
  let h13 := neg h (eq6592 r) rfl
  let h14 := neg h (eq6561 r) rfl
  let h15 := neg h (eq6510 r) rfl
  let h16 := neg h (eq6507 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq788 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq164 r) rfl
  fiveTestAdj r.q 6 3 0 5 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_7_us r 6 h8)
    (cut6_0_7_us r 3 h12)
    (cut6_5_7_us r 0 h6)
    (cut6_7_z_us r 7 5 h17)
    (cut3_6_z_7s r 6 h9)
    (cut3_0_6_us r 3 h15)
    (cut3_5_6_us r 0 h11)
    (cut3_7_6_5s r h5)
    (cut0_6_z_7s r 3 h13)
    (cut0_3_z_6s r 3 h16)
    (cut0_5_z_us r 3 0 h21)
    (cut0_7_z_5s r 3 h14)
    (cut5_6_z_7s r 0 h7)
    (cut5_3_z_6s r 0 h10)
    (cut5_0_z_us r 0 3 h24)
    (cut5_7_z_us r 0 5 h18)
    (cut7_6_z_us r 5 7 h19)
    (cut7_3_z_us r 5 6 h22)
    (cut7_0_z_us r 5 3 h23)
    (cut7_5_z_us r 5 0 h20)

theorem seed28915 (r : Model) : Yes (asgn r) (seeds 28915) :=
  moveClause r 28915 (sparseMask 0xc9014501690625097109bf09c709e90b81307f308531093147314f3245324732a332a5338b338d359d) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7162 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6611 r) rfl
  let h13 := neg h (eq6607 r) rfl
  let h14 := neg h (eq6576 r) rfl
  let h15 := neg h (eq6510 r) rfl
  let h16 := neg h (eq6507 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq788 r) rfl
  let h20 := neg h (eq164 r) rfl
  fiveTestAdj r.q 6 3 0 5 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_10_us r 6 h8)
    (cut6_0_10_us r 3 h12)
    (cut6_5_10_us r 0 h6)
    (cut6_10_z_us r 10 5 h17)
    (cut3_6_z_10s r 6 h9)
    (cut3_0_6_us r 3 h15)
    (cut3_5_6_us r 0 h11)
    (cut3_10_6_5s r h5)
    (cut0_6_z_10s r 3 h13)
    (cut0_3_z_6s r 3 h16)
    (cut0_5_z_us r 3 0 h19)
    (cut0_10_z_5s r 3 h14)
    (cut5_6_z_10s r 0 h7)
    (cut5_3_z_6s r 0 h10)
    (cut5_0_z_us r 0 3 h20)
    (cut5_10_z_us r 0 5 h18)
    (cut10_6_z_up r 5 10)
    (cut10_3_z_up r 5 6)
    (cut10_0_z_up r 5 3)
    (cut10_5_z_up r 5 0)

theorem seed28916 (r : Model) : Yes (asgn r) (seeds 28916) :=
  moveClause r 28916 (sparseMask 0xc9015d01ab04d9079107bb084b087d08ef09e90c4d307f30853129313131713179324b325d325f327933df33eb33ed36ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6737 r) rfl
  let h13 := neg h (eq6632 r) rfl
  let h14 := neg h (eq6628 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6510 r) rfl
  let h18 := neg h (eq6507 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1088 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAdj r.q 6 3 0 8 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h10)
    (cut6_0_7_us r 3 h15)
    (cut6_8_7_us r 0 h8)
    (cut6_7_z_8s r 7 h7)
    (cut3_6_z_7s r 6 h11)
    (cut3_0_6_us r 3 h17)
    (cut3_8_6_us r 0 h12)
    (cut3_7_6_8s r h5)
    (cut0_6_z_7s r 3 h16)
    (cut0_3_z_6s r 3 h18)
    (cut0_8_z_us r 3 0 h20)
    (cut0_7_z_8s r 3 h14)
    (cut8_6_z_us r 0 7 h22)
    (cut8_3_z_us r 0 6 h23)
    (cut8_0_z_us r 0 3 h24)
    (cut8_7_z_us r 0 8 h21)
    (cut7_6_8_us r 7 h6)
    (cut7_3_8_us r 6 h9)
    (cut7_0_8_us r 3 h13)
    (cut7_8_z_us r 8 0 h19)

theorem seed28917 (r : Model) : Yes (asgn r) (seeds 28917) :=
  moveClause r 28917 (sparseMask 0xc9016501ab01c004d904ea0790079e087d08f60909096e09e90c4d307f3085313d314531b9324b328b328d33f133ff36af) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7299 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6664 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6510 r) rfl
  let h15 := neg h (eq6507 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 6 3 0 8 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_9_us r 6 h8)
    (cut6_0_9_us r 3 h12)
    (cut6_8_9_us r 0 h6)
    (cut6_9_z_8s r 9 h7)
    (cut3_6_z_9s r 6 h9)
    (cut3_0_6_us r 3 h14)
    (cut3_8_6_us r 0 h10)
    (cut3_9_6_8s r h5)
    (cut0_6_z_9s r 3 h13)
    (cut0_3_z_6s r 3 h15)
    (cut0_8_z_us r 3 0 h16)
    (cut0_9_z_8s r 3 h11)
    (cut8_6_z_9p r 0 h21)
    (cut8_3_z_us r 0 6 h17)
    (cut8_0_z_us r 0 3 h18)
    (cut8_9_z_up r 0 8 h24)
    (cut9_6_z_up r 8 9 h22)
    (cut9_3_z_up r 8 6 h20)
    (cut9_0_z_up r 8 3 h19)
    (cut9_8_z_up r 8 0 h23)

theorem seed28918 (r : Model) : Yes (asgn r) (seeds 28918) :=
  moveClause r 28918 (sparseMask 0xc9015d01c004ea079e07c108560913096909e90c8d307f308531293131317b3183324d325d325f329133e333f933fb36bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1608 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7305 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6738 r) rfl
  let h13 := neg h (eq6637 r) rfl
  let h14 := neg h (eq6633 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6510 r) rfl
  let h18 := neg h (eq6507 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1163 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 6 3 0 9 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h10)
    (cut6_0_7_us r 3 h15)
    (cut6_9_7_us r 0 h8)
    (cut6_7_z_9s r 7 h7)
    (cut3_6_z_7s r 6 h11)
    (cut3_0_6_us r 3 h17)
    (cut3_9_6_us r 0 h12)
    (cut3_7_6_9s r h5)
    (cut0_6_z_7s r 3 h16)
    (cut0_3_z_6s r 3 h18)
    (cut0_9_z_us r 3 0 h20)
    (cut0_7_z_9s r 3 h14)
    (cut9_6_z_up r 0 7 h23)
    (cut9_3_z_up r 0 6 h22)
    (cut9_0_z_up r 0 3 h21)
    (cut9_7_z_up r 0 9 h24)
    (cut7_6_9_us r 7 h6)
    (cut7_3_9_us r 6 h9)
    (cut7_0_9_us r 3 h13)
    (cut7_9_z_us r 9 0 h19)

theorem seed28919 (r : Model) : Yes (asgn r) (seeds 28919) :=
  moveClause r 28919 (sparseMask 0xc9015d07c7098509cd09e90ccb307f3085312931313185318d324f325d325f32a933e73407340936c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1270 r) rfl
  let h3 := neg h (eq1639 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6642 r) rfl
  let h14 := neg h (eq6638 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq6510 r) rfl
  let h18 := neg h (eq6507 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1220 r) rfl
  fiveTestAdj r.q 6 3 0 10 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h10)
    (cut6_0_7_us r 3 h15)
    (cut6_10_7_us r 0 h8)
    (cut6_7_z_10s r 7 h7)
    (cut3_6_z_7s r 6 h11)
    (cut3_0_6_us r 3 h17)
    (cut3_10_6_us r 0 h12)
    (cut3_7_6_10s r h5)
    (cut0_6_z_7s r 3 h16)
    (cut0_3_z_6s r 3 h18)
    (cut0_10_z_us r 3 0 h20)
    (cut0_7_z_10s r 3 h14)
    (cut10_6_z_up r 0 7)
    (cut10_3_z_up r 0 6)
    (cut10_0_z_up r 0 3)
    (cut10_7_z_up r 0 10)
    (cut7_6_10_us r 7 h6)
    (cut7_3_10_us r 6 h9)
    (cut7_0_10_us r 3 h13)
    (cut7_10_z_us r 10 0 h19)

theorem seed28920 (r : Model) : Yes (asgn r) (seeds 28920) :=
  moveClause r 28920 (sparseMask 0xc9015d028102af04c5063d06af078107b1082d083d0a1d0ac330ed311131153169316d32453247325d325f335133533597) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7159 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq6562 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq800 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTestAdj r.q 6 3 1 5 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_7_us r 6 h8)
    (cut6_1_7_us r 3 h12)
    (cut6_5_7_us r 1 h6)
    (cut6_7_z_us r 7 5 h17)
    (cut3_6_z_7s r 6 h9)
    (cut3_1_6_us r 3 h14)
    (cut3_5_6_us r 1 h11)
    (cut3_7_6_5s r h5)
    (cut1_6_z_7s r 3 h13)
    (cut1_3_z_6s r 3 h15)
    (cut1_5_z_us r 3 1 h21)
    (cut1_7_z_5s r 3 h16)
    (cut5_6_z_7s r 1 h7)
    (cut5_3_z_6s r 1 h10)
    (cut5_1_z_us r 1 3 h24)
    (cut5_7_z_us r 1 5 h18)
    (cut7_6_z_us r 5 7 h19)
    (cut7_3_z_us r 5 6 h22)
    (cut7_1_z_us r 5 3 h23)
    (cut7_5_z_us r 5 1 h20)

theorem seed28921 (r : Model) : Yes (asgn r) (seeds 28921) :=
  moveClause r 28921 (sparseMask 0xc90165028102d404ea063d06d0079e08fd095709610a1d0ac331013111311531df31e332453247328b328d33773379359b) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7161 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq6572 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAdj r.q 6 3 1 5 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_9_us r 6 h8)
    (cut6_1_9_us r 3 h12)
    (cut6_5_9_us r 1 h6)
    (cut6_9_z_us r 9 5 h17)
    (cut3_6_z_9s r 6 h9)
    (cut3_1_6_us r 3 h14)
    (cut3_5_6_us r 1 h11)
    (cut3_9_6_5s r h5)
    (cut1_6_z_9s r 3 h13)
    (cut1_3_z_6s r 3 h15)
    (cut1_5_z_us r 3 1 h19)
    (cut1_9_z_5s r 3 h16)
    (cut5_6_z_9s r 1 h7)
    (cut5_3_z_6s r 1 h10)
    (cut5_1_z_us r 1 3 h20)
    (cut5_9_z_us r 1 5 h18)
    (cut9_6_z_up r 5 9 h24)
    (cut9_3_z_up r 5 6 h22)
    (cut9_1_z_up r 5 3 h21)
    (cut9_5_z_up r 5 1 h23)

theorem seed28922 (r : Model) : Yes (asgn r) (seeds 28922) :=
  moveClause r 28922 (sparseMask 0xc901690281063d097109bf09c70a1d0ac3310b31113115321332173245324732a332a5338b338d359d) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1296 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7162 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTestAdj r.q 6 3 1 5 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_10_us r 6 h8)
    (cut6_1_10_us r 3 h12)
    (cut6_5_10_us r 1 h6)
    (cut6_10_z_us r 10 5 h17)
    (cut3_6_z_10s r 6 h9)
    (cut3_1_6_us r 3 h14)
    (cut3_5_6_us r 1 h11)
    (cut3_10_6_5s r h5)
    (cut1_6_z_10s r 3 h13)
    (cut1_3_z_6s r 3 h15)
    (cut1_5_z_us r 3 1 h19)
    (cut1_10_z_5s r 3 h16)
    (cut5_6_z_10s r 1 h7)
    (cut5_3_z_6s r 1 h10)
    (cut5_1_z_us r 1 3 h20)
    (cut5_10_z_us r 1 5 h18)
    (cut10_6_z_up r 5 10)
    (cut10_3_z_up r 5 6)
    (cut10_1_z_up r 5 3)
    (cut10_5_z_up r 5 1)

theorem seed28923 (r : Model) : Yes (asgn r) (seeds 28923) :=
  moveClause r 28923 (sparseMask 0xc9016902af04c507df097909cd0a370ac331113115318932133217324932a332a533e73407340936a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7293 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6782 r) rfl
  let h10 := neg h (eq6781 r) rfl
  let h11 := neg h (eq6736 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq6582 r) rfl
  let h16 := neg h (eq6580 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAdj r.q 6 3 1 7 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_10_us r 6 h9)
    (cut6_1_10_us r 3 h12)
    (cut6_7_10_us r 1 h7)
    (cut6_10_z_7s r 10 h8)
    (cut3_6_z_10s r 6 h10)
    (cut3_1_6_us r 3 h15)
    (cut3_7_6_us r 1 h11)
    (cut3_10_6_7s r h5)
    (cut1_6_z_10s r 3 h13)
    (cut1_3_z_6s r 3 h16)
    (cut1_7_z_us r 3 1 h18)
    (cut1_10_z_7s r 3 h14)
    (cut7_6_z_10s r 1 h6)
    (cut7_3_z_us r 1 6 h19)
    (cut7_1_z_us r 1 3 h20)
    (cut7_10_z_us r 1 7 h17)
    (cut10_6_z_up r 7 10)
    (cut10_3_z_up r 7 6)
    (cut10_1_z_up r 7 3)
    (cut10_7_z_up r 7 1)

theorem seed28924 (r : Model) : Yes (asgn r) (seeds 28924) :=
  moveClause r 28924 (sparseMask 0xc9015d02c304d9079107bb084b088f08ef0a410ac3311131153169316d31af31b3324b325d325f327933df33eb33ed36ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6760 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6737 r) rfl
  let h13 := neg h (eq6661 r) rfl
  let h14 := neg h (eq6659 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq6582 r) rfl
  let h18 := neg h (eq6580 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1097 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAdj r.q 6 3 1 8 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h10)
    (cut6_1_7_us r 3 h15)
    (cut6_8_7_us r 1 h8)
    (cut6_7_z_8s r 7 h7)
    (cut3_6_z_7s r 6 h11)
    (cut3_1_6_us r 3 h17)
    (cut3_8_6_us r 1 h12)
    (cut3_7_6_8s r h5)
    (cut1_6_z_7s r 3 h16)
    (cut1_3_z_6s r 3 h18)
    (cut1_8_z_us r 3 1 h20)
    (cut1_7_z_8s r 3 h14)
    (cut8_6_z_us r 1 7 h22)
    (cut8_3_z_us r 1 6 h23)
    (cut8_1_z_us r 1 3 h24)
    (cut8_7_z_us r 1 8 h21)
    (cut7_6_8_us r 7 h6)
    (cut7_3_8_us r 6 h9)
    (cut7_1_8_us r 3 h13)
    (cut7_8_z_us r 8 1 h19)

theorem seed28925 (r : Model) : Yes (asgn r) (seeds 28925) :=
  moveClause r 28925 (sparseMask 0xc9016502c302d404d904ea0790079e088f08f60909096e0a410ac33111311531bb31df31e3324b328b328d33f133ff36af) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7299 r) rfl
  let h6 := neg h (eq6955 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6665 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 6 3 1 8 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_9_us r 6 h8)
    (cut6_1_9_us r 3 h11)
    (cut6_8_9_us r 1 h6)
    (cut6_9_z_8s r 9 h7)
    (cut3_6_z_9s r 6 h9)
    (cut3_1_6_us r 3 h14)
    (cut3_8_6_us r 1 h10)
    (cut3_9_6_8s r h5)
    (cut1_6_z_9s r 3 h12)
    (cut1_3_z_6s r 3 h15)
    (cut1_8_z_us r 3 1 h16)
    (cut1_9_z_8s r 3 h13)
    (cut8_6_z_9p r 1 h21)
    (cut8_3_z_us r 1 6 h17)
    (cut8_1_z_us r 1 3 h18)
    (cut8_9_z_up r 1 8 h24)
    (cut9_6_z_up r 8 9 h22)
    (cut9_3_z_up r 8 6 h20)
    (cut9_1_z_up r 8 3 h19)
    (cut9_8_z_up r 8 1 h23)

theorem seed28926 (r : Model) : Yes (asgn r) (seeds 28926) :=
  moveClause r 28926 (sparseMask 0xc9015d07c7099109cd0a4d0ac3311131153169316d321b321f324f325d325f32a933e73407340936c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6715 r) rfl
  let h14 := neg h (eq6713 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq6582 r) rfl
  let h18 := neg h (eq6580 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1226 r) rfl
  fiveTestAdj r.q 6 3 1 10 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h10)
    (cut6_1_7_us r 3 h15)
    (cut6_10_7_us r 1 h8)
    (cut6_7_z_10s r 7 h7)
    (cut3_6_z_7s r 6 h11)
    (cut3_1_6_us r 3 h17)
    (cut3_10_6_us r 1 h12)
    (cut3_7_6_10s r h5)
    (cut1_6_z_7s r 3 h16)
    (cut1_3_z_6s r 3 h18)
    (cut1_10_z_us r 3 1 h20)
    (cut1_7_z_10s r 3 h14)
    (cut10_6_z_up r 1 7)
    (cut10_3_z_up r 1 6)
    (cut10_1_z_up r 1 3)
    (cut10_7_z_up r 1 10)
    (cut7_6_10_us r 7 h6)
    (cut7_3_10_us r 6 h9)
    (cut7_1_10_us r 3 h13)
    (cut7_10_z_us r 10 1 h19)

theorem seed28927 (r : Model) : Yes (asgn r) (seeds 28927) :=
  moveClause r 28927 (sparseMask 0xc9016102c004d6078e0879099109d00a4d0ac33111311531a731ab3223324f3273327533f5340d36cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1379 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7313 r) rfl
  let h6 := neg h (eq6962 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6717 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6582 r) rfl
  let h15 := neg h (eq6580 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq620 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 6 3 1 10 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_8_us r 6 h8)
    (cut6_1_8_us r 3 h12)
    (cut6_10_8_us r 1 h7)
    (cut6_8_z_10s r 8 h6)
    (cut3_6_z_8s r 6 h9)
    (cut3_1_6_us r 3 h14)
    (cut3_10_6_us r 1 h10)
    (cut3_8_6_10s r h5)
    (cut1_6_z_8s r 3 h13)
    (cut1_3_z_6s r 3 h15)
    (cut1_10_z_us r 3 1 h16)
    (cut1_8_z_10s r 3 h11)
    (cut10_6_z_up r 1 8)
    (cut10_3_z_up r 1 6)
    (cut10_1_z_up r 1 3)
    (cut10_8_z_up r 1 10)
    (cut8_6_10_up r 8 h19)
    (cut8_3_10_up r 6 h18)
    (cut8_1_10_up r 3 h17)
    (cut8_10_z_up r 10 1 h20)

theorem seed28928 (r : Model) : Yes (asgn r) (seeds 28928) :=
  moveClause r 28928 (sparseMask 0xc9015d037503bd04c5056305c7078107f3081b083d0a7d0ad10b6331133117316b316f324132433249325d325f32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6747 r) rfl
  let h8 := neg h (eq6746 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq691 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq444 r) rfl
  fiveTestAdj r.q 6 3 2 4 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_7_us r 6 h7)
    (cut6_2_7_us r 3 h12)
    (cut6_4_7_us r 2 h5)
    (cut6_7_z_us r 7 4 h16)
    (cut3_6_z_7s r 6 h8)
    (cut3_2_6_us r 3 h14)
    (cut3_4_6_us r 2 h11)
    (cut3_7_6_us r 4 h9)
    (cut2_6_z_7s r 3 h13)
    (cut2_3_z_6s r 3 h15)
    (cut2_4_z_us r 3 2 h21)
    (cut2_7_z_us r 3 4 h18)
    (cut4_6_z_7s r 2 h6)
    (cut4_3_z_6s r 2 h10)
    (cut4_2_z_us r 2 3 h24)
    (cut4_7_z_us r 2 4 h17)
    (cut7_6_z_us r 4 7 h19)
    (cut7_3_z_us r 4 6 h22)
    (cut7_2_z_us r 4 3 h23)
    (cut7_4_z_us r 4 2 h20)

theorem seed28929 (r : Model) : Yes (asgn r) (seeds 28929) :=
  moveClause r 28929 (sparseMask 0xc9015d038f03bd04c5065506af078107b1082d083d0a8b0ad130ef31133117316b316f32453247325d325f335133533597) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7159 r) rfl
  let h6 := neg h (eq6869 r) rfl
  let h7 := neg h (eq6868 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq6563 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq457 r) rfl
  fiveTestAdj r.q 6 3 2 5 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_7_us r 6 h8)
    (cut6_2_7_us r 3 h12)
    (cut6_5_7_us r 2 h6)
    (cut6_7_z_us r 7 5 h17)
    (cut3_6_z_7s r 6 h9)
    (cut3_2_6_us r 3 h14)
    (cut3_5_6_us r 2 h11)
    (cut3_7_6_5s r h5)
    (cut2_6_z_7s r 3 h13)
    (cut2_3_z_6s r 3 h15)
    (cut2_5_z_us r 3 2 h21)
    (cut2_7_z_5s r 3 h16)
    (cut5_6_z_7s r 2 h7)
    (cut5_3_z_6s r 2 h10)
    (cut5_2_z_us r 2 3 h24)
    (cut5_7_z_us r 2 5 h18)
    (cut7_6_z_us r 5 7 h19)
    (cut7_3_z_us r 5 6 h22)
    (cut7_2_z_us r 5 3 h23)
    (cut7_5_z_us r 5 2 h20)

theorem seed28930 (r : Model) : Yes (asgn r) (seeds 28930) :=
  moveClause r 28930 (sparseMask 0xc90161038f03d104d9065506c10791086508d508e30a8b0ad130f93113311731a931ad3245324732733275336333653599) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7160 r) rfl
  let h6 := neg h (eq6878 r) rfl
  let h7 := neg h (eq6877 r) rfl
  let h8 := neg h (eq6758 r) rfl
  let h9 := neg h (eq6757 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq6568 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1132 r) rfl
  let h19 := neg h (eq970 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq812 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq457 r) rfl
  fiveTestAdj r.q 6 3 2 5 8 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_8_us r 6 h8)
    (cut6_2_8_us r 3 h12)
    (cut6_5_8_us r 2 h6)
    (cut6_8_z_us r 8 5 h17)
    (cut3_6_z_8s r 6 h9)
    (cut3_2_6_us r 3 h14)
    (cut3_5_6_us r 2 h11)
    (cut3_8_6_5s r h5)
    (cut2_6_z_8s r 3 h13)
    (cut2_3_z_6s r 3 h15)
    (cut2_5_z_us r 3 2 h21)
    (cut2_8_z_5s r 3 h16)
    (cut5_6_z_8s r 2 h7)
    (cut5_3_z_6s r 2 h10)
    (cut5_2_z_us r 2 3 h24)
    (cut5_8_z_us r 2 5 h18)
    (cut8_6_z_us r 5 8 h19)
    (cut8_3_z_us r 5 6 h22)
    (cut8_2_z_us r 5 3 h23)
    (cut8_5_z_us r 5 2 h20)

theorem seed28931 (r : Model) : Yes (asgn r) (seeds 28931) :=
  moveClause r 28931 (sparseMask 0xc90165038f03e204ea065506d0079e08fd095709610a8b0ad131033113311731e131e532453247328b328d33773379359b) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7161 r) rfl
  let h6 := neg h (eq6888 r) rfl
  let h7 := neg h (eq6887 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq6573 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1197 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAdj r.q 6 3 2 5 9 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_9_us r 6 h8)
    (cut6_2_9_us r 3 h12)
    (cut6_5_9_us r 2 h6)
    (cut6_9_z_us r 9 5 h17)
    (cut3_6_z_9s r 6 h9)
    (cut3_2_6_us r 3 h14)
    (cut3_5_6_us r 2 h11)
    (cut3_9_6_5s r h5)
    (cut2_6_z_9s r 3 h13)
    (cut2_3_z_6s r 3 h15)
    (cut2_5_z_us r 3 2 h19)
    (cut2_9_z_5s r 3 h16)
    (cut5_6_z_9s r 2 h7)
    (cut5_3_z_6s r 2 h10)
    (cut5_2_z_us r 2 3 h20)
    (cut5_9_z_us r 2 5 h18)
    (cut9_6_z_up r 5 9 h24)
    (cut9_3_z_up r 5 6 h22)
    (cut9_2_z_up r 5 3 h21)
    (cut9_5_z_up r 5 2 h23)

theorem seed28932 (r : Model) : Yes (asgn r) (seeds 28932) :=
  moveClause r 28932 (sparseMask 0xc90169038f0655097109bf09c70a8b0ad1310d31133117321532193245324732a332a5338b338d359d) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7162 r) rfl
  let h6 := neg h (eq6898 r) rfl
  let h7 := neg h (eq6897 r) rfl
  let h8 := neg h (eq6782 r) rfl
  let h9 := neg h (eq6781 r) rfl
  let h10 := neg h (eq6735 r) rfl
  let h11 := neg h (eq6734 r) rfl
  let h12 := neg h (eq6712 r) rfl
  let h13 := neg h (eq6710 r) rfl
  let h14 := neg h (eq6583 r) rfl
  let h15 := neg h (eq6581 r) rfl
  let h16 := neg h (eq6578 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1249 r) rfl
  let h19 := neg h (eq812 r) rfl
  let h20 := neg h (eq457 r) rfl
  fiveTestAdj r.q 6 3 2 5 10 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_10_us r 6 h8)
    (cut6_2_10_us r 3 h12)
    (cut6_5_10_us r 2 h6)
    (cut6_10_z_us r 10 5 h17)
    (cut3_6_z_10s r 6 h9)
    (cut3_2_6_us r 3 h14)
    (cut3_5_6_us r 2 h11)
    (cut3_10_6_5s r h5)
    (cut2_6_z_10s r 3 h13)
    (cut2_3_z_6s r 3 h15)
    (cut2_5_z_us r 3 2 h19)
    (cut2_10_z_5s r 3 h16)
    (cut5_6_z_10s r 2 h7)
    (cut5_3_z_6s r 2 h10)
    (cut5_2_z_us r 2 3 h20)
    (cut5_10_z_us r 2 5 h18)
    (cut10_6_z_up r 5 10)
    (cut10_3_z_up r 5 6)
    (cut10_2_z_up r 5 3)
    (cut10_5_z_up r 5 2)

theorem seed28933 (r : Model) : Yes (asgn r) (seeds 28933) :=
  moveClause r 28933 (sparseMask 0xc9015d03e204ea079e07c10856092f09690aaf0ad131133117316b316f31e931ed324d325d325f329133e333f933fb36bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7305 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6738 r) rfl
  let h13 := neg h (eq6690 r) rfl
  let h14 := neg h (eq6688 r) rfl
  let h15 := neg h (eq6627 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq6583 r) rfl
  let h18 := neg h (eq6581 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1177 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 6 3 2 9 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h10)
    (cut6_2_7_us r 3 h15)
    (cut6_9_7_us r 2 h8)
    (cut6_7_z_9s r 7 h7)
    (cut3_6_z_7s r 6 h11)
    (cut3_2_6_us r 3 h17)
    (cut3_9_6_us r 2 h12)
    (cut3_7_6_9s r h5)
    (cut2_6_z_7s r 3 h16)
    (cut2_3_z_6s r 3 h18)
    (cut2_9_z_us r 3 2 h20)
    (cut2_7_z_9s r 3 h14)
    (cut9_6_z_up r 2 7 h23)
    (cut9_3_z_up r 2 6 h22)
    (cut9_2_z_up r 2 3 h21)
    (cut9_7_z_up r 2 9 h24)
    (cut7_6_9_us r 7 h6)
    (cut7_3_9_us r 6 h9)
    (cut7_2_9_us r 3 h13)
    (cut7_9_z_us r 9 2 h19)

theorem seed28934 (r : Model) : Yes (asgn r) (seeds 28934) :=
  moveClause r 28934 (sparseMask 0xc9015d07c7099d09cd0ab30ad131133117316b316f321d3221324f325d325f32a933e73407340936c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1386 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6739 r) rfl
  let h13 := neg h (eq6716 r) rfl
  let h14 := neg h (eq6714 r) rfl
  let h15 := neg h (eq6627 r) rfl
  let h16 := neg h (eq6625 r) rfl
  let h17 := neg h (eq6583 r) rfl
  let h18 := neg h (eq6581 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1232 r) rfl
  fiveTestAdj r.q 6 3 2 10 7 h0 h1 ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h10)
    (cut6_2_7_us r 3 h15)
    (cut6_10_7_us r 2 h8)
    (cut6_7_z_10s r 7 h7)
    (cut3_6_z_7s r 6 h11)
    (cut3_2_6_us r 3 h17)
    (cut3_10_6_us r 2 h12)
    (cut3_7_6_10s r h5)
    (cut2_6_z_7s r 3 h16)
    (cut2_3_z_6s r 3 h18)
    (cut2_10_z_us r 3 2 h20)
    (cut2_7_z_10s r 3 h14)
    (cut10_6_z_up r 2 7)
    (cut10_3_z_up r 2 6)
    (cut10_2_z_up r 2 3)
    (cut10_7_z_up r 2 10)
    (cut7_6_10_us r 7 h6)
    (cut7_3_10_us r 6 h9)
    (cut7_2_10_us r 3 h13)
    (cut7_10_z_us r 10 2 h19)

theorem seed28935 (r : Model) : Yes (asgn r) (seeds 28935) :=
  moveClause r 28935 (sparseMask 0xc9016104c504d905c705db0791081b084b086d08ef0adf0b633241324332493273327532cd32d732d933df33eb33ed369f) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1459 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7291 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6808 r) rfl
  let h10 := neg h (eq6807 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6736 r) rfl
  let h15 := neg h (eq6733 r) rfl
  let h16 := neg h (eq6732 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTestAdj r.q 6 3 4 7 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_8_us r 6 h12)
    (cut6_4_8_us r 3 h9)
    (cut6_7_8_us r 4 h7)
    (cut6_8_z_7s r 8 h8)
    (cut3_6_z_8s r 6 h13)
    (cut3_4_6_us r 3 h16)
    (cut3_7_6_us r 4 h14)
    (cut3_8_6_7s r h5)
    (cut4_6_z_8s r 3 h10)
    (cut4_3_z_6s r 3 h15)
    (cut4_7_z_us r 3 4 h19)
    (cut4_8_z_7s r 3 h11)
    (cut7_6_z_8s r 4 h6)
    (cut7_3_z_us r 4 6 h24)
    (cut7_4_z_us r 4 3 h22)
    (cut7_8_z_us r 4 7 h17)
    (cut8_6_z_us r 7 8 h20)
    (cut8_3_z_us r 7 6 h23)
    (cut8_4_z_us r 7 3 h21)
    (cut8_7_z_us r 7 4 h18)

theorem seed28936 (r : Model) : Yes (asgn r) (seeds 28936) :=
  moveClause r 28936 (sparseMask 0xc9015d04d905db079107bb084b08c508ef0adf0b6b32413243324b325d325f327932c932cb32db32dd33df33eb33ed36ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6810 r) rfl
  let h10 := neg h (eq6809 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6760 r) rfl
  let h14 := neg h (eq6747 r) rfl
  let h15 := neg h (eq6746 r) rfl
  let h16 := neg h (eq6737 r) rfl
  let h17 := neg h (eq6733 r) rfl
  let h18 := neg h (eq6732 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1124 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq751 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTestAdj r.q 6 3 4 8 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h14)
    (cut6_4_7_us r 3 h11)
    (cut6_8_7_us r 4 h8)
    (cut6_7_z_8s r 7 h7)
    (cut3_6_z_7s r 6 h15)
    (cut3_4_6_us r 3 h18)
    (cut3_8_6_us r 4 h16)
    (cut3_7_6_8s r h5)
    (cut4_6_z_7s r 3 h12)
    (cut4_3_z_6s r 3 h17)
    (cut4_8_z_us r 3 4 h20)
    (cut4_7_z_8s r 3 h10)
    (cut8_6_z_us r 4 7 h22)
    (cut8_3_z_us r 4 6 h24)
    (cut8_4_z_us r 4 3 h23)
    (cut8_7_z_us r 4 8 h21)
    (cut7_6_8_us r 7 h6)
    (cut7_3_8_us r 6 h13)
    (cut7_4_8_us r 3 h9)
    (cut7_8_z_us r 8 4 h19)

theorem seed28937 (r : Model) : Yes (asgn r) (seeds 28937) :=
  moveClause r 28937 (sparseMask 0xc9015d04ea05ec079e07c10856094b09690adf0b7132413243324d325d325f329132c932cb32eb32ed33e333f933fb36bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7305 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6772 r) rfl
  let h14 := neg h (eq6747 r) rfl
  let h15 := neg h (eq6746 r) rfl
  let h16 := neg h (eq6738 r) rfl
  let h17 := neg h (eq6733 r) rfl
  let h18 := neg h (eq6732 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1191 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 6 3 4 9 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h14)
    (cut6_4_7_us r 3 h11)
    (cut6_9_7_us r 4 h8)
    (cut6_7_z_9s r 7 h7)
    (cut3_6_z_7s r 6 h15)
    (cut3_4_6_us r 3 h18)
    (cut3_9_6_us r 4 h16)
    (cut3_7_6_9s r h5)
    (cut4_6_z_7s r 3 h12)
    (cut4_3_z_6s r 3 h17)
    (cut4_9_z_us r 3 4 h20)
    (cut4_7_z_9s r 3 h10)
    (cut9_6_z_up r 4 7 h23)
    (cut9_3_z_up r 4 6 h21)
    (cut9_4_z_up r 4 3 h22)
    (cut9_7_z_up r 4 9 h24)
    (cut7_6_9_us r 7 h6)
    (cut7_3_9_us r 6 h13)
    (cut7_4_9_us r 3 h9)
    (cut7_9_z_us r 9 4 h19)

theorem seed28938 (r : Model) : Yes (asgn r) (seeds 28938) :=
  moveClause r 28938 (sparseMask 0xc9016904ea05ec094b09810adf0b7132413243324d32a332a532f132f732f93403341136bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1466 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7307 r) rfl
  let h6 := neg h (eq6964 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6824 r) rfl
  let h9 := neg h (eq6823 r) rfl
  let h10 := neg h (eq6820 r) rfl
  let h11 := neg h (eq6782 r) rfl
  let h12 := neg h (eq6781 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6733 r) rfl
  let h15 := neg h (eq6732 r) rfl
  let h16 := neg h (eq1191 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq759 r) rfl
  fiveTestAdj r.q 6 3 4 9 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_10_us r 6 h11)
    (cut6_4_10_us r 3 h8)
    (cut6_9_10_us r 4 h6)
    (cut6_10_z_9s r 10 h7)
    (cut3_6_z_10s r 6 h12)
    (cut3_4_6_us r 3 h15)
    (cut3_9_6_us r 4 h13)
    (cut3_10_6_9s r h5)
    (cut4_6_z_10s r 3 h9)
    (cut4_3_z_6s r 3 h14)
    (cut4_9_z_us r 3 4 h16)
    (cut4_10_z_9s r 3 h10)
    (cut9_6_z_10p r 4)
    (cut9_3_z_up r 4 6 h17)
    (cut9_4_z_up r 4 3 h18)
    (cut9_10_z_up r 4 9)
    (cut10_6_z_up r 9 10)
    (cut10_3_z_up r 9 6)
    (cut10_4_z_up r 9 3)
    (cut10_9_z_up r 9 4)

theorem seed28939 (r : Model) : Yes (asgn r) (seeds 28939) :=
  moveClause r 28939 (sparseMask 0xc9015d07c709b509cd0adf0b7532413243324f325d325f32a932c932cb32fb32fd33e73407340936c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1393 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq6960 r) rfl
  let h7 := neg h (eq6959 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6801 r) rfl
  let h12 := neg h (eq6800 r) rfl
  let h13 := neg h (eq6784 r) rfl
  let h14 := neg h (eq6747 r) rfl
  let h15 := neg h (eq6746 r) rfl
  let h16 := neg h (eq6739 r) rfl
  let h17 := neg h (eq6733 r) rfl
  let h18 := neg h (eq6732 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1244 r) rfl
  fiveTestAdj r.q 6 3 4 10 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h14)
    (cut6_4_7_us r 3 h11)
    (cut6_10_7_us r 4 h8)
    (cut6_7_z_10s r 7 h7)
    (cut3_6_z_7s r 6 h15)
    (cut3_4_6_us r 3 h18)
    (cut3_10_6_us r 4 h16)
    (cut3_7_6_10s r h5)
    (cut4_6_z_7s r 3 h12)
    (cut4_3_z_6s r 3 h17)
    (cut4_10_z_us r 3 4 h20)
    (cut4_7_z_10s r 3 h10)
    (cut10_6_z_up r 4 7)
    (cut10_3_z_up r 4 6)
    (cut10_4_z_up r 4 3)
    (cut10_7_z_up r 4 10)
    (cut7_6_10_us r 7 h6)
    (cut7_3_10_us r 6 h13)
    (cut7_4_10_us r 3 h9)
    (cut7_10_z_us r 10 4 h19)

theorem seed28940 (r : Model) : Yes (asgn r) (seeds 28940) :=
  moveClause r 28940 (sparseMask 0xc9016904c506af07b1082d097909cd0aed3245324732a332a5335f338b338d33e734073409359736a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq986 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7293 r) rfl
  let h6 := neg h (eq7159 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq6782 r) rfl
  let h14 := neg h (eq6781 r) rfl
  let h15 := neg h (eq6735 r) rfl
  let h16 := neg h (eq6734 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAdj r.q 6 3 5 7 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_10_us r 6 h13)
    (cut6_5_10_us r 3 h10)
    (cut6_7_10_us r 5 h8)
    (cut6_10_z_7s r 10 h9)
    (cut3_6_z_10s r 6 h14)
    (cut3_5_6_us r 3 h16)
    (cut3_7_6_5s r h6)
    (cut3_10_6_7s r h5)
    (cut5_6_z_10s r 3 h11)
    (cut5_3_z_6s r 3 h15)
    (cut5_7_z_us r 3 5 h18)
    (cut5_10_z_7s r 3 h12)
    (cut7_6_z_10s r 5 h7)
    (cut7_3_z_us r 5 6 h20)
    (cut7_5_z_us r 5 3 h19)
    (cut7_10_z_us r 5 7 h17)
    (cut10_6_z_up r 7 10)
    (cut10_3_z_up r 7 6)
    (cut10_5_z_up r 7 3)
    (cut10_7_z_up r 7 5)

theorem seed28941 (r : Model) : Yes (asgn r) (seeds 28941) :=
  moveClause r 28941 (sparseMask 0xc9015d04d906c1079107bb084b086508d508ef0aed32453247325d325f3279335133533369336b33df33eb33ed359936ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq7160 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6760 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq6735 r) rfl
  let h18 := neg h (eq6734 r) rfl
  let h19 := neg h (eq1145 r) rfl
  let h20 := neg h (eq1132 r) rfl
  let h21 := neg h (eq1063 r) rfl
  let h22 := neg h (eq970 r) rfl
  let h23 := neg h (eq866 r) rfl
  let h24 := neg h (eq622 r) rfl
  fiveTestAdj r.q 6 3 5 8 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h15)
    (cut6_5_7_us r 3 h12)
    (cut6_8_7_us r 5 h9)
    (cut6_7_z_8s r 7 h8)
    (cut3_6_z_7s r 6 h16)
    (cut3_5_6_us r 3 h18)
    (cut3_8_6_5s r h6)
    (cut3_7_6_8s r h5)
    (cut5_6_z_7s r 3 h13)
    (cut5_3_z_6s r 3 h17)
    (cut5_8_z_us r 3 5 h20)
    (cut5_7_z_8s r 3 h11)
    (cut8_6_z_us r 5 7 h22)
    (cut8_3_z_us r 5 6 h24)
    (cut8_5_z_us r 5 3 h23)
    (cut8_7_z_us r 5 8 h21)
    (cut7_6_8_us r 7 h7)
    (cut7_3_8_us r 6 h14)
    (cut7_5_8_us r 3 h10)
    (cut7_8_z_us r 8 5 h19)

theorem seed28942 (r : Model) : Yes (asgn r) (seeds 28942) :=
  moveClause r 28942 (sparseMask 0xc9016504d904ea06c106d00790079e086508d508f60909096e0aed32453247328b328d336f3377337933f133ff359936af) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7299 r) rfl
  let h6 := neg h (eq7160 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6883 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6735 r) rfl
  let h15 := neg h (eq6734 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 6 3 5 8 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_9_us r 6 h12)
    (cut6_5_9_us r 3 h9)
    (cut6_8_9_us r 5 h7)
    (cut6_9_z_8s r 9 h8)
    (cut3_6_z_9s r 6 h13)
    (cut3_5_6_us r 3 h15)
    (cut3_8_6_5s r h6)
    (cut3_9_6_8s r h5)
    (cut5_6_z_9s r 3 h10)
    (cut5_3_z_6s r 3 h14)
    (cut5_8_z_us r 3 5 h16)
    (cut5_9_z_8s r 3 h11)
    (cut8_6_z_9p r 5 h21)
    (cut8_3_z_us r 5 6 h18)
    (cut8_5_z_us r 5 3 h17)
    (cut8_9_z_up r 5 8 h24)
    (cut9_6_z_up r 8 9 h22)
    (cut9_3_z_up r 8 6 h19)
    (cut9_5_z_up r 8 3 h20)
    (cut9_8_z_up r 8 5 h23)

theorem seed28943 (r : Model) : Yes (asgn r) (seeds 28943) :=
  moveClause r 28943 (sparseMask 0xc9016904d906c1078e086508d5097d09d00aed3245324732a332a53373338b338d33f5340d359936b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7300 r) rfl
  let h6 := neg h (eq7160 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6885 r) rfl
  let h12 := neg h (eq6782 r) rfl
  let h13 := neg h (eq6781 r) rfl
  let h14 := neg h (eq6735 r) rfl
  let h15 := neg h (eq6734 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 6 3 5 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_10_us r 6 h12)
    (cut6_5_10_us r 3 h9)
    (cut6_8_10_us r 5 h7)
    (cut6_10_z_8s r 10 h8)
    (cut3_6_z_10s r 6 h13)
    (cut3_5_6_us r 3 h15)
    (cut3_8_6_5s r h6)
    (cut3_10_6_8s r h5)
    (cut5_6_z_10s r 3 h10)
    (cut5_3_z_6s r 3 h14)
    (cut5_8_z_us r 3 5 h16)
    (cut5_10_z_8s r 3 h11)
    (cut8_6_z_10p r 5 h19)
    (cut8_3_z_us r 5 6 h18)
    (cut8_5_z_us r 5 3 h17)
    (cut8_10_z_up r 5 8 h20)
    (cut10_6_z_up r 8 10)
    (cut10_3_z_up r 8 6)
    (cut10_5_z_up r 8 3)
    (cut10_8_z_up r 8 5)

theorem seed28944 (r : Model) : Yes (asgn r) (seeds 28944) :=
  moveClause r 28944 (sparseMask 0xc9015d04ea06d0079e07c1085608fd095709690aed32453247325d325f329133513353337d337f33e333f933fb359b36bb) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7305 r) rfl
  let h6 := neg h (eq7161 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6772 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq6735 r) rfl
  let h18 := neg h (eq6734 r) rfl
  let h19 := neg h (eq1206 r) rfl
  let h20 := neg h (eq1197 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 6 3 5 9 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h15)
    (cut6_5_7_us r 3 h12)
    (cut6_9_7_us r 5 h9)
    (cut6_7_z_9s r 7 h8)
    (cut3_6_z_7s r 6 h16)
    (cut3_5_6_us r 3 h18)
    (cut3_9_6_5s r h6)
    (cut3_7_6_9s r h5)
    (cut5_6_z_7s r 3 h13)
    (cut5_3_z_6s r 3 h17)
    (cut5_9_z_us r 3 5 h20)
    (cut5_7_z_9s r 3 h11)
    (cut9_6_z_up r 5 7 h23)
    (cut9_3_z_up r 5 6 h21)
    (cut9_5_z_up r 5 3 h22)
    (cut9_7_z_up r 5 9 h24)
    (cut7_6_9_us r 7 h7)
    (cut7_3_9_us r 6 h14)
    (cut7_5_9_us r 3 h10)
    (cut7_9_z_us r 9 5 h19)

theorem seed28945 (r : Model) : Yes (asgn r) (seeds 28945) :=
  moveClause r 28945 (sparseMask 0xc9015d07c7097109bf09cd0aed32453247325d325f32a9335133533391339333e734073409359d36c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7312 r) rfl
  let h6 := neg h (eq7162 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq6784 r) rfl
  let h15 := neg h (eq6747 r) rfl
  let h16 := neg h (eq6746 r) rfl
  let h17 := neg h (eq6735 r) rfl
  let h18 := neg h (eq6734 r) rfl
  let h19 := neg h (eq1256 r) rfl
  let h20 := neg h (eq1249 r) rfl
  fiveTestAdj r.q 6 3 5 10 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_7_us r 6 h15)
    (cut6_5_7_us r 3 h12)
    (cut6_10_7_us r 5 h9)
    (cut6_7_z_10s r 7 h8)
    (cut3_6_z_7s r 6 h16)
    (cut3_5_6_us r 3 h18)
    (cut3_10_6_5s r h6)
    (cut3_7_6_10s r h5)
    (cut5_6_z_7s r 3 h13)
    (cut5_3_z_6s r 3 h17)
    (cut5_10_z_us r 3 5 h20)
    (cut5_7_z_10s r 3 h11)
    (cut10_6_z_up r 5 7)
    (cut10_3_z_up r 5 6)
    (cut10_5_z_up r 5 3)
    (cut10_7_z_up r 5 10)
    (cut7_6_10_us r 7 h7)
    (cut7_3_10_us r 6 h14)
    (cut7_5_10_us r 3 h10)
    (cut7_10_z_us r 10 5 h19)

theorem seed28946 (r : Model) : Yes (asgn r) (seeds 28946) :=
  moveClause r 28946 (sparseMask 0xc90165090f097109bf0aed32453247328b328d33773379339b34033411359d36cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1400 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq7162 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6735 r) rfl
  let h15 := neg h (eq6734 r) rfl
  let h16 := neg h (eq1249 r) rfl
  fiveTestAdj r.q 6 3 5 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_9_us r 6 h12)
    (cut6_5_9_us r 3 h10)
    (cut6_10_9_us r 5 h8)
    (cut6_9_z_10s r 9 h7)
    (cut3_6_z_9s r 6 h13)
    (cut3_5_6_us r 3 h15)
    (cut3_10_6_5s r h6)
    (cut3_9_6_10s r h5)
    (cut5_6_z_9s r 3 h11)
    (cut5_3_z_6s r 3 h14)
    (cut5_10_z_us r 3 5 h16)
    (cut5_9_z_10s r 3 h9)
    (cut10_6_z_up r 5 9)
    (cut10_3_z_up r 5 6)
    (cut10_5_z_up r 5 3)
    (cut10_9_z_up r 5 10)
    (cut9_6_10_up r 9)
    (cut9_3_10_up r 6)
    (cut9_5_10_up r 3)
    (cut9_10_z_up r 10 5)

theorem seed28947 (r : Model) : Yes (asgn r) (seeds 28947) :=
  moveClause r 28947 (sparseMask 0xc9016104c504d9051505c705db0791081b084b08e308ef0b030b6b3249324b3273327532cd33eb33ed3697369937c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq7288 r) rfl
  let h8 := neg h (eq7287 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6758 r) rfl
  let h13 := neg h (eq6757 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq6736 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTestAdj r.q 6 3 7 4 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_8_us r 6 h12)
    (cut6_7_8_us r 3 h10)
    (cut6_4_8_7s r h5)
    (cut6_8_z_us r 8 4 h17)
    (cut3_6_z_8s r 6 h13)
    (cut3_7_6_us r 3 h15)
    (cut3_4_6_7s r h8)
    (cut3_8_6_us r 4 h14)
    (cut7_6_z_8s r 3 h9)
    (cut7_3_z_us r 3 6 h24)
    (cut7_4_z_us r 3 7 h22)
    (cut7_8_z_us r 3 4 h16)
    (cut4_6_7_8s r h6)
    (cut4_3_7_6s r h7)
    (cut4_7_z_us r 7 3 h19)
    (cut4_8_7_us r 4 h11)
    (cut8_6_z_us r 4 8 h20)
    (cut8_3_z_us r 4 6 h23)
    (cut8_7_z_us r 4 3 h18)
    (cut8_4_z_us r 4 7 h21)

theorem seed28948 (r : Model) : Yes (asgn r) (seeds 28948) :=
  moveClause r 28948 (sparseMask 0xc9016504c504ea051505c705ec079e081b0856096109690b030b713249324d328b328d32cf33f933fb3697369937d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq652 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq7288 r) rfl
  let h8 := neg h (eq7287 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6738 r) rfl
  let h15 := neg h (eq6736 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 6 3 7 4 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_9_us r 6 h12)
    (cut6_7_9_us r 3 h10)
    (cut6_4_9_7s r h5)
    (cut6_9_z_us r 9 4 h17)
    (cut3_6_z_9s r 6 h13)
    (cut3_7_6_us r 3 h15)
    (cut3_4_6_7s r h8)
    (cut3_9_6_us r 4 h14)
    (cut7_6_z_9s r 3 h9)
    (cut7_3_z_us r 3 6 h20)
    (cut7_4_z_us r 3 7 h19)
    (cut7_9_z_us r 3 4 h16)
    (cut4_6_7_9s r h6)
    (cut4_3_7_6s r h7)
    (cut4_7_z_us r 7 3 h18)
    (cut4_9_7_us r 4 h11)
    (cut9_6_z_up r 4 9 h23)
    (cut9_3_z_up r 4 6 h21)
    (cut9_7_z_up r 4 3 h24)
    (cut9_4_z_up r 4 7 h22)

theorem seed28949 (r : Model) : Yes (asgn r) (seeds 28949) :=
  moveClause r 28949 (sparseMask 0xc9016104c504d9060f06af06c10791082d084b086508e308ef0b03324932733275335733eb33ed3599369b369d37e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq7290 r) rfl
  let h8 := neg h (eq7289 r) rfl
  let h9 := neg h (eq7160 r) rfl
  let h10 := neg h (eq6946 r) rfl
  let h11 := neg h (eq6945 r) rfl
  let h12 := neg h (eq6871 r) rfl
  let h13 := neg h (eq6758 r) rfl
  let h14 := neg h (eq6757 r) rfl
  let h15 := neg h (eq6736 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTestAdj r.q 6 3 7 5 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_8_us r 6 h13)
    (cut6_7_8_us r 3 h11)
    (cut6_5_8_7s r h5)
    (cut6_8_z_us r 8 5 h17)
    (cut3_6_z_8s r 6 h14)
    (cut3_7_6_us r 3 h15)
    (cut3_5_6_7s r h8)
    (cut3_8_6_5s r h9)
    (cut7_6_z_8s r 3 h10)
    (cut7_3_z_us r 3 6 h24)
    (cut7_5_z_us r 3 7 h22)
    (cut7_8_z_us r 3 5 h16)
    (cut5_6_7_8s r h6)
    (cut5_3_7_6s r h7)
    (cut5_7_z_us r 7 3 h19)
    (cut5_8_7_us r 5 h12)
    (cut8_6_z_us r 5 8 h20)
    (cut8_3_z_us r 5 6 h23)
    (cut8_7_z_us r 5 3 h18)
    (cut8_5_z_us r 5 7 h21)

theorem seed28950 (r : Model) : Yes (asgn r) (seeds 28950) :=
  moveClause r 28950 (sparseMask 0xc9016504c504ea060f06af06d0079e082d085608fd096109690b033249328b328d335b33f933fb359b369b369d37ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq777 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq7290 r) rfl
  let h8 := neg h (eq7289 r) rfl
  let h9 := neg h (eq7161 r) rfl
  let h10 := neg h (eq6953 r) rfl
  let h11 := neg h (eq6952 r) rfl
  let h12 := neg h (eq6873 r) rfl
  let h13 := neg h (eq6770 r) rfl
  let h14 := neg h (eq6769 r) rfl
  let h15 := neg h (eq6736 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAdj r.q 6 3 7 5 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_9_us r 6 h13)
    (cut6_7_9_us r 3 h11)
    (cut6_5_9_7s r h5)
    (cut6_9_z_us r 9 5 h17)
    (cut3_6_z_9s r 6 h14)
    (cut3_7_6_us r 3 h15)
    (cut3_5_6_7s r h8)
    (cut3_9_6_5s r h9)
    (cut7_6_z_9s r 3 h10)
    (cut7_3_z_us r 3 6 h20)
    (cut7_5_z_us r 3 7 h19)
    (cut7_9_z_us r 3 5 h16)
    (cut5_6_7_9s r h6)
    (cut5_3_7_6s r h7)
    (cut5_7_z_us r 7 3 h18)
    (cut5_9_7_us r 5 h12)
    (cut9_6_z_up r 5 9 h23)
    (cut9_3_z_up r 5 6 h21)
    (cut9_7_z_up r 5 3 h24)
    (cut9_5_z_up r 5 7 h22)

theorem seed28951 (r : Model) : Yes (asgn r) (seeds 28951) :=
  moveClause r 28951 (sparseMask 0xc9016904c504d9078e084b086d08e008ef097d09cc09d00b03324932a332a533f534073409369f36b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq182 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7300 r) rfl
  let h6 := neg h (eq7291 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6782 r) rfl
  let h11 := neg h (eq6781 r) rfl
  let h12 := neg h (eq6736 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := neg h (eq612 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1137 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 6 3 7 8 10 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_10_us r 6 h10)
    (cut6_7_10_us r 3 h8)
    (cut6_8_10_7p r h18)
    (cut6_10_z_8s r 10 h9)
    (cut3_6_z_10s r 6 h11)
    (cut3_7_6_us r 3 h12)
    (cut3_8_6_7s r h6)
    (cut3_10_6_8s r h5)
    (cut7_6_z_10s r 3 h7)
    (cut7_3_z_us r 3 6 h16)
    (cut7_8_z_us r 3 7 h13)
    (cut7_10_z_8p r 3 h19)
    (cut8_6_z_10p r 7 h17)
    (cut8_3_z_us r 7 6 h15)
    (cut8_7_z_us r 7 3 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut10_6_z_up r 8 10)
    (cut10_3_z_up r 8 6)
    (cut10_7_z_up r 8 3)
    (cut10_8_z_up r 8 7)

theorem seed28952 (r : Model) : Yes (asgn r) (seeds 28952) :=
  moveClause r 28952 (sparseMask 0xc9016104c504d804ea0790079e084a0856087308ee08f6090509600969096e0b0332493273327533eb33ed33ff36a136bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7306 r) rfl
  let h6 := neg h (eq7292 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6736 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq612 r) rfl
  let h15 := pos h (eq621 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1201 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 6 3 7 9 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_8_us r 6 h10)
    (cut6_7_8_us r 3 h9)
    (cut6_9_8_7p r h23)
    (cut6_8_z_9s r 8 h7)
    (cut3_6_z_8s r 6 h11)
    (cut3_7_6_us r 3 h12)
    (cut3_9_6_7s r h6)
    (cut3_8_6_9s r h5)
    (cut7_6_z_8s r 3 h8)
    (cut7_3_z_us r 3 6 h14)
    (cut7_9_z_us r 3 7 h13)
    (cut7_8_z_9p r 3 h21)
    (cut9_6_z_up r 7 8 h18)
    (cut9_3_z_up r 7 6 h16)
    (cut9_7_z_up r 7 3 h20)
    (cut9_8_z_up r 7 9 h22)
    (cut8_6_9_up r 8 h17)
    (cut8_3_9_up r 6 h15)
    (cut8_7_9_up r 3 h19)
    (cut8_9_z_up r 9 7 h24)

theorem seed28953 (r : Model) : Yes (asgn r) (seeds 28953) :=
  moveClause r 28953 (sparseMask 0xc9016104c504d6078e0848087908ec097909c609cd09d00b0332493273327533eb33ed340d36a336cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq178 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7313 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6758 r) rfl
  let h11 := neg h (eq6757 r) rfl
  let h12 := neg h (eq6736 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq612 r) rfl
  let h15 := pos h (eq620 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAdj r.q 6 3 7 10 8 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_8_us r 6 h10)
    (cut6_7_8_us r 3 h9)
    (cut6_10_8_7p r h19)
    (cut6_8_z_10s r 8 h7)
    (cut3_6_z_8s r 6 h11)
    (cut3_7_6_us r 3 h12)
    (cut3_10_6_7s r h6)
    (cut3_8_6_10s r h5)
    (cut7_6_z_8s r 3 h8)
    (cut7_3_z_us r 3 6 h14)
    (cut7_10_z_us r 3 7 h13)
    (cut7_8_z_10p r 3 h18)
    (cut10_6_z_up r 7 8)
    (cut10_3_z_up r 7 6)
    (cut10_7_z_up r 7 3)
    (cut10_8_z_up r 7 10)
    (cut8_6_10_up r 8 h16)
    (cut8_3_10_up r 6 h15)
    (cut8_7_10_up r 3 h17)
    (cut8_10_z_up r 10 7 h20)

theorem seed28954 (r : Model) : Yes (asgn r) (seeds 28954) :=
  moveClause r 28954 (sparseMask 0xc9016504c5090f0966097909c409cd0b033249328b328d33f933fb341136a336cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1411 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq7293 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6770 r) rfl
  let h11 := neg h (eq6769 r) rfl
  let h12 := neg h (eq6736 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq612 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1251 r) rfl
  fiveTestAdj r.q 6 3 7 10 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut6_3_9_us r 6 h10)
    (cut6_7_9_us r 3 h9)
    (cut6_10_9_7p r h16)
    (cut6_9_z_10s r 9 h7)
    (cut3_6_z_9s r 6 h11)
    (cut3_7_6_us r 3 h12)
    (cut3_10_6_7s r h6)
    (cut3_9_6_10s r h5)
    (cut7_6_z_9s r 3 h8)
    (cut7_3_z_us r 3 6 h14)
    (cut7_10_z_us r 3 7 h13)
    (cut7_9_z_10p r 3 h15)
    (cut10_6_z_up r 7 9)
    (cut10_3_z_up r 7 6)
    (cut10_7_z_up r 7 3)
    (cut10_9_z_up r 7 10)
    (cut9_6_10_up r 9)
    (cut9_3_10_up r 6)
    (cut9_7_10_up r 3)
    (cut9_10_z_up r 10 7)

theorem seed28955 (r : Model) : Yes (asgn r) (seeds 28955) :=
  moveClause r 28955 (sparseMask 0xc9015d01f102c304c504d907810791083d084b088f08ef0a370b0b31af31b33249324b325d325f33df36113613371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq250 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7221 r) rfl
  let h8 := neg h (eq7220 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6737 r) rfl
  let h13 := neg h (eq6736 r) rfl
  let h14 := neg h (eq6661 r) rfl
  let h15 := neg h (eq6659 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAdj r.q 6 3 8 1 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_7_us r 6 h10)
    (cut6_8_7_us r 3 h9)
    (cut6_1_7_8s r h5)
    (cut6_7_z_us r 7 1 h19)
    (cut3_6_z_7s r 6 h11)
    (cut3_8_6_us r 3 h12)
    (cut3_1_6_8s r h7)
    (cut3_7_6_us r 1 h13)
    (cut8_6_z_us r 3 7 h20)
    (cut8_3_z_us r 3 6 h22)
    (cut8_1_z_us r 3 8 h24)
    (cut8_7_z_us r 3 1 h18)
    (cut1_6_8_7s r h6)
    (cut1_3_8_6s r h8)
    (cut1_8_z_us r 8 3 h17)
    (cut1_7_8_us r 1 h15)
    (cut7_6_z_us r 1 7 h21)
    (cut7_3_z_us r 1 6 h23)
    (cut7_8_z_us r 1 3 h16)
    (cut7_1_z_8s r 1 h14)

theorem seed28956 (r : Model) : Yes (asgn r) (seeds 28956) :=
  moveClause r 28956 (sparseMask 0xc9016504d904ea051b05db05ec0790079e08c508f60961096e0b0b0b71324b324d328b328d32df33ff36a536a7387b387d) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq655 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7530 r) rfl
  let h6 := neg h (eq7529 r) rfl
  let h7 := neg h (eq7295 r) rfl
  let h8 := neg h (eq7294 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6811 r) rfl
  let h11 := neg h (eq6770 r) rfl
  let h12 := neg h (eq6769 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1124 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq759 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 6 3 8 4 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_9_us r 6 h11)
    (cut6_8_9_us r 3 h9)
    (cut6_4_9_8s r h5)
    (cut6_9_z_us r 9 4 h15)
    (cut3_6_z_9s r 6 h12)
    (cut3_8_6_us r 3 h14)
    (cut3_4_6_8s r h8)
    (cut3_9_6_us r 4 h13)
    (cut8_6_z_9p r 3 h21)
    (cut8_3_z_us r 3 6 h18)
    (cut8_4_z_us r 3 8 h17)
    (cut8_9_z_up r 3 4 h24)
    (cut4_6_8_9s r h6)
    (cut4_3_8_6s r h7)
    (cut4_8_z_us r 8 3 h16)
    (cut4_9_8_us r 4 h10)
    (cut9_6_z_up r 4 9 h22)
    (cut9_3_z_up r 4 6 h19)
    (cut9_8_z_up r 4 3 h23)
    (cut9_4_z_up r 4 8 h20)

theorem seed28957 (r : Model) : Yes (asgn r) (seeds 28957) :=
  moveClause r 28957 (sparseMask 0xc9015d04c504d9061506c10781079107b1083d084b08d508ef0b0b324b325d325f3369336b33df359736a936ab37e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq176 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq986 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq7297 r) rfl
  let h8 := neg h (eq7296 r) rfl
  let h9 := neg h (eq7159 r) rfl
  let h10 := neg h (eq6939 r) rfl
  let h11 := neg h (eq6881 r) rfl
  let h12 := neg h (eq6880 r) rfl
  let h13 := neg h (eq6747 r) rfl
  let h14 := neg h (eq6746 r) rfl
  let h15 := neg h (eq6737 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTestAdj r.q 6 3 8 5 7 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_7_us r 6 h13)
    (cut6_8_7_us r 3 h10)
    (cut6_5_7_8s r h5)
    (cut6_7_z_us r 7 5 h19)
    (cut3_6_z_7s r 6 h14)
    (cut3_8_6_us r 3 h15)
    (cut3_5_6_8s r h8)
    (cut3_7_6_5s r h9)
    (cut8_6_z_us r 3 7 h20)
    (cut8_3_z_us r 3 6 h23)
    (cut8_5_z_us r 3 8 h22)
    (cut8_7_z_us r 3 5 h18)
    (cut5_6_8_7s r h6)
    (cut5_3_8_6s r h7)
    (cut5_8_z_us r 8 3 h17)
    (cut5_7_8_us r 5 h12)
    (cut7_6_z_us r 5 7 h21)
    (cut7_3_z_us r 5 6 h24)
    (cut7_8_z_us r 5 3 h16)
    (cut7_5_z_8s r 5 h11)

theorem seed28958 (r : Model) : Yes (asgn r) (seeds 28958) :=
  moveClause r 28958 (sparseMask 0xc9016504d904ea061506c106d00790079e08d508f608fd0961096e0b0b324b328b328d336f33ff359b36a936ab388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq780 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7297 r) rfl
  let h8 := neg h (eq7296 r) rfl
  let h9 := neg h (eq7161 r) rfl
  let h10 := neg h (eq6955 r) rfl
  let h11 := neg h (eq6883 r) rfl
  let h12 := neg h (eq6770 r) rfl
  let h13 := neg h (eq6769 r) rfl
  let h14 := neg h (eq6737 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 6 3 8 5 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_9_us r 6 h12)
    (cut6_8_9_us r 3 h10)
    (cut6_5_9_8s r h5)
    (cut6_9_z_us r 9 5 h15)
    (cut3_6_z_9s r 6 h13)
    (cut3_8_6_us r 3 h14)
    (cut3_5_6_8s r h8)
    (cut3_9_6_5s r h9)
    (cut8_6_z_9p r 3 h21)
    (cut8_3_z_us r 3 6 h18)
    (cut8_5_z_us r 3 8 h17)
    (cut8_9_z_up r 3 5 h24)
    (cut5_6_8_9s r h6)
    (cut5_3_8_6s r h7)
    (cut5_8_z_us r 8 3 h16)
    (cut5_9_8_us r 5 h11)
    (cut9_6_z_up r 5 9 h22)
    (cut9_3_z_up r 5 6 h19)
    (cut9_8_z_up r 5 3 h23)
    (cut9_5_z_up r 5 8 h20)

theorem seed28959 (r : Model) : Yes (asgn r) (seeds 28959) :=
  moveClause r 28959 (sparseMask 0xc9016504d904ea07800790079e07bb083c084b085608ef08f609050968096e0b0b324b3279328b328d33e333ff36a136ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq180 r) rfl
  let h1 := neg h (eq102 r) rfl
  let h2 := neg h (eq1415 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7298 r) rfl
  let h6 := neg h (eq7292 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6770 r) rfl
  let h10 := neg h (eq6769 r) rfl
  let h11 := neg h (eq6760 r) rfl
  let h12 := neg h (eq6737 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq622 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAdj r.q 6 3 8 7 9 h0 h1 ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut6_3_9_us r 6 h9)
    (cut6_8_9_us r 3 h7)
    (cut6_7_9_8p r h20)
    (cut6_9_z_7s r 9 h8)
    (cut3_6_z_9s r 6 h10)
    (cut3_8_6_us r 3 h12)
    (cut3_7_6_8s r h5)
    (cut3_9_6_7s r h6)
    (cut8_6_z_9p r 3 h18)
    (cut8_3_z_us r 3 6 h15)
    (cut8_7_z_us r 3 8 h14)
    (cut8_9_z_up r 3 7 h24)
    (cut7_6_8_9p r h17)
    (cut7_3_8_us r 6 h11)
    (cut7_8_z_us r 8 3 h13)
    (cut7_9_8_up r 7 h23)
    (cut9_6_z_up r 7 9 h19)
    (cut9_3_z_up r 7 6 h16)
    (cut9_8_z_up r 7 3 h22)
    (cut9_7_z_up r 7 8 h21)

end ElevenFiveSAT
