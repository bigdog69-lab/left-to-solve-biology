import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed26080 (r : Model) : Yes (asgn r) (seeds 26080) :=
  moveClause r 26080 (sparseMask 0x4b009302c303bd03d106af06c107f3082d084b086508d508ef0a370a8b30f731633167319f31a331af31b3355d370f3711) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1076 r) rfl
  let h5 := neg h (eq7348 r) rfl
  let h6 := neg h (eq7347 r) rfl
  let h7 := neg h (eq7130 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6653 r) rfl
  let h11 := neg h (eq6651 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 7 2 5 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_8_us r 1 h9)
    (cut1_2_8_7s r h6)
    (cut1_5_8_us r 2 h11)
    (cut1_8_z_5s r 8 h14)
    (cut7_1_z_8s r 1 h8)
    (cut7_2_z_us r 1 7 h23)
    (cut7_5_z_us r 1 2 h21)
    (cut7_8_z_us r 1 5 h15)
    (cut2_1_7_8s r h5)
    (cut2_7_z_us r 7 1 h19)
    (cut2_5_7_us r 2 h13)
    (cut2_8_7_5s r h7)
    (cut5_1_z_8s r 2 h10)
    (cut5_7_z_us r 2 1 h18)
    (cut5_2_z_7s r 2 h12)
    (cut5_8_z_us r 2 5 h16)
    (cut8_1_z_us r 5 8 h24)
    (cut8_7_z_us r 5 1 h17)
    (cut8_2_z_us r 5 7 h22)
    (cut8_5_z_us r 5 2 h20)

theorem seed26081 (r : Model) : Yes (asgn r) (seeds 26081) :=
  moveClause r 26081 (sparseMask 0x55009302d403bd03e206af06d007f3082d085608fd095709690a370a8b31013163316731d731db31e731eb355f37273729) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7360 r) rfl
  let h6 := neg h (eq7359 r) rfl
  let h7 := neg h (eq7131 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 7 2 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h9)
    (cut1_2_9_7s r h6)
    (cut1_5_9_us r 2 h11)
    (cut1_9_z_5s r 9 h14)
    (cut7_1_z_9s r 1 h8)
    (cut7_2_z_us r 1 7 h20)
    (cut7_5_z_us r 1 2 h19)
    (cut7_9_z_us r 1 5 h15)
    (cut2_1_7_9s r h5)
    (cut2_7_z_us r 7 1 h18)
    (cut2_5_7_us r 2 h13)
    (cut2_9_7_5s r h7)
    (cut5_1_z_9s r 2 h10)
    (cut5_7_z_us r 2 1 h17)
    (cut5_2_z_7s r 2 h12)
    (cut5_9_z_us r 2 5 h16)
    (cut9_1_z_up r 5 9 h21)
    (cut9_7_z_up r 5 1 h24)
    (cut9_2_z_up r 5 7 h22)
    (cut9_5_z_up r 5 2 h23)

theorem seed26082 (r : Model) : Yes (asgn r) (seeds 26082) :=
  moveClause r 26082 (sparseMask 0x5f009303bd06af07f3082d097109bf09cd0a370a8b310b31633167320b320f321b321f3561373f3741) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7372 r) rfl
  let h6 := neg h (eq7371 r) rfl
  let h7 := neg h (eq7132 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6707 r) rfl
  let h11 := neg h (eq6705 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 1 7 2 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h9)
    (cut1_2_10_7s r h6)
    (cut1_5_10_us r 2 h11)
    (cut1_10_z_5s r 10 h14)
    (cut7_1_z_10s r 1 h8)
    (cut7_2_z_us r 1 7 h20)
    (cut7_5_z_us r 1 2 h19)
    (cut7_10_z_us r 1 5 h15)
    (cut2_1_7_10s r h5)
    (cut2_7_z_us r 7 1 h18)
    (cut2_5_7_us r 2 h13)
    (cut2_10_7_5s r h7)
    (cut5_1_z_10s r 2 h10)
    (cut5_7_z_us r 2 1 h17)
    (cut5_2_z_7s r 2 h12)
    (cut5_10_z_us r 2 5 h16)
    (cut10_1_z_up r 5 10)
    (cut10_7_z_up r 5 1)
    (cut10_2_z_up r 5 7)
    (cut10_5_z_up r 5 2)

theorem seed26083 (r : Model) : Yes (asgn r) (seeds 26083) :=
  moveClause r 26083 (sparseMask 0x4b009302c303bd03d10781079107f3083d084b086908e308ef0a370a973137316b316f31a731ab31af31b3365b370f3711) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7348 r) rfl
  let h6 := neg h (eq7347 r) rfl
  let h7 := neg h (eq7257 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 7 2 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_8_us r 1 h9)
    (cut1_2_8_7s r h6)
    (cut1_6_8_us r 2 h11)
    (cut1_8_z_6s r 8 h14)
    (cut7_1_z_8s r 1 h8)
    (cut7_2_z_us r 1 7 h23)
    (cut7_6_z_us r 1 2 h21)
    (cut7_8_z_us r 1 6 h15)
    (cut2_1_7_8s r h5)
    (cut2_7_z_us r 7 1 h19)
    (cut2_6_7_us r 2 h13)
    (cut2_8_7_6s r h7)
    (cut6_1_z_8s r 2 h10)
    (cut6_7_z_us r 2 1 h18)
    (cut6_2_z_7s r 2 h12)
    (cut6_8_z_us r 2 6 h16)
    (cut8_1_z_us r 6 8 h24)
    (cut8_7_z_us r 6 1 h17)
    (cut8_2_z_us r 6 7 h22)
    (cut8_6_z_us r 6 2 h20)

theorem seed26084 (r : Model) : Yes (asgn r) (seeds 26084) :=
  moveClause r 26084 (sparseMask 0x55009302d403bd03e20781079e07f3083d08560901096109690a370a973141316b316f31df31e331e731eb365d37273729) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7360 r) rfl
  let h6 := neg h (eq7359 r) rfl
  let h7 := neg h (eq7258 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 7 2 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h9)
    (cut1_2_9_7s r h6)
    (cut1_6_9_us r 2 h11)
    (cut1_9_z_6s r 9 h14)
    (cut7_1_z_9s r 1 h8)
    (cut7_2_z_us r 1 7 h20)
    (cut7_6_z_us r 1 2 h19)
    (cut7_9_z_us r 1 6 h15)
    (cut2_1_7_9s r h5)
    (cut2_7_z_us r 7 1 h18)
    (cut2_6_7_us r 2 h13)
    (cut2_9_7_6s r h7)
    (cut6_1_z_9s r 2 h10)
    (cut6_7_z_us r 2 1 h17)
    (cut6_2_z_7s r 2 h12)
    (cut6_9_z_us r 2 6 h16)
    (cut9_1_z_up r 6 9 h21)
    (cut9_7_z_up r 6 1 h24)
    (cut9_2_z_up r 6 7 h22)
    (cut9_6_z_up r 6 2 h23)

theorem seed26085 (r : Model) : Yes (asgn r) (seeds 26085) :=
  moveClause r 26085 (sparseMask 0x5f009303bd078107f3083d097509c709cd0a370a97314b316b316f32133217321b321f365f373f3741) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7372 r) rfl
  let h6 := neg h (eq7371 r) rfl
  let h7 := neg h (eq7259 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6711 r) rfl
  let h11 := neg h (eq6709 r) rfl
  let h12 := neg h (eq6627 r) rfl
  let h13 := neg h (eq6625 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 1 7 2 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h9)
    (cut1_2_10_7s r h6)
    (cut1_6_10_us r 2 h11)
    (cut1_10_z_6s r 10 h14)
    (cut7_1_z_10s r 1 h8)
    (cut7_2_z_us r 1 7 h20)
    (cut7_6_z_us r 1 2 h19)
    (cut7_10_z_us r 1 6 h15)
    (cut2_1_7_10s r h5)
    (cut2_7_z_us r 7 1 h18)
    (cut2_6_7_us r 2 h13)
    (cut2_10_7_6s r h7)
    (cut6_1_z_10s r 2 h10)
    (cut6_7_z_us r 2 1 h17)
    (cut6_2_z_7s r 2 h12)
    (cut6_10_z_us r 2 6 h16)
    (cut10_1_z_up r 6 10)
    (cut10_7_z_up r 6 1)
    (cut10_2_z_up r 6 7)
    (cut10_6_z_up r 6 2)

theorem seed26086 (r : Model) : Yes (asgn r) (seeds 26086) :=
  moveClause r 26086 (sparseMask 0x1df02af02c302ff03bd03d1061506c107f3084b08d508ef0a370aa930ed30f73177319f31a33369336b34f334f5375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq385 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7388 r) rfl
  let h6 := neg h (eq7387 r) rfl
  let h7 := neg h (eq7078 r) rfl
  let h8 := neg h (eq7077 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6631 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1019 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 2 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_5_us r 1 h15)
    (cut1_2_5_7s r h8)
    (cut1_8_5_us r 2 h14)
    (cut1_5_z_8s r 5 h12)
    (cut7_1_z_us r 1 5 h24)
    (cut7_2_z_us r 1 7 h22)
    (cut7_8_z_us r 1 2 h16)
    (cut7_5_z_8s r 1 h9)
    (cut2_1_7_5s r h7)
    (cut2_7_z_us r 7 1 h19)
    (cut2_8_7_us r 2 h13)
    (cut2_5_7_8s r h6)
    (cut8_1_z_us r 2 5 h23)
    (cut8_7_z_us r 2 1 h18)
    (cut8_2_z_us r 2 7 h21)
    (cut8_5_z_us r 2 8 h20)
    (cut5_1_8_us r 5 h11)
    (cut5_7_8_us r 1 h10)
    (cut5_2_8_7s r h5)
    (cut5_8_z_us r 8 2 h17)

theorem seed26087 (r : Model) : Yes (asgn r) (seeds 26087) :=
  moveClause r 26087 (sparseMask 0x4b009302c202d403bd03d003e207f3084a0856087308ee08f60969096e0a370aaf318131af31b331bb31ef370f3711377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq7348 r) rfl
  let h7 := neg h (eq7347 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq354 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq489 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 7 2 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_8_us r 1 h11)
    (cut1_2_8_7s r h7)
    (cut1_9_8_us r 2 h9)
    (cut1_8_z_9s r 8 h8)
    (cut7_1_z_8s r 1 h10)
    (cut7_2_z_us r 1 7 h15)
    (cut7_9_z_us r 1 2 h13)
    (cut7_8_z_9p r 1 h22)
    (cut2_1_7_8s r h6)
    (cut2_7_z_us r 7 1 h14)
    (cut2_9_7_us r 2 h12)
    (cut2_8_7_9s r h5)
    (cut9_1_z_up r 2 8 h17)
    (cut9_7_z_up r 2 1 h21)
    (cut9_2_z_up r 2 7 h19)
    (cut9_8_z_up r 2 9 h23)
    (cut8_1_9_up r 8 h16)
    (cut8_7_9_up r 1 h20)
    (cut8_2_9_up r 7 h18)
    (cut8_9_z_up r 9 2 h24)

theorem seed26088 (r : Model) : Yes (asgn r) (seeds 26088) :=
  moveClause r 26088 (sparseMask 0x4b009302c003bd03ce07f30848087908ec09cd09d00a370ab3318b31af31b331c33223370f3711378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq7348 r) rfl
  let h7 := neg h (eq7347 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6669 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 7 2 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_8_us r 1 h11)
    (cut1_2_8_7s r h7)
    (cut1_10_8_us r 2 h9)
    (cut1_8_z_10s r 8 h8)
    (cut7_1_z_8s r 1 h10)
    (cut7_2_z_us r 1 7 h15)
    (cut7_10_z_us r 1 2 h13)
    (cut7_8_z_10p r 1 h19)
    (cut2_1_7_8s r h6)
    (cut2_7_z_us r 7 1 h14)
    (cut2_10_7_us r 2 h12)
    (cut2_8_7_10s r h5)
    (cut10_1_z_up r 2 8)
    (cut10_7_z_up r 2 1)
    (cut10_2_z_up r 2 7)
    (cut10_8_z_up r 2 10)
    (cut8_1_10_up r 8 h16)
    (cut8_7_10_up r 1 h18)
    (cut8_2_10_up r 7 h17)
    (cut8_10_z_up r 10 2 h20)

theorem seed26089 (r : Model) : Yes (asgn r) (seeds 26089) :=
  moveClause r 26089 (sparseMask 0x55009303bd07f3090f096609cd0a370ab3318b31e731eb31f73227372737293791) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7360 r) rfl
  let h7 := neg h (eq7359 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1019 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 1 7 2 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_9_us r 1 h11)
    (cut1_2_9_7s r h7)
    (cut1_10_9_us r 2 h9)
    (cut1_9_z_10s r 9 h8)
    (cut7_1_z_9s r 1 h10)
    (cut7_2_z_us r 1 7 h15)
    (cut7_10_z_us r 1 2 h13)
    (cut7_9_z_10p r 1 h16)
    (cut2_1_7_9s r h6)
    (cut2_7_z_us r 7 1 h14)
    (cut2_10_7_us r 2 h12)
    (cut2_9_7_10s r h5)
    (cut10_1_z_up r 2 9)
    (cut10_7_z_up r 2 1)
    (cut10_2_z_up r 2 7)
    (cut10_9_z_up r 2 10)
    (cut9_1_10_up r 9)
    (cut9_7_10_up r 1)
    (cut9_2_10_up r 7)
    (cut9_10_z_up r 10 2)

theorem seed26090 (r : Model) : Yes (asgn r) (seeds 26090) :=
  moveClause r 26090 (sparseMask 0x4b00cd018f01ab02c304c504d907cb0807084b087d088f08ef09e90a370c4d308b30913093309931af31b3326137133715) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7350 r) rfl
  let h6 := neg h (eq7349 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6520 r) rfl
  let h11 := neg h (eq6517 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1097 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 1 7 3 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_8_us r 1 h9)
    (cut1_3_8_7s r h6)
    (cut1_0_8_us r 3 h10)
    (cut1_8_z_us r 8 0 h15)
    (cut7_1_z_8s r 1 h8)
    (cut7_3_z_us r 1 7 h21)
    (cut7_0_z_us r 1 3 h24)
    (cut7_8_z_us r 1 0 h14)
    (cut3_1_7_8s r h5)
    (cut3_7_z_us r 7 1 h18)
    (cut3_0_7_us r 3 h12)
    (cut3_8_7_us r 0 h7)
    (cut0_1_z_8s r 3 h11)
    (cut0_7_z_us r 3 1 h19)
    (cut0_3_z_7s r 3 h13)
    (cut0_8_z_us r 3 0 h16)
    (cut8_1_z_us r 0 8 h22)
    (cut8_7_z_us r 0 1 h17)
    (cut8_3_z_us r 0 7 h20)
    (cut8_0_z_us r 0 3 h23)

theorem seed26091 (r : Model) : Yes (asgn r) (seeds 26091) :=
  moveClause r 26091 (sparseMask 0x5500cd018f01c002d404c504ea07cb0807085609130921096909e90a370c8d308b3091309f30a531e731eb3263372b372d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7362 r) rfl
  let h6 := neg h (eq7361 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6526 r) rfl
  let h11 := neg h (eq6523 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1170 r) rfl
  let h16 := neg h (eq1163 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 7 3 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h9)
    (cut1_3_9_7s r h6)
    (cut1_0_9_us r 3 h10)
    (cut1_9_z_us r 9 0 h15)
    (cut7_1_z_9s r 1 h8)
    (cut7_3_z_us r 1 7 h19)
    (cut7_0_z_us r 1 3 h20)
    (cut7_9_z_us r 1 0 h14)
    (cut3_1_7_9s r h5)
    (cut3_7_z_us r 7 1 h17)
    (cut3_0_7_us r 3 h12)
    (cut3_9_7_us r 0 h7)
    (cut0_1_z_9s r 3 h11)
    (cut0_7_z_us r 3 1 h18)
    (cut0_3_z_7s r 3 h13)
    (cut0_9_z_us r 3 0 h16)
    (cut9_1_z_up r 0 9 h22)
    (cut9_7_z_up r 0 1 h24)
    (cut9_3_z_up r 0 7 h23)
    (cut9_0_z_up r 0 3 h21)

theorem seed26092 (r : Model) : Yes (asgn r) (seeds 26092) :=
  moveClause r 26092 (sparseMask 0x5f00cd018f04c507cb08070985099109cd09e90a370ccb308b309130ab30b1321b321f326537433745) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7374 r) rfl
  let h6 := neg h (eq7373 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6715 r) rfl
  let h9 := neg h (eq6713 r) rfl
  let h10 := neg h (eq6532 r) rfl
  let h11 := neg h (eq6529 r) rfl
  let h12 := neg h (eq6516 r) rfl
  let h13 := neg h (eq6513 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTestAlt r.q 1 7 3 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h9)
    (cut1_3_10_7s r h6)
    (cut1_0_10_us r 3 h10)
    (cut1_10_z_us r 10 0 h15)
    (cut7_1_z_10s r 1 h8)
    (cut7_3_z_us r 1 7 h19)
    (cut7_0_z_us r 1 3 h20)
    (cut7_10_z_us r 1 0 h14)
    (cut3_1_7_10s r h5)
    (cut3_7_z_us r 7 1 h17)
    (cut3_0_7_us r 3 h12)
    (cut3_10_7_us r 0 h7)
    (cut0_1_z_10s r 3 h11)
    (cut0_7_z_us r 3 1 h18)
    (cut0_3_z_7s r 3 h13)
    (cut0_10_z_us r 3 0 h16)
    (cut10_1_z_up r 0 10)
    (cut10_7_z_up r 0 1)
    (cut10_3_z_up r 0 7)
    (cut10_0_z_up r 0 3)

theorem seed26093 (r : Model) : Yes (asgn r) (seeds 26093) :=
  moveClause r 26093 (sparseMask 0x5500cd02d403bd03e204c504ea07f3080708560921092f09690a370aaf0ad13153315731e731eb3263327f3281372b372d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7362 r) rfl
  let h6 := neg h (eq7361 r) rfl
  let h7 := neg h (eq6764 r) rfl
  let h8 := neg h (eq6763 r) rfl
  let h9 := neg h (eq6749 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1177 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq630 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 7 3 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h11)
    (cut1_3_9_7s r h6)
    (cut1_2_9_us r 3 h8)
    (cut1_9_z_us r 9 2 h16)
    (cut7_1_z_9s r 1 h10)
    (cut7_3_z_us r 1 7 h19)
    (cut7_2_z_us r 1 3 h20)
    (cut7_9_z_us r 1 2 h14)
    (cut3_1_7_9s r h5)
    (cut3_7_z_us r 7 1 h17)
    (cut3_2_7_us r 3 h12)
    (cut3_9_7_us r 2 h9)
    (cut2_1_z_9s r 3 h7)
    (cut2_7_z_us r 3 1 h18)
    (cut2_3_z_7s r 3 h13)
    (cut2_9_z_us r 3 2 h15)
    (cut9_1_z_up r 2 9 h21)
    (cut9_7_z_up r 2 1 h24)
    (cut9_3_z_up r 2 7 h23)
    (cut9_2_z_up r 2 3 h22)

theorem seed26094 (r : Model) : Yes (asgn r) (seeds 26094) :=
  moveClause r 26094 (sparseMask 0x5f00cd03bd04c507f308070991099d09cd0a370ab30ad131533157321b321f32653297329937433745) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7374 r) rfl
  let h6 := neg h (eq7373 r) rfl
  let h7 := neg h (eq6776 r) rfl
  let h8 := neg h (eq6775 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6615 r) rfl
  let h13 := neg h (eq6613 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 1 7 3 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_3_10_7s r h6)
    (cut1_2_10_us r 3 h8)
    (cut1_10_z_us r 10 2 h16)
    (cut7_1_z_10s r 1 h10)
    (cut7_3_z_us r 1 7 h19)
    (cut7_2_z_us r 1 3 h20)
    (cut7_10_z_us r 1 2 h14)
    (cut3_1_7_10s r h5)
    (cut3_7_z_us r 7 1 h17)
    (cut3_2_7_us r 3 h12)
    (cut3_10_7_us r 2 h9)
    (cut2_1_z_10s r 3 h7)
    (cut2_7_z_us r 3 1 h18)
    (cut2_3_z_7s r 3 h13)
    (cut2_10_z_us r 3 2 h15)
    (cut10_1_z_up r 2 10)
    (cut10_7_z_up r 2 1)
    (cut10_3_z_up r 2 7)
    (cut10_2_z_up r 2 3)

theorem seed26095 (r : Model) : Yes (asgn r) (seeds 26095) :=
  moveClause r 26095 (sparseMask 0x4b00cd02c304c504d905c705db0807081b084b088f08c508ef0a370adf0b6b3197319b31af31b332553257326137133715) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7350 r) rfl
  let h6 := neg h (eq7349 r) rfl
  let h7 := neg h (eq6748 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6649 r) rfl
  let h13 := neg h (eq6647 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 7 3 4 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_8_us r 1 h11)
    (cut1_3_8_7s r h6)
    (cut1_4_8_us r 3 h13)
    (cut1_8_z_us r 8 4 h16)
    (cut7_1_z_8s r 1 h10)
    (cut7_3_z_us r 1 7 h23)
    (cut7_4_z_us r 1 3 h21)
    (cut7_8_z_us r 1 4 h14)
    (cut3_1_7_8s r h5)
    (cut3_7_z_us r 7 1 h19)
    (cut3_4_7_us r 3 h9)
    (cut3_8_7_us r 4 h7)
    (cut4_1_z_8s r 3 h12)
    (cut4_7_z_us r 3 1 h18)
    (cut4_3_z_7s r 3 h8)
    (cut4_8_z_us r 3 4 h15)
    (cut8_1_z_us r 4 8 h24)
    (cut8_7_z_us r 4 1 h17)
    (cut8_3_z_us r 4 7 h22)
    (cut8_4_z_us r 4 3 h20)

theorem seed26096 (r : Model) : Yes (asgn r) (seeds 26096) :=
  moveClause r 26096 (sparseMask 0x5500cd02d404c504ea05c705ec0807081b08560921094b09690a370adf0b7131cf31d331e731eb325532573263372b372d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7362 r) rfl
  let h6 := neg h (eq7361 r) rfl
  let h7 := neg h (eq6749 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6677 r) rfl
  let h13 := neg h (eq6675 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1191 r) rfl
  let h16 := neg h (eq1170 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 7 3 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h11)
    (cut1_3_9_7s r h6)
    (cut1_4_9_us r 3 h13)
    (cut1_9_z_us r 9 4 h16)
    (cut7_1_z_9s r 1 h10)
    (cut7_3_z_us r 1 7 h20)
    (cut7_4_z_us r 1 3 h19)
    (cut7_9_z_us r 1 4 h14)
    (cut3_1_7_9s r h5)
    (cut3_7_z_us r 7 1 h18)
    (cut3_4_7_us r 3 h9)
    (cut3_9_7_us r 4 h7)
    (cut4_1_z_9s r 3 h12)
    (cut4_7_z_us r 3 1 h17)
    (cut4_3_z_7s r 3 h8)
    (cut4_9_z_us r 3 4 h15)
    (cut9_1_z_up r 4 9 h21)
    (cut9_7_z_up r 4 1 h24)
    (cut9_3_z_up r 4 7 h22)
    (cut9_4_z_up r 4 3 h23)

theorem seed26097 (r : Model) : Yes (asgn r) (seeds 26097) :=
  moveClause r 26097 (sparseMask 0x5f00cd04c505c70807081b099109b509cd0a370adf0b7532033207321b321f32553257326537433745) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1393 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7374 r) rfl
  let h6 := neg h (eq7373 r) rfl
  let h7 := neg h (eq6750 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6703 r) rfl
  let h13 := neg h (eq6701 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 1 7 3 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_3_10_7s r h6)
    (cut1_4_10_us r 3 h13)
    (cut1_10_z_us r 10 4 h16)
    (cut7_1_z_10s r 1 h10)
    (cut7_3_z_us r 1 7 h20)
    (cut7_4_z_us r 1 3 h19)
    (cut7_10_z_us r 1 4 h14)
    (cut3_1_7_10s r h5)
    (cut3_7_z_us r 7 1 h18)
    (cut3_4_7_us r 3 h9)
    (cut3_10_7_us r 4 h7)
    (cut4_1_z_10s r 3 h12)
    (cut4_7_z_us r 3 1 h17)
    (cut4_3_z_7s r 3 h8)
    (cut4_10_z_us r 3 4 h15)
    (cut10_1_z_up r 4 10)
    (cut10_7_z_up r 4 1)
    (cut10_3_z_up r 4 7)
    (cut10_4_z_up r 4 3)

theorem seed26098 (r : Model) : Yes (asgn r) (seeds 26098) :=
  moveClause r 26098 (sparseMask 0x5500cd02d404c504ea06af06d00807082d085608fd095709690a370aed310131d731db31e731eb3259325b35a7372b372d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1400 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7362 r) rfl
  let h6 := neg h (eq7361 r) rfl
  let h7 := neg h (eq7167 r) rfl
  let h8 := neg h (eq6745 r) rfl
  let h9 := neg h (eq6744 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 7 3 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h11)
    (cut1_3_9_7s r h6)
    (cut1_5_9_us r 3 h13)
    (cut1_9_z_5s r 9 h14)
    (cut7_1_z_9s r 1 h10)
    (cut7_3_z_us r 1 7 h20)
    (cut7_5_z_us r 1 3 h19)
    (cut7_9_z_us r 1 5 h15)
    (cut3_1_7_9s r h5)
    (cut3_7_z_us r 7 1 h18)
    (cut3_5_7_us r 3 h9)
    (cut3_9_7_5s r h7)
    (cut5_1_z_9s r 3 h12)
    (cut5_7_z_us r 3 1 h17)
    (cut5_3_z_7s r 3 h8)
    (cut5_9_z_us r 3 5 h16)
    (cut9_1_z_up r 5 9 h21)
    (cut9_7_z_up r 5 1 h24)
    (cut9_3_z_up r 5 7 h22)
    (cut9_5_z_up r 5 3 h23)

theorem seed26099 (r : Model) : Yes (asgn r) (seeds 26099) :=
  moveClause r 26099 (sparseMask 0x29902af02f903a703bd040d04c50719072f078107df0807083d0a370a5f0af9312f31513155323d323f325d325f364f3651) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7252 r) rfl
  let h6 := neg h (eq7251 r) rfl
  let h7 := neg h (eq6747 r) rfl
  let h8 := neg h (eq6746 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6614 r) rfl
  let h12 := neg h (eq6612 r) rfl
  let h13 := neg h (eq6595 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 7 3 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 2 1 h16)
    (cut1_3_z_7s r 2 h12)
    (cut1_6_z_us r 2 3 h19)
    (cut1_2_z_6s r 2 h10)
    (cut7_1_z_us r 1 2 h23)
    (cut7_3_z_us r 1 7 h20)
    (cut7_6_z_us r 1 3 h17)
    (cut7_2_z_us r 1 6 h21)
    (cut3_1_7_us r 2 h11)
    (cut3_7_z_us r 7 1 h15)
    (cut3_6_7_us r 3 h8)
    (cut3_2_7_6s r h5)
    (cut6_1_z_us r 3 2 h24)
    (cut6_7_z_us r 3 1 h14)
    (cut6_3_z_7s r 3 h7)
    (cut6_2_z_us r 3 6 h22)
    (cut2_1_6_us r 2 h9)
    (cut2_7_6_us r 1 h13)
    (cut2_3_6_7s r h6)
    (cut2_6_z_us r 6 3 h18)

theorem seed26100 (r : Model) : Yes (asgn r) (seeds 26100) :=
  moveClause r 26100 (sparseMask 0x4b00cd02c304c504d9078107910807083d084b086908e308ef0a370af9313731a731ab31af31b3325d325f369f37133715) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7350 r) rfl
  let h6 := neg h (eq7349 r) rfl
  let h7 := neg h (eq7291 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1029 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq612 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 1 7 3 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_8_us r 1 h11)
    (cut1_3_8_7s r h6)
    (cut1_6_8_us r 3 h13)
    (cut1_8_z_6s r 8 h14)
    (cut7_1_z_8s r 1 h10)
    (cut7_3_z_us r 1 7 h23)
    (cut7_6_z_us r 1 3 h21)
    (cut7_8_z_us r 1 6 h15)
    (cut3_1_7_8s r h5)
    (cut3_7_z_us r 7 1 h19)
    (cut3_6_7_us r 3 h9)
    (cut3_8_7_6s r h7)
    (cut6_1_z_8s r 3 h12)
    (cut6_7_z_us r 3 1 h18)
    (cut6_3_z_7s r 3 h8)
    (cut6_8_z_us r 3 6 h16)
    (cut8_1_z_us r 6 8 h24)
    (cut8_7_z_us r 6 1 h17)
    (cut8_3_z_us r 6 7 h22)
    (cut8_6_z_us r 6 3 h20)

theorem seed26101 (r : Model) : Yes (asgn r) (seeds 26101) :=
  moveClause r 26101 (sparseMask 0x5500cd02d404c504ea0781079e0807083d08560901096109690a370af9314131df31e331e731eb325d325f36a1372b372d) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7362 r) rfl
  let h6 := neg h (eq7361 r) rfl
  let h7 := neg h (eq7292 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 7 3 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h11)
    (cut1_3_9_7s r h6)
    (cut1_6_9_us r 3 h13)
    (cut1_9_z_6s r 9 h14)
    (cut7_1_z_9s r 1 h10)
    (cut7_3_z_us r 1 7 h20)
    (cut7_6_z_us r 1 3 h19)
    (cut7_9_z_us r 1 6 h15)
    (cut3_1_7_9s r h5)
    (cut3_7_z_us r 7 1 h18)
    (cut3_6_7_us r 3 h9)
    (cut3_9_7_6s r h7)
    (cut6_1_z_9s r 3 h12)
    (cut6_7_z_us r 3 1 h17)
    (cut6_3_z_7s r 3 h8)
    (cut6_9_z_us r 3 6 h16)
    (cut9_1_z_up r 6 9 h21)
    (cut9_7_z_up r 6 1 h24)
    (cut9_3_z_up r 6 7 h22)
    (cut9_6_z_up r 6 3 h23)

theorem seed26102 (r : Model) : Yes (asgn r) (seeds 26102) :=
  moveClause r 26102 (sparseMask 0x1fd040d04c507810807083d097509c709cd0a370af9314b32133217321b321f325d325f36a337433745) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7374 r) rfl
  let h6 := neg h (eq7373 r) rfl
  let h7 := neg h (eq7293 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 1 7 3 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_3_10_7s r h6)
    (cut1_6_10_us r 3 h13)
    (cut1_10_z_6s r 10 h14)
    (cut7_1_z_10s r 1 h10)
    (cut7_3_z_us r 1 7 h20)
    (cut7_6_z_us r 1 3 h19)
    (cut7_10_z_us r 1 6 h15)
    (cut3_1_7_10s r h5)
    (cut3_7_z_us r 7 1 h18)
    (cut3_6_7_us r 3 h9)
    (cut3_10_7_6s r h7)
    (cut6_1_z_10s r 3 h12)
    (cut6_7_z_us r 3 1 h17)
    (cut6_3_z_7s r 3 h8)
    (cut6_10_z_us r 3 6 h16)
    (cut10_1_z_up r 6 10)
    (cut10_7_z_up r 6 1)
    (cut10_3_z_up r 6 7)
    (cut10_6_z_up r 6 3)

theorem seed26103 (r : Model) : Yes (asgn r) (seeds 26103) :=
  moveClause r 26103 (sparseMask 0x5f00cd04c507810807083d097509c709cd0a370af9314b32133217321b321f325d325f36a337433745) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1406 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7374 r) rfl
  let h6 := neg h (eq7373 r) rfl
  let h7 := neg h (eq7293 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 1 7 3 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_3_10_7s r h6)
    (cut1_6_10_us r 3 h13)
    (cut1_10_z_6s r 10 h14)
    (cut7_1_z_10s r 1 h10)
    (cut7_3_z_us r 1 7 h20)
    (cut7_6_z_us r 1 3 h19)
    (cut7_10_z_us r 1 6 h15)
    (cut3_1_7_10s r h5)
    (cut3_7_z_us r 7 1 h18)
    (cut3_6_7_us r 3 h9)
    (cut3_10_7_6s r h7)
    (cut6_1_z_10s r 3 h12)
    (cut6_7_z_us r 3 1 h17)
    (cut6_3_z_7s r 3 h8)
    (cut6_10_z_us r 3 6 h16)
    (cut10_1_z_up r 6 10)
    (cut10_7_z_up r 6 1)
    (cut10_3_z_up r 6 7)
    (cut10_6_z_up r 6 3)

theorem seed26104 (r : Model) : Yes (asgn r) (seeds 26104) :=
  moveClause r 26104 (sparseMask 0x5500cd02c202d404c504d904ea0807084b085608ef08f609090968096e0a370b0b31bb31e731eb31ef3261372b372d379f) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7419 r) rfl
  let h6 := neg h (eq7362 r) rfl
  let h7 := neg h (eq7361 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := pos h (eq354 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 7 3 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h11)
    (cut1_3_9_7s r h7)
    (cut1_8_9_us r 3 h9)
    (cut1_9_z_8s r 9 h12)
    (cut7_1_z_9s r 1 h10)
    (cut7_3_z_us r 1 7 h17)
    (cut7_8_z_us r 1 3 h13)
    (cut7_9_z_8p r 1 h23)
    (cut3_1_7_9s r h6)
    (cut3_7_z_us r 7 1 h15)
    (cut3_8_7_us r 3 h8)
    (cut3_9_7_8s r h5)
    (cut8_1_z_9p r 3 h18)
    (cut8_7_z_us r 3 1 h14)
    (cut8_3_z_us r 3 7 h16)
    (cut8_9_z_up r 3 8 h24)
    (cut9_1_z_up r 8 9 h19)
    (cut9_7_z_up r 8 1 h21)
    (cut9_3_z_up r 8 7 h20)
    (cut9_8_z_up r 8 3 h22)

theorem seed26105 (r : Model) : Yes (asgn r) (seeds 26105) :=
  moveClause r 26105 (sparseMask 0x1fd02c0040d04c504d90807084b08ef097d09cc09d00a370b0b31c3321b321f322332613743374537a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7420 r) rfl
  let h6 := neg h (eq7374 r) rfl
  let h7 := neg h (eq7373 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 3 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_3_10_7s r h7)
    (cut1_8_10_us r 3 h9)
    (cut1_10_z_8s r 10 h12)
    (cut7_1_z_10s r 1 h10)
    (cut7_3_z_us r 1 7 h17)
    (cut7_8_z_us r 1 3 h13)
    (cut7_10_z_8p r 1 h19)
    (cut3_1_7_10s r h6)
    (cut3_7_z_us r 7 1 h15)
    (cut3_8_7_us r 3 h8)
    (cut3_10_7_8s r h5)
    (cut8_1_z_10p r 3 h18)
    (cut8_7_z_us r 3 1 h14)
    (cut8_3_z_us r 3 7 h16)
    (cut8_10_z_up r 3 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_7_z_up r 8 1)
    (cut10_3_z_up r 8 7)
    (cut10_8_z_up r 8 3)

theorem seed26106 (r : Model) : Yes (asgn r) (seeds 26106) :=
  moveClause r 26106 (sparseMask 0x5f00cd02c004c504d90807084b08ef097d09cc09d00a370b0b31c3321b321f322332613743374537a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7420 r) rfl
  let h6 := neg h (eq7374 r) rfl
  let h7 := neg h (eq7373 r) rfl
  let h8 := neg h (eq6748 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq622 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 7 3 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_3_10_7s r h7)
    (cut1_8_10_us r 3 h9)
    (cut1_10_z_8s r 10 h12)
    (cut7_1_z_10s r 1 h10)
    (cut7_3_z_us r 1 7 h17)
    (cut7_8_z_us r 1 3 h13)
    (cut7_10_z_8p r 1 h19)
    (cut3_1_7_10s r h6)
    (cut3_7_z_us r 7 1 h15)
    (cut3_8_7_us r 3 h8)
    (cut3_10_7_8s r h5)
    (cut8_1_z_10p r 3 h18)
    (cut8_7_z_us r 3 1 h14)
    (cut8_3_z_us r 3 7 h16)
    (cut8_10_z_up r 3 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_7_z_up r 8 1)
    (cut10_3_z_up r 8 7)
    (cut10_8_z_up r 8 3)

theorem seed26107 (r : Model) : Yes (asgn r) (seeds 26107) :=
  moveClause r 26107 (sparseMask 0x1df02af02d4040d04c504ea061b06d008070856095709690a370b1130ed310131d731db3263337d337f34f734f937a737a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7424 r) rfl
  let h6 := neg h (eq7423 r) rfl
  let h7 := neg h (eq7080 r) rfl
  let h8 := neg h (eq7079 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 3 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_5_us r 1 h15)
    (cut1_3_5_7s r h8)
    (cut1_9_5_us r 3 h14)
    (cut1_5_z_9s r 5 h13)
    (cut7_1_z_us r 1 5 h20)
    (cut7_3_z_us r 1 7 h19)
    (cut7_9_z_us r 1 3 h16)
    (cut7_5_z_9s r 1 h9)
    (cut3_1_7_5s r h7)
    (cut3_7_z_us r 7 1 h18)
    (cut3_9_7_us r 3 h11)
    (cut3_5_7_9s r h6)
    (cut9_1_z_up r 3 5 h21)
    (cut9_7_z_up r 3 1 h24)
    (cut9_3_z_up r 3 7 h22)
    (cut9_5_z_up r 3 9 h23)
    (cut5_1_9_us r 5 h12)
    (cut5_7_9_us r 1 h10)
    (cut5_3_9_7s r h5)
    (cut5_9_z_us r 9 3 h17)

theorem seed26108 (r : Model) : Yes (asgn r) (seeds 26108) :=
  moveClause r 26108 (sparseMask 0x1f102c202d4040d04c504d804ea0807084a0856087308ee08f60969096e0a370b1131af31b331bb31ef32633713371537af) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq7350 r) rfl
  let h7 := neg h (eq7349 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq354 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 7 3 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_8_us r 1 h12)
    (cut1_3_8_7s r h7)
    (cut1_9_8_us r 3 h10)
    (cut1_8_z_9s r 8 h9)
    (cut7_1_z_8s r 1 h11)
    (cut7_3_z_us r 1 7 h15)
    (cut7_9_z_us r 1 3 h13)
    (cut7_8_z_9p r 1 h22)
    (cut3_1_7_8s r h6)
    (cut3_7_z_us r 7 1 h14)
    (cut3_9_7_us r 3 h8)
    (cut3_8_7_9s r h5)
    (cut9_1_z_up r 3 8 h17)
    (cut9_7_z_up r 3 1 h21)
    (cut9_3_z_up r 3 7 h19)
    (cut9_8_z_up r 3 9 h23)
    (cut8_1_9_up r 8 h16)
    (cut8_7_9_up r 1 h20)
    (cut8_3_9_up r 7 h18)
    (cut8_9_z_up r 9 3 h24)

theorem seed26109 (r : Model) : Yes (asgn r) (seeds 26109) :=
  moveClause r 26109 (sparseMask 0x4b00cd02c202d404c504d804ea0807084a0856087308ee08f60969096e0a370b1131af31b331bb31ef32633713371537af) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq7350 r) rfl
  let h7 := neg h (eq7349 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6665 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq354 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq621 r) rfl
  let h19 := pos h (eq630 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 7 3 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_8_us r 1 h12)
    (cut1_3_8_7s r h7)
    (cut1_9_8_us r 3 h10)
    (cut1_8_z_9s r 8 h9)
    (cut7_1_z_8s r 1 h11)
    (cut7_3_z_us r 1 7 h15)
    (cut7_9_z_us r 1 3 h13)
    (cut7_8_z_9p r 1 h22)
    (cut3_1_7_8s r h6)
    (cut3_7_z_us r 7 1 h14)
    (cut3_9_7_us r 3 h8)
    (cut3_8_7_9s r h5)
    (cut9_1_z_up r 3 8 h17)
    (cut9_7_z_up r 3 1 h21)
    (cut9_3_z_up r 3 7 h19)
    (cut9_8_z_up r 3 9 h23)
    (cut8_1_9_up r 8 h16)
    (cut8_7_9_up r 1 h20)
    (cut8_3_9_up r 7 h18)
    (cut8_9_z_up r 9 3 h24)

theorem seed26110 (r : Model) : Yes (asgn r) (seeds 26110) :=
  moveClause r 26110 (sparseMask 0x1fd040d04c504ea080708560969098109ca0a370b1131f7321b321f322732633743374537b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7428 r) rfl
  let h6 := neg h (eq7374 r) rfl
  let h7 := neg h (eq7373 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 7 3 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_3_10_7s r h7)
    (cut1_9_10_us r 3 h9)
    (cut1_10_z_9s r 10 h12)
    (cut7_1_z_10s r 1 h10)
    (cut7_3_z_us r 1 7 h15)
    (cut7_9_z_us r 1 3 h13)
    (cut7_10_z_9p r 1 h18)
    (cut3_1_7_10s r h6)
    (cut3_7_z_us r 7 1 h14)
    (cut3_9_7_us r 3 h8)
    (cut3_10_7_9s r h5)
    (cut9_1_z_10p r 3)
    (cut9_7_z_up r 3 1 h17)
    (cut9_3_z_up r 3 7 h16)
    (cut9_10_z_up r 3 9)
    (cut10_1_z_up r 9 10)
    (cut10_7_z_up r 9 1)
    (cut10_3_z_up r 9 7)
    (cut10_9_z_up r 9 3)

theorem seed26111 (r : Model) : Yes (asgn r) (seeds 26111) :=
  moveClause r 26111 (sparseMask 0x5f00cd04c504ea080708560969098109ca0a370b1131f7321b321f322732633743374537b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7428 r) rfl
  let h6 := neg h (eq7374 r) rfl
  let h7 := neg h (eq7373 r) rfl
  let h8 := neg h (eq6749 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq630 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 1 7 3 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_3_10_7s r h7)
    (cut1_9_10_us r 3 h9)
    (cut1_10_z_9s r 10 h12)
    (cut7_1_z_10s r 1 h10)
    (cut7_3_z_us r 1 7 h15)
    (cut7_9_z_us r 1 3 h13)
    (cut7_10_z_9p r 1 h18)
    (cut3_1_7_10s r h6)
    (cut3_7_z_us r 7 1 h14)
    (cut3_9_7_us r 3 h8)
    (cut3_10_7_9s r h5)
    (cut9_1_z_10p r 3)
    (cut9_7_z_up r 3 1 h17)
    (cut9_3_z_up r 3 7 h16)
    (cut9_10_z_up r 3 9)
    (cut10_1_z_up r 9 10)
    (cut10_7_z_up r 9 1)
    (cut10_3_z_up r 9 7)
    (cut10_9_z_up r 9 3)

theorem seed26112 (r : Model) : Yes (asgn r) (seeds 26112) :=
  moveClause r 26112 (sparseMask 0x2af040d04c5052707df0807099109b509cd0a370b150b253151315532033207326532fb32fd37b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq520 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq6826 r) rfl
  let h8 := neg h (eq6825 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6703 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6614 r) rfl
  let h13 := neg h (eq6612 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1244 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 3 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 4 1 h18)
    (cut1_3_z_7s r 4 h13)
    (cut1_10_z_us r 4 3 h16)
    (cut1_4_z_10s r 4 h11)
    (cut7_1_z_us r 1 4 h20)
    (cut7_3_z_us r 1 7 h19)
    (cut7_10_z_us r 1 3 h14)
    (cut7_4_z_10s r 1 h7)
    (cut3_1_7_us r 4 h12)
    (cut3_7_z_us r 7 1 h17)
    (cut3_10_7_us r 3 h9)
    (cut3_4_7_10s r h6)
    (cut10_1_z_up r 3 4)
    (cut10_7_z_up r 3 1)
    (cut10_3_z_up r 3 7)
    (cut10_4_z_up r 3 10)
    (cut4_1_10_us r 4 h10)
    (cut4_7_10_us r 1 h8)
    (cut4_3_10_7s r h5)
    (cut4_10_z_us r 10 3 h15)

theorem seed26113 (r : Model) : Yes (asgn r) (seeds 26113) :=
  moveClause r 26113 (sparseMask 0x4b00cd02c004c504d608070848087908ec09cd09d00a370b1531af31b331c3322332653713371537bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7350 r) rfl
  let h7 := neg h (eq7349 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 7 3 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_8_us r 1 h12)
    (cut1_3_8_7s r h7)
    (cut1_10_8_us r 3 h10)
    (cut1_8_z_10s r 8 h9)
    (cut7_1_z_8s r 1 h11)
    (cut7_3_z_us r 1 7 h15)
    (cut7_10_z_us r 1 3 h13)
    (cut7_8_z_10p r 1 h19)
    (cut3_1_7_8s r h6)
    (cut3_7_z_us r 7 1 h14)
    (cut3_10_7_us r 3 h8)
    (cut3_8_7_10s r h5)
    (cut10_1_z_up r 3 8)
    (cut10_7_z_up r 3 1)
    (cut10_3_z_up r 3 7)
    (cut10_8_z_up r 3 10)
    (cut8_1_10_up r 8 h16)
    (cut8_7_10_up r 1 h18)
    (cut8_3_10_up r 7 h17)
    (cut8_10_z_up r 10 3 h20)

theorem seed26114 (r : Model) : Yes (asgn r) (seeds 26114) :=
  moveClause r 26114 (sparseMask 0x5500cd04c50807090f096609cd0a370b1531e731eb31f732273265372b372d37c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq7362 r) rfl
  let h7 := neg h (eq7361 r) rfl
  let h8 := neg h (eq6750 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1029 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 1 7 3 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_9_us r 1 h12)
    (cut1_3_9_7s r h7)
    (cut1_10_9_us r 3 h10)
    (cut1_9_z_10s r 9 h9)
    (cut7_1_z_9s r 1 h11)
    (cut7_3_z_us r 1 7 h15)
    (cut7_10_z_us r 1 3 h13)
    (cut7_9_z_10p r 1 h16)
    (cut3_1_7_9s r h6)
    (cut3_7_z_us r 7 1 h14)
    (cut3_10_7_us r 3 h8)
    (cut3_9_7_10s r h5)
    (cut10_1_z_up r 3 9)
    (cut10_7_z_up r 3 1)
    (cut10_3_z_up r 3 7)
    (cut10_9_z_up r 3 10)
    (cut9_1_10_up r 9)
    (cut9_7_10_up r 1)
    (cut9_3_10_up r 7)
    (cut9_10_z_up r 10 3)

theorem seed26115 (r : Model) : Yes (asgn r) (seeds 26115) :=
  moveClause r 26115 (sparseMask 0x1fd03bd051505c707f3081b0991099d09cd0a370ab30b33315b315f321b321f3297329932d137473749) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1435 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7376 r) rfl
  let h6 := neg h (eq7375 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6619 r) rfl
  let h13 := neg h (eq6617 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1232 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTest r.q 1 7 4 2 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_4_10_7s r h6)
    (cut1_2_10_us r 4 h9)
    (cut1_10_z_us r 10 2 h16)
    (cut7_1_z_10s r 1 h10)
    (cut7_4_z_us r 1 7 h19)
    (cut7_2_z_us r 1 4 h20)
    (cut7_10_z_us r 1 2 h14)
    (cut4_1_7_10s r h5)
    (cut4_7_z_us r 7 1 h17)
    (cut4_2_7_us r 4 h12)
    (cut4_10_7_us r 2 h7)
    (cut2_1_z_10s r 4 h8)
    (cut2_7_z_us r 4 1 h18)
    (cut2_4_z_7s r 4 h13)
    (cut2_10_z_us r 4 2 h15)
    (cut10_1_z_up r 2 10)
    (cut10_7_z_up r 2 1)
    (cut10_4_z_up r 2 7)
    (cut10_2_z_up r 2 4)

theorem seed26116 (r : Model) : Yes (asgn r) (seeds 26116) :=
  moveClause r 26116 (sparseMask 0x1fd04c5051505c70807081b099109a909cd0a370b150b4131fb31ff321b321f3255325732d137473749) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7376 r) rfl
  let h6 := neg h (eq7375 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 1 7 4 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_4_10_7s r h6)
    (cut1_3_10_us r 4 h13)
    (cut1_10_z_us r 10 3 h16)
    (cut7_1_z_10s r 1 h10)
    (cut7_4_z_us r 1 7 h19)
    (cut7_3_z_us r 1 4 h20)
    (cut7_10_z_us r 1 3 h14)
    (cut4_1_7_10s r h5)
    (cut4_7_z_us r 7 1 h17)
    (cut4_3_7_us r 4 h8)
    (cut4_10_7_us r 3 h7)
    (cut3_1_z_10s r 4 h12)
    (cut3_7_z_us r 4 1 h18)
    (cut3_4_z_7s r 4 h9)
    (cut3_10_z_us r 4 3 h15)
    (cut10_1_z_up r 3 10)
    (cut10_7_z_up r 3 1)
    (cut10_4_z_up r 3 7)
    (cut10_3_z_up r 3 4)

theorem seed26117 (r : Model) : Yes (asgn r) (seeds 26117) :=
  moveClause r 26117 (sparseMask 0x5f010704c505c70807081b099109a909cd0a370b150b4131fb31ff321b321f3255325732d137473749) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq1442 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7376 r) rfl
  let h6 := neg h (eq7375 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6743 r) rfl
  let h9 := neg h (eq6742 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6699 r) rfl
  let h13 := neg h (eq6697 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1029 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 1 7 4 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_4_10_7s r h6)
    (cut1_3_10_us r 4 h13)
    (cut1_10_z_us r 10 3 h16)
    (cut7_1_z_10s r 1 h10)
    (cut7_4_z_us r 1 7 h19)
    (cut7_3_z_us r 1 4 h20)
    (cut7_10_z_us r 1 3 h14)
    (cut4_1_7_10s r h5)
    (cut4_7_z_us r 7 1 h17)
    (cut4_3_7_us r 4 h8)
    (cut4_10_7_us r 3 h7)
    (cut3_1_z_10s r 4 h12)
    (cut3_7_z_us r 4 1 h18)
    (cut3_4_z_7s r 4 h9)
    (cut3_10_z_us r 4 3 h15)
    (cut10_1_z_up r 3 10)
    (cut10_7_z_up r 3 1)
    (cut10_4_z_up r 3 7)
    (cut10_3_z_up r 3 4)

theorem seed26118 (r : Model) : Yes (asgn r) (seeds 26118) :=
  moveClause r 26118 (sparseMask 0x1f702d4051505c705ec06af06d0081b082d085608fd095709690a370b4d310131d731db31e731eb32c532c735db372f3731) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7364 r) rfl
  let h6 := neg h (eq7363 r) rfl
  let h7 := neg h (eq7193 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1197 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 4 5 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h11)
    (cut1_4_9_7s r h6)
    (cut1_5_9_us r 4 h13)
    (cut1_9_z_5s r 9 h14)
    (cut7_1_z_9s r 1 h10)
    (cut7_4_z_us r 1 7 h20)
    (cut7_5_z_us r 1 4 h19)
    (cut7_9_z_us r 1 5 h15)
    (cut4_1_7_9s r h5)
    (cut4_7_z_us r 7 1 h18)
    (cut4_5_7_us r 4 h9)
    (cut4_9_7_5s r h7)
    (cut5_1_z_9s r 4 h12)
    (cut5_7_z_us r 4 1 h17)
    (cut5_4_z_7s r 4 h8)
    (cut5_9_z_us r 4 5 h16)
    (cut9_1_z_up r 5 9 h21)
    (cut9_7_z_up r 5 1 h24)
    (cut9_4_z_up r 5 7 h22)
    (cut9_5_z_up r 5 4 h23)

theorem seed26119 (r : Model) : Yes (asgn r) (seeds 26119) :=
  moveClause r 26119 (sparseMask 0x1fd051505c706af081b082d097109bf09cd0a370b4d310b320b320f321b321f32c532c735dd37473749) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1448 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7376 r) rfl
  let h6 := neg h (eq7375 r) rfl
  let h7 := neg h (eq7194 r) rfl
  let h8 := neg h (eq6799 r) rfl
  let h9 := neg h (eq6798 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1249 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 1 7 4 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_4_10_7s r h6)
    (cut1_5_10_us r 4 h13)
    (cut1_10_z_5s r 10 h14)
    (cut7_1_z_10s r 1 h10)
    (cut7_4_z_us r 1 7 h20)
    (cut7_5_z_us r 1 4 h19)
    (cut7_10_z_us r 1 5 h15)
    (cut4_1_7_10s r h5)
    (cut4_7_z_us r 7 1 h18)
    (cut4_5_7_us r 4 h9)
    (cut4_10_7_5s r h7)
    (cut5_1_z_10s r 4 h12)
    (cut5_7_z_us r 4 1 h17)
    (cut5_4_z_7s r 4 h8)
    (cut5_10_z_us r 4 5 h16)
    (cut10_1_z_up r 5 10)
    (cut10_7_z_up r 5 1)
    (cut10_4_z_up r 5 7)
    (cut10_5_z_up r 5 4)

theorem seed26120 (r : Model) : Yes (asgn r) (seeds 26120) :=
  moveClause r 26120 (sparseMask 0x1f102c3051505c705db07810791081b083d084b086908e308ef0a370b59313731a731ab31af31b332c932cb36d337173719) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7352 r) rfl
  let h6 := neg h (eq7351 r) rfl
  let h7 := neg h (eq7317 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq741 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 7 4 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_8_us r 1 h11)
    (cut1_4_8_7s r h6)
    (cut1_6_8_us r 4 h13)
    (cut1_8_z_6s r 8 h14)
    (cut7_1_z_8s r 1 h10)
    (cut7_4_z_us r 1 7 h23)
    (cut7_6_z_us r 1 4 h21)
    (cut7_8_z_us r 1 6 h15)
    (cut4_1_7_8s r h5)
    (cut4_7_z_us r 7 1 h19)
    (cut4_6_7_us r 4 h9)
    (cut4_8_7_6s r h7)
    (cut6_1_z_8s r 4 h12)
    (cut6_7_z_us r 4 1 h18)
    (cut6_4_z_7s r 4 h8)
    (cut6_8_z_us r 4 6 h16)
    (cut8_1_z_us r 6 8 h24)
    (cut8_7_z_us r 6 1 h17)
    (cut8_4_z_us r 6 7 h22)
    (cut8_6_z_us r 6 4 h20)

theorem seed26121 (r : Model) : Yes (asgn r) (seeds 26121) :=
  moveClause r 26121 (sparseMask 0x1f702d4051505c705ec0781079e081b083d08560901096109690a370b59314131df31e331e731eb32c932cb36d5372f3731) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7364 r) rfl
  let h6 := neg h (eq7363 r) rfl
  let h7 := neg h (eq7318 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 4 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h11)
    (cut1_4_9_7s r h6)
    (cut1_6_9_us r 4 h13)
    (cut1_9_z_6s r 9 h14)
    (cut7_1_z_9s r 1 h10)
    (cut7_4_z_us r 1 7 h20)
    (cut7_6_z_us r 1 4 h19)
    (cut7_9_z_us r 1 6 h15)
    (cut4_1_7_9s r h5)
    (cut4_7_z_us r 7 1 h18)
    (cut4_6_7_us r 4 h9)
    (cut4_9_7_6s r h7)
    (cut6_1_z_9s r 4 h12)
    (cut6_7_z_us r 4 1 h17)
    (cut6_4_z_7s r 4 h8)
    (cut6_9_z_us r 4 6 h16)
    (cut9_1_z_up r 6 9 h21)
    (cut9_7_z_up r 6 1 h24)
    (cut9_4_z_up r 6 7 h22)
    (cut9_6_z_up r 6 4 h23)

theorem seed26122 (r : Model) : Yes (asgn r) (seeds 26122) :=
  moveClause r 26122 (sparseMask 0x1fd051505c70781081b083d097509c709cd0a370b59314b32133217321b321f32c932cb36d737473749) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1454 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7376 r) rfl
  let h6 := neg h (eq7375 r) rfl
  let h7 := neg h (eq7319 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6711 r) rfl
  let h13 := neg h (eq6709 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  fiveTest r.q 1 7 4 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_4_10_7s r h6)
    (cut1_6_10_us r 4 h13)
    (cut1_10_z_6s r 10 h14)
    (cut7_1_z_10s r 1 h10)
    (cut7_4_z_us r 1 7 h20)
    (cut7_6_z_us r 1 4 h19)
    (cut7_10_z_us r 1 6 h15)
    (cut4_1_7_10s r h5)
    (cut4_7_z_us r 7 1 h18)
    (cut4_6_7_us r 4 h9)
    (cut4_10_7_6s r h7)
    (cut6_1_z_10s r 4 h12)
    (cut6_7_z_us r 4 1 h17)
    (cut6_4_z_7s r 4 h8)
    (cut6_10_z_us r 4 6 h16)
    (cut10_1_z_up r 6 10)
    (cut10_7_z_up r 6 1)
    (cut10_4_z_up r 6 7)
    (cut10_6_z_up r 6 4)

theorem seed26123 (r : Model) : Yes (asgn r) (seeds 26123) :=
  moveClause r 26123 (sparseMask 0x2af02c3041304d9051505c705db07df081b084b088f08b308ef0a370ac30b6b3159315d318f31933277327932cd37933795) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7414 r) rfl
  let h6 := neg h (eq7413 r) rfl
  let h7 := neg h (eq6802 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6645 r) rfl
  let h11 := neg h (eq6643 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 4 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h19)
    (cut1_4_z_7s r 3 h13)
    (cut1_8_z_us r 3 4 h16)
    (cut1_3_z_8s r 3 h11)
    (cut7_1_z_us r 1 3 h24)
    (cut7_4_z_us r 1 7 h21)
    (cut7_8_z_us r 1 4 h14)
    (cut7_3_z_8s r 1 h8)
    (cut4_1_7_us r 3 h12)
    (cut4_7_z_us r 7 1 h18)
    (cut4_8_7_us r 4 h7)
    (cut4_3_7_8s r h5)
    (cut8_1_z_us r 4 3 h23)
    (cut8_7_z_us r 4 1 h17)
    (cut8_4_z_us r 4 7 h20)
    (cut8_3_z_us r 4 8 h22)
    (cut3_1_8_us r 3 h10)
    (cut3_7_8_us r 1 h9)
    (cut3_4_8_7s r h6)
    (cut3_8_z_us r 8 4 h15)

theorem seed26124 (r : Model) : Yes (asgn r) (seeds 26124) :=
  moveClause r 26124 (sparseMask 0x1e502af02c3051505c705db06f30791081b084b08e308ef0a370b6b312d313731a731ab32cd33eb33ed35ff360137c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq7212 r) rfl
  let h8 := neg h (eq7211 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6802 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1039 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq751 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 4 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_6_us r 1 h15)
    (cut1_4_6_7s r h8)
    (cut1_8_6_us r 4 h14)
    (cut1_6_z_8s r 6 h13)
    (cut7_1_z_us r 1 6 h24)
    (cut7_4_z_us r 1 7 h22)
    (cut7_8_z_us r 1 4 h16)
    (cut7_6_z_8s r 1 h9)
    (cut4_1_7_6s r h7)
    (cut4_7_z_us r 7 1 h19)
    (cut4_8_7_us r 4 h11)
    (cut4_6_7_8s r h6)
    (cut8_1_z_us r 4 6 h23)
    (cut8_7_z_us r 4 1 h18)
    (cut8_4_z_us r 4 7 h21)
    (cut8_6_z_us r 4 8 h20)
    (cut6_1_8_us r 6 h12)
    (cut6_7_8_us r 1 h10)
    (cut6_4_8_7s r h5)
    (cut6_8_z_us r 8 4 h17)

theorem seed26125 (r : Model) : Yes (asgn r) (seeds 26125) :=
  moveClause r 26125 (sparseMask 0x1fd02c0051505c705db081b084b08ef097d09cc09d00a370b6b31c3321b321f322332cd3747374937cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1463 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7442 r) rfl
  let h6 := neg h (eq7376 r) rfl
  let h7 := neg h (eq7375 r) rfl
  let h8 := neg h (eq6802 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq751 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 4 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_4_10_7s r h7)
    (cut1_8_10_us r 4 h9)
    (cut1_10_z_8s r 10 h12)
    (cut7_1_z_10s r 1 h10)
    (cut7_4_z_us r 1 7 h17)
    (cut7_8_z_us r 1 4 h13)
    (cut7_10_z_8p r 1 h19)
    (cut4_1_7_10s r h6)
    (cut4_7_z_us r 7 1 h15)
    (cut4_8_7_us r 4 h8)
    (cut4_10_7_8s r h5)
    (cut8_1_z_10p r 4 h18)
    (cut8_7_z_us r 4 1 h14)
    (cut8_4_z_us r 4 7 h16)
    (cut8_10_z_up r 4 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_7_z_up r 8 1)
    (cut10_4_z_up r 8 7)
    (cut10_8_z_up r 8 4)

theorem seed26126 (r : Model) : Yes (asgn r) (seeds 26126) :=
  moveClause r 26126 (sparseMask 0x2af041f051505c707df081b099109a909cd0a370ac30b753159315d31fb31ff32a732a932d137b337b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7430 r) rfl
  let h6 := neg h (eq7429 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6699 r) rfl
  let h11 := neg h (eq6697 r) rfl
  let h12 := neg h (eq6618 r) rfl
  let h13 := neg h (eq6616 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1238 r) rfl
  let h16 := neg h (eq1226 r) rfl
  let h17 := neg h (eq1039 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 4 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h18)
    (cut1_4_z_7s r 3 h13)
    (cut1_10_z_us r 3 4 h16)
    (cut1_3_z_10s r 3 h11)
    (cut7_1_z_us r 1 3 h20)
    (cut7_4_z_us r 1 7 h19)
    (cut7_10_z_us r 1 4 h14)
    (cut7_3_z_10s r 1 h8)
    (cut4_1_7_us r 3 h12)
    (cut4_7_z_us r 7 1 h17)
    (cut4_10_7_us r 4 h7)
    (cut4_3_7_10s r h5)
    (cut10_1_z_up r 4 3)
    (cut10_7_z_up r 4 1)
    (cut10_4_z_up r 4 7)
    (cut10_3_z_up r 4 10)
    (cut3_1_10_us r 3 h10)
    (cut3_7_10_us r 1 h9)
    (cut3_4_10_7s r h6)
    (cut3_10_z_us r 10 4 h15)

theorem seed26127 (r : Model) : Yes (asgn r) (seeds 26127) :=
  moveClause r 26127 (sparseMask 0x1df02af051505c70621081b09bf09cd0a370b7530ed310b320b320f32d13391339334fb34fd37db37dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7450 r) rfl
  let h6 := neg h (eq7449 r) rfl
  let h7 := neg h (eq7082 r) rfl
  let h8 := neg h (eq7081 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6577 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 4 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_5_us r 1 h15)
    (cut1_4_5_7s r h8)
    (cut1_10_5_us r 4 h14)
    (cut1_5_z_10s r 5 h13)
    (cut7_1_z_us r 1 5 h20)
    (cut7_4_z_us r 1 7 h19)
    (cut7_10_z_us r 1 4 h16)
    (cut7_5_z_10s r 1 h9)
    (cut4_1_7_5s r h7)
    (cut4_7_z_us r 7 1 h18)
    (cut4_10_7_us r 4 h11)
    (cut4_5_7_10s r h6)
    (cut10_1_z_up r 4 5)
    (cut10_7_z_up r 4 1)
    (cut10_4_z_up r 4 7)
    (cut10_5_z_up r 4 10)
    (cut5_1_10_us r 5 h12)
    (cut5_7_10_us r 1 h10)
    (cut5_4_10_7s r h5)
    (cut5_10_z_us r 10 4 h17)

theorem seed26128 (r : Model) : Yes (asgn r) (seeds 26128) :=
  moveClause r 26128 (sparseMask 0x1f102c0051505c705d8081b0848087908ec09cd09d00a370b7531af31b331c3322332d13717371937e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq7352 r) rfl
  let h7 := neg h (eq7351 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6669 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 4 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_8_us r 1 h12)
    (cut1_4_8_7s r h7)
    (cut1_10_8_us r 4 h10)
    (cut1_8_z_10s r 8 h9)
    (cut7_1_z_8s r 1 h11)
    (cut7_4_z_us r 1 7 h15)
    (cut7_10_z_us r 1 4 h13)
    (cut7_8_z_10p r 1 h19)
    (cut4_1_7_8s r h6)
    (cut4_7_z_us r 7 1 h14)
    (cut4_10_7_us r 4 h8)
    (cut4_8_7_10s r h5)
    (cut10_1_z_up r 4 8)
    (cut10_7_z_up r 4 1)
    (cut10_4_z_up r 4 7)
    (cut10_8_z_up r 4 10)
    (cut8_1_10_up r 8 h16)
    (cut8_7_10_up r 1 h18)
    (cut8_4_10_up r 7 h17)
    (cut8_10_z_up r 10 4 h20)

theorem seed26129 (r : Model) : Yes (asgn r) (seeds 26129) :=
  moveClause r 26129 (sparseMask 0x1f7051505c7081b090f096609cd0a370b7531e731eb31f7322732d1372f373137e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq652 r) rfl
  let h3 := neg h (eq1468 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7454 r) rfl
  let h6 := neg h (eq7364 r) rfl
  let h7 := neg h (eq7363 r) rfl
  let h8 := neg h (eq6804 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6695 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1039 r) rfl
  let h15 := neg h (eq741 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 1 7 4 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_9_us r 1 h12)
    (cut1_4_9_7s r h7)
    (cut1_10_9_us r 4 h10)
    (cut1_9_z_10s r 9 h9)
    (cut7_1_z_9s r 1 h11)
    (cut7_4_z_us r 1 7 h15)
    (cut7_10_z_us r 1 4 h13)
    (cut7_9_z_10p r 1 h16)
    (cut4_1_7_9s r h6)
    (cut4_7_z_us r 7 1 h14)
    (cut4_10_7_us r 4 h8)
    (cut4_9_7_10s r h5)
    (cut10_1_z_up r 4 9)
    (cut10_7_z_up r 4 1)
    (cut10_4_z_up r 4 7)
    (cut10_9_z_up r 4 10)
    (cut9_1_10_up r 9)
    (cut9_7_10_up r 1)
    (cut9_4_10_up r 7)
    (cut9_10_z_up r 10 4)

theorem seed26130 (r : Model) : Yes (asgn r) (seeds 26130) :=
  moveClause r 26130 (sparseMask 0x1f102c302f303bd03d1060f06af06c1082d084b088f08ef0a370aa930ef30f93163316731af31b3335735073509371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq379 r) rfl
  let h4 := neg h (eq1366 r) rfl
  let h5 := neg h (eq7354 r) rfl
  let h6 := neg h (eq7353 r) rfl
  let h7 := neg h (eq7088 r) rfl
  let h8 := neg h (eq7087 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTest r.q 1 7 5 2 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_8_us r 1 h11)
    (cut1_5_8_7s r h6)
    (cut1_2_8_5s r h8)
    (cut1_8_z_us r 8 2 h17)
    (cut7_1_z_8s r 1 h10)
    (cut7_5_z_us r 1 7 h21)
    (cut7_2_z_us r 1 5 h23)
    (cut7_8_z_us r 1 2 h16)
    (cut5_1_7_8s r h5)
    (cut5_7_z_us r 7 1 h19)
    (cut5_2_7_us r 5 h12)
    (cut5_8_7_us r 2 h9)
    (cut2_1_5_8s r h7)
    (cut2_7_5_us r 1 h15)
    (cut2_5_z_7s r 5 h13)
    (cut2_8_5_us r 2 h14)
    (cut8_1_z_us r 2 8 h24)
    (cut8_7_z_us r 2 1 h18)
    (cut8_5_z_us r 2 7 h20)
    (cut8_2_z_us r 2 5 h22)

theorem seed26131 (r : Model) : Yes (asgn r) (seeds 26131) :=
  moveClause r 26131 (sparseMask 0x1fd040104c5060f06af082d099109cd0a370b15321b321f3235323b3259325b335f35333535374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq514 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq7110 r) rfl
  let h8 := neg h (eq7109 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6745 r) rfl
  let h11 := neg h (eq6744 r) rfl
  let h12 := neg h (eq6729 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq6715 r) rfl
  let h15 := neg h (eq6713 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTest r.q 1 7 5 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h15)
    (cut1_5_10_7s r h6)
    (cut1_3_10_5s r h8)
    (cut1_10_z_us r 10 3 h17)
    (cut7_1_z_10s r 1 h14)
    (cut7_5_z_us r 1 7 h19)
    (cut7_3_z_us r 1 5 h20)
    (cut7_10_z_us r 1 3 h16)
    (cut5_1_7_10s r h5)
    (cut5_7_z_us r 7 1 h18)
    (cut5_3_7_us r 5 h10)
    (cut5_10_7_us r 3 h9)
    (cut3_1_5_10s r h7)
    (cut3_7_5_us r 1 h13)
    (cut3_5_z_7s r 5 h11)
    (cut3_10_5_us r 3 h12)
    (cut10_1_z_up r 3 10)
    (cut10_7_z_up r 3 1)
    (cut10_5_z_up r 3 7)
    (cut10_3_z_up r 3 5)

theorem seed26132 (r : Model) : Yes (asgn r) (seeds 26132) :=
  moveClause r 26132 (sparseMask 0x29902af02f903a703bd060f06af06e7078107df082d083d0a370a5f30e330e5312f31613165323d323f3351335336573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6622 r) rfl
  let h12 := neg h (eq6620 r) rfl
  let h13 := neg h (eq6595 r) rfl
  let h14 := neg h (eq6558 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq480 r) rfl
  let h22 := neg h (eq469 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 7 5 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 2 1 h18)
    (cut1_5_z_7s r 2 h12)
    (cut1_6_z_5s r 2 h15)
    (cut1_2_z_6s r 2 h10)
    (cut7_1_z_us r 1 2 h23)
    (cut7_5_z_us r 1 7 h20)
    (cut7_6_z_us r 1 5 h19)
    (cut7_2_z_us r 1 6 h21)
    (cut5_1_7_us r 2 h11)
    (cut5_7_z_us r 7 1 h17)
    (cut5_6_7_us r 5 h8)
    (cut5_2_7_6s r h5)
    (cut6_1_z_us r 5 2 h24)
    (cut6_7_z_us r 5 1 h16)
    (cut6_5_z_7s r 5 h7)
    (cut6_2_z_us r 5 6 h22)
    (cut2_1_6_us r 2 h9)
    (cut2_7_6_us r 1 h13)
    (cut2_5_6_7s r h6)
    (cut2_6_z_5s r 6 h14)

theorem seed26133 (r : Model) : Yes (asgn r) (seeds 26133) :=
  moveClause r 26133 (sparseMask 0x29902af040704af04c5060f06af06e7078107df082d083d0a370ac330e331113115316131653233324933513353369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq517 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq6869 r) rfl
  let h8 := neg h (eq6868 r) rfl
  let h9 := neg h (eq6736 r) rfl
  let h10 := neg h (eq6725 r) rfl
  let h11 := neg h (eq6622 r) rfl
  let h12 := neg h (eq6620 r) rfl
  let h13 := neg h (eq6582 r) rfl
  let h14 := neg h (eq6580 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq601 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTest r.q 1 7 5 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h18)
    (cut1_5_z_7s r 3 h12)
    (cut1_6_z_5s r 3 h15)
    (cut1_3_z_6s r 3 h14)
    (cut7_1_z_us r 1 3 h23)
    (cut7_5_z_us r 1 7 h20)
    (cut7_6_z_us r 1 5 h19)
    (cut7_3_z_us r 1 6 h21)
    (cut5_1_7_us r 3 h11)
    (cut5_7_z_us r 7 1 h17)
    (cut5_6_7_us r 5 h8)
    (cut5_3_7_6s r h5)
    (cut6_1_z_us r 5 3 h24)
    (cut6_7_z_us r 5 1 h16)
    (cut6_5_z_7s r 5 h7)
    (cut6_3_z_us r 5 6 h22)
    (cut3_1_6_us r 3 h13)
    (cut3_7_6_us r 1 h9)
    (cut3_5_6_7s r h6)
    (cut3_6_z_5s r 6 h10)

theorem seed26134 (r : Model) : Yes (asgn r) (seeds 26134) :=
  moveClause r 26134 (sparseMask 0x55013502d406af06d006e70781079e082d083d08560901096109690a37314131e331e731eb33513353352736f937333735) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq156 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7366 r) rfl
  let h6 := neg h (eq7365 r) rfl
  let h7 := neg h (eq7336 r) rfl
  let h8 := neg h (eq7103 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6689 r) rfl
  let h12 := neg h (eq6687 r) rfl
  let h13 := neg h (eq6685 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 7 5 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h12)
    (cut1_5_9_7s r h6)
    (cut1_6_9_5s r h8)
    (cut1_9_z_6s r 9 h14)
    (cut7_1_z_9s r 1 h11)
    (cut7_5_z_us r 1 7 h20)
    (cut7_6_z_us r 1 5 h19)
    (cut7_9_z_us r 1 6 h15)
    (cut5_1_7_9s r h5)
    (cut5_7_z_us r 7 1 h18)
    (cut5_6_7_us r 5 h10)
    (cut5_9_7_6s r h7)
    (cut6_1_z_9s r 5 h13)
    (cut6_7_z_us r 5 1 h17)
    (cut6_5_z_7s r 5 h9)
    (cut6_9_z_us r 5 6 h16)
    (cut9_1_z_up r 6 9 h21)
    (cut9_7_z_up r 6 1 h24)
    (cut9_5_z_up r 6 7 h22)
    (cut9_6_z_up r 6 5 h23)

theorem seed26135 (r : Model) : Yes (asgn r) (seeds 26135) :=
  moveClause r 26135 (sparseMask 0x1fd060f06af06e70781082d083d097509c709cd0a37314b3217321b321f33513353353b36fb374b374d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq885 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7378 r) rfl
  let h6 := neg h (eq7377 r) rfl
  let h7 := neg h (eq7337 r) rfl
  let h8 := neg h (eq7113 r) rfl
  let h9 := neg h (eq6869 r) rfl
  let h10 := neg h (eq6868 r) rfl
  let h11 := neg h (eq6715 r) rfl
  let h12 := neg h (eq6713 r) rfl
  let h13 := neg h (eq6711 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTest r.q 1 7 5 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h12)
    (cut1_5_10_7s r h6)
    (cut1_6_10_5s r h8)
    (cut1_10_z_6s r 10 h14)
    (cut7_1_z_10s r 1 h11)
    (cut7_5_z_us r 1 7 h20)
    (cut7_6_z_us r 1 5 h19)
    (cut7_10_z_us r 1 6 h15)
    (cut5_1_7_10s r h5)
    (cut5_7_z_us r 7 1 h18)
    (cut5_6_7_us r 5 h10)
    (cut5_10_7_6s r h7)
    (cut6_1_z_10s r 5 h13)
    (cut6_7_z_us r 5 1 h17)
    (cut6_5_z_7s r 5 h9)
    (cut6_10_z_us r 5 6 h16)
    (cut10_1_z_up r 6 10)
    (cut10_7_z_up r 6 1)
    (cut10_5_z_up r 6 7)
    (cut10_6_z_up r 6 5)

theorem seed26136 (r : Model) : Yes (asgn r) (seeds 26136) :=
  moveClause r 26136 (sparseMask 0x2af02c3030503d1060f06af06c107df082d084b086508ef0a370a5f30f730f93161316531b131b5326732693357375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7388 r) rfl
  let h6 := neg h (eq7387 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq6567 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 5 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 2 1 h19)
    (cut1_5_z_7s r 2 h13)
    (cut1_8_z_5s r 2 h15)
    (cut1_2_z_8s r 2 h9)
    (cut7_1_z_us r 1 2 h24)
    (cut7_5_z_us r 1 7 h21)
    (cut7_8_z_us r 1 5 h16)
    (cut7_2_z_8s r 1 h10)
    (cut5_1_7_us r 2 h12)
    (cut5_7_z_us r 7 1 h18)
    (cut5_8_7_us r 5 h7)
    (cut5_2_7_8s r h5)
    (cut8_1_z_us r 5 2 h23)
    (cut8_7_z_us r 5 1 h17)
    (cut8_5_z_us r 5 7 h20)
    (cut8_2_z_us r 5 8 h22)
    (cut2_1_8_us r 2 h8)
    (cut2_7_8_us r 1 h11)
    (cut2_5_8_7s r h6)
    (cut2_8_z_5s r 8 h14)

theorem seed26137 (r : Model) : Yes (asgn r) (seeds 26137) :=
  moveClause r 26137 (sparseMask 0x2af02c3051b05db060f06af06c107df082d084b086508ef0a370b2530f7316131653197319b32b332db32dd335737c337c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7438 r) rfl
  let h6 := neg h (eq7437 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6789 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq6622 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq6567 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 5 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 4 1 h19)
    (cut1_5_z_7s r 4 h14)
    (cut1_8_z_5s r 4 h15)
    (cut1_4_z_8s r 4 h12)
    (cut7_1_z_us r 1 4 h24)
    (cut7_5_z_us r 1 7 h21)
    (cut7_8_z_us r 1 5 h16)
    (cut7_4_z_8s r 1 h8)
    (cut5_1_7_us r 4 h13)
    (cut5_7_z_us r 7 1 h18)
    (cut5_8_7_us r 5 h7)
    (cut5_4_7_8s r h5)
    (cut8_1_z_us r 5 4 h23)
    (cut8_7_z_us r 5 1 h17)
    (cut8_5_z_us r 5 7 h20)
    (cut8_4_z_us r 5 8 h22)
    (cut4_1_8_us r 4 h11)
    (cut4_7_8_us r 1 h9)
    (cut4_5_8_7s r h6)
    (cut4_8_z_5s r 8 h10)

theorem seed26138 (r : Model) : Yes (asgn r) (seeds 26138) :=
  moveClause r 26138 (sparseMask 0x1e502af02c3060f06af06c106f30791082d084b086508e308ef0a37312d31a731ab335733eb33ed34ed3603360537e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq7214 r) rfl
  let h8 := neg h (eq7213 r) rfl
  let h9 := neg h (eq7074 r) rfl
  let h10 := neg h (eq6946 r) rfl
  let h11 := neg h (eq6945 r) rfl
  let h12 := neg h (eq6871 r) rfl
  let h13 := neg h (eq6657 r) rfl
  let h14 := neg h (eq6655 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1139 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1048 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 5 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_6_us r 1 h15)
    (cut1_5_6_7s r h8)
    (cut1_8_6_5s r h9)
    (cut1_6_z_8s r 6 h14)
    (cut7_1_z_us r 1 6 h24)
    (cut7_5_z_us r 1 7 h22)
    (cut7_8_z_us r 1 5 h16)
    (cut7_6_z_8s r 1 h10)
    (cut5_1_7_6s r h7)
    (cut5_7_z_us r 7 1 h19)
    (cut5_8_7_us r 5 h12)
    (cut5_6_7_8s r h6)
    (cut8_1_z_us r 5 6 h23)
    (cut8_7_z_us r 5 1 h18)
    (cut8_5_z_us r 5 7 h21)
    (cut8_6_z_us r 5 8 h20)
    (cut6_1_8_us r 6 h13)
    (cut6_7_8_us r 1 h11)
    (cut6_5_8_7s r h5)
    (cut6_8_z_us r 8 5 h17)

theorem seed26139 (r : Model) : Yes (asgn r) (seeds 26139) :=
  moveClause r 26139 (sparseMask 0x1fd02c0060f06af06c1082d084b086508ef097d09cc09d00a3731c3321b321f3357353f374b374d37ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1076 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7378 r) rfl
  let h7 := neg h (eq7377 r) rfl
  let h8 := neg h (eq7115 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1048 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := pos h (eq353 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 5 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_5_10_7s r h7)
    (cut1_8_10_5s r h8)
    (cut1_10_z_8s r 10 h12)
    (cut7_1_z_10s r 1 h10)
    (cut7_5_z_us r 1 7 h17)
    (cut7_8_z_us r 1 5 h13)
    (cut7_10_z_8p r 1 h19)
    (cut5_1_7_10s r h6)
    (cut5_7_z_us r 7 1 h15)
    (cut5_8_7_us r 5 h9)
    (cut5_10_7_8s r h5)
    (cut8_1_z_10p r 5 h18)
    (cut8_7_z_us r 5 1 h14)
    (cut8_5_z_us r 5 7 h16)
    (cut8_10_z_up r 5 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_7_z_up r 8 1)
    (cut10_5_z_up r 8 7)
    (cut10_8_z_up r 8 5)

theorem seed26140 (r : Model) : Yes (asgn r) (seeds 26140) :=
  moveClause r 26140 (sparseMask 0x1e502af02d4060f06af06d006f9079e082d085608fd096109690a37312d31df31e3335b33f933fb34ef3603360537ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq7214 r) rfl
  let h8 := neg h (eq7213 r) rfl
  let h9 := neg h (eq7075 r) rfl
  let h10 := neg h (eq6953 r) rfl
  let h11 := neg h (eq6952 r) rfl
  let h12 := neg h (eq6873 r) rfl
  let h13 := neg h (eq6685 r) rfl
  let h14 := neg h (eq6683 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 5 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_6_us r 1 h15)
    (cut1_5_6_7s r h8)
    (cut1_9_6_5s r h9)
    (cut1_6_z_9s r 6 h14)
    (cut7_1_z_us r 1 6 h20)
    (cut7_5_z_us r 1 7 h19)
    (cut7_9_z_us r 1 5 h16)
    (cut7_6_z_9s r 1 h10)
    (cut5_1_7_6s r h7)
    (cut5_7_z_us r 7 1 h18)
    (cut5_9_7_us r 5 h12)
    (cut5_6_7_9s r h6)
    (cut9_1_z_up r 5 6 h21)
    (cut9_7_z_up r 5 1 h24)
    (cut9_5_z_up r 5 7 h22)
    (cut9_6_z_up r 5 9 h23)
    (cut6_1_9_us r 6 h13)
    (cut6_7_9_us r 1 h11)
    (cut6_5_9_7s r h5)
    (cut6_9_z_us r 9 5 h17)

theorem seed26141 (r : Model) : Yes (asgn r) (seeds 26141) :=
  moveClause r 26141 (sparseMask 0x1fd060f06af06d0082d085608fd0969098109ca0a3731f7321b321f335b3541374b374d37f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1152 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7462 r) rfl
  let h6 := neg h (eq7378 r) rfl
  let h7 := neg h (eq7377 r) rfl
  let h8 := neg h (eq7116 r) rfl
  let h9 := neg h (eq6873 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 7 5 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_5_10_7s r h7)
    (cut1_9_10_5s r h8)
    (cut1_10_z_9s r 10 h12)
    (cut7_1_z_10s r 1 h10)
    (cut7_5_z_us r 1 7 h15)
    (cut7_9_z_us r 1 5 h13)
    (cut7_10_z_9p r 1 h18)
    (cut5_1_7_10s r h6)
    (cut5_7_z_us r 7 1 h14)
    (cut5_9_7_us r 5 h9)
    (cut5_10_7_9s r h5)
    (cut9_1_z_10p r 5)
    (cut9_7_z_up r 5 1 h17)
    (cut9_5_z_up r 5 7 h16)
    (cut9_10_z_up r 5 9)
    (cut10_1_z_up r 9 10)
    (cut10_7_z_up r 9 1)
    (cut10_5_z_up r 9 7)
    (cut10_9_z_up r 9 5)

theorem seed26142 (r : Model) : Yes (asgn r) (seeds 26142) :=
  moveClause r 26142 (sparseMask 0x2af041f060f06af07df082d097109cd0a370ac3310b3161316531fb31ff323b32a732a9335f37b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq6875 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6729 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6622 r) rfl
  let h14 := neg h (eq6620 r) rfl
  let h15 := neg h (eq6577 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 5 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h18)
    (cut1_5_z_7s r 3 h14)
    (cut1_10_z_5s r 3 h15)
    (cut1_3_z_10s r 3 h12)
    (cut7_1_z_us r 1 3 h20)
    (cut7_5_z_us r 1 7 h19)
    (cut7_10_z_us r 1 5 h16)
    (cut7_3_z_10s r 1 h8)
    (cut5_1_7_us r 3 h13)
    (cut5_7_z_us r 7 1 h17)
    (cut5_10_7_us r 5 h7)
    (cut5_3_7_10s r h5)
    (cut10_1_z_up r 5 3)
    (cut10_7_z_up r 5 1)
    (cut10_5_z_up r 5 7)
    (cut10_3_z_up r 5 10)
    (cut3_1_10_us r 3 h11)
    (cut3_7_10_us r 1 h9)
    (cut3_5_10_7s r h6)
    (cut3_10_z_5s r 10 h10)

theorem seed26143 (r : Model) : Yes (asgn r) (seeds 26143) :=
  moveClause r 26143 (sparseMask 0x1e502af060f06af06ff082d097109c709cd0a37312d32133217335f3407340934f13603360537f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7214 r) rfl
  let h8 := neg h (eq7213 r) rfl
  let h9 := neg h (eq7076 r) rfl
  let h10 := neg h (eq6960 r) rfl
  let h11 := neg h (eq6959 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq6711 r) rfl
  let h14 := neg h (eq6709 r) rfl
  let h15 := neg h (eq6594 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1253 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 5 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_6_us r 1 h15)
    (cut1_5_6_7s r h8)
    (cut1_10_6_5s r h9)
    (cut1_6_z_10s r 6 h14)
    (cut7_1_z_us r 1 6 h20)
    (cut7_5_z_us r 1 7 h19)
    (cut7_10_z_us r 1 5 h16)
    (cut7_6_z_10s r 1 h10)
    (cut5_1_7_6s r h7)
    (cut5_7_z_us r 7 1 h18)
    (cut5_10_7_us r 5 h12)
    (cut5_6_7_10s r h6)
    (cut10_1_z_up r 5 6)
    (cut10_7_z_up r 5 1)
    (cut10_5_z_up r 5 7)
    (cut10_6_z_up r 5 10)
    (cut6_1_10_us r 6 h13)
    (cut6_7_10_us r 1 h11)
    (cut6_5_10_7s r h5)
    (cut6_10_z_us r 10 5 h17)

theorem seed26144 (r : Model) : Yes (asgn r) (seeds 26144) :=
  moveClause r 26144 (sparseMask 0x1f102c0060f06af06be082d0848087908ec097109cd09d00a3731af31b33223335f3519371b371d37fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq777 r) rfl
  let h3 := neg h (eq1210 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7465 r) rfl
  let h6 := neg h (eq7354 r) rfl
  let h7 := neg h (eq7353 r) rfl
  let h8 := neg h (eq7096 r) rfl
  let h9 := neg h (eq6875 r) rfl
  let h10 := neg h (eq6717 r) rfl
  let h11 := neg h (eq6661 r) rfl
  let h12 := neg h (eq6659 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1048 r) rfl
  let h15 := neg h (eq857 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 5 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_8_us r 1 h12)
    (cut1_5_8_7s r h7)
    (cut1_10_8_5s r h8)
    (cut1_8_z_10s r 8 h10)
    (cut7_1_z_8s r 1 h11)
    (cut7_5_z_us r 1 7 h15)
    (cut7_10_z_us r 1 5 h13)
    (cut7_8_z_10p r 1 h19)
    (cut5_1_7_8s r h6)
    (cut5_7_z_us r 7 1 h14)
    (cut5_10_7_us r 5 h9)
    (cut5_8_7_10s r h5)
    (cut10_1_z_up r 5 8)
    (cut10_7_z_up r 5 1)
    (cut10_5_z_up r 5 7)
    (cut10_8_z_up r 5 10)
    (cut8_1_10_up r 8 h16)
    (cut8_7_10_up r 1 h18)
    (cut8_5_10_up r 7 h17)
    (cut8_10_z_up r 10 5 h20)

theorem seed26145 (r : Model) : Yes (asgn r) (seeds 26145) :=
  moveClause r 26145 (sparseMask 0x3d004b015d018f01ab02c307810791083d084b088f08ef0a370c4d3129312b3131313531af31b333df34bb34bd371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7050 r) rfl
  let h8 := neg h (eq7049 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq6598 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6592 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1097 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 1 7 6 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_8_us r 1 h11)
    (cut1_6_8_7s r h6)
    (cut1_0_8_6s r h7)
    (cut1_8_z_us r 8 0 h17)
    (cut7_1_z_8s r 1 h10)
    (cut7_6_z_us r 1 7 h21)
    (cut7_0_z_us r 1 6 h24)
    (cut7_8_z_us r 1 0 h16)
    (cut6_1_7_8s r h5)
    (cut6_7_z_us r 7 1 h19)
    (cut6_0_7_us r 6 h13)
    (cut6_8_7_us r 0 h9)
    (cut0_1_6_8s r h8)
    (cut0_7_6_us r 1 h14)
    (cut0_6_z_7s r 6 h15)
    (cut0_8_6_us r 0 h12)
    (cut8_1_z_us r 0 8 h22)
    (cut8_7_z_us r 0 1 h18)
    (cut8_6_z_us r 0 7 h20)
    (cut8_0_z_us r 0 6 h23)

theorem seed26146 (r : Model) : Yes (asgn r) (seeds 26146) :=
  moveClause r 26146 (sparseMask 0x3d005f015d018f0781083d099109cd0a370ccb3129312b31313149321b321f33e734c334c5374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq32 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7054 r) rfl
  let h8 := neg h (eq7053 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6715 r) rfl
  let h11 := neg h (eq6713 r) rfl
  let h12 := neg h (eq6608 r) rfl
  let h13 := neg h (eq6596 r) rfl
  let h14 := neg h (eq6593 r) rfl
  let h15 := neg h (eq6592 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1226 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTestAlt r.q 1 7 6 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h11)
    (cut1_6_10_7s r h6)
    (cut1_0_10_6s r h7)
    (cut1_10_z_us r 10 0 h17)
    (cut7_1_z_10s r 1 h10)
    (cut7_6_z_us r 1 7 h19)
    (cut7_0_z_us r 1 6 h20)
    (cut7_10_z_us r 1 0 h16)
    (cut6_1_7_10s r h5)
    (cut6_7_z_us r 7 1 h18)
    (cut6_0_7_us r 6 h13)
    (cut6_10_7_us r 0 h9)
    (cut0_1_6_10s r h8)
    (cut0_7_6_us r 1 h14)
    (cut0_6_z_7s r 6 h15)
    (cut0_10_6_us r 0 h12)
    (cut10_1_z_up r 0 10)
    (cut10_7_z_up r 0 1)
    (cut10_6_z_up r 0 7)
    (cut10_0_z_up r 0 6)

theorem seed26147 (r : Model) : Yes (asgn r) (seeds 26147) :=
  moveClause r 26147 (sparseMask 0x1df028102af040704c5063d06af06ed0781082d083d0a370aed30ed316d324532473249325d325f3351335334e334e534ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7083 r) rfl
  let h6 := neg h (eq7070 r) rfl
  let h7 := neg h (eq7069 r) rfl
  let h8 := neg h (eq6869 r) rfl
  let h9 := neg h (eq6868 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6736 r) rfl
  let h13 := neg h (eq6735 r) rfl
  let h14 := neg h (eq6734 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6562 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq800 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 7 6 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_5_us r 1 h16)
    (cut1_6_5_7s r h5)
    (cut1_3_5_6s r h7)
    (cut1_5_z_us r 5 3 h21)
    (cut7_1_z_us r 1 5 h23)
    (cut7_6_z_us r 1 7 h19)
    (cut7_3_z_us r 1 6 h22)
    (cut7_5_z_us r 1 3 h20)
    (cut6_1_7_us r 5 h15)
    (cut6_7_z_us r 7 1 h17)
    (cut6_3_7_us r 6 h10)
    (cut6_5_7_us r 3 h8)
    (cut3_1_6_5s r h6)
    (cut3_7_6_us r 1 h12)
    (cut3_6_z_7s r 6 h11)
    (cut3_5_6_us r 3 h14)
    (cut5_1_z_us r 3 5 h24)
    (cut5_7_z_us r 3 1 h18)
    (cut5_6_z_7s r 3 h9)
    (cut5_3_z_6s r 3 h13)

theorem seed26148 (r : Model) : Yes (asgn r) (seeds 26148) :=
  moveClause r 26148 (sparseMask 0x55015d02d4040704c504ea0781079e083d0856092109690a370b1131e731eb3249324d325d325f33e33627362937373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq517 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq7232 r) rfl
  let h8 := neg h (eq7231 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6747 r) rfl
  let h11 := neg h (eq6746 r) rfl
  let h12 := neg h (eq6738 r) rfl
  let h13 := neg h (eq6736 r) rfl
  let h14 := neg h (eq6689 r) rfl
  let h15 := neg h (eq6687 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1170 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 7 6 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h15)
    (cut1_6_9_7s r h6)
    (cut1_3_9_6s r h8)
    (cut1_9_z_us r 9 3 h17)
    (cut7_1_z_9s r 1 h14)
    (cut7_6_z_us r 1 7 h19)
    (cut7_3_z_us r 1 6 h20)
    (cut7_9_z_us r 1 3 h16)
    (cut6_1_7_9s r h5)
    (cut6_7_z_us r 7 1 h18)
    (cut6_3_7_us r 6 h10)
    (cut6_9_7_us r 3 h9)
    (cut3_1_6_9s r h7)
    (cut3_7_6_us r 1 h13)
    (cut3_6_z_7s r 6 h11)
    (cut3_9_6_us r 3 h12)
    (cut9_1_z_up r 3 9 h21)
    (cut9_7_z_up r 3 1 h24)
    (cut9_6_z_up r 3 7 h23)
    (cut9_3_z_up r 3 6 h22)

theorem seed26149 (r : Model) : Yes (asgn r) (seeds 26149) :=
  moveClause r 26149 (sparseMask 0x24502af043f04c5050f05c706ed078107df0807083d0a370ac30b413119311d3169316d32413243325d325f32bd32c932cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6801 r) rfl
  let h6 := neg h (eq6800 r) rfl
  let h7 := neg h (eq6794 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6733 r) rfl
  let h11 := neg h (eq6732 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6586 r) rfl
  let h15 := neg h (eq6584 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq1029 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq741 r) rfl
  let h21 := neg h (eq612 r) rfl
  let h22 := neg h (eq545 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq292 r) rfl
  fiveTest r.q 1 7 6 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h18)
    (cut1_6_z_7s r 3 h13)
    (cut1_4_z_6s r 3 h15)
    (cut1_3_z_us r 3 4 h22)
    (cut7_1_z_us r 1 3 h23)
    (cut7_6_z_us r 1 7 h19)
    (cut7_4_z_us r 1 6 h20)
    (cut7_3_z_us r 1 4 h21)
    (cut6_1_7_us r 3 h12)
    (cut6_7_z_us r 7 1 h16)
    (cut6_4_7_us r 6 h5)
    (cut6_3_7_us r 4 h8)
    (cut4_1_6_us r 3 h14)
    (cut4_7_6_us r 1 h7)
    (cut4_6_z_7s r 6 h6)
    (cut4_3_6_us r 4 h10)
    (cut3_1_z_us r 4 3 h24)
    (cut3_7_z_us r 4 1 h17)
    (cut3_6_z_7s r 4 h9)
    (cut3_4_z_6s r 4 h11)

theorem seed26150 (r : Model) : Yes (asgn r) (seeds 26150) :=
  moveClause r 26150 (sparseMask 0x55015d02d4050f05c705ec0781079e083d0856092109690a370b7131e731eb32bd32c132c932cb33e3362b362d37373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq649 r) rfl
  let h4 := neg h (eq1466 r) rfl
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
  fiveTestAlt r.q 1 7 6 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h15)
    (cut1_6_9_7s r h6)
    (cut1_4_9_6s r h8)
    (cut1_9_z_us r 9 4 h17)
    (cut7_1_z_9s r 1 h14)
    (cut7_6_z_us r 1 7 h19)
    (cut7_4_z_us r 1 6 h20)
    (cut7_9_z_us r 1 4 h16)
    (cut6_1_7_9s r h5)
    (cut6_7_z_us r 7 1 h18)
    (cut6_4_7_us r 6 h10)
    (cut6_9_7_us r 4 h9)
    (cut4_1_6_9s r h7)
    (cut4_7_6_us r 1 h13)
    (cut4_6_z_7s r 6 h11)
    (cut4_9_6_us r 4 h12)
    (cut9_1_z_up r 4 9 h21)
    (cut9_7_z_up r 4 1 h24)
    (cut9_6_z_up r 4 7 h23)
    (cut9_4_z_up r 4 6 h22)

theorem seed26151 (r : Model) : Yes (asgn r) (seeds 26151) :=
  moveClause r 26151 (sparseMask 0x55015d02d4060906af06d00781079e083d085608fd09690a37310131e731eb334133493351335333e3362f363137373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq7236 r) rfl
  let h8 := neg h (eq7235 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6869 r) rfl
  let h11 := neg h (eq6868 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6689 r) rfl
  let h15 := neg h (eq6687 r) rfl
  let h16 := neg h (eq6572 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 1 7 6 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h15)
    (cut1_6_9_7s r h6)
    (cut1_5_9_6s r h8)
    (cut1_9_z_5s r 9 h16)
    (cut7_1_z_9s r 1 h14)
    (cut7_6_z_us r 1 7 h19)
    (cut7_5_z_us r 1 6 h20)
    (cut7_9_z_us r 1 5 h17)
    (cut6_1_7_9s r h5)
    (cut6_7_z_us r 7 1 h18)
    (cut6_5_7_us r 6 h10)
    (cut6_9_7_us r 5 h9)
    (cut5_1_6_9s r h7)
    (cut5_7_6_us r 1 h13)
    (cut5_6_z_7s r 6 h11)
    (cut5_9_6_us r 5 h12)
    (cut9_1_z_up r 5 9 h21)
    (cut9_7_z_up r 5 1 h24)
    (cut9_6_z_up r 5 7 h23)
    (cut9_5_z_up r 5 6 h22)

theorem seed26152 (r : Model) : Yes (asgn r) (seeds 26152) :=
  moveClause r 26152 (sparseMask 0x1fd060906af06ed0781083d097109cd0a37310b321b321f3341334d3351335333e736453647374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7247 r) rfl
  let h8 := neg h (eq7246 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6869 r) rfl
  let h11 := neg h (eq6868 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6715 r) rfl
  let h15 := neg h (eq6713 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTest r.q 1 7 6 5 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h15)
    (cut1_6_10_7s r h6)
    (cut1_5_10_6s r h8)
    (cut1_10_z_5s r 10 h16)
    (cut7_1_z_10s r 1 h14)
    (cut7_6_z_us r 1 7 h19)
    (cut7_5_z_us r 1 6 h20)
    (cut7_10_z_us r 1 5 h17)
    (cut6_1_7_10s r h5)
    (cut6_7_z_us r 7 1 h18)
    (cut6_5_7_us r 6 h10)
    (cut6_10_7_us r 5 h9)
    (cut5_1_6_10s r h7)
    (cut5_7_6_us r 1 h13)
    (cut5_6_z_7s r 6 h11)
    (cut5_10_6_us r 5 h12)
    (cut10_1_z_up r 5 10)
    (cut10_7_z_up r 5 1)
    (cut10_6_z_up r 5 7)
    (cut10_5_z_up r 5 6)

theorem seed26153 (r : Model) : Yes (asgn r) (seeds 26153) :=
  moveClause r 26153 (sparseMask 0x5f015d060906af0781083d097109cd0a37310b321b321f3341334d3351335333e736453647374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq774 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7247 r) rfl
  let h8 := neg h (eq7246 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6869 r) rfl
  let h11 := neg h (eq6868 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6715 r) rfl
  let h15 := neg h (eq6713 r) rfl
  let h16 := neg h (eq6577 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  fiveTestAlt r.q 1 7 6 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h15)
    (cut1_6_10_7s r h6)
    (cut1_5_10_6s r h8)
    (cut1_10_z_5s r 10 h16)
    (cut7_1_z_10s r 1 h14)
    (cut7_6_z_us r 1 7 h19)
    (cut7_5_z_us r 1 6 h20)
    (cut7_10_z_us r 1 5 h17)
    (cut6_1_7_10s r h5)
    (cut6_7_z_us r 7 1 h18)
    (cut6_5_7_us r 6 h10)
    (cut6_10_7_us r 5 h9)
    (cut5_1_6_10s r h7)
    (cut5_7_6_us r 1 h13)
    (cut5_6_z_7s r 6 h11)
    (cut5_10_6_us r 5 h12)
    (cut10_1_z_up r 5 10)
    (cut10_7_z_up r 5 1)
    (cut10_6_z_up r 5 7)
    (cut10_5_z_up r 5 6)

theorem seed26154 (r : Model) : Yes (asgn r) (seeds 26154) :=
  moveClause r 26154 (sparseMask 0x2af02c3041304d906ed0781079107df083d084b086908ef0a370ac331373169316d318f3193324b3277327933df379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7418 r) rfl
  let h6 := neg h (eq7417 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6760 r) rfl
  let h9 := neg h (eq6759 r) rfl
  let h10 := neg h (eq6737 r) rfl
  let h11 := neg h (eq6645 r) rfl
  let h12 := neg h (eq6643 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6599 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 6 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h19)
    (cut1_6_z_7s r 3 h14)
    (cut1_8_z_6s r 3 h15)
    (cut1_3_z_8s r 3 h12)
    (cut7_1_z_us r 1 3 h24)
    (cut7_6_z_us r 1 7 h21)
    (cut7_8_z_us r 1 6 h16)
    (cut7_3_z_8s r 1 h8)
    (cut6_1_7_us r 3 h13)
    (cut6_7_z_us r 7 1 h18)
    (cut6_8_7_us r 6 h7)
    (cut6_3_7_8s r h5)
    (cut8_1_z_us r 6 3 h23)
    (cut8_7_z_us r 6 1 h17)
    (cut8_6_z_us r 6 7 h20)
    (cut8_3_z_us r 6 8 h22)
    (cut3_1_8_us r 3 h11)
    (cut3_7_8_us r 1 h9)
    (cut3_6_8_7s r h6)
    (cut3_8_z_6s r 8 h10)

theorem seed26155 (r : Model) : Yes (asgn r) (seeds 26155) :=
  moveClause r 26155 (sparseMask 0x2af02c3051b05db06ed0781079107df083d084b086908ef0a370b2531373169316d3197319b32bf32db32dd33df37c737c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7440 r) rfl
  let h6 := neg h (eq7439 r) rfl
  let h7 := neg h (eq6939 r) rfl
  let h8 := neg h (eq6810 r) rfl
  let h9 := neg h (eq6809 r) rfl
  let h10 := neg h (eq6795 r) rfl
  let h11 := neg h (eq6649 r) rfl
  let h12 := neg h (eq6647 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6599 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq751 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 6 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 4 1 h19)
    (cut1_6_z_7s r 4 h14)
    (cut1_8_z_6s r 4 h15)
    (cut1_4_z_8s r 4 h12)
    (cut7_1_z_us r 1 4 h24)
    (cut7_6_z_us r 1 7 h21)
    (cut7_8_z_us r 1 6 h16)
    (cut7_4_z_8s r 1 h8)
    (cut6_1_7_us r 4 h13)
    (cut6_7_z_us r 7 1 h18)
    (cut6_8_7_us r 6 h7)
    (cut6_4_7_8s r h5)
    (cut8_1_z_us r 6 4 h23)
    (cut8_7_z_us r 6 1 h17)
    (cut8_6_z_us r 6 7 h20)
    (cut8_4_z_us r 6 8 h22)
    (cut4_1_8_us r 4 h11)
    (cut4_7_8_us r 1 h9)
    (cut4_6_8_7s r h6)
    (cut4_8_z_6s r 8 h10)

theorem seed26156 (r : Model) : Yes (asgn r) (seeds 26156) :=
  moveClause r 26156 (sparseMask 0x55015d02c202d407810791079e083d084b0856086908ef08f6090909600968096e0a3731bb31e731eb33df363537373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq7238 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq1145 r) rfl
  let h13 := neg h (eq1063 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := pos h (eq354 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1148 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 7 6 8 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h10)
    (cut1_6_9_7s r h6)
    (cut1_8_9_6s r h7)
    (cut1_9_z_8s r 9 h11)
    (cut7_1_z_9s r 1 h9)
    (cut7_6_z_us r 1 7 h16)
    (cut7_8_z_us r 1 6 h12)
    (cut7_9_z_8p r 1 h23)
    (cut6_1_7_9s r h5)
    (cut6_7_z_us r 7 1 h14)
    (cut6_8_7_us r 6 h8)
    (cut6_9_7_8p r h22)
    (cut8_1_z_9p r 6 h17)
    (cut8_7_z_us r 6 1 h13)
    (cut8_6_z_us r 6 7 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut9_1_z_up r 8 9 h18)
    (cut9_7_z_up r 8 1 h20)
    (cut9_6_z_up r 8 7 h19)
    (cut9_8_z_up r 8 6 h21)

theorem seed26157 (r : Model) : Yes (asgn r) (seeds 26157) :=
  moveClause r 26157 (sparseMask 0x1fd02c006ed07810791083d084b086908ef097d09c609cc09d00a3731c3321b321f33df364b374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7249 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1145 r) rfl
  let h13 := neg h (eq1063 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq1252 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h10)
    (cut1_6_10_7s r h6)
    (cut1_8_10_6s r h7)
    (cut1_10_z_8s r 10 h11)
    (cut7_1_z_10s r 1 h9)
    (cut7_6_z_us r 1 7 h16)
    (cut7_8_z_us r 1 6 h12)
    (cut7_10_z_8p r 1 h19)
    (cut6_1_7_10s r h5)
    (cut6_7_z_us r 7 1 h14)
    (cut6_8_7_us r 6 h8)
    (cut6_10_7_8p r h18)
    (cut8_1_z_10p r 6 h17)
    (cut8_7_z_us r 6 1 h13)
    (cut8_6_z_us r 6 7 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_7_z_up r 8 1)
    (cut10_6_z_up r 8 7)
    (cut10_8_z_up r 8 6)

theorem seed26158 (r : Model) : Yes (asgn r) (seeds 26158) :=
  moveClause r 26158 (sparseMask 0x5f015d02c007810791083d084b086908ef097d09c609cc09d00a3731c3321b321f33df364b374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7249 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq1145 r) rfl
  let h13 := neg h (eq1063 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := pos h (eq353 r) rfl
  let h18 := pos h (eq1252 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 7 6 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h10)
    (cut1_6_10_7s r h6)
    (cut1_8_10_6s r h7)
    (cut1_10_z_8s r 10 h11)
    (cut7_1_z_10s r 1 h9)
    (cut7_6_z_us r 1 7 h16)
    (cut7_8_z_us r 1 6 h12)
    (cut7_10_z_8p r 1 h19)
    (cut6_1_7_10s r h5)
    (cut6_7_z_us r 7 1 h14)
    (cut6_8_7_us r 6 h8)
    (cut6_10_7_8p r h18)
    (cut8_1_z_10p r 6 h17)
    (cut8_7_z_us r 6 1 h13)
    (cut8_6_z_us r 6 7 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_1_z_up r 8 10)
    (cut10_7_z_up r 8 1)
    (cut10_6_z_up r 8 7)
    (cut10_8_z_up r 8 6)

theorem seed26159 (r : Model) : Yes (asgn r) (seeds 26159) :=
  moveClause r 26159 (sparseMask 0x2af02d4052105ec06ed0781079e07df083d0856090109690a370b2531413169316d31cf31d332c132eb32ed33e337d337d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7446 r) rfl
  let h6 := neg h (eq7445 r) rfl
  let h7 := neg h (eq6941 r) rfl
  let h8 := neg h (eq6818 r) rfl
  let h9 := neg h (eq6817 r) rfl
  let h10 := neg h (eq6796 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6604 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 6 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 4 1 h18)
    (cut1_6_z_7s r 4 h14)
    (cut1_9_z_6s r 4 h15)
    (cut1_4_z_9s r 4 h12)
    (cut7_1_z_us r 1 4 h20)
    (cut7_6_z_us r 1 7 h19)
    (cut7_9_z_us r 1 6 h16)
    (cut7_4_z_9s r 1 h8)
    (cut6_1_7_us r 4 h13)
    (cut6_7_z_us r 7 1 h17)
    (cut6_9_7_us r 6 h7)
    (cut6_4_7_9s r h5)
    (cut9_1_z_up r 6 4 h21)
    (cut9_7_z_up r 6 1 h24)
    (cut9_6_z_up r 6 7 h23)
    (cut9_4_z_up r 6 9 h22)
    (cut4_1_9_us r 4 h11)
    (cut4_7_9_us r 1 h9)
    (cut4_6_9_7s r h6)
    (cut4_9_z_6s r 9 h10)

theorem seed26160 (r : Model) : Yes (asgn r) (seeds 26160) :=
  moveClause r 26160 (sparseMask 0x4b015d02c202d407810790079e083d084a0856087308e208ee08f609010969096e0a3731af31b331ef33e3361f371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7227 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq354 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1138 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 7 6 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_8_us r 1 h11)
    (cut1_6_8_7s r h6)
    (cut1_9_8_6s r h7)
    (cut1_8_z_9s r 8 h9)
    (cut7_1_z_8s r 1 h10)
    (cut7_6_z_us r 1 7 h14)
    (cut7_9_z_us r 1 6 h12)
    (cut7_8_z_9p r 1 h22)
    (cut6_1_7_8s r h5)
    (cut6_7_z_us r 7 1 h13)
    (cut6_9_7_us r 6 h8)
    (cut6_8_7_9p r h21)
    (cut9_1_z_up r 6 8 h16)
    (cut9_7_z_up r 6 1 h20)
    (cut9_6_z_up r 6 7 h18)
    (cut9_8_z_up r 6 9 h23)
    (cut8_1_9_up r 8 h15)
    (cut8_7_9_up r 1 h19)
    (cut8_6_9_up r 7 h17)
    (cut8_9_z_up r 9 6 h24)

theorem seed26161 (r : Model) : Yes (asgn r) (seeds 26161) :=
  moveClause r 26161 (sparseMask 0x5f015d0781079e083d085609010969098109c409ca0a3731f7321b321f33e3364d374f3751) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7380 r) rfl
  let h6 := neg h (eq7379 r) rfl
  let h7 := neg h (eq7250 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq1251 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 1 7 6 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h10)
    (cut1_6_10_7s r h6)
    (cut1_9_10_6s r h7)
    (cut1_10_z_9s r 10 h11)
    (cut7_1_z_10s r 1 h9)
    (cut7_6_z_us r 1 7 h14)
    (cut7_9_z_us r 1 6 h12)
    (cut7_10_z_9p r 1 h18)
    (cut6_1_7_10s r h5)
    (cut6_7_z_us r 7 1 h13)
    (cut6_9_7_us r 6 h8)
    (cut6_10_7_9p r h17)
    (cut9_1_z_10p r 6)
    (cut9_7_z_up r 6 1 h16)
    (cut9_6_z_up r 6 7 h15)
    (cut9_10_z_up r 6 9)
    (cut10_1_z_up r 9 10)
    (cut10_7_z_up r 9 1)
    (cut10_6_z_up r 9 7)
    (cut10_9_z_up r 9 6)

theorem seed26162 (r : Model) : Yes (asgn r) (seeds 26162) :=
  moveClause r 26162 (sparseMask 0x2af031106ed078107df083d097509cd0a370a5f314b314d3169316d321d32213297329933e7378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6776 r) rfl
  let h9 := neg h (eq6775 r) rfl
  let h10 := neg h (eq6716 r) rfl
  let h11 := neg h (eq6714 r) rfl
  let h12 := neg h (eq6626 r) rfl
  let h13 := neg h (eq6624 r) rfl
  let h14 := neg h (eq6610 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 6 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 2 1 h18)
    (cut1_6_z_7s r 2 h13)
    (cut1_10_z_6s r 2 h15)
    (cut1_2_z_10s r 2 h9)
    (cut7_1_z_us r 1 2 h20)
    (cut7_6_z_us r 1 7 h19)
    (cut7_10_z_us r 1 6 h16)
    (cut7_2_z_10s r 1 h10)
    (cut6_1_7_us r 2 h12)
    (cut6_7_z_us r 7 1 h17)
    (cut6_10_7_us r 6 h7)
    (cut6_2_7_10s r h5)
    (cut10_1_z_up r 6 2)
    (cut10_7_z_up r 6 1)
    (cut10_6_z_up r 6 7)
    (cut10_2_z_up r 6 10)
    (cut2_1_10_us r 2 h8)
    (cut2_7_10_us r 1 h11)
    (cut2_6_10_7s r h6)
    (cut2_10_z_6s r 10 h14)

theorem seed26163 (r : Model) : Yes (asgn r) (seeds 26163) :=
  moveClause r 26163 (sparseMask 0x2af041f06ed078107df083d097509cd0a370ac3314b3169316d31fb31ff324f32a732a933e737bb37bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7434 r) rfl
  let h6 := neg h (eq7433 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6784 r) rfl
  let h9 := neg h (eq6783 r) rfl
  let h10 := neg h (eq6739 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 6 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h18)
    (cut1_6_z_7s r 3 h14)
    (cut1_10_z_6s r 3 h15)
    (cut1_3_z_10s r 3 h12)
    (cut7_1_z_us r 1 3 h20)
    (cut7_6_z_us r 1 7 h19)
    (cut7_10_z_us r 1 6 h16)
    (cut7_3_z_10s r 1 h8)
    (cut6_1_7_us r 3 h13)
    (cut6_7_z_us r 7 1 h17)
    (cut6_10_7_us r 6 h7)
    (cut6_3_7_10s r h5)
    (cut10_1_z_up r 6 3)
    (cut10_7_z_up r 6 1)
    (cut10_6_z_up r 6 7)
    (cut10_3_z_up r 6 10)
    (cut3_1_10_us r 3 h11)
    (cut3_7_10_us r 1 h9)
    (cut3_6_10_7s r h6)
    (cut3_10_z_6s r 10 h10)

theorem seed26164 (r : Model) : Yes (asgn r) (seeds 26164) :=
  moveClause r 26164 (sparseMask 0x2af052706ed078107df083d097509cd0a370b25314b3169316d3203320732c332fb32fd33e737df37e1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7452 r) rfl
  let h6 := neg h (eq7451 r) rfl
  let h7 := neg h (eq6943 r) rfl
  let h8 := neg h (eq6826 r) rfl
  let h9 := neg h (eq6825 r) rfl
  let h10 := neg h (eq6797 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6626 r) rfl
  let h14 := neg h (eq6624 r) rfl
  let h15 := neg h (eq6609 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 6 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 4 1 h18)
    (cut1_6_z_7s r 4 h14)
    (cut1_10_z_6s r 4 h15)
    (cut1_4_z_10s r 4 h12)
    (cut7_1_z_us r 1 4 h20)
    (cut7_6_z_us r 1 7 h19)
    (cut7_10_z_us r 1 6 h16)
    (cut7_4_z_10s r 1 h8)
    (cut6_1_7_us r 4 h13)
    (cut6_7_z_us r 7 1 h17)
    (cut6_10_7_us r 6 h7)
    (cut6_4_7_10s r h5)
    (cut10_1_z_up r 6 4)
    (cut10_7_z_up r 6 1)
    (cut10_6_z_up r 6 7)
    (cut10_4_z_up r 6 10)
    (cut4_1_10_us r 4 h11)
    (cut4_7_10_us r 1 h9)
    (cut4_6_10_7s r h6)
    (cut4_10_z_6s r 10 h10)

theorem seed26165 (r : Model) : Yes (asgn r) (seeds 26165) :=
  moveClause r 26165 (sparseMask 0x1df02af062106ed0781083d097509cd0a3730ed316d320b320f334d3391339333e734f134ff37f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq786 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7083 r) rfl
  let h8 := neg h (eq7076 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6707 r) rfl
  let h14 := neg h (eq6705 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6562 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 6 10 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_5_us r 1 h16)
    (cut1_6_5_7s r h7)
    (cut1_10_5_6s r h8)
    (cut1_5_z_10s r 5 h14)
    (cut7_1_z_us r 1 5 h20)
    (cut7_6_z_us r 1 7 h19)
    (cut7_10_z_us r 1 6 h17)
    (cut7_5_z_10s r 1 h10)
    (cut6_1_7_us r 5 h15)
    (cut6_7_z_us r 7 1 h18)
    (cut6_10_7_us r 6 h9)
    (cut6_5_7_10s r h5)
    (cut10_1_z_up r 6 5)
    (cut10_7_z_up r 6 1)
    (cut10_6_z_up r 6 7)
    (cut10_5_z_up r 6 10)
    (cut5_1_10_us r 5 h13)
    (cut5_7_10_us r 1 h11)
    (cut5_6_10_7s r h6)
    (cut5_10_z_6s r 10 h12)

theorem seed26166 (r : Model) : Yes (asgn r) (seeds 26166) :=
  moveClause r 26166 (sparseMask 0x1f102c006ed0781078e083d0848087908e008ec097509cd09d00a3731af31b3322333e73621371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7228 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1137 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 6 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_8_us r 1 h11)
    (cut1_6_8_7s r h6)
    (cut1_10_8_6s r h7)
    (cut1_8_z_10s r 8 h9)
    (cut7_1_z_8s r 1 h10)
    (cut7_6_z_us r 1 7 h14)
    (cut7_10_z_us r 1 6 h12)
    (cut7_8_z_10p r 1 h19)
    (cut6_1_7_8s r h5)
    (cut6_7_z_us r 7 1 h13)
    (cut6_10_7_us r 6 h8)
    (cut6_8_7_10p r h18)
    (cut10_1_z_up r 6 8)
    (cut10_7_z_up r 6 1)
    (cut10_6_z_up r 6 7)
    (cut10_8_z_up r 6 10)
    (cut8_1_10_up r 8 h15)
    (cut8_7_10_up r 1 h17)
    (cut8_6_10_up r 7 h16)
    (cut8_10_z_up r 10 6 h20)

theorem seed26167 (r : Model) : Yes (asgn r) (seeds 26167) :=
  moveClause r 26167 (sparseMask 0x4b015d02c00781078e083d0848087908e008ec097509cd09d00a3731af31b3322333e73621371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq39 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7228 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6661 r) rfl
  let h11 := neg h (eq6659 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1137 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 7 6 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_8_us r 1 h11)
    (cut1_6_8_7s r h6)
    (cut1_10_8_6s r h7)
    (cut1_8_z_10s r 8 h9)
    (cut7_1_z_8s r 1 h10)
    (cut7_6_z_us r 1 7 h14)
    (cut7_10_z_us r 1 6 h12)
    (cut7_8_z_10p r 1 h19)
    (cut6_1_7_8s r h5)
    (cut6_7_z_us r 7 1 h13)
    (cut6_10_7_us r 6 h8)
    (cut6_8_7_10p r h18)
    (cut10_1_z_up r 6 8)
    (cut10_7_z_up r 6 1)
    (cut10_6_z_up r 6 7)
    (cut10_8_z_up r 6 10)
    (cut8_1_10_up r 8 h15)
    (cut8_7_10_up r 1 h17)
    (cut8_6_10_up r 7 h16)
    (cut8_10_z_up r 10 6 h20)

theorem seed26168 (r : Model) : Yes (asgn r) (seeds 26168) :=
  moveClause r 26168 (sparseMask 0x55015d0781083d090f095e0966097509cd0a3731e731eb322733e7363737373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7368 r) rfl
  let h6 := neg h (eq7367 r) rfl
  let h7 := neg h (eq7239 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq1200 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 1 7 6 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_9_us r 1 h11)
    (cut1_6_9_7s r h6)
    (cut1_10_9_6s r h7)
    (cut1_9_z_10s r 9 h9)
    (cut7_1_z_9s r 1 h10)
    (cut7_6_z_us r 1 7 h14)
    (cut7_10_z_us r 1 6 h12)
    (cut7_9_z_10p r 1 h16)
    (cut6_1_7_9s r h5)
    (cut6_7_z_us r 7 1 h13)
    (cut6_10_7_us r 6 h8)
    (cut6_9_7_10p r h15)
    (cut10_1_z_up r 6 9)
    (cut10_7_z_up r 6 1)
    (cut10_6_z_up r 6 7)
    (cut10_9_z_up r 6 10)
    (cut9_1_10_up r 9)
    (cut9_7_10_up r 1)
    (cut9_6_10_up r 7)
    (cut9_10_z_up r 10 6)

theorem seed26169 (r : Model) : Yes (asgn r) (seeds 26169) :=
  moveClause r 26169 (sparseMask 0x1df02af02c3060906af06c106f30791084b086d08ef0a3730ed3121312531ab33413363336533df33eb33ed3501351336f7) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7335 r) rfl
  let h6 := neg h (eq7093 r) rfl
  let h7 := neg h (eq7084 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6939 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6657 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq6562 r) rfl
  let h18 := neg h (eq1145 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 8 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_5_us r 1 h17)
    (cut1_8_5_7s r h7)
    (cut1_6_5_8s r h6)
    (cut1_5_z_6s r 5 h16)
    (cut7_1_z_us r 1 5 h24)
    (cut7_8_z_us r 1 7 h18)
    (cut7_6_z_8s r 1 h8)
    (cut7_5_z_us r 1 6 h22)
    (cut8_1_z_us r 7 5 h23)
    (cut8_7_z_us r 7 1 h19)
    (cut8_6_z_us r 7 8 h20)
    (cut8_5_z_us r 7 6 h21)
    (cut6_1_8_us r 5 h14)
    (cut6_7_8_us r 1 h9)
    (cut6_8_z_7s r 8 h10)
    (cut6_5_8_us r 6 h11)
    (cut5_1_6_us r 5 h15)
    (cut5_7_6_us r 1 h13)
    (cut5_8_6_7s r h5)
    (cut5_6_z_8s r 6 h12)

theorem seed26170 (r : Model) : Yes (asgn r) (seeds 26170) :=
  moveClause r 26170 (sparseMask 0x1f702c202d406f30791079e084b0856086d08ef08f609010969096e0a37314131e731eb33df33eb33ed33f1373b380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7476 r) rfl
  let h6 := neg h (eq7475 r) rfl
  let h7 := neg h (eq7369 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6604 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq976 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 7 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h13)
    (cut1_8_9_7s r h7)
    (cut1_6_9_8s r h6)
    (cut1_9_z_6s r 9 h14)
    (cut7_1_z_9s r 1 h12)
    (cut7_8_z_us r 1 7 h16)
    (cut7_6_z_8s r 1 h9)
    (cut7_9_z_us r 1 6 h15)
    (cut8_1_z_9p r 7 h19)
    (cut8_7_z_us r 7 1 h17)
    (cut8_6_z_us r 7 8 h18)
    (cut8_9_z_up r 7 6 h24)
    (cut6_1_8_9s r h5)
    (cut6_7_8_us r 1 h10)
    (cut6_8_z_7s r 8 h11)
    (cut6_9_8_us r 6 h8)
    (cut9_1_z_up r 6 9 h20)
    (cut9_7_z_up r 6 1 h22)
    (cut9_8_z_up r 6 7 h23)
    (cut9_6_z_up r 6 8 h21)

theorem seed26171 (r : Model) : Yes (asgn r) (seeds 26171) :=
  moveClause r 26171 (sparseMask 0x1fd02c006f30791084b086d08ef097509cd09d00a37314b321b321f33df33eb33ed33f5375338273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7381 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq6609 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 8 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h13)
    (cut1_8_10_7s r h7)
    (cut1_6_10_8s r h6)
    (cut1_10_z_6s r 10 h14)
    (cut7_1_z_10s r 1 h12)
    (cut7_8_z_us r 1 7 h16)
    (cut7_6_z_8s r 1 h9)
    (cut7_10_z_us r 1 6 h15)
    (cut8_1_z_10p r 7 h19)
    (cut8_7_z_us r 7 1 h17)
    (cut8_6_z_us r 7 8 h18)
    (cut8_10_z_up r 7 6 h20)
    (cut6_1_8_10s r h5)
    (cut6_7_8_us r 1 h10)
    (cut6_8_z_7s r 8 h11)
    (cut6_10_8_us r 6 h8)
    (cut10_1_z_up r 6 10)
    (cut10_7_z_up r 6 1)
    (cut10_8_z_up r 6 7)
    (cut10_6_z_up r 6 8)

theorem seed26172 (r : Model) : Yes (asgn r) (seeds 26172) :=
  moveClause r 26172 (sparseMask 0x2af02c302d4041904d804ea07df084b0856086d08ef08f609090968096e0a370ac3317531bb31c731cb327b328f329137af) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq526 r) rfl
  let h5 := neg h (eq7427 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6761 r) rfl
  let h9 := neg h (eq6673 r) rfl
  let h10 := neg h (eq6671 r) rfl
  let h11 := neg h (eq6665 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := neg h (eq345 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 7 8 9 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h15)
    (cut1_8_z_7s r 3 h12)
    (cut1_9_z_8s r 3 h11)
    (cut1_3_z_9s r 3 h10)
    (cut7_1_z_us r 1 3 h17)
    (cut7_8_z_us r 1 7 h13)
    (cut7_9_z_8p r 1 h23)
    (cut7_3_z_9s r 1 h6)
    (cut8_1_z_us r 7 3 h16)
    (cut8_7_z_us r 7 1 h14)
    (cut8_9_z_up r 7 8 h24)
    (cut8_3_z_9p r 7 h19)
    (cut9_1_z_up r 8 3 h18)
    (cut9_7_z_up r 8 1 h21)
    (cut9_8_z_up r 8 7 h22)
    (cut9_3_z_up r 8 9 h20)
    (cut3_1_9_us r 3 h9)
    (cut3_7_9_us r 1 h7)
    (cut3_8_9_7s r h5)
    (cut3_9_z_8s r 9 h8)

theorem seed26173 (r : Model) : Yes (asgn r) (seeds 26173) :=
  moveClause r 26173 (sparseMask 0x1fd02c0084b0856086d08ef08f609090968096e098109ca0a3731f7321b321f3753382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq7381 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6713 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq1145 r) rfl
  let h11 := neg h (eq1063 r) rfl
  let h12 := pos h (eq353 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  fiveTest r.q 1 7 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h8)
    (cut1_8_10_7s r h6)
    (cut1_9_10_8s r h5)
    (cut1_10_z_9s r 10 h9)
    (cut7_1_z_10s r 1 h7)
    (cut7_8_z_us r 1 7 h10)
    (cut7_9_z_8p r 1 h15)
    (cut7_10_z_9p r 1 h17)
    (cut8_1_z_10p r 7 h12)
    (cut8_7_z_us r 7 1 h11)
    (cut8_9_z_up r 7 8 h16)
    (cut8_10_z_9p r 7)
    (cut9_1_z_10p r 8)
    (cut9_7_z_up r 8 1 h13)
    (cut9_8_z_up r 8 7 h14)
    (cut9_10_z_up r 8 9)
    (cut10_1_z_up r 9 10)
    (cut10_7_z_up r 9 1)
    (cut10_8_z_up r 9 7)
    (cut10_9_z_up r 9 8)

theorem seed26174 (r : Model) : Yes (asgn r) (seeds 26174) :=
  moveClause r 26174 (sparseMask 0x2af02c3031103ce07df084b086d08ef097d09cc09d00a370a5f317531c331c5321d322132973299378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := neg h (eq345 r) rfl
  let h18 := pos h (eq488 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 8 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 2 1 h15)
    (cut1_8_z_7s r 2 h12)
    (cut1_10_z_8s r 2 h11)
    (cut1_2_z_10s r 2 h7)
    (cut7_1_z_us r 1 2 h17)
    (cut7_8_z_us r 1 7 h13)
    (cut7_10_z_8p r 1 h19)
    (cut7_2_z_10s r 1 h8)
    (cut8_1_z_us r 7 2 h16)
    (cut8_7_z_us r 7 1 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut8_2_z_10p r 7 h18)
    (cut10_1_z_up r 8 2)
    (cut10_7_z_up r 8 1)
    (cut10_8_z_up r 8 7)
    (cut10_2_z_up r 8 10)
    (cut2_1_10_us r 2 h6)
    (cut2_7_10_us r 1 h9)
    (cut2_8_10_7s r h5)
    (cut2_10_z_8s r 10 h10)

theorem seed26175 (r : Model) : Yes (asgn r) (seeds 26175) :=
  moveClause r 26175 (sparseMask 0x2af02c3052705d807df084b086d08ef097d09cc09d00a370b25317531c33203320732e132fb32fd37e3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7453 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6812 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6630 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1009 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := neg h (eq345 r) rfl
  let h18 := pos h (eq749 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 8 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 4 1 h15)
    (cut1_8_z_7s r 4 h12)
    (cut1_10_z_8s r 4 h11)
    (cut1_4_z_10s r 4 h10)
    (cut7_1_z_us r 1 4 h17)
    (cut7_8_z_us r 1 7 h13)
    (cut7_10_z_8p r 1 h19)
    (cut7_4_z_10s r 1 h6)
    (cut8_1_z_us r 7 4 h16)
    (cut8_7_z_us r 7 1 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut8_4_z_10p r 7 h18)
    (cut10_1_z_up r 8 4)
    (cut10_7_z_up r 8 1)
    (cut10_8_z_up r 8 7)
    (cut10_4_z_up r 8 10)
    (cut4_1_10_us r 4 h9)
    (cut4_7_10_us r 1 h7)
    (cut4_8_10_7s r h5)
    (cut4_10_z_8s r 10 h8)

theorem seed26176 (r : Model) : Yes (asgn r) (seeds 26176) :=
  moveClause r 26176 (sparseMask 0x1f702c2084b086d08ef090f0966097d09cc09d00a3731e731eb3227373b3815) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7478 r) rfl
  let h6 := neg h (eq7369 r) rfl
  let h7 := neg h (eq6719 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq1145 r) rfl
  let h11 := neg h (eq1063 r) rfl
  let h12 := pos h (eq354 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1255 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_9_us r 1 h9)
    (cut1_8_9_7s r h6)
    (cut1_10_9_8s r h5)
    (cut1_9_z_10s r 9 h7)
    (cut7_1_z_9s r 1 h8)
    (cut7_8_z_us r 1 7 h10)
    (cut7_10_z_8p r 1 h14)
    (cut7_9_z_10p r 1 h13)
    (cut8_1_z_9p r 7 h12)
    (cut8_7_z_us r 7 1 h11)
    (cut8_10_z_up r 7 8 h15)
    (cut8_9_z_10p r 7)
    (cut10_1_z_up r 8 9)
    (cut10_7_z_up r 8 1)
    (cut10_8_z_up r 8 7)
    (cut10_9_z_up r 8 10)
    (cut9_1_10_up r 9)
    (cut9_7_10_up r 1)
    (cut9_8_10_up r 7)
    (cut9_10_z_up r 10 8)

theorem seed26177 (r : Model) : Yes (asgn r) (seeds 26177) :=
  moveClause r 26177 (sparseMask 0x26702af02d4030b03e2054705c705ec07df081b0856090509690a370a7d0b25317f318131d131d531e931ed327f328132cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq391 r) rfl
  let h4 := neg h (eq1344 r) rfl
  let h5 := neg h (eq6803 r) rfl
  let h6 := neg h (eq6764 r) rfl
  let h7 := neg h (eq6763 r) rfl
  let h8 := neg h (eq6690 r) rfl
  let h9 := neg h (eq6688 r) rfl
  let h10 := neg h (eq6678 r) rfl
  let h11 := neg h (eq6676 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq677 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 9 2 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_z_us r 4 1 h16)
    (cut1_9_z_7s r 4 h13)
    (cut1_2_z_9s r 4 h7)
    (cut1_4_z_us r 4 2 h18)
    (cut7_1_z_us r 1 4 h19)
    (cut7_9_z_us r 1 7 h14)
    (cut7_2_z_9s r 1 h8)
    (cut7_4_z_us r 1 2 h17)
    (cut9_1_z_up r 7 4 h21)
    (cut9_7_z_up r 7 1 h24)
    (cut9_2_z_up r 7 9 h22)
    (cut9_4_z_up r 7 2 h23)
    (cut2_1_9_us r 4 h6)
    (cut2_7_9_us r 1 h9)
    (cut2_9_z_7s r 9 h12)
    (cut2_4_9_us r 2 h11)
    (cut4_1_z_us r 2 4 h20)
    (cut4_7_z_us r 2 1 h15)
    (cut4_9_z_7s r 2 h5)
    (cut4_2_z_9s r 2 h10)

theorem seed26178 (r : Model) : Yes (asgn r) (seeds 26178) :=
  moveClause r 26178 (sparseMask 0x26702af02d4041904ea054705c705ec07df081b0856090509690a370adf0b25317f31c731cb326332833285328f329132cf) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6803 r) rfl
  let h6 := neg h (eq6772 r) rfl
  let h7 := neg h (eq6771 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6673 r) rfl
  let h12 := neg h (eq6671 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq677 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq309 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 9 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_z_us r 4 1 h16)
    (cut1_9_z_7s r 4 h13)
    (cut1_3_z_9s r 4 h12)
    (cut1_4_z_us r 4 3 h18)
    (cut7_1_z_us r 1 4 h19)
    (cut7_9_z_us r 1 7 h14)
    (cut7_3_z_9s r 1 h6)
    (cut7_4_z_us r 1 3 h17)
    (cut9_1_z_up r 7 4 h21)
    (cut9_7_z_up r 7 1 h24)
    (cut9_3_z_up r 7 9 h22)
    (cut9_4_z_up r 7 3 h23)
    (cut3_1_9_us r 4 h11)
    (cut3_7_9_us r 1 h7)
    (cut3_9_z_7s r 9 h10)
    (cut3_4_9_us r 3 h9)
    (cut4_1_z_us r 3 4 h20)
    (cut4_7_z_us r 3 1 h15)
    (cut4_9_z_7s r 3 h5)
    (cut4_3_z_9s r 3 h8)

theorem seed26179 (r : Model) : Yes (asgn r) (seeds 26179) :=
  moveClause r 26179 (sparseMask 0x1df028102af02d4041904ea063d06af06d0082d0856090509690a370aed30ed326332873289328f3291335b3503351f3521) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7100 r) rfl
  let h6 := neg h (eq7099 r) rfl
  let h7 := neg h (eq7085 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6768 r) rfl
  let h12 := neg h (eq6767 r) rfl
  let h13 := neg h (eq6749 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq322 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 9 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_5_us r 1 h14)
    (cut1_9_5_7s r h7)
    (cut1_3_5_9s r h6)
    (cut1_5_z_us r 5 3 h18)
    (cut7_1_z_us r 1 5 h19)
    (cut7_9_z_us r 1 7 h15)
    (cut7_3_z_9s r 1 h9)
    (cut7_5_z_us r 1 3 h17)
    (cut9_1_z_up r 7 5 h21)
    (cut9_7_z_up r 7 1 h24)
    (cut9_3_z_up r 7 9 h22)
    (cut9_5_z_up r 7 3 h23)
    (cut3_1_9_5s r h5)
    (cut3_7_9_us r 1 h10)
    (cut3_9_z_7s r 9 h13)
    (cut3_5_9_us r 3 h12)
    (cut5_1_z_us r 3 5 h20)
    (cut5_7_z_us r 3 1 h16)
    (cut5_9_z_7s r 3 h8)
    (cut5_3_z_9s r 3 h11)

theorem seed26180 (r : Model) : Yes (asgn r) (seeds 26180) :=
  moveClause r 26180 (sparseMask 0x1fd041904ea085609050969099109cd0a370b15321b321f3263328f32913295375538a338a5) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq526 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7550 r) rfl
  let h6 := neg h (eq7549 r) rfl
  let h7 := neg h (eq7382 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6772 r) rfl
  let h10 := neg h (eq6771 r) rfl
  let h11 := neg h (eq6749 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 9 3 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h13)
    (cut1_9_10_7s r h7)
    (cut1_3_10_9s r h6)
    (cut1_10_z_us r 10 3 h15)
    (cut7_1_z_10s r 1 h12)
    (cut7_9_z_us r 1 7 h16)
    (cut7_3_z_9s r 1 h9)
    (cut7_10_z_us r 1 3 h14)
    (cut9_1_z_10p r 7)
    (cut9_7_z_up r 7 1 h18)
    (cut9_3_z_up r 7 9 h17)
    (cut9_10_z_up r 7 3)
    (cut3_1_9_10s r h5)
    (cut3_7_9_us r 1 h10)
    (cut3_9_z_7s r 9 h11)
    (cut3_10_9_us r 3 h8)
    (cut10_1_z_up r 3 10)
    (cut10_7_z_up r 3 1)
    (cut10_9_z_up r 3 7)
    (cut10_3_z_up r 3 9)

theorem seed26181 (r : Model) : Yes (asgn r) (seeds 26181) :=
  moveClause r 26181 (sparseMask 0x24502af02d4043f04c504ea052105ec07df08070856090509690a370ac30b41317f31cf31d332633283328532cf32eb32ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6818 r) rfl
  let h6 := neg h (eq6817 r) rfl
  let h7 := neg h (eq6803 r) rfl
  let h8 := neg h (eq6766 r) rfl
  let h9 := neg h (eq6765 r) rfl
  let h10 := neg h (eq6749 r) rfl
  let h11 := neg h (eq6677 r) rfl
  let h12 := neg h (eq6675 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq292 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq759 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 9 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h16)
    (cut1_9_z_7s r 3 h13)
    (cut1_4_z_9s r 3 h12)
    (cut1_3_z_us r 3 4 h18)
    (cut7_1_z_us r 1 3 h19)
    (cut7_9_z_us r 1 7 h14)
    (cut7_4_z_9s r 1 h5)
    (cut7_3_z_us r 1 4 h17)
    (cut9_1_z_up r 7 3 h21)
    (cut9_7_z_up r 7 1 h24)
    (cut9_4_z_up r 7 9 h23)
    (cut9_3_z_up r 7 4 h22)
    (cut4_1_9_us r 3 h11)
    (cut4_7_9_us r 1 h6)
    (cut4_9_z_7s r 9 h7)
    (cut4_3_9_us r 4 h8)
    (cut3_1_z_us r 4 3 h20)
    (cut3_7_z_us r 4 1 h15)
    (cut3_9_z_7s r 4 h10)
    (cut3_4_z_9s r 4 h9)

theorem seed26182 (r : Model) : Yes (asgn r) (seeds 26182) :=
  moveClause r 26182 (sparseMask 0x1e5029902af02d4052105ec07190781079e083d0856090509690a370b59312d32cf32e732e932eb32ed33e33609362b362d) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7234 r) rfl
  let h6 := neg h (eq7233 r) rfl
  let h7 := neg h (eq7216 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6816 r) rfl
  let h12 := neg h (eq6815 r) rfl
  let h13 := neg h (eq6803 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 9 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_6_us r 1 h14)
    (cut1_9_6_7s r h7)
    (cut1_4_6_9s r h6)
    (cut1_6_z_us r 6 4 h18)
    (cut7_1_z_us r 1 6 h19)
    (cut7_9_z_us r 1 7 h15)
    (cut7_4_z_9s r 1 h9)
    (cut7_6_z_us r 1 4 h17)
    (cut9_1_z_up r 7 6 h21)
    (cut9_7_z_up r 7 1 h24)
    (cut9_4_z_up r 7 9 h22)
    (cut9_6_z_up r 7 4 h23)
    (cut4_1_9_6s r h5)
    (cut4_7_9_us r 1 h10)
    (cut4_9_z_7s r 9 h13)
    (cut4_6_9_us r 4 h12)
    (cut6_1_z_us r 4 6 h20)
    (cut6_7_z_us r 4 1 h16)
    (cut6_9_z_7s r 4 h8)
    (cut6_4_z_9s r 4 h11)

theorem seed26183 (r : Model) : Yes (asgn r) (seeds 26183) :=
  moveClause r 26183 (sparseMask 0x1f102c302d4052105da05ec084b0856088f08ef08f609050969096e0a370b6b31af31b332cf32eb32ed32ef372338073809) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7472 r) rfl
  let h6 := neg h (eq7471 r) rfl
  let h7 := neg h (eq7357 r) rfl
  let h8 := neg h (eq6819 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq750 r) rfl
  let h21 := pos h (eq759 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 7 9 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_8_us r 1 h13)
    (cut1_9_8_7s r h7)
    (cut1_4_8_9s r h6)
    (cut1_8_z_us r 8 4 h16)
    (cut7_1_z_8s r 1 h12)
    (cut7_9_z_us r 1 7 h14)
    (cut7_4_z_9s r 1 h9)
    (cut7_8_z_us r 1 4 h15)
    (cut9_1_z_up r 7 8 h19)
    (cut9_7_z_up r 7 1 h22)
    (cut9_4_z_up r 7 9 h21)
    (cut9_8_z_up r 7 4 h23)
    (cut4_1_9_8s r h5)
    (cut4_7_9_us r 1 h10)
    (cut4_9_z_7s r 9 h11)
    (cut4_8_9_us r 4 h8)
    (cut8_1_z_us r 4 8 h18)
    (cut8_7_z_us r 4 1 h17)
    (cut8_9_z_up r 4 7 h24)
    (cut8_4_z_9p r 4 h20)

theorem seed26184 (r : Model) : Yes (asgn r) (seeds 26184) :=
  moveClause r 26184 (sparseMask 0x1fd052105ec085609050969099109cd0a370b75321b321f32cf32eb32ed32f1375538a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq658 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7552 r) rfl
  let h6 := neg h (eq7551 r) rfl
  let h7 := neg h (eq7382 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6818 r) rfl
  let h10 := neg h (eq6817 r) rfl
  let h11 := neg h (eq6803 r) rfl
  let h12 := neg h (eq6715 r) rfl
  let h13 := neg h (eq6713 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1226 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq759 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 9 4 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h13)
    (cut1_9_10_7s r h7)
    (cut1_4_10_9s r h6)
    (cut1_10_z_us r 10 4 h15)
    (cut7_1_z_10s r 1 h12)
    (cut7_9_z_us r 1 7 h16)
    (cut7_4_z_9s r 1 h9)
    (cut7_10_z_us r 1 4 h14)
    (cut9_1_z_10p r 7)
    (cut9_7_z_up r 7 1 h18)
    (cut9_4_z_up r 7 9 h17)
    (cut9_10_z_up r 7 4)
    (cut4_1_9_10s r h5)
    (cut4_7_9_us r 1 h10)
    (cut4_9_z_7s r 9 h11)
    (cut4_10_9_us r 4 h8)
    (cut10_1_z_up r 4 10)
    (cut10_7_z_up r 4 1)
    (cut10_9_z_up r 4 7)
    (cut10_4_z_up r 4 9)

theorem seed26185 (r : Model) : Yes (asgn r) (seeds 26185) :=
  moveClause r 26185 (sparseMask 0x2af02d402f303bd03e2061b06d007df0856090509690a370a5f30ef317f31d731d931db31dd322b322d335b337d337f355f) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq379 r) rfl
  let h5 := neg h (eq7131 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6722 r) rfl
  let h10 := neg h (eq6721 r) rfl
  let h11 := neg h (eq6682 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6680 r) rfl
  let h14 := neg h (eq6679 r) rfl
  let h15 := neg h (eq6635 r) rfl
  let h16 := neg h (eq6563 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 9 5 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 2 1 h18)
    (cut1_9_z_7s r 2 h15)
    (cut1_5_z_9s r 2 h14)
    (cut1_2_z_5s r 2 h10)
    (cut7_1_z_us r 1 2 h20)
    (cut7_9_z_us r 1 7 h17)
    (cut7_5_z_9s r 1 h6)
    (cut7_2_z_us r 1 5 h19)
    (cut9_1_z_up r 7 2 h21)
    (cut9_7_z_up r 7 1 h24)
    (cut9_5_z_up r 7 9 h23)
    (cut9_2_z_up r 7 5 h22)
    (cut5_1_9_us r 2 h12)
    (cut5_7_9_us r 1 h7)
    (cut5_9_z_7s r 9 h8)
    (cut5_2_9_us r 5 h11)
    (cut2_1_5_us r 2 h9)
    (cut2_7_5_us r 1 h16)
    (cut2_9_5_7s r h5)
    (cut2_5_z_9s r 5 h13)

theorem seed26186 (r : Model) : Yes (asgn r) (seeds 26186) :=
  moveClause r 26186 (sparseMask 0x2af02d4040104c504ea061b06d007df0856090509690a370ac330cf30d3317f31d731db323532873289335b337d337f35a7) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7167 r) rfl
  let h6 := neg h (eq6891 r) rfl
  let h7 := neg h (eq6890 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6681 r) rfl
  let h13 := neg h (eq6679 r) rfl
  let h14 := neg h (eq6635 r) rfl
  let h15 := neg h (eq6549 r) rfl
  let h16 := neg h (eq6547 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 9 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h18)
    (cut1_9_z_7s r 3 h14)
    (cut1_5_z_9s r 3 h13)
    (cut1_3_z_5s r 3 h16)
    (cut7_1_z_us r 1 3 h20)
    (cut7_9_z_us r 1 7 h17)
    (cut7_5_z_9s r 1 h6)
    (cut7_3_z_us r 1 5 h19)
    (cut9_1_z_up r 7 3 h21)
    (cut9_7_z_up r 7 1 h24)
    (cut9_5_z_up r 7 9 h23)
    (cut9_3_z_up r 7 5 h22)
    (cut5_1_9_us r 3 h12)
    (cut5_7_9_us r 1 h7)
    (cut5_9_z_7s r 9 h8)
    (cut5_3_9_us r 5 h9)
    (cut3_1_5_us r 3 h15)
    (cut3_7_5_us r 1 h11)
    (cut3_9_5_7s r h5)
    (cut3_5_z_9s r 5 h10)

theorem seed26187 (r : Model) : Yes (asgn r) (seeds 26187) :=
  moveClause r 26187 (sparseMask 0x1e5029902af02d4061b06d006e70781079e083d0856090509690a3730e3312d335b33773379337d337f33e33609362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq783 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7236 r) rfl
  let h6 := neg h (eq7235 r) rfl
  let h7 := neg h (eq7216 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6888 r) rfl
  let h12 := neg h (eq6887 r) rfl
  let h13 := neg h (eq6873 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 9 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_6_us r 1 h14)
    (cut1_9_6_7s r h7)
    (cut1_5_6_9s r h6)
    (cut1_6_z_5s r 6 h15)
    (cut7_1_z_us r 1 6 h19)
    (cut7_9_z_us r 1 7 h16)
    (cut7_5_z_9s r 1 h9)
    (cut7_6_z_us r 1 5 h18)
    (cut9_1_z_up r 7 6 h21)
    (cut9_7_z_up r 7 1 h24)
    (cut9_5_z_up r 7 9 h22)
    (cut9_6_z_up r 7 5 h23)
    (cut5_1_9_6s r h5)
    (cut5_7_9_us r 1 h10)
    (cut5_9_z_7s r 9 h13)
    (cut5_6_9_us r 5 h12)
    (cut6_1_z_us r 5 6 h20)
    (cut6_7_z_us r 5 1 h17)
    (cut6_9_z_7s r 5 h8)
    (cut6_5_z_9s r 5 h11)

theorem seed26188 (r : Model) : Yes (asgn r) (seeds 26188) :=
  moveClause r 26188 (sparseMask 0x2af02d402f903bd03e206f9079e07df0856090509690a370a5f312f317f31df31e131e331e5323d323f33e333f933fb365d) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq382 r) rfl
  let h5 := neg h (eq7258 r) rfl
  let h6 := neg h (eq6953 r) rfl
  let h7 := neg h (eq6952 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6731 r) rfl
  let h10 := neg h (eq6730 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6683 r) rfl
  let h15 := neg h (eq6635 r) rfl
  let h16 := neg h (eq6595 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTest r.q 1 7 9 6 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 2 1 h18)
    (cut1_9_z_7s r 2 h15)
    (cut1_6_z_9s r 2 h14)
    (cut1_2_z_6s r 2 h10)
    (cut7_1_z_us r 1 2 h20)
    (cut7_9_z_us r 1 7 h17)
    (cut7_6_z_9s r 1 h6)
    (cut7_2_z_us r 1 6 h19)
    (cut9_1_z_up r 7 2 h21)
    (cut9_7_z_up r 7 1 h24)
    (cut9_6_z_up r 7 9 h23)
    (cut9_2_z_up r 7 6 h22)
    (cut6_1_9_us r 2 h12)
    (cut6_7_9_us r 1 h7)
    (cut6_9_z_7s r 9 h8)
    (cut6_2_9_us r 6 h11)
    (cut2_1_6_us r 2 h9)
    (cut2_7_6_us r 1 h16)
    (cut2_9_6_7s r h5)
    (cut2_6_z_9s r 6 h13)

theorem seed26189 (r : Model) : Yes (asgn r) (seeds 26189) :=
  moveClause r 26189 (sparseMask 0x2af02c202d4051b05da05ec07df084a0856087308ee08f609050969096e0a370b25317f3197319b31ef32db32dd32ef37cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7441 r) rfl
  let h6 := neg h (eq6819 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6691 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6647 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq354 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq750 r) rfl
  let h19 := pos h (eq759 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 7 9 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 4 1 h14)
    (cut1_9_z_7s r 4 h12)
    (cut1_8_z_9s r 4 h9)
    (cut1_4_z_8s r 4 h11)
    (cut7_1_z_us r 1 4 h15)
    (cut7_9_z_us r 1 7 h13)
    (cut7_8_z_9p r 1 h22)
    (cut7_4_z_8s r 1 h7)
    (cut9_1_z_up r 7 4 h17)
    (cut9_7_z_up r 7 1 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut9_4_z_up r 7 8 h19)
    (cut8_1_9_up r 4 h16)
    (cut8_7_9_up r 1 h20)
    (cut8_9_z_up r 9 7 h24)
    (cut8_4_9_up r 8 h18)
    (cut4_1_8_us r 4 h10)
    (cut4_7_8_us r 1 h8)
    (cut4_9_8_7s r h5)
    (cut4_8_z_9s r 8 h6)

theorem seed26190 (r : Model) : Yes (asgn r) (seeds 26190) :=
  moveClause r 26190 (sparseMask 0x1fd084a0856087308ee08f609050969096e097d09cc0a3731c3321b321f375538b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq256 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7382 r) rfl
  let h7 := neg h (eq6715 r) rfl
  let h8 := neg h (eq6713 r) rfl
  let h9 := neg h (eq6669 r) rfl
  let h10 := neg h (eq1206 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTest r.q 1 7 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_10_us r 1 h8)
    (cut1_9_10_7s r h6)
    (cut1_8_10_9s r h5)
    (cut1_10_z_8s r 10 h9)
    (cut7_1_z_10s r 1 h7)
    (cut7_9_z_us r 1 7 h10)
    (cut7_8_z_9p r 1 h13)
    (cut7_10_z_8p r 1 h16)
    (cut9_1_z_10p r 7)
    (cut9_7_z_up r 7 1 h12)
    (cut9_8_z_up r 7 9 h14)
    (cut9_10_z_up r 7 8)
    (cut8_1_9_10p r )
    (cut8_7_9_up r 1 h11)
    (cut8_9_z_up r 9 7 h15)
    (cut8_10_9_up r 8)
    (cut10_1_z_up r 8 10)
    (cut10_7_z_up r 8 1)
    (cut10_9_z_up r 8 7)
    (cut10_8_z_up r 8 9)

theorem seed26191 (r : Model) : Yes (asgn r) (seeds 26191) :=
  moveClause r 26191 (sparseMask 0x2af02d4031107df085609050969098109ca0a370a5f317f31f731f9321d3221329732993791) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq394 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq6776 r) rfl
  let h7 := neg h (eq6775 r) rfl
  let h8 := neg h (eq6716 r) rfl
  let h9 := neg h (eq6714 r) rfl
  let h10 := neg h (eq6696 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 7 9 10 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 2 1 h14)
    (cut1_9_z_7s r 2 h12)
    (cut1_10_z_9s r 2 h11)
    (cut1_2_z_10s r 2 h7)
    (cut7_1_z_us r 1 2 h15)
    (cut7_9_z_us r 1 7 h13)
    (cut7_10_z_9p r 1 h18)
    (cut7_2_z_10s r 1 h8)
    (cut9_1_z_up r 7 2 h16)
    (cut9_7_z_up r 7 1 h17)
    (cut9_10_z_up r 7 9)
    (cut9_2_z_10p r 7)
    (cut10_1_z_up r 9 2)
    (cut10_7_z_up r 9 1)
    (cut10_9_z_up r 9 7)
    (cut10_2_z_up r 9 10)
    (cut2_1_10_us r 2 h6)
    (cut2_7_10_us r 1 h9)
    (cut2_9_10_7s r h5)
    (cut2_10_z_9s r 10 h10)

theorem seed26192 (r : Model) : Yes (asgn r) (seeds 26192) :=
  moveClause r 26192 (sparseMask 0x2af02d4041f07df085609050969098109ca0a370ac3317f31f731fb31ff329532a732a937c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq529 r) rfl
  let h5 := neg h (eq7436 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6774 r) rfl
  let h9 := neg h (eq6699 r) rfl
  let h10 := neg h (eq6697 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 7 9 10 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h14)
    (cut1_9_z_7s r 3 h12)
    (cut1_10_z_9s r 3 h11)
    (cut1_3_z_10s r 3 h10)
    (cut7_1_z_us r 1 3 h15)
    (cut7_9_z_us r 1 7 h13)
    (cut7_10_z_9p r 1 h18)
    (cut7_3_z_10s r 1 h6)
    (cut9_1_z_up r 7 3 h16)
    (cut9_7_z_up r 7 1 h17)
    (cut9_10_z_up r 7 9)
    (cut9_3_z_10p r 7)
    (cut10_1_z_up r 9 3)
    (cut10_7_z_up r 9 1)
    (cut10_9_z_up r 9 7)
    (cut10_3_z_up r 9 10)
    (cut3_1_10_us r 3 h9)
    (cut3_7_10_us r 1 h7)
    (cut3_9_10_7s r h5)
    (cut3_10_z_9s r 10 h8)

theorem seed26193 (r : Model) : Yes (asgn r) (seeds 26193) :=
  moveClause r 26193 (sparseMask 0x2af02d4052707df085609050969098109ca0a370b25317f31f73203320732f132fb32fd37e5) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq661 r) rfl
  let h5 := neg h (eq7454 r) rfl
  let h6 := neg h (eq6826 r) rfl
  let h7 := neg h (eq6825 r) rfl
  let h8 := neg h (eq6820 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6701 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6635 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 1 7 9 10 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 4 1 h14)
    (cut1_9_z_7s r 4 h12)
    (cut1_10_z_9s r 4 h11)
    (cut1_4_z_10s r 4 h10)
    (cut7_1_z_us r 1 4 h15)
    (cut7_9_z_us r 1 7 h13)
    (cut7_10_z_9p r 1 h18)
    (cut7_4_z_10s r 1 h6)
    (cut9_1_z_up r 7 4 h16)
    (cut9_7_z_up r 7 1 h17)
    (cut9_10_z_up r 7 9)
    (cut9_4_z_10p r 7)
    (cut10_1_z_up r 9 4)
    (cut10_7_z_up r 9 1)
    (cut10_9_z_up r 9 7)
    (cut10_4_z_up r 9 10)
    (cut4_1_10_us r 4 h9)
    (cut4_7_10_us r 1 h7)
    (cut4_9_10_7s r h5)
    (cut4_10_z_9s r 10 h8)

theorem seed26194 (r : Model) : Yes (asgn r) (seeds 26194) :=
  moveClause r 26194 (sparseMask 0x26702af041f054705c707df081b097909cd0a370adf0b25318931fb31ff3265329b329d32a732a932d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1393 r) rfl
  let h5 := neg h (eq6804 r) rfl
  let h6 := neg h (eq6784 r) rfl
  let h7 := neg h (eq6783 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6699 r) rfl
  let h12 := neg h (eq6697 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1039 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq741 r) rfl
  let h18 := neg h (eq677 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq309 r) rfl
  fiveTest r.q 1 7 10 3 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_z_us r 4 1 h16)
    (cut1_10_z_7s r 4 h13)
    (cut1_3_z_10s r 4 h12)
    (cut1_4_z_us r 4 3 h18)
    (cut7_1_z_us r 1 4 h19)
    (cut7_10_z_us r 1 7 h14)
    (cut7_3_z_10s r 1 h6)
    (cut7_4_z_us r 1 3 h17)
    (cut10_1_z_up r 7 4)
    (cut10_7_z_up r 7 1)
    (cut10_3_z_up r 7 10)
    (cut10_4_z_up r 7 3)
    (cut3_1_10_us r 4 h11)
    (cut3_7_10_us r 1 h7)
    (cut3_10_z_7s r 10 h10)
    (cut3_4_10_us r 3 h9)
    (cut4_1_z_us r 3 4 h20)
    (cut4_7_z_us r 3 1 h15)
    (cut4_10_z_7s r 3 h5)
    (cut4_3_z_10s r 3 h8)

theorem seed26195 (r : Model) : Yes (asgn r) (seeds 26195) :=
  moveClause r 26195 (sparseMask 0x1df028102af041f063d06af082d097909cd0a370aed30ed3265329f32a132a732a9335f350535333535) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq529 r) rfl
  let h4 := neg h (eq1400 r) rfl
  let h5 := neg h (eq7110 r) rfl
  let h6 := neg h (eq7109 r) rfl
  let h7 := neg h (eq7086 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6784 r) rfl
  let h10 := neg h (eq6783 r) rfl
  let h11 := neg h (eq6780 r) rfl
  let h12 := neg h (eq6779 r) rfl
  let h13 := neg h (eq6750 r) rfl
  let h14 := neg h (eq6562 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1048 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := neg h (eq800 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq322 r) rfl
  fiveTest r.q 1 7 10 3 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_5_us r 1 h14)
    (cut1_10_5_7s r h7)
    (cut1_3_5_10s r h6)
    (cut1_5_z_us r 5 3 h18)
    (cut7_1_z_us r 1 5 h19)
    (cut7_10_z_us r 1 7 h15)
    (cut7_3_z_10s r 1 h9)
    (cut7_5_z_us r 1 3 h17)
    (cut10_1_z_up r 7 5)
    (cut10_7_z_up r 7 1)
    (cut10_3_z_up r 7 10)
    (cut10_5_z_up r 7 3)
    (cut3_1_10_5s r h5)
    (cut3_7_10_us r 1 h10)
    (cut3_10_z_7s r 10 h13)
    (cut3_5_10_us r 3 h12)
    (cut5_1_z_us r 3 5 h20)
    (cut5_7_z_us r 3 1 h16)
    (cut5_10_z_7s r 3 h8)
    (cut5_3_z_10s r 3 h11)

theorem seed26196 (r : Model) : Yes (asgn r) (seeds 26196) :=
  moveClause r 26196 (sparseMask 0x22302af033103bd052707df07f3097909cd0a370a5f0b333189318b320332053207320932d132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1435 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6704 r) rfl
  let h9 := neg h (eq6703 r) rfl
  let h10 := neg h (eq6702 r) rfl
  let h11 := neg h (eq6701 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1019 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := neg h (eq410 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq275 r) rfl
  fiveTest r.q 1 7 10 4 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 2 1 h16)
    (cut1_10_z_7s r 2 h13)
    (cut1_4_z_10s r 2 h11)
    (cut1_2_z_us r 2 4 h18)
    (cut7_1_z_us r 1 2 h19)
    (cut7_10_z_us r 1 7 h14)
    (cut7_4_z_10s r 1 h5)
    (cut7_2_z_us r 1 4 h17)
    (cut10_1_z_up r 7 2)
    (cut10_7_z_up r 7 1)
    (cut10_4_z_up r 7 10)
    (cut10_2_z_up r 7 4)
    (cut4_1_10_us r 2 h9)
    (cut4_7_10_us r 1 h6)
    (cut4_10_z_7s r 10 h7)
    (cut4_2_10_us r 4 h8)
    (cut2_1_z_us r 4 2 h20)
    (cut2_7_z_us r 4 1 h15)
    (cut2_10_z_7s r 4 h12)
    (cut2_4_z_10s r 4 h10)

theorem seed26197 (r : Model) : Yes (asgn r) (seeds 26197) :=
  moveClause r 26197 (sparseMask 0x24502af043f04c5052707df0807097909cd0a370ac30b413189320332073265329b329d32d132fb32fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6826 r) rfl
  let h6 := neg h (eq6825 r) rfl
  let h7 := neg h (eq6804 r) rfl
  let h8 := neg h (eq6778 r) rfl
  let h9 := neg h (eq6777 r) rfl
  let h10 := neg h (eq6750 r) rfl
  let h11 := neg h (eq6703 r) rfl
  let h12 := neg h (eq6701 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1029 r) rfl
  let h16 := neg h (eq1009 r) rfl
  let h17 := neg h (eq612 r) rfl
  let h18 := neg h (eq545 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq292 r) rfl
  fiveTest r.q 1 7 10 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h16)
    (cut1_10_z_7s r 3 h13)
    (cut1_4_z_10s r 3 h12)
    (cut1_3_z_us r 3 4 h18)
    (cut7_1_z_us r 1 3 h19)
    (cut7_10_z_us r 1 7 h14)
    (cut7_4_z_10s r 1 h5)
    (cut7_3_z_us r 1 4 h17)
    (cut10_1_z_up r 7 3)
    (cut10_7_z_up r 7 1)
    (cut10_4_z_up r 7 10)
    (cut10_3_z_up r 7 4)
    (cut4_1_10_us r 3 h11)
    (cut4_7_10_us r 1 h6)
    (cut4_10_z_7s r 10 h7)
    (cut4_3_10_us r 4 h8)
    (cut3_1_z_us r 4 3 h20)
    (cut3_7_z_us r 4 1 h15)
    (cut3_10_z_7s r 4 h10)
    (cut3_4_z_10s r 4 h9)

theorem seed26198 (r : Model) : Yes (asgn r) (seeds 26198) :=
  moveClause r 26198 (sparseMask 0x1e5029902af052707190781083d097909cd0a370b59312d32d132f732f932fb32fd33e7360b36413643) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7245 r) rfl
  let h6 := neg h (eq7244 r) rfl
  let h7 := neg h (eq7217 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6824 r) rfl
  let h12 := neg h (eq6823 r) rfl
  let h13 := neg h (eq6804 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 7 10 4 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_6_us r 1 h14)
    (cut1_10_6_7s r h7)
    (cut1_4_6_10s r h6)
    (cut1_6_z_us r 6 4 h18)
    (cut7_1_z_us r 1 6 h19)
    (cut7_10_z_us r 1 7 h15)
    (cut7_4_z_10s r 1 h9)
    (cut7_6_z_us r 1 4 h17)
    (cut10_1_z_up r 7 6)
    (cut10_7_z_up r 7 1)
    (cut10_4_z_up r 7 10)
    (cut10_6_z_up r 7 4)
    (cut4_1_10_6s r h5)
    (cut4_7_10_us r 1 h10)
    (cut4_10_z_7s r 10 h13)
    (cut4_6_10_us r 4 h12)
    (cut6_1_z_us r 4 6 h20)
    (cut6_7_z_us r 4 1 h16)
    (cut6_10_z_7s r 4 h8)
    (cut6_4_z_10s r 4 h11)

theorem seed26199 (r : Model) : Yes (asgn r) (seeds 26199) :=
  moveClause r 26199 (sparseMask 0x1f102c3052705d8084b088f08ef097909cd09d00a370b6b31af31b332d132fb32fd32ff3725381f3821) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1463 r) rfl
  let h5 := neg h (eq7484 r) rfl
  let h6 := neg h (eq7483 r) rfl
  let h7 := neg h (eq7358 r) rfl
  let h8 := neg h (eq6827 r) rfl
  let h9 := neg h (eq6826 r) rfl
  let h10 := neg h (eq6825 r) rfl
  let h11 := neg h (eq6804 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq749 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 10 4 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_8_us r 1 h13)
    (cut1_10_8_7s r h7)
    (cut1_4_8_10s r h6)
    (cut1_8_z_us r 8 4 h16)
    (cut7_1_z_8s r 1 h12)
    (cut7_10_z_us r 1 7 h14)
    (cut7_4_z_10s r 1 h9)
    (cut7_8_z_us r 1 4 h15)
    (cut10_1_z_up r 7 8)
    (cut10_7_z_up r 7 1)
    (cut10_4_z_up r 7 10)
    (cut10_8_z_up r 7 4)
    (cut4_1_10_8s r h5)
    (cut4_7_10_us r 1 h10)
    (cut4_10_z_7s r 10 h11)
    (cut4_8_10_us r 4 h8)
    (cut8_1_z_us r 4 8 h18)
    (cut8_7_z_us r 4 1 h17)
    (cut8_10_z_up r 4 7 h20)
    (cut8_4_z_10p r 4 h19)

theorem seed26200 (r : Model) : Yes (asgn r) (seeds 26200) :=
  moveClause r 26200 (sparseMask 0x1f702d40527085609210969097909cd0a370b7131e731eb32d132fb32fd3301373d38a738a9) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq661 r) rfl
  let h4 := neg h (eq1466 r) rfl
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
  fiveTest r.q 1 7 10 4 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h13)
    (cut1_10_9_7s r h7)
    (cut1_4_9_10s r h6)
    (cut1_9_z_us r 9 4 h16)
    (cut7_1_z_9s r 1 h12)
    (cut7_10_z_us r 1 7 h14)
    (cut7_4_z_10s r 1 h9)
    (cut7_9_z_us r 1 4 h15)
    (cut10_1_z_up r 7 9)
    (cut10_7_z_up r 7 1)
    (cut10_4_z_up r 7 10)
    (cut10_9_z_up r 7 4)
    (cut4_1_10_9s r h5)
    (cut4_7_10_us r 1 h10)
    (cut4_10_z_7s r 10 h11)
    (cut4_9_10_us r 4 h8)
    (cut9_1_z_up r 4 9 h17)
    (cut9_7_z_up r 4 1 h18)
    (cut9_10_z_up r 4 7)
    (cut9_4_z_10p r 4)

theorem seed26201 (r : Model) : Yes (asgn r) (seeds 26201) :=
  moveClause r 26201 (sparseMask 0x2af050905c7062107df097909cd0a370b2530d730db3189320b320f32b132f332f5335f3391339335dd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq7194 r) rfl
  let h6 := neg h (eq6901 r) rfl
  let h7 := neg h (eq6900 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := neg h (eq6822 r) rfl
  let h10 := neg h (eq6821 r) rfl
  let h11 := neg h (eq6788 r) rfl
  let h12 := neg h (eq6707 r) rfl
  let h13 := neg h (eq6705 r) rfl
  let h14 := neg h (eq6640 r) rfl
  let h15 := neg h (eq6553 r) rfl
  let h16 := neg h (eq6551 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq741 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 10 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 4 1 h18)
    (cut1_10_z_7s r 4 h14)
    (cut1_5_z_10s r 4 h13)
    (cut1_4_z_5s r 4 h16)
    (cut7_1_z_us r 1 4 h20)
    (cut7_10_z_us r 1 7 h17)
    (cut7_5_z_10s r 1 h6)
    (cut7_4_z_us r 1 5 h19)
    (cut10_1_z_up r 7 4)
    (cut10_7_z_up r 7 1)
    (cut10_5_z_up r 7 10)
    (cut10_4_z_up r 7 5)
    (cut5_1_10_us r 4 h12)
    (cut5_7_10_us r 1 h7)
    (cut5_10_z_7s r 10 h8)
    (cut5_4_10_us r 5 h9)
    (cut4_1_5_us r 4 h15)
    (cut4_7_5_us r 1 h11)
    (cut4_10_5_7s r h5)
    (cut4_5_z_10s r 5 h10)

theorem seed26202 (r : Model) : Yes (asgn r) (seeds 26202) :=
  moveClause r 26202 (sparseMask 0x1e5029902af062106e70781083d097909cd0a3730e3312d335f338b338d3391339333e7360b36453647) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq786 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7247 r) rfl
  let h6 := neg h (eq7246 r) rfl
  let h7 := neg h (eq7217 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6898 r) rfl
  let h12 := neg h (eq6897 r) rfl
  let h13 := neg h (eq6875 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq6557 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1056 r) rfl
  let h18 := neg h (eq962 r) rfl
  let h19 := neg h (eq345 r) rfl
  let h20 := neg h (eq334 r) rfl
  fiveTest r.q 1 7 10 5 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_6_us r 1 h14)
    (cut1_10_6_7s r h7)
    (cut1_5_6_10s r h6)
    (cut1_6_z_5s r 6 h15)
    (cut7_1_z_us r 1 6 h19)
    (cut7_10_z_us r 1 7 h16)
    (cut7_5_z_10s r 1 h9)
    (cut7_6_z_us r 1 5 h18)
    (cut10_1_z_up r 7 6)
    (cut10_7_z_up r 7 1)
    (cut10_5_z_up r 7 10)
    (cut10_6_z_up r 7 5)
    (cut5_1_10_6s r h5)
    (cut5_7_10_us r 1 h10)
    (cut5_10_z_7s r 10 h13)
    (cut5_6_10_us r 5 h12)
    (cut6_1_z_us r 5 6 h20)
    (cut6_7_z_us r 5 1 h17)
    (cut6_10_z_7s r 5 h8)
    (cut6_5_z_10s r 5 h11)

theorem seed26203 (r : Model) : Yes (asgn r) (seeds 26203) :=
  moveClause r 26203 (sparseMask 0x2af040704c506ff07df097909cd0a370ac331113115318932133217324932a332a533e73407340936a3) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq517 r) rfl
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
  fiveTest r.q 1 7 10 6 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h18)
    (cut1_10_z_7s r 3 h14)
    (cut1_6_z_10s r 3 h13)
    (cut1_3_z_6s r 3 h16)
    (cut7_1_z_us r 1 3 h20)
    (cut7_10_z_us r 1 7 h17)
    (cut7_6_z_10s r 1 h6)
    (cut7_3_z_us r 1 6 h19)
    (cut10_1_z_up r 7 3)
    (cut10_7_z_up r 7 1)
    (cut10_6_z_up r 7 10)
    (cut10_3_z_up r 7 6)
    (cut6_1_10_us r 3 h12)
    (cut6_7_10_us r 1 h7)
    (cut6_10_z_7s r 10 h8)
    (cut6_3_10_us r 6 h9)
    (cut3_1_6_us r 3 h15)
    (cut3_7_6_us r 1 h11)
    (cut3_10_6_7s r h5)
    (cut3_6_z_10s r 6 h10)

theorem seed26204 (r : Model) : Yes (asgn r) (seeds 26204) :=
  moveClause r 26204 (sparseMask 0x1df02af060906af06ff097909cd0a3730ed3121312532173341338b338d33e7340734093505353b36fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq774 r) rfl
  let h5 := neg h (eq7337 r) rfl
  let h6 := neg h (eq7113 r) rfl
  let h7 := neg h (eq7086 r) rfl
  let h8 := neg h (eq6960 r) rfl
  let h9 := neg h (eq6959 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6898 r) rfl
  let h12 := neg h (eq6897 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6711 r) rfl
  let h15 := neg h (eq6590 r) rfl
  let h16 := neg h (eq6588 r) rfl
  let h17 := neg h (eq6562 r) rfl
  let h18 := neg h (eq1256 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTest r.q 1 7 10 6 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_5_us r 1 h17)
    (cut1_10_5_7s r h7)
    (cut1_6_5_10s r h6)
    (cut1_5_z_6s r 5 h16)
    (cut7_1_z_us r 1 5 h20)
    (cut7_10_z_us r 1 7 h18)
    (cut7_6_z_10s r 1 h8)
    (cut7_5_z_us r 1 6 h19)
    (cut10_1_z_up r 7 5)
    (cut10_7_z_up r 7 1)
    (cut10_6_z_up r 7 10)
    (cut10_5_z_up r 7 6)
    (cut6_1_10_us r 5 h14)
    (cut6_7_10_us r 1 h9)
    (cut6_10_z_7s r 10 h10)
    (cut6_5_10_us r 6 h11)
    (cut5_1_6_us r 5 h15)
    (cut5_7_6_us r 1 h13)
    (cut5_10_6_7s r h5)
    (cut5_6_z_10s r 6 h12)

theorem seed26205 (r : Model) : Yes (asgn r) (seeds 26205) :=
  moveClause r 26205 (sparseMask 0x1f102c306ff078e084b086908ef097909cd09d00a37313731af31b333e734073409340d372538273829) (by decide +kernel) fun h =>
  let h0 := neg h (eq250 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7488 r) rfl
  let h6 := neg h (eq7487 r) rfl
  let h7 := neg h (eq7358 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6943 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6599 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 10 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_8_us r 1 h13)
    (cut1_10_8_7s r h7)
    (cut1_6_8_10s r h6)
    (cut1_8_z_6s r 8 h14)
    (cut7_1_z_8s r 1 h12)
    (cut7_10_z_us r 1 7 h15)
    (cut7_6_z_10s r 1 h9)
    (cut7_8_z_us r 1 6 h16)
    (cut10_1_z_up r 7 8)
    (cut10_7_z_up r 7 1)
    (cut10_6_z_up r 7 10)
    (cut10_8_z_up r 7 6)
    (cut6_1_10_8s r h5)
    (cut6_7_10_us r 1 h10)
    (cut6_10_z_7s r 10 h11)
    (cut6_8_10_us r 6 h8)
    (cut8_1_z_us r 6 8 h18)
    (cut8_7_z_us r 6 1 h17)
    (cut8_10_z_up r 6 7 h20)
    (cut8_6_z_10p r 6 h19)

theorem seed26206 (r : Model) : Yes (asgn r) (seeds 26206) :=
  moveClause r 26206 (sparseMask 0x2af02c0030503ce07df0848087908ec097909cd09d00a370a5f318931b131b532233225326732693769) (by decide +kernel) fun h =>
  let h0 := neg h (eq1329 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq388 r) rfl
  let h5 := neg h (eq7392 r) rfl
  let h6 := neg h (eq6752 r) rfl
  let h7 := neg h (eq6751 r) rfl
  let h8 := neg h (eq6718 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6662 r) rfl
  let h11 := neg h (eq6660 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq488 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 10 8 2 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 2 1 h14)
    (cut1_10_z_7s r 2 h12)
    (cut1_8_z_10s r 2 h9)
    (cut1_2_z_8s r 2 h7)
    (cut7_1_z_us r 1 2 h15)
    (cut7_10_z_us r 1 7 h13)
    (cut7_8_z_10p r 1 h19)
    (cut7_2_z_8s r 1 h10)
    (cut10_1_z_up r 7 2)
    (cut10_7_z_up r 7 1)
    (cut10_8_z_up r 7 10)
    (cut10_2_z_up r 7 8)
    (cut8_1_10_up r 2 h16)
    (cut8_7_10_up r 1 h18)
    (cut8_10_z_up r 10 7 h20)
    (cut8_2_10_up r 8 h17)
    (cut2_1_8_us r 2 h6)
    (cut2_7_8_us r 1 h11)
    (cut2_10_8_7s r h5)
    (cut2_8_z_10s r 8 h8)

theorem seed26207 (r : Model) : Yes (asgn r) (seeds 26207) :=
  moveClause r 26207 (sparseMask 0x2af02c0041304d607df0848087908ec097909cd09d00a370ac33189318f319332233277327932ab37a1) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq523 r) rfl
  let h5 := neg h (eq7420 r) rfl
  let h6 := neg h (eq6785 r) rfl
  let h7 := neg h (eq6760 r) rfl
  let h8 := neg h (eq6759 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6645 r) rfl
  let h11 := neg h (eq6643 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 10 8 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 3 1 h14)
    (cut1_10_z_7s r 3 h12)
    (cut1_8_z_10s r 3 h9)
    (cut1_3_z_8s r 3 h11)
    (cut7_1_z_us r 1 3 h15)
    (cut7_10_z_us r 1 7 h13)
    (cut7_8_z_10p r 1 h19)
    (cut7_3_z_8s r 1 h7)
    (cut10_1_z_up r 7 3)
    (cut10_7_z_up r 7 1)
    (cut10_8_z_up r 7 10)
    (cut10_3_z_up r 7 8)
    (cut8_1_10_up r 3 h16)
    (cut8_7_10_up r 1 h18)
    (cut8_10_z_up r 10 7 h20)
    (cut8_3_10_up r 8 h17)
    (cut3_1_8_us r 3 h10)
    (cut3_7_8_us r 1 h8)
    (cut3_10_8_7s r h5)
    (cut3_8_z_10s r 8 h6)

theorem seed26208 (r : Model) : Yes (asgn r) (seeds 26208) :=
  moveClause r 26208 (sparseMask 0x2af02c0051b05d807df0848087908ec097909cd09d00a370b2531893197319b322332db32dd32ff37cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq655 r) rfl
  let h5 := neg h (eq7442 r) rfl
  let h6 := neg h (eq6827 r) rfl
  let h7 := neg h (eq6810 r) rfl
  let h8 := neg h (eq6809 r) rfl
  let h9 := neg h (eq6717 r) rfl
  let h10 := neg h (eq6649 r) rfl
  let h11 := neg h (eq6647 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq749 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 10 8 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 4 1 h14)
    (cut1_10_z_7s r 4 h12)
    (cut1_8_z_10s r 4 h9)
    (cut1_4_z_8s r 4 h11)
    (cut7_1_z_us r 1 4 h15)
    (cut7_10_z_us r 1 7 h13)
    (cut7_8_z_10p r 1 h19)
    (cut7_4_z_8s r 1 h7)
    (cut10_1_z_up r 7 4)
    (cut10_7_z_up r 7 1)
    (cut10_8_z_up r 7 10)
    (cut10_4_z_up r 7 8)
    (cut8_1_10_up r 4 h16)
    (cut8_7_10_up r 1 h18)
    (cut8_10_z_up r 10 7 h20)
    (cut8_4_10_up r 8 h17)
    (cut4_1_8_us r 4 h10)
    (cut4_7_8_us r 1 h8)
    (cut4_10_8_7s r h5)
    (cut4_8_z_10s r 8 h6)

theorem seed26209 (r : Model) : Yes (asgn r) (seeds 26209) :=
  moveClause r 26209 (sparseMask 0x1df02af02c0061506be0848087908ec097909cd09d00a3730ed319f31a33369336b33973505353f37ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq780 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7115 r) rfl
  let h7 := neg h (eq7086 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6653 r) rfl
  let h12 := neg h (eq6651 r) rfl
  let h13 := neg h (eq6562 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq353 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 10 8 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_5_us r 1 h13)
    (cut1_10_5_7s r h7)
    (cut1_8_5_10s r h6)
    (cut1_5_z_8s r 5 h12)
    (cut7_1_z_us r 1 5 h15)
    (cut7_10_z_us r 1 7 h14)
    (cut7_8_z_10p r 1 h19)
    (cut7_5_z_8s r 1 h9)
    (cut10_1_z_up r 7 5)
    (cut10_7_z_up r 7 1)
    (cut10_8_z_up r 7 10)
    (cut10_5_z_up r 7 8)
    (cut8_1_10_up r 5 h16)
    (cut8_7_10_up r 1 h18)
    (cut8_10_z_up r 10 7 h20)
    (cut8_5_10_up r 8 h17)
    (cut5_1_8_us r 5 h11)
    (cut5_7_8_us r 1 h10)
    (cut5_10_8_7s r h5)
    (cut5_8_z_10s r 8 h8)

theorem seed26210 (r : Model) : Yes (asgn r) (seeds 26210) :=
  moveClause r 26210 (sparseMask 0x1e502af02c006f3078e0848087908ec097909c609cd09d00a37312d31a731ab33eb33ed340d360b364b) (by decide +kernel) fun h =>
  let h0 := neg h (eq244 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7249 r) rfl
  let h6 := neg h (eq7217 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq6594 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq345 r) rfl
  let h15 := pos h (eq353 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 10 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_6_us r 1 h12)
    (cut1_10_6_7s r h6)
    (cut1_8_6_10s r h5)
    (cut1_6_z_8s r 6 h11)
    (cut7_1_z_us r 1 6 h14)
    (cut7_10_z_us r 1 7 h13)
    (cut7_8_z_10p r 1 h18)
    (cut7_6_z_8s r 1 h8)
    (cut10_1_z_up r 7 6)
    (cut10_7_z_up r 7 1)
    (cut10_8_z_up r 7 10)
    (cut10_6_z_up r 7 8)
    (cut8_1_10_up r 6 h15)
    (cut8_7_10_up r 1 h17)
    (cut8_10_z_up r 10 7 h20)
    (cut8_6_10_up r 8 h16)
    (cut6_1_8_us r 6 h10)
    (cut6_7_8_us r 1 h9)
    (cut6_10_8_7p r h19)
    (cut6_8_z_10s r 8 h7)

theorem seed26211 (r : Model) : Yes (asgn r) (seeds 26211) :=
  moveClause r 26211 (sparseMask 0x1f702d408480856087908ec09090968097909cd09d00a3731bb31e731eb373d38b5) (by decide +kernel) fun h =>
  let h0 := neg h (eq253 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7558 r) rfl
  let h6 := neg h (eq7370 r) rfl
  let h7 := neg h (eq6689 r) rfl
  let h8 := neg h (eq6687 r) rfl
  let h9 := neg h (eq6665 r) rfl
  let h10 := neg h (eq1256 r) rfl
  let h11 := pos h (eq363 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 1 7 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_7_9_us r 1 h8)
    (cut1_10_9_7s r h6)
    (cut1_8_9_10s r h5)
    (cut1_9_z_8s r 9 h9)
    (cut7_1_z_9s r 1 h7)
    (cut7_10_z_us r 1 7 h10)
    (cut7_8_z_10p r 1 h14)
    (cut7_9_z_8p r 1 h15)
    (cut10_1_z_up r 7 9)
    (cut10_7_z_up r 7 1)
    (cut10_8_z_up r 7 10)
    (cut10_9_z_up r 7 8)
    (cut8_1_10_9p r )
    (cut8_7_10_up r 1 h12)
    (cut8_10_z_up r 10 7 h16)
    (cut8_9_10_up r 8)
    (cut9_1_z_up r 8 9 h11)
    (cut9_7_z_up r 8 1 h13)
    (cut9_10_z_up r 8 7)
    (cut9_8_z_10p r 8)

theorem seed26212 (r : Model) : Yes (asgn r) (seeds 26212) :=
  moveClause r 26212 (sparseMask 0x2af052107df090f0966097909cd0a370b25318931cf31d3322732eb32ed330137d9) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1309 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq658 r) rfl
  let h5 := neg h (eq7448 r) rfl
  let h6 := neg h (eq6828 r) rfl
  let h7 := neg h (eq6818 r) rfl
  let h8 := neg h (eq6817 r) rfl
  let h9 := neg h (eq6719 r) rfl
  let h10 := neg h (eq6677 r) rfl
  let h11 := neg h (eq6675 r) rfl
  let h12 := neg h (eq6640 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1009 r) rfl
  let h15 := neg h (eq345 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 1 7 10 9 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_7_z_us r 4 1 h14)
    (cut1_10_z_7s r 4 h12)
    (cut1_9_z_10s r 4 h9)
    (cut1_4_z_9s r 4 h11)
    (cut7_1_z_us r 1 4 h15)
    (cut7_10_z_us r 1 7 h13)
    (cut7_9_z_10p r 1 h16)
    (cut7_4_z_9s r 1 h7)
    (cut10_1_z_up r 7 4)
    (cut10_7_z_up r 7 1)
    (cut10_9_z_up r 7 10)
    (cut10_4_z_up r 7 9)
    (cut9_1_10_up r 4)
    (cut9_7_10_up r 1)
    (cut9_10_z_up r 10 7)
    (cut9_4_10_up r 9)
    (cut4_1_9_us r 4 h10)
    (cut4_7_9_us r 1 h8)
    (cut4_10_9_7s r h5)
    (cut4_9_z_10s r 9 h6)

theorem seed26213 (r : Model) : Yes (asgn r) (seeds 26213) :=
  moveClause r 26213 (sparseMask 0x19002d01ab028102c3038f03d1063d065506c1087d08a108d50a410a5d0a8b3095309b30f330f730fb322b322d34ab34ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1351 r) rfl
  let h5 := neg h (eq7042 r) rfl
  let h6 := neg h (eq7041 r) rfl
  let h7 := neg h (eq6722 r) rfl
  let h8 := neg h (eq6721 r) rfl
  let h9 := neg h (eq6569 r) rfl
  let h10 := neg h (eq6567 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq812 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq457 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 1 8 0 2 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_5_us r 1 h10)
    (cut1_0_5_8s r h5)
    (cut1_2_5_us r 0 h8)
    (cut1_5_z_us r 5 2 h19)
    (cut8_1_z_us r 1 5 h22)
    (cut8_0_z_us r 1 8 h24)
    (cut8_2_z_us r 1 0 h20)
    (cut8_5_z_us r 1 2 h17)
    (cut0_1_8_5s r h6)
    (cut0_8_z_us r 8 1 h16)
    (cut0_2_8_us r 0 h13)
    (cut0_5_8_us r 2 h11)
    (cut2_1_z_5s r 0 h7)
    (cut2_8_z_us r 0 1 h15)
    (cut2_0_z_8s r 0 h12)
    (cut2_5_z_us r 0 2 h18)
    (cut5_1_z_us r 2 5 h23)
    (cut5_8_z_us r 2 1 h14)
    (cut5_0_z_8s r 2 h9)
    (cut5_2_z_us r 2 0 h21)

theorem seed26214 (r : Model) : Yes (asgn r) (seeds 26214) :=
  moveClause r 26214 (sparseMask 0x19003701ab029902c303a703d10719072f0791087d08a108e30a410a5d0a973095309b31333137313b323d323f34bb34bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7050 r) rfl
  let h6 := neg h (eq7049 r) rfl
  let h7 := neg h (eq6731 r) rfl
  let h8 := neg h (eq6730 r) rfl
  let h9 := neg h (eq6601 r) rfl
  let h10 := neg h (eq6599 r) rfl
  let h11 := neg h (eq6597 r) rfl
  let h12 := neg h (eq6521 r) rfl
  let h13 := neg h (eq6518 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq490 r) rfl
  let h21 := neg h (eq469 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 1 8 0 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_6_us r 1 h10)
    (cut1_0_6_8s r h5)
    (cut1_2_6_us r 0 h8)
    (cut1_6_z_us r 6 2 h19)
    (cut8_1_z_us r 1 6 h22)
    (cut8_0_z_us r 1 8 h24)
    (cut8_2_z_us r 1 0 h20)
    (cut8_6_z_us r 1 2 h17)
    (cut0_1_8_6s r h6)
    (cut0_8_z_us r 8 1 h16)
    (cut0_2_8_us r 0 h13)
    (cut0_6_8_us r 2 h11)
    (cut2_1_z_6s r 0 h7)
    (cut2_8_z_us r 0 1 h15)
    (cut2_0_z_8s r 0 h12)
    (cut2_6_z_us r 0 2 h18)
    (cut6_1_z_us r 2 6 h23)
    (cut6_8_z_us r 2 1 h14)
    (cut6_0_z_8s r 2 h9)
    (cut6_2_z_us r 2 0 h21)

theorem seed26215 (r : Model) : Yes (asgn r) (seeds 26215) :=
  moveClause r 26215 (sparseMask 0x19003701ab029902c304af04d9071907450791087d08b308e30a410ac10af93097309d3111311531333137313b34bb34bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7050 r) rfl
  let h6 := neg h (eq7049 r) rfl
  let h7 := neg h (eq6601 r) rfl
  let h8 := neg h (eq6599 r) rfl
  let h9 := neg h (eq6597 r) rfl
  let h10 := neg h (eq6582 r) rfl
  let h11 := neg h (eq6580 r) rfl
  let h12 := neg h (eq6522 r) rfl
  let h13 := neg h (eq6519 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq601 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 1 8 0 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_6_us r 1 h8)
    (cut1_0_6_8s r h5)
    (cut1_3_6_us r 0 h11)
    (cut1_6_z_us r 6 3 h19)
    (cut8_1_z_us r 1 6 h22)
    (cut8_0_z_us r 1 8 h24)
    (cut8_3_z_us r 1 0 h20)
    (cut8_6_z_us r 1 3 h17)
    (cut0_1_8_6s r h6)
    (cut0_8_z_us r 8 1 h16)
    (cut0_3_8_us r 0 h13)
    (cut0_6_8_us r 3 h9)
    (cut3_1_z_6s r 0 h10)
    (cut3_8_z_us r 0 1 h15)
    (cut3_0_z_8s r 0 h12)
    (cut3_6_z_us r 0 3 h18)
    (cut6_1_z_us r 3 6 h23)
    (cut6_8_z_us r 3 1 h14)
    (cut6_0_z_8s r 3 h7)
    (cut6_3_z_us r 3 0 h21)

theorem seed26216 (r : Model) : Yes (asgn r) (seeds 26216) :=
  moveClause r 26216 (sparseMask 0x19002d01ab028102c3059905db063d068506c1087d08c508d50a410b230b4d30c330c530d730db30f330f730fb34ab34ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq24 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1448 r) rfl
  let h5 := neg h (eq7042 r) rfl
  let h6 := neg h (eq7041 r) rfl
  let h7 := neg h (eq6569 r) rfl
  let h8 := neg h (eq6567 r) rfl
  let h9 := neg h (eq6565 r) rfl
  let h10 := neg h (eq6553 r) rfl
  let h11 := neg h (eq6551 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq322 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 1 8 0 4 5 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_5_us r 1 h8)
    (cut1_0_5_8s r h5)
    (cut1_4_5_us r 0 h11)
    (cut1_5_z_us r 5 4 h19)
    (cut8_1_z_us r 1 5 h22)
    (cut8_0_z_us r 1 8 h24)
    (cut8_4_z_us r 1 0 h20)
    (cut8_5_z_us r 1 4 h17)
    (cut0_1_8_5s r h6)
    (cut0_8_z_us r 8 1 h16)
    (cut0_4_8_us r 0 h13)
    (cut0_5_8_us r 4 h9)
    (cut4_1_z_5s r 0 h10)
    (cut4_8_z_us r 0 1 h15)
    (cut4_0_z_8s r 0 h12)
    (cut4_5_z_us r 0 4 h18)
    (cut5_1_z_us r 4 5 h23)
    (cut5_8_z_us r 4 1 h14)
    (cut5_0_z_8s r 4 h7)
    (cut5_4_z_us r 4 0 h21)

theorem seed26217 (r : Model) : Yes (asgn r) (seeds 26217) :=
  moveClause r 26217 (sparseMask 0x19003701ab029902c305b105db0719075b0791087d08c508e30a410b230b5930c330c53119311d31333137313b34bb34bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1454 r) rfl
  let h5 := neg h (eq7050 r) rfl
  let h6 := neg h (eq7049 r) rfl
  let h7 := neg h (eq6601 r) rfl
  let h8 := neg h (eq6599 r) rfl
  let h9 := neg h (eq6597 r) rfl
  let h10 := neg h (eq6586 r) rfl
  let h11 := neg h (eq6584 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq943 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq730 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 1 8 0 4 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_6_us r 1 h8)
    (cut1_0_6_8s r h5)
    (cut1_4_6_us r 0 h11)
    (cut1_6_z_us r 6 4 h19)
    (cut8_1_z_us r 1 6 h22)
    (cut8_0_z_us r 1 8 h24)
    (cut8_4_z_us r 1 0 h20)
    (cut8_6_z_us r 1 4 h17)
    (cut0_1_8_6s r h6)
    (cut0_8_z_us r 8 1 h16)
    (cut0_4_8_us r 0 h13)
    (cut0_6_8_us r 4 h9)
    (cut4_1_z_6s r 0 h10)
    (cut4_8_z_us r 0 1 h15)
    (cut4_0_z_8s r 0 h12)
    (cut4_6_z_us r 0 4 h18)
    (cut6_1_z_us r 4 6 h23)
    (cut6_8_z_us r 4 1 h14)
    (cut6_0_z_8s r 4 h7)
    (cut6_4_z_us r 4 0 h21)

theorem seed26218 (r : Model) : Yes (asgn r) (seeds 26218) :=
  moveClause r 26218 (sparseMask 0x19004101ab02af02c305c705db07df081b084b087d08c508ef0a410b230b6330c330c53159315d31713175317934c734c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1427 r) rfl
  let h4 := neg h (eq1459 r) rfl
  let h5 := neg h (eq7056 r) rfl
  let h6 := neg h (eq7055 r) rfl
  let h7 := neg h (eq6632 r) rfl
  let h8 := neg h (eq6630 r) rfl
  let h9 := neg h (eq6628 r) rfl
  let h10 := neg h (eq6618 r) rfl
  let h11 := neg h (eq6616 r) rfl
  let h12 := neg h (eq6542 r) rfl
  let h13 := neg h (eq6541 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1039 r) rfl
  let h19 := neg h (eq1009 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq741 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 1 8 0 4 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_7_us r 1 h8)
    (cut1_0_7_8s r h5)
    (cut1_4_7_us r 0 h11)
    (cut1_7_z_us r 7 4 h19)
    (cut8_1_z_us r 1 7 h22)
    (cut8_0_z_us r 1 8 h24)
    (cut8_4_z_us r 1 0 h20)
    (cut8_7_z_us r 1 4 h17)
    (cut0_1_8_7s r h6)
    (cut0_8_z_us r 8 1 h16)
    (cut0_4_8_us r 0 h13)
    (cut0_7_8_us r 4 h9)
    (cut4_1_z_7s r 0 h10)
    (cut4_8_z_us r 0 1 h15)
    (cut4_0_z_8s r 0 h12)
    (cut4_7_z_us r 0 4 h18)
    (cut7_1_z_us r 4 7 h23)
    (cut7_8_z_us r 4 1 h14)
    (cut7_0_z_8s r 4 h7)
    (cut7_4_z_us r 4 0 h21)

theorem seed26219 (r : Model) : Yes (asgn r) (seeds 26219) :=
  moveClause r 26219 (sparseMask 0x19003701ab029902c3069b06c106e7076f0791087d08d508e30a410b8130e330f330fb312131253137313b334334bb34bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq29 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq885 r) rfl
  let h5 := neg h (eq7050 r) rfl
  let h6 := neg h (eq7049 r) rfl
  let h7 := neg h (eq6861 r) rfl
  let h8 := neg h (eq6601 r) rfl
  let h9 := neg h (eq6599 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6588 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq6557 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1132 r) rfl
  let h17 := neg h (eq1088 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := neg h (eq953 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq334 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 1 8 0 5 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_6_us r 1 h9)
    (cut1_0_6_8s r h5)
    (cut1_5_6_us r 0 h11)
    (cut1_6_z_5s r 6 h14)
    (cut8_1_z_us r 1 6 h22)
    (cut8_0_z_us r 1 8 h24)
    (cut8_5_z_us r 1 0 h20)
    (cut8_6_z_us r 1 5 h18)
    (cut0_1_8_6s r h6)
    (cut0_8_z_us r 8 1 h17)
    (cut0_5_8_us r 0 h13)
    (cut0_6_8_5s r h7)
    (cut5_1_z_6s r 0 h10)
    (cut5_8_z_us r 0 1 h16)
    (cut5_0_z_8s r 0 h12)
    (cut5_6_z_us r 0 5 h19)
    (cut6_1_z_us r 5 6 h23)
    (cut6_8_z_us r 5 1 h15)
    (cut6_0_z_8s r 5 h8)
    (cut6_5_z_us r 5 0 h21)

theorem seed26220 (r : Model) : Yes (asgn r) (seeds 26220) :=
  moveClause r 26220 (sparseMask 0x19005501ab01c002c202d406c106d0087d08d508f608fd0957096e0a410b8130f330fb310131d731db31ef338134d334d5) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1474 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7062 r) rfl
  let h6 := neg h (eq7061 r) rfl
  let h7 := neg h (eq6892 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6681 r) rfl
  let h10 := neg h (eq6679 r) rfl
  let h11 := neg h (eq6572 r) rfl
  let h12 := neg h (eq6569 r) rfl
  let h13 := neg h (eq6565 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 0 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h8)
    (cut1_0_9_8s r h5)
    (cut1_5_9_us r 0 h10)
    (cut1_9_z_5s r 9 h11)
    (cut8_1_z_9p r 1 h20)
    (cut8_0_z_us r 1 8 h18)
    (cut8_5_z_us r 1 0 h17)
    (cut8_9_z_up r 1 5 h24)
    (cut0_1_8_9s r h6)
    (cut0_8_z_us r 8 1 h16)
    (cut0_5_8_us r 0 h13)
    (cut0_9_8_5s r h7)
    (cut5_1_z_9s r 0 h9)
    (cut5_8_z_us r 0 1 h15)
    (cut5_0_z_8s r 0 h12)
    (cut5_9_z_us r 0 5 h14)
    (cut9_1_z_up r 5 9 h21)
    (cut9_8_z_up r 5 1 h23)
    (cut9_0_z_up r 5 8 h19)
    (cut9_5_z_up r 5 0 h22)

theorem seed26221 (r : Model) : Yes (asgn r) (seeds 26221) :=
  moveClause r 26221 (sparseMask 0x19004101ab02af02c30781079107b5083d084b087d08e308ef0a410bc7312d3133313b3169316d3175317933dd34c734c9) (by decide +kernel) fun h =>
  let h0 := neg h (eq34 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq14 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7056 r) rfl
  let h6 := neg h (eq7055 r) rfl
  let h7 := neg h (eq6938 r) rfl
  let h8 := neg h (eq6632 r) rfl
  let h9 := neg h (eq6630 r) rfl
  let h10 := neg h (eq6626 r) rfl
  let h11 := neg h (eq6624 r) rfl
  let h12 := neg h (eq6601 r) rfl
  let h13 := neg h (eq6597 r) rfl
  let h14 := neg h (eq6594 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq1088 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 1 8 0 6 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_7_us r 1 h9)
    (cut1_0_7_8s r h5)
    (cut1_6_7_us r 0 h11)
    (cut1_7_z_6s r 7 h14)
    (cut8_1_z_us r 1 7 h22)
    (cut8_0_z_us r 1 8 h24)
    (cut8_6_z_us r 1 0 h20)
    (cut8_7_z_us r 1 6 h18)
    (cut0_1_8_7s r h6)
    (cut0_8_z_us r 8 1 h17)
    (cut0_6_8_us r 0 h13)
    (cut0_7_8_6s r h7)
    (cut6_1_z_7s r 0 h10)
    (cut6_8_z_us r 0 1 h16)
    (cut6_0_z_8s r 0 h12)
    (cut6_7_z_us r 0 6 h19)
    (cut7_1_z_us r 6 7 h23)
    (cut7_8_z_us r 6 1 h15)
    (cut7_0_z_8s r 6 h8)
    (cut7_6_z_us r 6 0 h21)

theorem seed26222 (r : Model) : Yes (asgn r) (seeds 26222) :=
  moveClause r 26222 (sparseMask 0x55009701ab01c002c202d403d103e2087d08a108f609130921096e09d10a410c8d3095309b309f30a531bd31ef37ff3801) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7468 r) rfl
  let h6 := neg h (eq7467 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6666 r) rfl
  let h9 := neg h (eq6526 r) rfl
  let h10 := neg h (eq6523 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 2 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h7)
    (cut1_2_9_8s r h6)
    (cut1_0_9_us r 2 h9)
    (cut1_9_z_us r 9 0 h13)
    (cut8_1_z_9p r 1 h20)
    (cut8_2_z_us r 1 8 h17)
    (cut8_0_z_us r 1 2 h18)
    (cut8_9_z_up r 1 0 h24)
    (cut2_1_8_9s r h5)
    (cut2_8_z_us r 8 1 h15)
    (cut2_0_8_us r 2 h11)
    (cut2_9_8_us r 0 h8)
    (cut0_1_z_9s r 2 h10)
    (cut0_8_z_us r 2 1 h16)
    (cut0_2_z_8s r 2 h12)
    (cut0_9_z_us r 2 0 h14)
    (cut9_1_z_up r 0 9 h21)
    (cut9_8_z_up r 0 1 h23)
    (cut9_2_z_up r 0 8 h22)
    (cut9_0_z_up r 0 2 h19)

theorem seed26223 (r : Model) : Yes (asgn r) (seeds 26223) :=
  moveClause r 26223 (sparseMask 0x5f009701ab02c003d1087d08a10985099109d009d10a410ccb3095309b30ab30b131c5322338173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6670 r) rfl
  let h9 := neg h (eq6532 r) rfl
  let h10 := neg h (eq6529 r) rfl
  let h11 := neg h (eq6521 r) rfl
  let h12 := neg h (eq6518 r) rfl
  let h13 := neg h (eq1226 r) rfl
  let h14 := neg h (eq1220 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 2 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h7)
    (cut1_2_10_8s r h6)
    (cut1_0_10_us r 2 h9)
    (cut1_10_z_us r 10 0 h13)
    (cut8_1_z_10p r 1 h19)
    (cut8_2_z_us r 1 8 h17)
    (cut8_0_z_us r 1 2 h18)
    (cut8_10_z_up r 1 0 h20)
    (cut2_1_8_10s r h5)
    (cut2_8_z_us r 8 1 h15)
    (cut2_0_8_us r 2 h11)
    (cut2_10_8_us r 0 h8)
    (cut0_1_z_10s r 2 h10)
    (cut0_8_z_us r 2 1 h16)
    (cut0_2_z_8s r 2 h12)
    (cut0_10_z_us r 2 0 h14)
    (cut10_1_z_up r 0 10)
    (cut10_8_z_up r 0 1)
    (cut10_2_z_up r 0 8)
    (cut10_0_z_up r 0 2)

theorem seed26224 (r : Model) : Yes (asgn r) (seeds 26224) :=
  moveClause r 26224 (sparseMask 0x55009702c202d403d103e204d904ea08a108b308f60921093d096e0a410a6d0b113191319531bd31c731cb31ef37ff3801) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7468 r) rfl
  let h6 := neg h (eq7467 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6673 r) rfl
  let h9 := neg h (eq6671 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1184 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 2 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h7)
    (cut1_2_9_8s r h6)
    (cut1_3_9_us r 2 h9)
    (cut1_9_z_us r 9 3 h14)
    (cut8_1_z_9p r 1 h19)
    (cut8_2_z_us r 1 8 h18)
    (cut8_3_z_us r 1 2 h17)
    (cut8_9_z_up r 1 3 h24)
    (cut2_1_8_9s r h5)
    (cut2_8_z_us r 8 1 h16)
    (cut2_3_8_us r 2 h12)
    (cut2_9_8_us r 3 h10)
    (cut3_1_z_9s r 2 h8)
    (cut3_8_z_us r 2 1 h15)
    (cut3_2_z_8s r 2 h11)
    (cut3_9_z_us r 2 3 h13)
    (cut9_1_z_up r 3 9 h20)
    (cut9_8_z_up r 3 1 h23)
    (cut9_2_z_up r 3 8 h21)
    (cut9_3_z_up r 3 2 h22)

theorem seed26225 (r : Model) : Yes (asgn r) (seeds 26225) :=
  moveClause r 26225 (sparseMask 0x5f009702c003d104d908a108b3099109a909d00a410a6d0b153191319531c531fb31ff322338173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6699 r) rfl
  let h9 := neg h (eq6697 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6646 r) rfl
  let h12 := neg h (eq6644 r) rfl
  let h13 := neg h (eq1238 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 2 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h7)
    (cut1_2_10_8s r h6)
    (cut1_3_10_us r 2 h9)
    (cut1_10_z_us r 10 3 h14)
    (cut8_1_z_10p r 1 h19)
    (cut8_2_z_us r 1 8 h18)
    (cut8_3_z_us r 1 2 h17)
    (cut8_10_z_up r 1 3 h20)
    (cut2_1_8_10s r h5)
    (cut2_8_z_us r 8 1 h16)
    (cut2_3_8_us r 2 h12)
    (cut2_10_8_us r 3 h10)
    (cut3_1_z_10s r 2 h8)
    (cut3_8_z_us r 2 1 h15)
    (cut3_2_z_8s r 2 h11)
    (cut3_10_z_us r 2 3 h13)
    (cut10_1_z_up r 3 10)
    (cut10_8_z_up r 3 1)
    (cut10_2_z_up r 3 8)
    (cut10_3_z_up r 3 2)

theorem seed26226 (r : Model) : Yes (asgn r) (seeds 26226) :=
  moveClause r 26226 (sparseMask 0x245026702c3030503d1043f047d04d90547057f05db088f08a108b308c50a410a7d0ac30b41319131953199319d32673269) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1442 r) rfl
  let h5 := neg h (eq6752 r) rfl
  let h6 := neg h (eq6751 r) rfl
  let h7 := neg h (eq6650 r) rfl
  let h8 := neg h (eq6648 r) rfl
  let h9 := neg h (eq6646 r) rfl
  let h10 := neg h (eq6644 r) rfl
  let h11 := neg h (eq1124 r) rfl
  let h12 := neg h (eq1115 r) rfl
  let h13 := neg h (eq1106 r) rfl
  let h14 := neg h (eq1097 r) rfl
  let h15 := neg h (eq751 r) rfl
  let h16 := neg h (eq705 r) rfl
  let h17 := neg h (eq677 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := neg h (eq576 r) rfl
  let h20 := neg h (eq545 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq309 r) rfl
  let h24 := neg h (eq292 r) rfl
  fiveTest r.q 1 8 2 4 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h14)
    (cut1_2_z_8s r 3 h6)
    (cut1_4_z_us r 3 2 h17)
    (cut1_3_z_us r 3 4 h20)
    (cut8_1_z_us r 1 3 h22)
    (cut8_2_z_us r 1 8 h21)
    (cut8_4_z_us r 1 2 h15)
    (cut8_3_z_us r 1 4 h18)
    (cut2_1_8_us r 3 h5)
    (cut2_8_z_us r 8 1 h13)
    (cut2_4_8_us r 2 h8)
    (cut2_3_8_us r 4 h10)
    (cut4_1_z_us r 2 3 h23)
    (cut4_8_z_us r 2 1 h11)
    (cut4_2_z_8s r 2 h7)
    (cut4_3_z_us r 2 4 h19)
    (cut3_1_z_us r 4 3 h24)
    (cut3_8_z_us r 4 1 h12)
    (cut3_2_z_8s r 4 h9)
    (cut3_4_z_us r 4 2 h16)

theorem seed26227 (r : Model) : Yes (asgn r) (seeds 26227) :=
  moveClause r 26227 (sparseMask 0x55009702c202d403d103e205db05ec08a108c508f60921094b096e0a410a7d0b713199319d31bd31cf31d331ef37ff3801) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1466 r) rfl
  let h5 := neg h (eq7468 r) rfl
  let h6 := neg h (eq7467 r) rfl
  let h7 := neg h (eq6691 r) rfl
  let h8 := neg h (eq6677 r) rfl
  let h9 := neg h (eq6675 r) rfl
  let h10 := neg h (eq6666 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1191 r) rfl
  let h14 := neg h (eq1170 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq759 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 2 4 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h7)
    (cut1_2_9_8s r h6)
    (cut1_4_9_us r 2 h9)
    (cut1_9_z_us r 9 4 h14)
    (cut8_1_z_9p r 1 h19)
    (cut8_2_z_us r 1 8 h18)
    (cut8_4_z_us r 1 2 h17)
    (cut8_9_z_up r 1 4 h24)
    (cut2_1_8_9s r h5)
    (cut2_8_z_us r 8 1 h16)
    (cut2_4_8_us r 2 h12)
    (cut2_9_8_us r 4 h10)
    (cut4_1_z_9s r 2 h8)
    (cut4_8_z_us r 2 1 h15)
    (cut4_2_z_8s r 2 h11)
    (cut4_9_z_us r 2 4 h13)
    (cut9_1_z_up r 4 9 h20)
    (cut9_8_z_up r 4 1 h23)
    (cut9_2_z_up r 4 8 h21)
    (cut9_4_z_up r 4 2 h22)

theorem seed26228 (r : Model) : Yes (asgn r) (seeds 26228) :=
  moveClause r 26228 (sparseMask 0x5f009702c003d105db08a108c5099109b509d00a410a7d0b753199319d31c532033207322338173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1344 r) rfl
  let h4 := neg h (eq1468 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq6717 r) rfl
  let h8 := neg h (eq6703 r) rfl
  let h9 := neg h (eq6701 r) rfl
  let h10 := neg h (eq6670 r) rfl
  let h11 := neg h (eq6650 r) rfl
  let h12 := neg h (eq6648 r) rfl
  let h13 := neg h (eq1244 r) rfl
  let h14 := neg h (eq1226 r) rfl
  let h15 := neg h (eq1124 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq751 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 2 4 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h7)
    (cut1_2_10_8s r h6)
    (cut1_4_10_us r 2 h9)
    (cut1_10_z_us r 10 4 h14)
    (cut8_1_z_10p r 1 h19)
    (cut8_2_z_us r 1 8 h18)
    (cut8_4_z_us r 1 2 h17)
    (cut8_10_z_up r 1 4 h20)
    (cut2_1_8_10s r h5)
    (cut2_8_z_us r 8 1 h16)
    (cut2_4_8_us r 2 h12)
    (cut2_10_8_us r 4 h10)
    (cut4_1_z_10s r 2 h8)
    (cut4_8_z_us r 2 1 h15)
    (cut4_2_z_8s r 2 h11)
    (cut4_10_z_us r 2 4 h13)
    (cut10_1_z_up r 4 10)
    (cut10_8_z_up r 4 1)
    (cut10_2_z_up r 4 8)
    (cut10_4_z_up r 4 2)

theorem seed26229 (r : Model) : Yes (asgn r) (seeds 26229) :=
  moveClause r 26229 (sparseMask 0x28102c3030503d10401049704d9063d066d06c1088f08a108d50a410a8b0ac330cf30d331a131a532373267326935633565) (by decide +kernel) fun h =>
  let h0 := neg h (eq1379 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq514 r) rfl
  let h5 := neg h (eq7134 r) rfl
  let h6 := neg h (eq7133 r) rfl
  let h7 := neg h (eq6752 r) rfl
  let h8 := neg h (eq6751 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6549 r) rfl
  let h13 := neg h (eq6547 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq824 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq622 r) rfl
  let h21 := neg h (eq589 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 8 2 5 3 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 3 1 h16)
    (cut1_2_z_8s r 3 h8)
    (cut1_5_z_us r 3 2 h19)
    (cut1_3_z_5s r 3 h13)
    (cut8_1_z_us r 1 3 h23)
    (cut8_2_z_us r 1 8 h22)
    (cut8_5_z_us r 1 2 h17)
    (cut8_3_z_us r 1 5 h20)
    (cut2_1_8_us r 3 h7)
    (cut2_8_z_us r 8 1 h15)
    (cut2_5_8_us r 2 h11)
    (cut2_3_8_5s r h6)
    (cut5_1_z_us r 2 3 h24)
    (cut5_8_z_us r 2 1 h14)
    (cut5_2_z_8s r 2 h10)
    (cut5_3_z_us r 2 5 h21)
    (cut3_1_5_us r 3 h12)
    (cut3_8_5_us r 1 h9)
    (cut3_2_5_8s r h5)
    (cut3_5_z_us r 5 2 h18)

theorem seed26230 (r : Model) : Yes (asgn r) (seeds 26230) :=
  moveClause r 26230 (sparseMask 0x28102c3030503d10509059905db063d068506c1088f08a108d50a410a8b0b2530d730db31a131a53267326932b335673569) (by decide +kernel) fun h =>
  let h0 := neg h (eq1428 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq646 r) rfl
  let h5 := neg h (eq7136 r) rfl
  let h6 := neg h (eq7135 r) rfl
  let h7 := neg h (eq6789 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6654 r) rfl
  let h11 := neg h (eq6652 r) rfl
  let h12 := neg h (eq6553 r) rfl
  let h13 := neg h (eq6551 r) rfl
  let h14 := neg h (eq1132 r) rfl
  let h15 := neg h (eq1106 r) rfl
  let h16 := neg h (eq1097 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq836 r) rfl
  let h19 := neg h (eq800 r) rfl
  let h20 := neg h (eq751 r) rfl
  let h21 := neg h (eq718 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq322 r) rfl
  fiveTest r.q 1 8 2 5 4 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_z_us r 4 1 h16)
    (cut1_2_z_8s r 4 h9)
    (cut1_5_z_us r 4 2 h19)
    (cut1_4_z_5s r 4 h13)
    (cut8_1_z_us r 1 4 h23)
    (cut8_2_z_us r 1 8 h22)
    (cut8_5_z_us r 1 2 h17)
    (cut8_4_z_us r 1 5 h20)
    (cut2_1_8_us r 4 h8)
    (cut2_8_z_us r 8 1 h15)
    (cut2_5_8_us r 2 h11)
    (cut2_4_8_5s r h6)
    (cut5_1_z_us r 2 4 h24)
    (cut5_8_z_us r 2 1 h14)
    (cut5_2_z_8s r 2 h10)
    (cut5_4_z_us r 2 5 h21)
    (cut4_1_5_us r 4 h12)
    (cut4_8_5_us r 1 h7)
    (cut4_2_5_8s r h5)
    (cut4_5_z_us r 5 2 h18)

theorem seed26231 (r : Model) : Yes (asgn r) (seeds 26231) :=
  moveClause r 26231 (sparseMask 0x55009702c202d403d103e206c106d008a108d508f608fd0957096e0a410a8b310131a131a531d731db31ef356f37ff3801) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1152 r) rfl
  let h5 := neg h (eq7468 r) rfl
  let h6 := neg h (eq7467 r) rfl
  let h7 := neg h (eq7139 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6681 r) rfl
  let h10 := neg h (eq6679 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6652 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1197 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 2 5 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h8)
    (cut1_2_9_8s r h6)
    (cut1_5_9_us r 2 h10)
    (cut1_9_z_5s r 9 h13)
    (cut8_1_z_9p r 1 h19)
    (cut8_2_z_us r 1 8 h18)
    (cut8_5_z_us r 1 2 h17)
    (cut8_9_z_up r 1 5 h24)
    (cut2_1_8_9s r h5)
    (cut2_8_z_us r 8 1 h16)
    (cut2_5_8_us r 2 h12)
    (cut2_9_8_5s r h7)
    (cut5_1_z_9s r 2 h9)
    (cut5_8_z_us r 2 1 h15)
    (cut5_2_z_8s r 2 h11)
    (cut5_9_z_us r 2 5 h14)
    (cut9_1_z_up r 5 9 h20)
    (cut9_8_z_up r 5 1 h23)
    (cut9_2_z_up r 5 8 h21)
    (cut9_5_z_up r 5 2 h22)

theorem seed26232 (r : Model) : Yes (asgn r) (seeds 26232) :=
  moveClause r 26232 (sparseMask 0x5f009702c003d106c108a108d5097109bf09d00a410a8b310b31a131a5320b320f3223357138173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1351 r) rfl
  let h4 := neg h (eq1210 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq7140 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6707 r) rfl
  let h10 := neg h (eq6705 r) rfl
  let h11 := neg h (eq6654 r) rfl
  let h12 := neg h (eq6652 r) rfl
  let h13 := neg h (eq6577 r) rfl
  let h14 := neg h (eq1249 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 2 5 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h8)
    (cut1_2_10_8s r h6)
    (cut1_5_10_us r 2 h10)
    (cut1_10_z_5s r 10 h13)
    (cut8_1_z_10p r 1 h19)
    (cut8_2_z_us r 1 8 h18)
    (cut8_5_z_us r 1 2 h17)
    (cut8_10_z_up r 1 5 h20)
    (cut2_1_8_10s r h5)
    (cut2_8_z_us r 8 1 h16)
    (cut2_5_8_us r 2 h12)
    (cut2_10_8_5s r h7)
    (cut5_1_z_10s r 2 h9)
    (cut5_8_z_us r 2 1 h15)
    (cut5_2_z_8s r 2 h11)
    (cut5_10_z_us r 2 5 h14)
    (cut10_1_z_up r 5 10)
    (cut10_8_z_up r 5 1)
    (cut10_2_z_up r 5 8)
    (cut10_5_z_up r 5 2)

theorem seed26233 (r : Model) : Yes (asgn r) (seeds 26233) :=
  moveClause r 26233 (sparseMask 0x55009702c202d403d103e20791079e08a108e308f609010961096e0a410a97314131a931ad31df31e331ef366f37ff3801) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7468 r) rfl
  let h6 := neg h (eq7467 r) rfl
  let h7 := neg h (eq7267 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6685 r) rfl
  let h10 := neg h (eq6683 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6604 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 2 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h8)
    (cut1_2_9_8s r h6)
    (cut1_6_9_us r 2 h10)
    (cut1_9_z_6s r 9 h13)
    (cut8_1_z_9p r 1 h19)
    (cut8_2_z_us r 1 8 h18)
    (cut8_6_z_us r 1 2 h17)
    (cut8_9_z_up r 1 6 h24)
    (cut2_1_8_9s r h5)
    (cut2_8_z_us r 8 1 h16)
    (cut2_6_8_us r 2 h12)
    (cut2_9_8_6s r h7)
    (cut6_1_z_9s r 2 h9)
    (cut6_8_z_us r 2 1 h15)
    (cut6_2_z_8s r 2 h11)
    (cut6_9_z_us r 2 6 h14)
    (cut9_1_z_up r 6 9 h20)
    (cut9_8_z_up r 6 1 h23)
    (cut9_2_z_up r 6 8 h21)
    (cut9_6_z_up r 6 2 h22)

theorem seed26234 (r : Model) : Yes (asgn r) (seeds 26234) :=
  moveClause r 26234 (sparseMask 0x5f009702c003d1079108a108e3097509c709d00a410a97314b31a931ad321332173223367138173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq7268 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6711 r) rfl
  let h10 := neg h (eq6709 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6609 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 2 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h8)
    (cut1_2_10_8s r h6)
    (cut1_6_10_us r 2 h10)
    (cut1_10_z_6s r 10 h13)
    (cut8_1_z_10p r 1 h19)
    (cut8_2_z_us r 1 8 h18)
    (cut8_6_z_us r 1 2 h17)
    (cut8_10_z_up r 1 6 h20)
    (cut2_1_8_10s r h5)
    (cut2_8_z_us r 8 1 h16)
    (cut2_6_8_us r 2 h12)
    (cut2_10_8_6s r h7)
    (cut6_1_z_10s r 2 h9)
    (cut6_8_z_us r 2 1 h15)
    (cut6_2_z_8s r 2 h11)
    (cut6_10_z_us r 2 6 h14)
    (cut10_1_z_up r 6 10)
    (cut10_8_z_up r 6 1)
    (cut10_2_z_up r 6 8)
    (cut10_6_z_up r 6 2)

theorem seed26235 (r : Model) : Yes (asgn r) (seeds 26235) :=
  moveClause r 26235 (sparseMask 0x55009702c202d403d103e2084b085608a108ef08f609050969096e0a410aa1317f31b131b531e731eb31ef376737ff3801) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7468 r) rfl
  let h6 := neg h (eq7467 r) rfl
  let h7 := neg h (eq7391 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6689 r) rfl
  let h10 := neg h (eq6687 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6635 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 2 7 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h8)
    (cut1_2_9_8s r h6)
    (cut1_7_9_us r 2 h10)
    (cut1_9_z_7s r 9 h13)
    (cut8_1_z_9p r 1 h19)
    (cut8_2_z_us r 1 8 h18)
    (cut8_7_z_us r 1 2 h17)
    (cut8_9_z_up r 1 7 h24)
    (cut2_1_8_9s r h5)
    (cut2_8_z_us r 8 1 h16)
    (cut2_7_8_us r 2 h12)
    (cut2_9_8_7s r h7)
    (cut7_1_z_9s r 2 h9)
    (cut7_8_z_us r 2 1 h15)
    (cut7_2_z_8s r 2 h11)
    (cut7_9_z_us r 2 7 h14)
    (cut9_1_z_up r 7 9 h20)
    (cut9_8_z_up r 7 1 h23)
    (cut9_2_z_up r 7 8 h21)
    (cut9_7_z_up r 7 2 h22)

theorem seed26236 (r : Model) : Yes (asgn r) (seeds 26236) :=
  moveClause r 26236 (sparseMask 0x5f009702c003d1084b08a108ef097909cd09d00a410aa1318931b131b5321b321f3223376938173819) (by decide +kernel) fun h =>
  let h0 := neg h (eq49 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7480 r) rfl
  let h6 := neg h (eq7479 r) rfl
  let h7 := neg h (eq7392 r) rfl
  let h8 := neg h (eq6717 r) rfl
  let h9 := neg h (eq6715 r) rfl
  let h10 := neg h (eq6713 r) rfl
  let h11 := neg h (eq6662 r) rfl
  let h12 := neg h (eq6660 r) rfl
  let h13 := neg h (eq6640 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq353 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 2 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_10_us r 1 h8)
    (cut1_2_10_8s r h6)
    (cut1_7_10_us r 2 h10)
    (cut1_10_z_7s r 10 h13)
    (cut8_1_z_10p r 1 h19)
    (cut8_2_z_us r 1 8 h18)
    (cut8_7_z_us r 1 2 h17)
    (cut8_10_z_up r 1 7 h20)
    (cut2_1_8_10s r h5)
    (cut2_8_z_us r 8 1 h16)
    (cut2_7_8_us r 2 h12)
    (cut2_10_8_7s r h7)
    (cut7_1_z_10s r 2 h9)
    (cut7_8_z_us r 2 1 h15)
    (cut7_2_z_8s r 2 h11)
    (cut7_10_z_us r 2 7 h14)
    (cut10_1_z_up r 7 10)
    (cut10_8_z_up r 7 1)
    (cut10_2_z_up r 7 8)
    (cut10_7_z_up r 7 2)

theorem seed26237 (r : Model) : Yes (asgn r) (seeds 26237) :=
  moveClause r 26237 (sparseMask 0x1df02c302d4030503d103e2061b06c006d008a108f60957096e0a410aaf30f7310131bd31d731db33833507350938373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq241 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq388 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq783 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq7088 r) rfl
  let h8 := neg h (eq7087 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6681 r) rfl
  let h11 := neg h (eq6679 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1106 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 1 8 2 9 5 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_5_us r 1 h14)
    (cut1_2_5_8s r h8)
    (cut1_9_5_us r 2 h13)
    (cut1_5_z_9s r 5 h11)
    (cut8_1_z_us r 1 5 h18)
    (cut8_2_z_us r 1 8 h17)
    (cut8_9_z_up r 1 2 h24)
    (cut8_5_z_9p r 1 h21)
    (cut2_1_8_5s r h7)
    (cut2_8_z_us r 8 1 h16)
    (cut2_9_8_us r 2 h12)
    (cut2_5_8_9s r h6)
    (cut9_1_z_up r 2 5 h19)
    (cut9_8_z_up r 2 1 h23)
    (cut9_2_z_up r 2 8 h20)
    (cut9_5_z_up r 2 9 h22)
    (cut5_1_9_us r 5 h10)
    (cut5_8_9_us r 1 h9)
    (cut5_2_9_8s r h5)
    (cut5_9_z_us r 9 2 h15)

theorem seed26238 (r : Model) : Yes (asgn r) (seeds 26238) :=
  moveClause r 26238 (sparseMask 0x55009702c203d108a1090f09d00a410ab331c531ef31f7322737ff38013855) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7468 r) rfl
  let h7 := neg h (eq7467 r) rfl
  let h8 := neg h (eq6719 r) rfl
  let h9 := neg h (eq6695 r) rfl
  let h10 := neg h (eq6691 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq1106 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq354 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 1 8 2 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut1_8_9_us r 1 h10)
    (cut1_2_9_8s r h7)
    (cut1_10_9_us r 2 h9)
    (cut1_9_z_10s r 9 h8)
    (cut8_1_z_9p r 1 h14)
    (cut8_2_z_us r 1 8 h13)
    (cut8_10_z_up r 1 2 h15)
    (cut8_9_z_10p r 1)
    (cut2_1_8_9s r h6)
    (cut2_8_z_us r 8 1 h12)
    (cut2_10_8_us r 2 h11)
    (cut2_9_8_10s r h5)
    (cut10_1_z_up r 2 9)
    (cut10_8_z_up r 2 1)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut9_1_10_up r 9)
    (cut9_8_10_up r 1)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)

theorem seed26239 (r : Model) : Yes (asgn r) (seeds 26239) :=
  moveClause r 26239 (sparseMask 0x5500d101ab01c002c202d404d904ea087d08b308f609130921096e09e90a410c8d3097309d309f30a531ef327b38033805) (by decide +kernel) fun h =>
  let h0 := neg h (eq44 r) rfl
  let h1 := neg h (eq1314 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1608 r) rfl
  let h5 := neg h (eq7470 r) rfl
  let h6 := neg h (eq7469 r) rfl
  let h7 := neg h (eq6761 r) rfl
  let h8 := neg h (eq6691 r) rfl
  let h9 := neg h (eq6526 r) rfl
  let h10 := neg h (eq6523 r) rfl
  let h11 := neg h (eq6522 r) rfl
  let h12 := neg h (eq6519 r) rfl
  let h13 := neg h (eq1170 r) rfl
  let h14 := neg h (eq1163 r) rfl
  let h15 := neg h (eq1115 r) rfl
  let h16 := neg h (eq1088 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq215 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq354 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 1 8 3 0 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut1_8_9_us r 1 h8)
    (cut1_3_9_8s r h6)
    (cut1_0_9_us r 3 h9)
    (cut1_9_z_us r 9 0 h13)
    (cut8_1_z_9p r 1 h20)
    (cut8_3_z_us r 1 8 h17)
    (cut8_0_z_us r 1 3 h18)
    (cut8_9_z_up r 1 0 h24)
    (cut3_1_8_9s r h5)
    (cut3_8_z_us r 8 1 h15)
    (cut3_0_8_us r 3 h11)
    (cut3_9_8_us r 0 h7)
    (cut0_1_z_9s r 3 h10)
    (cut0_8_z_us r 3 1 h16)
    (cut0_3_z_8s r 3 h12)
    (cut0_9_z_us r 3 0 h14)
    (cut9_1_z_up r 0 9 h21)
    (cut9_8_z_up r 0 1 h23)
    (cut9_3_z_up r 0 8 h22)
    (cut9_0_z_up r 0 3 h19)

end ElevenFiveSAT
