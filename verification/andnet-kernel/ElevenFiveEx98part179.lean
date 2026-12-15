import SparseMask
import ElevenFiveTable
import ElevenFiveCuts
namespace ElevenFiveSAT
open Eleven Resolution
set_option maxHeartbeats 4000000
private theorem moveClause (r : Model) (j c : Nat) (hi : seeds j = c)
    (derive : ¬Yes (asgn r) c → False) : Yes (asgn r) (seeds j) :=
  hi.symm ▸ Classical.byContradiction derive

theorem seed28640 (r : Model) : Yes (asgn r) (seeds 28640) :=
  moveClause r 28640 (sparseMask 0xc9014104af04ea06e7079e096109810b113233324d3387338b338d339b340336bf36c536c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7311 r) rfl
  let h6 := neg h (eq7310 r) rfl
  let h7 := neg h (eq7307 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6895 r) rfl
  let h13 := neg h (eq6738 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := pos h (eq630 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 6 3 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_10_us r 5 h11)
    (cut5_3_10_6s r h5)
    (cut5_9_10_us r 3 h9)
    (cut5_10_z_9s r 10 h12)
    (cut6_5_z_10s r 5 h10)
    (cut6_3_z_us r 5 6 h16)
    (cut6_9_z_us r 5 3 h15)
    (cut6_10_z_9s r 5 h8)
    (cut3_5_6_10s r h6)
    (cut3_6_z_5s r 6 h14)
    (cut3_9_6_us r 3 h13)
    (cut3_10_6_9s r h7)
    (cut9_5_z_10p r 3)
    (cut9_6_z_up r 3 5 h18)
    (cut9_3_z_up r 3 6 h17)
    (cut9_10_z_up r 3 9)
    (cut10_5_z_up r 9 10)
    (cut10_6_z_up r 9 5)
    (cut10_3_z_up r 9 6)
    (cut10_9_z_up r 9 3)

theorem seed28641 (r : Model) : Yes (asgn r) (seeds 28641) :=
  moveClause r 28641 (sparseMask 0xc9013904af04d606be06e7078e087909c709d00b153233324f3363336533733397340d36a936ab36cb) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7313 r) rfl
  let h6 := neg h (eq7297 r) rfl
  let h7 := neg h (eq7296 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq601 r) rfl
  let h17 := pos h (eq620 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 6 3 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_8_us r 5 h12)
    (cut5_3_8_6s r h6)
    (cut5_10_8_us r 3 h10)
    (cut5_8_z_10s r 8 h9)
    (cut6_5_z_8s r 5 h11)
    (cut6_3_z_us r 5 6 h16)
    (cut6_10_z_us r 5 3 h15)
    (cut6_8_z_10s r 5 h8)
    (cut3_5_6_8s r h7)
    (cut3_6_z_5s r 6 h14)
    (cut3_10_6_us r 3 h13)
    (cut3_8_6_10s r h5)
    (cut10_5_z_up r 3 8)
    (cut10_6_z_up r 3 5)
    (cut10_3_z_up r 3 6)
    (cut10_8_z_up r 3 10)
    (cut8_5_10_up r 8 h18)
    (cut8_6_10_up r 5 h19)
    (cut8_3_10_up r 6 h17)
    (cut8_10_z_up r 10 3 h20)

theorem seed28642 (r : Model) : Yes (asgn r) (seeds 28642) :=
  moveClause r 28642 (sparseMask 0xc9013d04af06e7090f09c70b153233324f337733793387339b341136b736b936cd) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq102 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7314 r) rfl
  let h6 := neg h (eq7304 r) rfl
  let h7 := neg h (eq7303 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6888 r) rfl
  let h12 := neg h (eq6887 r) rfl
  let h13 := neg h (eq6739 r) rfl
  let h14 := neg h (eq6725 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq601 r) rfl
  fiveTestAlt r.q 5 6 3 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_9_us r 5 h12)
    (cut5_3_9_6s r h6)
    (cut5_10_9_us r 3 h10)
    (cut5_9_z_10s r 9 h9)
    (cut6_5_z_9s r 5 h11)
    (cut6_3_z_us r 5 6 h16)
    (cut6_10_z_us r 5 3 h15)
    (cut6_9_z_10s r 5 h8)
    (cut3_5_6_9s r h7)
    (cut3_6_z_5s r 6 h14)
    (cut3_10_6_us r 3 h13)
    (cut3_9_6_10s r h5)
    (cut10_5_z_up r 3 9)
    (cut10_6_z_up r 3 5)
    (cut10_3_z_up r 3 6)
    (cut10_9_z_up r 3 10)
    (cut9_5_10_up r 9)
    (cut9_6_10_up r 5)
    (cut9_3_10_up r 6)
    (cut9_10_z_up r 10 3)

theorem seed28643 (r : Model) : Yes (asgn r) (seeds 28643) :=
  moveClause r 28643 (sparseMask 0x61b06c006d006e707810791079e07b5083d084b0856086d08ef08f609090968096e336f33773379337f33df33f1370337f3) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7461 r) rfl
  let h6 := neg h (eq7341 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6883 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 6 7 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_9_us r 5 h11)
    (cut5_7_9_6s r h6)
    (cut5_8_9_7s r h5)
    (cut5_9_z_8s r 9 h12)
    (cut6_5_z_9s r 5 h10)
    (cut6_7_z_us r 5 6 h15)
    (cut6_8_z_7s r 5 h8)
    (cut6_9_z_8s r 5 h7)
    (cut7_5_z_9s r 6 h9)
    (cut7_6_z_us r 6 5 h17)
    (cut7_8_z_us r 6 7 h13)
    (cut7_9_z_8p r 6 h23)
    (cut8_5_z_9p r 7 h18)
    (cut8_6_z_us r 7 5 h16)
    (cut8_7_z_us r 7 6 h14)
    (cut8_9_z_up r 7 8 h24)
    (cut9_5_z_up r 8 9 h19)
    (cut9_6_z_up r 8 5 h20)
    (cut9_7_z_up r 8 6 h21)
    (cut9_8_z_up r 8 7 h22)

theorem seed28644 (r : Model) : Yes (asgn r) (seeds 28644) :=
  moveClause r 28644 (sparseMask 0x62106be06e70781079107b5083d084b086d08ef097d09cc09d03373338b338d339333df33f5370937fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1080 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7465 r) rfl
  let h6 := neg h (eq7344 r) rfl
  let h7 := neg h (eq6950 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6885 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq1056 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 6 7 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_10_us r 5 h11)
    (cut5_7_10_6s r h6)
    (cut5_8_10_7s r h5)
    (cut5_10_z_8s r 10 h12)
    (cut6_5_z_10s r 5 h10)
    (cut6_7_z_us r 5 6 h15)
    (cut6_8_z_7s r 5 h8)
    (cut6_10_z_8s r 5 h7)
    (cut7_5_z_10s r 6 h9)
    (cut7_6_z_us r 6 5 h17)
    (cut7_8_z_us r 6 7 h13)
    (cut7_10_z_8p r 6 h19)
    (cut8_5_z_10p r 7 h18)
    (cut8_6_z_us r 7 5 h16)
    (cut8_7_z_us r 7 6 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut10_5_z_up r 8 10)
    (cut10_6_z_up r 8 5)
    (cut10_7_z_up r 8 6)
    (cut10_8_z_up r 8 7)

theorem seed28645 (r : Model) : Yes (asgn r) (seeds 28645) :=
  moveClause r 28645 (sparseMask 0x61506c006d006e707810790079e07b5083d084a0856087308ee08f609050969096e33633365336b338333e333ff36fd37eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7457 r) rfl
  let h6 := neg h (eq7338 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq865 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 6 7 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_8_us r 5 h12)
    (cut5_7_8_6s r h6)
    (cut5_9_8_7s r h5)
    (cut5_8_z_9s r 8 h9)
    (cut6_5_z_8s r 5 h11)
    (cut6_7_z_us r 5 6 h14)
    (cut6_9_z_7s r 5 h8)
    (cut6_8_z_9s r 5 h7)
    (cut7_5_z_8s r 6 h10)
    (cut7_6_z_us r 6 5 h15)
    (cut7_9_z_us r 6 7 h13)
    (cut7_8_z_9p r 6 h22)
    (cut9_5_z_up r 7 8 h17)
    (cut9_6_z_up r 7 5 h19)
    (cut9_7_z_up r 7 6 h21)
    (cut9_8_z_up r 7 9 h23)
    (cut8_5_9_up r 8 h16)
    (cut8_6_9_up r 5 h18)
    (cut8_7_9_up r 6 h20)
    (cut8_9_z_up r 9 7 h24)

theorem seed28646 (r : Model) : Yes (asgn r) (seeds 28646) :=
  moveClause r 28646 (sparseMask 0x62106e70781079e07b5083d085609050969098109ca3387338b338d339333e33403370937fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq7344 r) rfl
  let h7 := neg h (eq6957 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6895 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 5 6 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_10_us r 5 h11)
    (cut5_7_10_6s r h6)
    (cut5_9_10_7s r h5)
    (cut5_10_z_9s r 10 h12)
    (cut6_5_z_10s r 5 h10)
    (cut6_7_z_us r 5 6 h14)
    (cut6_9_z_7s r 5 h8)
    (cut6_10_z_9s r 5 h7)
    (cut7_5_z_10s r 6 h9)
    (cut7_6_z_us r 6 5 h15)
    (cut7_9_z_us r 6 7 h13)
    (cut7_10_z_9p r 6 h18)
    (cut9_5_z_10p r 7)
    (cut9_6_z_up r 7 5 h16)
    (cut9_7_z_up r 7 6 h17)
    (cut9_10_z_up r 7 9)
    (cut10_5_z_up r 9 10)
    (cut10_6_z_up r 9 5)
    (cut10_7_z_up r 9 6)
    (cut10_9_z_up r 9 7)

theorem seed28647 (r : Model) : Yes (asgn r) (seeds 28647) :=
  moveClause r 28647 (sparseMask 0x61506be06e70781078e07b5083d0848087908ec097909cd09d033633365336b339733e7340d36fd37ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7338 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq864 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 6 7 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_8_us r 5 h12)
    (cut5_7_8_6s r h6)
    (cut5_10_8_7s r h5)
    (cut5_8_z_10s r 8 h9)
    (cut6_5_z_8s r 5 h11)
    (cut6_7_z_us r 5 6 h14)
    (cut6_10_z_7s r 5 h8)
    (cut6_8_z_10s r 5 h7)
    (cut7_5_z_8s r 6 h10)
    (cut7_6_z_us r 6 5 h15)
    (cut7_10_z_us r 6 7 h13)
    (cut7_8_z_10p r 6 h19)
    (cut10_5_z_up r 7 8)
    (cut10_6_z_up r 7 5)
    (cut10_7_z_up r 7 6)
    (cut10_8_z_up r 7 10)
    (cut8_5_10_up r 8 h16)
    (cut8_6_10_up r 5 h17)
    (cut8_7_10_up r 6 h18)
    (cut8_10_z_up r 10 7 h20)

theorem seed28648 (r : Model) : Yes (asgn r) (seeds 28648) :=
  moveClause r 28648 (sparseMask 0x61b06e7078107b5083d090f0966097909cd33773379337f339b33e73411370337f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq988 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7462 r) rfl
  let h6 := neg h (eq7341 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6888 r) rfl
  let h12 := neg h (eq6887 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq962 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 5 6 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_9_us r 5 h12)
    (cut5_7_9_6s r h6)
    (cut5_10_9_7s r h5)
    (cut5_9_z_10s r 9 h9)
    (cut6_5_z_9s r 5 h11)
    (cut6_7_z_us r 5 6 h14)
    (cut6_10_z_7s r 5 h8)
    (cut6_9_z_10s r 5 h7)
    (cut7_5_z_9s r 6 h10)
    (cut7_6_z_us r 6 5 h15)
    (cut7_10_z_us r 6 7 h13)
    (cut7_9_z_10p r 6 h16)
    (cut10_5_z_up r 7 9)
    (cut10_6_z_up r 7 5)
    (cut10_7_z_up r 7 6)
    (cut10_9_z_up r 7 10)
    (cut9_5_10_up r 9)
    (cut9_6_10_up r 5)
    (cut9_7_10_up r 6)
    (cut9_10_z_up r 10 7)

theorem seed28649 (r : Model) : Yes (asgn r) (seeds 28649) :=
  moveClause r 28649 (sparseMask 0x61b06ae06c006d006e70791079e07bb084b0856086908e308ef08f609050968096e335b3377337933e333eb33ed37053893) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7342 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6873 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq856 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 6 8 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_9_us r 5 h11)
    (cut5_8_9_6s r h6)
    (cut5_7_9_8s r h5)
    (cut5_9_z_7s r 9 h12)
    (cut6_5_z_9s r 5 h10)
    (cut6_8_z_us r 5 6 h14)
    (cut6_7_z_8s r 5 h8)
    (cut6_9_z_7s r 5 h9)
    (cut8_5_z_9p r 6 h18)
    (cut8_6_z_us r 6 5 h16)
    (cut8_7_z_us r 6 8 h15)
    (cut8_9_z_up r 6 7 h24)
    (cut7_5_8_9p r h17)
    (cut7_6_8_us r 5 h7)
    (cut7_8_z_us r 8 6 h13)
    (cut7_9_8_up r 7 h23)
    (cut9_5_z_up r 7 9 h19)
    (cut9_6_z_up r 7 5 h20)
    (cut9_8_z_up r 7 6 h22)
    (cut9_7_z_up r 7 8 h21)

theorem seed28650 (r : Model) : Yes (asgn r) (seeds 28650) :=
  moveClause r 28650 (sparseMask 0x62106ac06be06e7079107bb084b086908e308ef097909cc09d0335f338b338d33e733eb33ed370b389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq991 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq7345 r) rfl
  let h7 := neg h (eq6946 r) rfl
  let h8 := neg h (eq6945 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq855 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 6 8 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_10_us r 5 h11)
    (cut5_8_10_6s r h6)
    (cut5_7_10_8s r h5)
    (cut5_10_z_7s r 10 h12)
    (cut6_5_z_10s r 5 h10)
    (cut6_8_z_us r 5 6 h14)
    (cut6_7_z_8s r 5 h8)
    (cut6_10_z_7s r 5 h9)
    (cut8_5_z_10p r 6 h18)
    (cut8_6_z_us r 6 5 h16)
    (cut8_7_z_us r 6 8 h15)
    (cut8_10_z_up r 6 7 h20)
    (cut7_5_8_10p r h17)
    (cut7_6_8_us r 5 h7)
    (cut7_8_z_us r 8 6 h13)
    (cut7_10_8_up r 7 h19)
    (cut10_5_z_up r 7 10)
    (cut10_6_z_up r 7 5)
    (cut10_8_z_up r 7 6)
    (cut10_7_z_up r 7 8)

theorem seed28651 (r : Model) : Yes (asgn r) (seeds 28651) :=
  moveClause r 28651 (sparseMask 0x60f06c106d006e70791079e07c1084a0856086908e308ee08f609090968096e33513353337d337f33f133f933fb36f737eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7457 r) rfl
  let h6 := neg h (eq7335 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 6 8 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_7_us r 5 h13)
    (cut5_8_7_6s r h6)
    (cut5_9_7_8s r h5)
    (cut5_7_z_9s r 7 h11)
    (cut6_5_z_7s r 5 h12)
    (cut6_8_z_us r 5 6 h14)
    (cut6_9_z_8s r 5 h9)
    (cut6_7_z_9s r 5 h8)
    (cut8_5_z_us r 6 7 h16)
    (cut8_6_z_us r 6 5 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut8_7_z_9p r 6 h19)
    (cut9_5_z_up r 8 7 h17)
    (cut9_6_z_up r 8 5 h18)
    (cut9_8_z_up r 8 6 h22)
    (cut9_7_z_up r 8 9 h20)
    (cut7_5_9_us r 7 h10)
    (cut7_6_9_us r 5 h7)
    (cut7_8_9_up r 6 h21)
    (cut7_9_z_8p r 9 h23)

theorem seed28652 (r : Model) : Yes (asgn r) (seeds 28652) :=
  moveClause r 28652 (sparseMask 0x60f06c106e7079107c70848086908e308ec097d09cc09d0335133533391339333f53407340936f737ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1078 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7458 r) rfl
  let h6 := neg h (eq7335 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq1139 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 6 8 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_7_us r 5 h13)
    (cut5_8_7_6s r h6)
    (cut5_10_7_8s r h5)
    (cut5_7_z_10s r 7 h11)
    (cut6_5_z_7s r 5 h12)
    (cut6_8_z_us r 5 6 h14)
    (cut6_10_z_8s r 5 h9)
    (cut6_7_z_10s r 5 h8)
    (cut8_5_z_us r 6 7 h16)
    (cut8_6_z_us r 6 5 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut8_7_z_10p r 6 h17)
    (cut10_5_z_up r 8 7)
    (cut10_6_z_up r 8 5)
    (cut10_8_z_up r 8 6)
    (cut10_7_z_up r 8 10)
    (cut7_5_10_us r 7 h10)
    (cut7_6_10_us r 5 h7)
    (cut7_8_10_up r 6 h18)
    (cut7_10_z_8p r 10 h19)

theorem seed28653 (r : Model) : Yes (asgn r) (seeds 28653) :=
  moveClause r 28653 (sparseMask 0x61506ae06c106d006e70791079e07c1084a0856086d08ee08f6090109610969096e33573363336533df33f933fb36ff3893) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7339 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6871 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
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
  fiveTest r.q 5 6 9 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_8_us r 5 h11)
    (cut5_9_8_6s r h6)
    (cut5_7_8_9s r h5)
    (cut5_8_z_7s r 8 h12)
    (cut6_5_z_8s r 5 h10)
    (cut6_9_z_us r 5 6 h14)
    (cut6_7_z_9s r 5 h8)
    (cut6_8_z_7s r 5 h9)
    (cut9_5_z_up r 6 8 h18)
    (cut9_6_z_up r 6 5 h19)
    (cut9_7_z_up r 6 9 h21)
    (cut9_8_z_up r 6 7 h23)
    (cut7_5_9_8p r h17)
    (cut7_6_9_us r 5 h7)
    (cut7_9_z_us r 9 6 h13)
    (cut7_8_9_up r 7 h22)
    (cut8_5_z_us r 7 8 h16)
    (cut8_6_z_us r 7 5 h15)
    (cut8_9_z_up r 7 6 h24)
    (cut8_7_z_9p r 7 h20)

theorem seed28654 (r : Model) : Yes (asgn r) (seeds 28654) :=
  moveClause r 28654 (sparseMask 0x62106aa06e7079e07c10856090109610969097909ca335f338b338d33e733f933fb370d38eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7346 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6943 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := pos h (eq854 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 5 6 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_10_us r 5 h11)
    (cut5_9_10_6s r h6)
    (cut5_7_10_9s r h5)
    (cut5_10_z_7s r 10 h12)
    (cut6_5_z_10s r 5 h10)
    (cut6_9_z_us r 5 6 h14)
    (cut6_7_z_9s r 5 h8)
    (cut6_10_z_7s r 5 h9)
    (cut9_5_z_10p r 6)
    (cut9_6_z_up r 6 5 h16)
    (cut9_7_z_up r 6 9 h17)
    (cut9_10_z_up r 6 7)
    (cut7_5_9_10p r h15)
    (cut7_6_9_us r 5 h7)
    (cut7_9_z_us r 9 6 h13)
    (cut7_10_9_up r 7 h18)
    (cut10_5_z_up r 7 10)
    (cut10_6_z_up r 7 5)
    (cut10_9_z_up r 7 6)
    (cut10_7_z_up r 7 9)

theorem seed28655 (r : Model) : Yes (asgn r) (seeds 28655) :=
  moveClause r 28655 (sparseMask 0x62106e70790079e087308f609010961096e097d3373338b338d33f533ff370d38ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7346 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6885 r) rfl
  let h12 := neg h (eq1202 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 5 6 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_10_us r 5 h10)
    (cut5_9_10_6s r h6)
    (cut5_8_10_9s r h5)
    (cut5_10_z_8s r 10 h11)
    (cut6_5_z_10s r 5 h9)
    (cut6_9_z_us r 5 6 h12)
    (cut6_8_z_9s r 5 h7)
    (cut6_10_z_8s r 5 h8)
    (cut9_5_z_10p r 6)
    (cut9_6_z_up r 6 5 h14)
    (cut9_8_z_up r 6 9 h15)
    (cut9_10_z_up r 6 8)
    (cut8_5_9_10p r )
    (cut8_6_9_up r 5 h13)
    (cut8_9_z_up r 9 6 h16)
    (cut8_10_9_up r 8)
    (cut10_5_z_up r 8 10)
    (cut10_6_z_up r 8 5)
    (cut10_9_z_up r 8 6)
    (cut10_8_z_up r 8 9)

theorem seed28656 (r : Model) : Yes (asgn r) (seeds 28656) :=
  moveClause r 28656 (sparseMask 0x60f06d006e7079e07c7090109610966098109ca335133533391339334033407340936f937f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7462 r) rfl
  let h6 := neg h (eq7336 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6900 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1204 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 5 6 9 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_7_us r 5 h13)
    (cut5_9_7_6s r h6)
    (cut5_10_7_9s r h5)
    (cut5_7_z_10s r 7 h11)
    (cut6_5_z_7s r 5 h12)
    (cut6_9_z_us r 5 6 h14)
    (cut6_10_z_9s r 5 h9)
    (cut6_7_z_10s r 5 h8)
    (cut9_5_z_up r 6 7 h15)
    (cut9_6_z_up r 6 5 h16)
    (cut9_10_z_up r 6 9)
    (cut9_7_z_10p r 6)
    (cut10_5_z_up r 9 7)
    (cut10_6_z_up r 9 5)
    (cut10_9_z_up r 9 6)
    (cut10_7_z_up r 9 10)
    (cut7_5_10_us r 7 h10)
    (cut7_6_10_us r 5 h7)
    (cut7_9_10_up r 6 h17)
    (cut7_10_z_9p r 10 h18)

theorem seed28657 (r : Model) : Yes (asgn r) (seeds 28657) :=
  moveClause r 28657 (sparseMask 0x61506be06d006e7078e079e08790901096109813363336533973403340d36ff3895) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1154 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7339 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq1202 r) rfl
  let h13 := pos h (eq864 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq968 r) rfl
  let h16 := pos h (eq976 r) rfl
  fiveTest r.q 5 6 9 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_8_us r 5 h11)
    (cut5_9_8_6s r h6)
    (cut5_10_8_9s r h5)
    (cut5_8_z_10s r 8 h9)
    (cut6_5_z_8s r 5 h10)
    (cut6_9_z_us r 5 6 h12)
    (cut6_10_z_9s r 5 h8)
    (cut6_8_z_10s r 5 h7)
    (cut9_5_z_up r 6 8 h14)
    (cut9_6_z_up r 6 5 h16)
    (cut9_10_z_up r 6 9)
    (cut9_8_z_10p r 6)
    (cut10_5_z_up r 9 8)
    (cut10_6_z_up r 9 5)
    (cut10_9_z_up r 9 6)
    (cut10_8_z_up r 9 10)
    (cut8_5_10_up r 8 h13)
    (cut8_6_10_up r 5 h15)
    (cut8_9_10_up r 6)
    (cut8_10_z_9p r 10)

theorem seed28658 (r : Model) : Yes (asgn r) (seeds 28658) :=
  moveClause r 28658 (sparseMask 0x61506ac06c106e7079107c70848086d08ec097509c709cd09d033573363336533df340734093701389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq7340 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6871 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq855 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 6 10 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_8_us r 5 h11)
    (cut5_10_8_6s r h6)
    (cut5_7_8_10s r h5)
    (cut5_8_z_7s r 8 h12)
    (cut6_5_z_8s r 5 h10)
    (cut6_10_z_us r 5 6 h14)
    (cut6_7_z_10s r 5 h8)
    (cut6_8_z_7s r 5 h9)
    (cut10_5_z_up r 6 8)
    (cut10_6_z_up r 6 5)
    (cut10_7_z_up r 6 10)
    (cut10_8_z_up r 6 7)
    (cut7_5_10_8p r h17)
    (cut7_6_10_us r 5 h7)
    (cut7_10_z_us r 10 6 h13)
    (cut7_8_10_up r 7 h19)
    (cut8_5_z_us r 7 8 h16)
    (cut8_6_z_us r 7 5 h15)
    (cut8_10_z_up r 7 6 h20)
    (cut8_7_z_10p r 7 h18)

theorem seed28659 (r : Model) : Yes (asgn r) (seeds 28659) :=
  moveClause r 28659 (sparseMask 0x60f06be06e7078e07bb0848087908ec097509c709cc09d0335133533369336b33eb33ed340d36fb37fb) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7465 r) rfl
  let h6 := neg h (eq7337 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 6 10 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_7_us r 5 h13)
    (cut5_10_7_6s r h6)
    (cut5_8_7_10s r h5)
    (cut5_7_z_8s r 7 h11)
    (cut6_5_z_7s r 5 h12)
    (cut6_10_z_us r 5 6 h14)
    (cut6_8_z_10s r 5 h7)
    (cut6_7_z_8s r 5 h9)
    (cut10_5_z_up r 6 7)
    (cut10_6_z_up r 6 5)
    (cut10_8_z_up r 6 10)
    (cut10_7_z_up r 6 8)
    (cut8_5_10_up r 7 h15)
    (cut8_6_10_up r 5 h16)
    (cut8_10_z_up r 10 6 h20)
    (cut8_7_10_up r 8 h17)
    (cut7_5_8_us r 7 h10)
    (cut7_6_8_us r 5 h8)
    (cut7_10_8_up r 6 h19)
    (cut7_8_z_10p r 8 h18)

theorem seed28660 (r : Model) : Yes (asgn r) (seeds 28660) :=
  moveClause r 28660 (sparseMask 0x61b06d006e7078e079e08790909097509c709d0336f3377337933f1340d370738ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7343 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6883 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := pos h (eq873 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 5 6 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_6_9_us r 5 h10)
    (cut5_10_9_6s r h6)
    (cut5_8_9_10s r h5)
    (cut5_9_z_8s r 9 h11)
    (cut6_5_z_9s r 5 h9)
    (cut6_10_z_us r 5 6 h12)
    (cut6_8_z_10s r 5 h7)
    (cut6_9_z_8s r 5 h8)
    (cut10_5_z_up r 6 9)
    (cut10_6_z_up r 6 5)
    (cut10_8_z_up r 6 10)
    (cut10_9_z_up r 6 8)
    (cut8_5_10_9p r )
    (cut8_6_10_up r 5 h14)
    (cut8_10_z_up r 10 6 h16)
    (cut8_9_10_up r 8)
    (cut9_5_z_up r 8 9 h13)
    (cut9_6_z_up r 8 5 h15)
    (cut9_10_z_up r 8 6)
    (cut9_8_z_10p r 8)

theorem seed28661 (r : Model) : Yes (asgn r) (seeds 28661) :=
  moveClause r 28661 (sparseMask 0x60f06e707c1090f0966097509c709ca33513353337d337f33f933fb341136fb37fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq7337 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6869 r) rfl
  let h13 := neg h (eq6868 r) rfl
  let h14 := neg h (eq1253 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 5 6 10 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_7_us r 5 h13)
    (cut5_10_7_6s r h6)
    (cut5_9_7_10s r h5)
    (cut5_7_z_9s r 7 h11)
    (cut6_5_z_7s r 5 h12)
    (cut6_10_z_us r 5 6 h14)
    (cut6_9_z_10s r 5 h7)
    (cut6_7_z_9s r 5 h9)
    (cut10_5_z_up r 6 7)
    (cut10_6_z_up r 6 5)
    (cut10_9_z_up r 6 10)
    (cut10_7_z_up r 6 9)
    (cut9_5_10_up r 7)
    (cut9_6_10_up r 5)
    (cut9_10_z_up r 10 6)
    (cut9_7_10_up r 9)
    (cut7_5_9_us r 7 h10)
    (cut7_6_9_us r 5 h8)
    (cut7_10_9_up r 6 h16)
    (cut7_9_z_10p r 9 h15)

theorem seed28662 (r : Model) : Yes (asgn r) (seeds 28662) :=
  moveClause r 28662 (sparseMask 0x61506c006e707900873090f097509c733633365338333ff34113701389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq885 r) rfl
  let h2 := neg h (eq1212 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7340 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq1253 r) rfl
  let h13 := pos h (eq865 r) rfl
  let h14 := pos h (eq969 r) rfl
  fiveTest r.q 5 6 10 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_6_8_us r 5 h11)
    (cut5_10_8_6s r h6)
    (cut5_9_8_10s r h5)
    (cut5_8_z_9s r 8 h9)
    (cut6_5_z_8s r 5 h10)
    (cut6_10_z_us r 5 6 h12)
    (cut6_9_z_10s r 5 h7)
    (cut6_8_z_9s r 5 h8)
    (cut10_5_z_up r 6 8)
    (cut10_6_z_up r 6 5)
    (cut10_9_z_up r 6 10)
    (cut10_8_z_up r 6 9)
    (cut9_5_10_up r 8)
    (cut9_6_10_up r 5)
    (cut9_10_z_up r 10 6)
    (cut9_8_10_up r 9)
    (cut8_5_9_up r 8 h13)
    (cut8_6_9_up r 5 h14)
    (cut8_10_9_up r 6)
    (cut8_9_z_10p r 9)

theorem seed28663 (r : Model) : Yes (asgn r) (seeds 28663) :=
  moveClause r 28663 (sparseMask 0x410131016d018f02af069b06af0703076f078107b1083d0a4f0bc73087308d30df30e730eb30ed3169316d334136033605) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq34 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7214 r) rfl
  let h6 := neg h (eq7213 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6626 r) rfl
  let h9 := neg h (eq6624 r) rfl
  let h10 := neg h (eq6562 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6514 r) rfl
  let h15 := neg h (eq6511 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq345 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 5 7 1 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_6_us r 5 h7)
    (cut5_1_6_7s r h5)
    (cut5_0_6_us r 1 h12)
    (cut5_6_z_us r 6 0 h18)
    (cut7_5_z_us r 5 6 h20)
    (cut7_1_z_us r 5 7 h22)
    (cut7_0_z_us r 5 1 h23)
    (cut7_6_z_us r 5 0 h17)
    (cut1_5_7_6s r h6)
    (cut1_7_z_5s r 7 h10)
    (cut1_0_7_us r 1 h14)
    (cut1_6_7_us r 0 h9)
    (cut0_5_z_6s r 1 h13)
    (cut0_7_z_5s r 1 h11)
    (cut0_1_z_7s r 1 h15)
    (cut0_6_z_us r 1 0 h19)
    (cut6_5_z_us r 0 6 h21)
    (cut6_7_z_us r 0 5 h16)
    (cut6_1_z_7s r 0 h8)
    (cut6_0_z_us r 0 1 h24)

theorem seed28664 (r : Model) : Yes (asgn r) (seeds 28664) :=
  moveClause r 28664 (sparseMask 0x930131016d018f03bd069b06af0703076f078107b1083d09d10bc73089308f30df30e730eb30ef316b316f334136573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6627 r) rfl
  let h9 := neg h (eq6625 r) rfl
  let h10 := neg h (eq6563 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 5 7 2 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_6_us r 5 h7)
    (cut5_2_6_7s r h5)
    (cut5_0_6_us r 2 h12)
    (cut5_6_z_us r 6 0 h18)
    (cut7_5_z_us r 5 6 h20)
    (cut7_2_z_us r 5 7 h22)
    (cut7_0_z_us r 5 2 h23)
    (cut7_6_z_us r 5 0 h17)
    (cut2_5_7_6s r h6)
    (cut2_7_z_5s r 7 h10)
    (cut2_0_7_us r 2 h14)
    (cut2_6_7_us r 0 h9)
    (cut0_5_z_6s r 2 h13)
    (cut0_7_z_5s r 2 h11)
    (cut0_2_z_7s r 2 h15)
    (cut0_6_z_us r 2 0 h19)
    (cut6_5_z_us r 0 6 h21)
    (cut6_7_z_us r 0 5 h16)
    (cut6_2_z_7s r 0 h8)
    (cut6_0_z_us r 0 2 h24)

theorem seed28665 (r : Model) : Yes (asgn r) (seeds 28665) :=
  moveClause r 28665 (sparseMask 0x930139018f01ab03bd03d106c107b1084b087d08d508ef09d10c4d3089308f30eb30ef30f330fb31773369336b375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7388 r) rfl
  let h6 := neg h (eq7387 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6631 r) rfl
  let h10 := neg h (eq6569 r) rfl
  let h11 := neg h (eq6565 r) rfl
  let h12 := neg h (eq6563 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6515 r) rfl
  let h15 := neg h (eq6512 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq490 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 5 7 2 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_8_us r 5 h8)
    (cut5_2_8_7s r h5)
    (cut5_0_8_us r 2 h10)
    (cut5_8_z_us r 8 0 h17)
    (cut7_5_z_8s r 5 h7)
    (cut7_2_z_us r 5 7 h22)
    (cut7_0_z_us r 5 2 h24)
    (cut7_8_z_us r 5 0 h16)
    (cut2_5_7_8s r h6)
    (cut2_7_z_5s r 7 h12)
    (cut2_0_7_us r 2 h14)
    (cut2_8_7_us r 0 h9)
    (cut0_5_z_8s r 2 h11)
    (cut0_7_z_5s r 2 h13)
    (cut0_2_z_7s r 2 h15)
    (cut0_8_z_us r 2 0 h18)
    (cut8_5_z_us r 0 8 h20)
    (cut8_7_z_us r 0 5 h19)
    (cut8_2_z_us r 0 7 h21)
    (cut8_0_z_us r 0 2 h23)

theorem seed28666 (r : Model) : Yes (asgn r) (seeds 28666) :=
  moveClause r 28666 (sparseMask 0x930131029902af03bd069b06af0719076f078107b1083d0a2b0a5f30ed30ef31213125316b316f32513253334136573659) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7256 r) rfl
  let h6 := neg h (eq7255 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6741 r) rfl
  let h9 := neg h (eq6740 r) rfl
  let h10 := neg h (eq6627 r) rfl
  let h11 := neg h (eq6625 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq480 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 5 7 2 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_6_us r 5 h7)
    (cut5_2_6_7s r h5)
    (cut5_1_6_us r 2 h12)
    (cut5_6_z_us r 6 1 h18)
    (cut7_5_z_us r 5 6 h20)
    (cut7_2_z_us r 5 7 h22)
    (cut7_1_z_us r 5 2 h23)
    (cut7_6_z_us r 5 1 h17)
    (cut2_5_7_6s r h6)
    (cut2_7_z_5s r 7 h14)
    (cut2_1_7_us r 2 h8)
    (cut2_6_7_us r 1 h11)
    (cut1_5_z_6s r 2 h13)
    (cut1_7_z_5s r 2 h15)
    (cut1_2_z_7s r 2 h9)
    (cut1_6_z_us r 2 1 h19)
    (cut6_5_z_us r 1 6 h21)
    (cut6_7_z_us r 1 5 h16)
    (cut6_2_z_7s r 1 h10)
    (cut6_1_z_us r 1 2 h24)

theorem seed28667 (r : Model) : Yes (asgn r) (seeds 28667) :=
  moveClause r 28667 (sparseMask 0x93013d02af02d403bd03e206d007b108560921095709690a490a5f30ed30ef318131d731db32513253337d337f37733775) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1318 r) rfl
  let h5 := neg h (eq7398 r) rfl
  let h6 := neg h (eq7397 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6741 r) rfl
  let h10 := neg h (eq6740 r) rfl
  let h11 := neg h (eq6681 r) rfl
  let h12 := neg h (eq6679 r) rfl
  let h13 := neg h (eq6636 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1170 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 5 7 2 1 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_9_us r 5 h8)
    (cut5_2_9_7s r h5)
    (cut5_1_9_us r 2 h11)
    (cut5_9_z_us r 9 1 h17)
    (cut7_5_z_9s r 5 h7)
    (cut7_2_z_us r 5 7 h19)
    (cut7_1_z_us r 5 2 h20)
    (cut7_9_z_us r 5 1 h16)
    (cut2_5_7_9s r h6)
    (cut2_7_z_5s r 7 h14)
    (cut2_1_7_us r 2 h9)
    (cut2_9_7_us r 1 h13)
    (cut1_5_z_9s r 2 h12)
    (cut1_7_z_5s r 2 h15)
    (cut1_2_z_7s r 2 h10)
    (cut1_9_z_us r 2 1 h18)
    (cut9_5_z_up r 1 9 h23)
    (cut9_7_z_up r 1 5 h24)
    (cut9_2_z_up r 1 7 h22)
    (cut9_1_z_up r 1 2 h21)

theorem seed28668 (r : Model) : Yes (asgn r) (seeds 28668) :=
  moveClause r 28668 (sparseMask 0x93014102af03bd07b1099109bf09cd0a4d0a5f30ed30ef318b320b320f325132533391339337873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7408 r) rfl
  let h6 := neg h (eq7407 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6741 r) rfl
  let h10 := neg h (eq6740 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6641 r) rfl
  let h14 := neg h (eq6563 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq480 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 5 7 2 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_10_us r 5 h8)
    (cut5_2_10_7s r h5)
    (cut5_1_10_us r 2 h11)
    (cut5_10_z_us r 10 1 h17)
    (cut7_5_z_10s r 5 h7)
    (cut7_2_z_us r 5 7 h19)
    (cut7_1_z_us r 5 2 h20)
    (cut7_10_z_us r 5 1 h16)
    (cut2_5_7_10s r h6)
    (cut2_7_z_5s r 7 h14)
    (cut2_1_7_us r 2 h9)
    (cut2_10_7_us r 1 h13)
    (cut1_5_z_10s r 2 h12)
    (cut1_7_z_5s r 2 h15)
    (cut1_2_z_7s r 2 h10)
    (cut1_10_z_us r 2 1 h18)
    (cut10_5_z_up r 1 10)
    (cut10_7_z_up r 1 5)
    (cut10_2_z_up r 1 7)
    (cut10_1_z_up r 1 2)

theorem seed28669 (r : Model) : Yes (asgn r) (seeds 28669) :=
  moveClause r 28669 (sparseMask 0x93013d03bd03e204c504ea06d007b10856093d095709690a6d0b1130ef315331573181323532873289337d337f37733775) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7398 r) rfl
  let h6 := neg h (eq7397 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6768 r) rfl
  let h10 := neg h (eq6767 r) rfl
  let h11 := neg h (eq6726 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6615 r) rfl
  let h14 := neg h (eq6613 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1197 r) rfl
  let h18 := neg h (eq1184 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 5 7 2 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_9_us r 5 h8)
    (cut5_2_9_7s r h5)
    (cut5_3_9_us r 2 h9)
    (cut5_9_z_us r 9 3 h17)
    (cut7_5_z_9s r 5 h7)
    (cut7_2_z_us r 5 7 h20)
    (cut7_3_z_us r 5 2 h19)
    (cut7_9_z_us r 5 3 h16)
    (cut2_5_7_9s r h6)
    (cut2_7_z_5s r 7 h15)
    (cut2_3_7_us r 2 h14)
    (cut2_9_7_us r 3 h12)
    (cut3_5_z_9s r 2 h10)
    (cut3_7_z_5s r 2 h11)
    (cut3_2_z_7s r 2 h13)
    (cut3_9_z_us r 2 3 h18)
    (cut9_5_z_up r 3 9 h23)
    (cut9_7_z_up r 3 5 h24)
    (cut9_2_z_up r 3 7 h21)
    (cut9_3_z_up r 3 2 h22)

theorem seed28670 (r : Model) : Yes (asgn r) (seeds 28670) :=
  moveClause r 28670 (sparseMask 0x93013d03bd03e206d00781079e07b1083d08560901096109690a9730ef316b316f334933773379337d337f365d37733775) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7398 r) rfl
  let h6 := neg h (eq7397 r) rfl
  let h7 := neg h (eq7258 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6627 r) rfl
  let h14 := neg h (eq6625 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1202 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 5 7 2 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_9_us r 5 h9)
    (cut5_2_9_7s r h5)
    (cut5_6_9_us r 2 h11)
    (cut5_9_z_6s r 9 h12)
    (cut7_5_z_9s r 5 h8)
    (cut7_2_z_us r 5 7 h20)
    (cut7_6_z_us r 5 2 h19)
    (cut7_9_z_us r 5 6 h16)
    (cut2_5_7_9s r h6)
    (cut2_7_z_5s r 7 h15)
    (cut2_6_7_us r 2 h14)
    (cut2_9_7_6s r h7)
    (cut6_5_z_9s r 2 h10)
    (cut6_7_z_us r 2 5 h18)
    (cut6_2_z_7s r 2 h13)
    (cut6_9_z_us r 2 6 h17)
    (cut9_5_z_up r 6 9 h22)
    (cut9_7_z_up r 6 5 h24)
    (cut9_2_z_up r 6 7 h21)
    (cut9_6_z_up r 6 2 h23)

theorem seed28671 (r : Model) : Yes (asgn r) (seeds 28671) :=
  moveClause r 28671 (sparseMask 0x93013103bd03d106af06c106f3079107b1084b08e308ef0aa930ef3177334133453363336533eb33ed3657365937633765) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7390 r) rfl
  let h6 := neg h (eq7389 r) rfl
  let h7 := neg h (eq7256 r) rfl
  let h8 := neg h (eq7255 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6860 r) rfl
  let h15 := neg h (eq6631 r) rfl
  let h16 := neg h (eq6563 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq490 r) rfl
  let h24 := neg h (eq480 r) rfl
  fiveTestAlt r.q 5 7 2 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_6_us r 5 h14)
    (cut5_2_6_7s r h7)
    (cut5_8_6_us r 2 h13)
    (cut5_6_z_8s r 6 h12)
    (cut7_5_z_us r 5 6 h22)
    (cut7_2_z_us r 5 7 h24)
    (cut7_8_z_us r 5 2 h17)
    (cut7_6_z_8s r 5 h9)
    (cut2_5_7_6s r h8)
    (cut2_7_z_5s r 7 h16)
    (cut2_8_7_us r 2 h15)
    (cut2_6_7_8s r h6)
    (cut8_5_z_us r 2 6 h21)
    (cut8_7_z_us r 2 5 h19)
    (cut8_2_z_us r 2 7 h23)
    (cut8_6_z_us r 2 8 h20)
    (cut6_5_8_us r 6 h11)
    (cut6_7_8_us r 5 h10)
    (cut6_2_8_7s r h5)
    (cut6_8_z_us r 8 2 h18)

theorem seed28672 (r : Model) : Yes (asgn r) (seeds 28672) :=
  moveClause r 28672 (sparseMask 0x93014103bd03d106be07b1084b08ef097d09cc09d00aa930ef31773373339133933397376937873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1366 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7408 r) rfl
  let h6 := neg h (eq7407 r) rfl
  let h7 := neg h (eq7392 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6885 r) rfl
  let h12 := neg h (eq6631 r) rfl
  let h13 := neg h (eq6563 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := neg h (eq480 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 7 2 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_10_us r 5 h10)
    (cut5_2_10_7s r h5)
    (cut5_8_10_us r 2 h8)
    (cut5_10_z_8s r 10 h11)
    (cut7_5_z_10s r 5 h9)
    (cut7_2_z_us r 5 7 h17)
    (cut7_8_z_us r 5 2 h14)
    (cut7_10_z_8p r 5 h19)
    (cut2_5_7_10s r h6)
    (cut2_7_z_5s r 7 h13)
    (cut2_8_7_us r 2 h12)
    (cut2_10_7_8s r h7)
    (cut8_5_z_10p r 2 h18)
    (cut8_7_z_us r 2 5 h15)
    (cut8_2_z_us r 2 7 h16)
    (cut8_10_z_up r 2 8 h20)
    (cut10_5_z_up r 8 10)
    (cut10_7_z_up r 8 5)
    (cut10_2_z_up r 8 7)
    (cut10_8_z_up r 8 2)

theorem seed28673 (r : Model) : Yes (asgn r) (seeds 28673) :=
  moveClause r 28673 (sparseMask 0x93013103bd03e206af06d006f9079e07b10856096109690aaf30ef3181334133493377337933f933fb3657365937773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq7256 r) rfl
  let h8 := neg h (eq7255 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6888 r) rfl
  let h12 := neg h (eq6887 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := neg h (eq6860 r) rfl
  let h15 := neg h (eq6636 r) rfl
  let h16 := neg h (eq6563 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 5 7 2 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_6_us r 5 h14)
    (cut5_2_6_7s r h7)
    (cut5_9_6_us r 2 h13)
    (cut5_6_z_9s r 6 h12)
    (cut7_5_z_us r 5 6 h19)
    (cut7_2_z_us r 5 7 h20)
    (cut7_9_z_us r 5 2 h17)
    (cut7_6_z_9s r 5 h9)
    (cut2_5_7_6s r h8)
    (cut2_7_z_5s r 7 h16)
    (cut2_9_7_us r 2 h15)
    (cut2_6_7_9s r h6)
    (cut9_5_z_up r 2 6 h22)
    (cut9_7_z_up r 2 5 h24)
    (cut9_2_z_up r 2 7 h21)
    (cut9_6_z_up r 2 9 h23)
    (cut6_5_9_us r 6 h11)
    (cut6_7_9_us r 5 h10)
    (cut6_2_9_7s r h5)
    (cut6_9_z_us r 9 2 h18)

theorem seed28674 (r : Model) : Yes (asgn r) (seeds 28674) :=
  moveClause r 28674 (sparseMask 0x93013903bd03d003e206c006d007b1084a0856087308ee08f60969096e0aaf30ef31813369336b336f3383375f3761377b) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7401 r) rfl
  let h6 := neg h (eq7388 r) rfl
  let h7 := neg h (eq7387 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6563 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq489 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 7 2 9 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_8_us r 5 h11)
    (cut5_2_8_7s r h6)
    (cut5_9_8_us r 2 h9)
    (cut5_8_z_9s r 8 h8)
    (cut7_5_z_8s r 5 h10)
    (cut7_2_z_us r 5 7 h15)
    (cut7_9_z_us r 5 2 h14)
    (cut7_8_z_9p r 5 h22)
    (cut2_5_7_8s r h7)
    (cut2_7_z_5s r 7 h13)
    (cut2_9_7_us r 2 h12)
    (cut2_8_7_9s r h5)
    (cut9_5_z_up r 2 8 h19)
    (cut9_7_z_up r 2 5 h21)
    (cut9_2_z_up r 2 7 h17)
    (cut9_8_z_up r 2 9 h23)
    (cut8_5_9_up r 8 h18)
    (cut8_7_9_up r 5 h20)
    (cut8_2_9_up r 7 h16)
    (cut8_9_z_up r 9 2 h24)

theorem seed28675 (r : Model) : Yes (asgn r) (seeds 28675) :=
  moveClause r 28675 (sparseMask 0x93014103bd03e207b108560969098109ca0aaf30ef3181338733913393339b377d37873789) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7408 r) rfl
  let h6 := neg h (eq7407 r) rfl
  let h7 := neg h (eq7402 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6895 r) rfl
  let h12 := neg h (eq6636 r) rfl
  let h13 := neg h (eq6563 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTestAlt r.q 5 7 2 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_10_us r 5 h10)
    (cut5_2_10_7s r h5)
    (cut5_9_10_us r 2 h8)
    (cut5_10_z_9s r 10 h11)
    (cut7_5_z_10s r 5 h9)
    (cut7_2_z_us r 5 7 h15)
    (cut7_9_z_us r 5 2 h14)
    (cut7_10_z_9p r 5 h18)
    (cut2_5_7_10s r h6)
    (cut2_7_z_5s r 7 h13)
    (cut2_9_7_us r 2 h12)
    (cut2_10_7_9s r h7)
    (cut9_5_z_10p r 2)
    (cut9_7_z_up r 2 5 h17)
    (cut9_2_z_up r 2 7 h16)
    (cut9_10_z_up r 2 9)
    (cut10_5_z_up r 9 10)
    (cut10_7_z_up r 9 5)
    (cut10_2_z_up r 9 7)
    (cut10_9_z_up r 9 2)

theorem seed28676 (r : Model) : Yes (asgn r) (seeds 28676) :=
  moveClause r 28676 (sparseMask 0x93013103bd06af06ff07b109c709cd0ab330ef318b3341334d338b338d3407340936573659378b378d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7410 r) rfl
  let h6 := neg h (eq7409 r) rfl
  let h7 := neg h (eq7256 r) rfl
  let h8 := neg h (eq7255 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6898 r) rfl
  let h12 := neg h (eq6897 r) rfl
  let h13 := neg h (eq6866 r) rfl
  let h14 := neg h (eq6860 r) rfl
  let h15 := neg h (eq6641 r) rfl
  let h16 := neg h (eq6563 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 5 7 2 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_6_us r 5 h14)
    (cut5_2_6_7s r h7)
    (cut5_10_6_us r 2 h13)
    (cut5_6_z_10s r 6 h12)
    (cut7_5_z_us r 5 6 h19)
    (cut7_2_z_us r 5 7 h20)
    (cut7_10_z_us r 5 2 h17)
    (cut7_6_z_10s r 5 h9)
    (cut2_5_7_6s r h8)
    (cut2_7_z_5s r 7 h16)
    (cut2_10_7_us r 2 h15)
    (cut2_6_7_10s r h6)
    (cut10_5_z_up r 2 6)
    (cut10_7_z_up r 2 5)
    (cut10_2_z_up r 2 7)
    (cut10_6_z_up r 2 10)
    (cut6_5_10_us r 6 h11)
    (cut6_7_10_us r 5 h10)
    (cut6_2_10_7s r h5)
    (cut6_10_z_us r 10 2 h18)

theorem seed28677 (r : Model) : Yes (asgn r) (seeds 28677) :=
  moveClause r 28677 (sparseMask 0x93013903bd03ce06be07b10848087908ec09cd09d00ab330ef318b3369336b33733397375f3761378f) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7411 r) rfl
  let h6 := neg h (eq7388 r) rfl
  let h7 := neg h (eq7387 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq6563 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq488 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 7 2 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_8_us r 5 h11)
    (cut5_2_8_7s r h6)
    (cut5_10_8_us r 2 h9)
    (cut5_8_z_10s r 8 h8)
    (cut7_5_z_8s r 5 h10)
    (cut7_2_z_us r 5 7 h15)
    (cut7_10_z_us r 5 2 h14)
    (cut7_8_z_10p r 5 h19)
    (cut2_5_7_8s r h7)
    (cut2_7_z_5s r 7 h13)
    (cut2_10_7_us r 2 h12)
    (cut2_8_7_10s r h5)
    (cut10_5_z_up r 2 8)
    (cut10_7_z_up r 2 5)
    (cut10_2_z_up r 2 7)
    (cut10_8_z_up r 2 10)
    (cut8_5_10_up r 8 h17)
    (cut8_7_10_up r 5 h18)
    (cut8_2_10_up r 7 h16)
    (cut8_10_z_up r 10 2 h20)

theorem seed28678 (r : Model) : Yes (asgn r) (seeds 28678) :=
  moveClause r 28678 (sparseMask 0x93013d03bd07b1090f096609cd0ab330ef318b337d337f3387339b377337753791) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq75 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7412 r) rfl
  let h6 := neg h (eq7398 r) rfl
  let h7 := neg h (eq7397 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq6641 r) rfl
  let h13 := neg h (eq6563 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq480 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 5 7 2 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_9_us r 5 h11)
    (cut5_2_9_7s r h6)
    (cut5_10_9_us r 2 h9)
    (cut5_9_z_10s r 9 h8)
    (cut7_5_z_9s r 5 h10)
    (cut7_2_z_us r 5 7 h15)
    (cut7_10_z_us r 5 2 h14)
    (cut7_9_z_10p r 5 h16)
    (cut2_5_7_9s r h7)
    (cut2_7_z_5s r 7 h13)
    (cut2_10_7_us r 2 h12)
    (cut2_9_7_10s r h5)
    (cut10_5_z_up r 2 9)
    (cut10_7_z_up r 2 5)
    (cut10_2_z_up r 2 7)
    (cut10_9_z_up r 2 10)
    (cut9_5_10_up r 9)
    (cut9_7_10_up r 5)
    (cut9_2_10_up r 7)
    (cut9_10_z_up r 10 2)

theorem seed28679 (r : Model) : Yes (asgn r) (seeds 28679) :=
  moveClause r 28679 (sparseMask 0xcd0131016d018f04c5069b06af0703076f078107b1083d09e90bc7308b309130df30e730eb3235325d325f3341369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 5 7 3 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_6_us r 5 h7)
    (cut5_3_6_7s r h5)
    (cut5_0_6_us r 3 h12)
    (cut5_6_z_us r 6 0 h18)
    (cut7_5_z_us r 5 6 h20)
    (cut7_3_z_us r 5 7 h22)
    (cut7_0_z_us r 5 3 h23)
    (cut7_6_z_us r 5 0 h17)
    (cut3_5_7_6s r h6)
    (cut3_7_z_5s r 7 h10)
    (cut3_0_7_us r 3 h14)
    (cut3_6_7_us r 0 h9)
    (cut0_5_z_6s r 3 h13)
    (cut0_7_z_5s r 3 h11)
    (cut0_3_z_7s r 3 h15)
    (cut0_6_z_us r 3 0 h19)
    (cut6_5_z_us r 0 6 h21)
    (cut6_7_z_us r 0 5 h16)
    (cut6_3_z_7s r 0 h8)
    (cut6_0_z_us r 0 3 h24)

theorem seed28680 (r : Model) : Yes (asgn r) (seeds 28680) :=
  moveClause r 28680 (sparseMask 0xcd0139018f01ab04c504d906c107b1084b087d08d508ef09e90c4d308b309130eb30f330fb323532613369336b37973799) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1576 r) rfl
  let h5 := neg h (eq7416 r) rfl
  let h6 := neg h (eq7415 r) rfl
  let h7 := neg h (eq6881 r) rfl
  let h8 := neg h (eq6880 r) rfl
  let h9 := neg h (eq6748 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6569 r) rfl
  let h12 := neg h (eq6565 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1132 r) rfl
  let h18 := neg h (eq1088 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq622 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 5 7 3 0 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_8_us r 5 h8)
    (cut5_3_8_7s r h5)
    (cut5_0_8_us r 3 h11)
    (cut5_8_z_us r 8 0 h17)
    (cut7_5_z_8s r 5 h7)
    (cut7_3_z_us r 5 7 h22)
    (cut7_0_z_us r 5 3 h24)
    (cut7_8_z_us r 5 0 h16)
    (cut3_5_7_8s r h6)
    (cut3_7_z_5s r 7 h10)
    (cut3_0_7_us r 3 h14)
    (cut3_8_7_us r 0 h9)
    (cut0_5_z_8s r 3 h12)
    (cut0_7_z_5s r 3 h13)
    (cut0_3_z_7s r 3 h15)
    (cut0_8_z_us r 3 0 h18)
    (cut8_5_z_us r 0 8 h20)
    (cut8_7_z_us r 0 5 h19)
    (cut8_3_z_us r 0 7 h21)
    (cut8_0_z_us r 0 3 h23)

theorem seed28681 (r : Model) : Yes (asgn r) (seeds 28681) :=
  moveClause r 28681 (sparseMask 0xcd0141018f04c507b1098509bf09cd09e90ccb308b309130eb3107310f323532653391339337b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1270 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6579 r) rfl
  let h12 := neg h (eq6575 r) rfl
  let h13 := neg h (eq6561 r) rfl
  let h14 := neg h (eq6516 r) rfl
  let h15 := neg h (eq6513 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1220 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq201 r) rfl
  fiveTestAlt r.q 5 7 3 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_10_us r 5 h8)
    (cut5_3_10_7s r h5)
    (cut5_0_10_us r 3 h11)
    (cut5_10_z_us r 10 0 h17)
    (cut7_5_z_10s r 5 h7)
    (cut7_3_z_us r 5 7 h19)
    (cut7_0_z_us r 5 3 h20)
    (cut7_10_z_us r 5 0 h16)
    (cut3_5_7_10s r h6)
    (cut3_7_z_5s r 7 h10)
    (cut3_0_7_us r 3 h14)
    (cut3_10_7_us r 0 h9)
    (cut0_5_z_10s r 3 h12)
    (cut0_7_z_5s r 3 h13)
    (cut0_3_z_7s r 3 h15)
    (cut0_10_z_us r 3 0 h18)
    (cut10_5_z_up r 0 10)
    (cut10_7_z_up r 0 5)
    (cut10_3_z_up r 0 7)
    (cut10_0_z_up r 0 3)

theorem seed28682 (r : Model) : Yes (asgn r) (seeds 28682) :=
  moveClause r 28682 (sparseMask 0xcd0131029902af04c5069b06af0719076f078107b1083d0a2b0ac330ed31213125315131553235325d325f3341369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6614 r) rfl
  let h12 := neg h (eq6612 r) rfl
  let h13 := neg h (eq6590 r) rfl
  let h14 := neg h (eq6588 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq345 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 5 7 3 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_6_us r 5 h7)
    (cut5_3_6_7s r h5)
    (cut5_1_6_us r 3 h13)
    (cut5_6_z_us r 6 1 h18)
    (cut7_5_z_us r 5 6 h20)
    (cut7_3_z_us r 5 7 h22)
    (cut7_1_z_us r 5 3 h23)
    (cut7_6_z_us r 5 1 h17)
    (cut3_5_7_6s r h6)
    (cut3_7_z_5s r 7 h10)
    (cut3_1_7_us r 3 h11)
    (cut3_6_7_us r 1 h9)
    (cut1_5_z_6s r 3 h14)
    (cut1_7_z_5s r 3 h15)
    (cut1_3_z_7s r 3 h12)
    (cut1_6_z_us r 3 1 h19)
    (cut6_5_z_us r 1 6 h21)
    (cut6_7_z_us r 1 5 h16)
    (cut6_3_z_7s r 1 h8)
    (cut6_1_z_us r 1 3 h24)

theorem seed28683 (r : Model) : Yes (asgn r) (seeds 28683) :=
  moveClause r 28683 (sparseMask 0xcd014102af04c507b1099109bf09cd0a4d0ac330ed31513155320b320f323532653391339337b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1379 r) rfl
  let h4 := neg h (eq1320 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6707 r) rfl
  let h12 := neg h (eq6705 r) rfl
  let h13 := neg h (eq6614 r) rfl
  let h14 := neg h (eq6612 r) rfl
  let h15 := neg h (eq6562 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1226 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq345 r) rfl
  fiveTestAlt r.q 5 7 3 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_10_us r 5 h8)
    (cut5_3_10_7s r h5)
    (cut5_1_10_us r 3 h11)
    (cut5_10_z_us r 10 1 h17)
    (cut7_5_z_10s r 5 h7)
    (cut7_3_z_us r 5 7 h19)
    (cut7_1_z_us r 5 3 h20)
    (cut7_10_z_us r 5 1 h16)
    (cut3_5_7_10s r h6)
    (cut3_7_z_5s r 7 h10)
    (cut3_1_7_us r 3 h13)
    (cut3_10_7_us r 1 h9)
    (cut1_5_z_10s r 3 h12)
    (cut1_7_z_5s r 3 h15)
    (cut1_3_z_7s r 3 h14)
    (cut1_10_z_us r 3 1 h18)
    (cut10_5_z_up r 1 10)
    (cut10_7_z_up r 1 5)
    (cut10_3_z_up r 1 7)
    (cut10_1_z_up r 1 3)

theorem seed28684 (r : Model) : Yes (asgn r) (seeds 28684) :=
  moveClause r 28684 (sparseMask 0xcd013103a703bd04c5069b06af072f076f078107b1083d0a970ad130ef31233127315331573235325d325f3341369b369d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7290 r) rfl
  let h6 := neg h (eq7289 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6747 r) rfl
  let h9 := neg h (eq6746 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6615 r) rfl
  let h12 := neg h (eq6613 r) rfl
  let h13 := neg h (eq6591 r) rfl
  let h14 := neg h (eq6589 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq612 r) rfl
  let h23 := neg h (eq480 r) rfl
  let h24 := neg h (eq469 r) rfl
  fiveTestAlt r.q 5 7 3 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_6_us r 5 h7)
    (cut5_3_6_7s r h5)
    (cut5_2_6_us r 3 h13)
    (cut5_6_z_us r 6 2 h18)
    (cut7_5_z_us r 5 6 h20)
    (cut7_3_z_us r 5 7 h22)
    (cut7_2_z_us r 5 3 h23)
    (cut7_6_z_us r 5 2 h17)
    (cut3_5_7_6s r h6)
    (cut3_7_z_5s r 7 h10)
    (cut3_2_7_us r 3 h11)
    (cut3_6_7_us r 2 h9)
    (cut2_5_z_6s r 3 h14)
    (cut2_7_z_5s r 3 h15)
    (cut2_3_z_7s r 3 h12)
    (cut2_6_z_us r 3 2 h19)
    (cut6_5_z_us r 2 6 h21)
    (cut6_7_z_us r 2 5 h16)
    (cut6_3_z_7s r 2 h8)
    (cut6_2_z_us r 2 3 h24)

theorem seed28685 (r : Model) : Yes (asgn r) (seeds 28685) :=
  moveClause r 28685 (sparseMask 0xcd014103bd04c507b1099d09bf09cd0ab30ad130ef31533157320d3211323532653391339337b737b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7432 r) rfl
  let h6 := neg h (eq7431 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6750 r) rfl
  let h10 := neg h (eq6726 r) rfl
  let h11 := neg h (eq6708 r) rfl
  let h12 := neg h (eq6706 r) rfl
  let h13 := neg h (eq6615 r) rfl
  let h14 := neg h (eq6613 r) rfl
  let h15 := neg h (eq6563 r) rfl
  let h16 := neg h (eq1256 r) rfl
  let h17 := neg h (eq1249 r) rfl
  let h18 := neg h (eq1232 r) rfl
  let h19 := neg h (eq612 r) rfl
  let h20 := neg h (eq480 r) rfl
  fiveTestAlt r.q 5 7 3 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_10_us r 5 h8)
    (cut5_3_10_7s r h5)
    (cut5_2_10_us r 3 h11)
    (cut5_10_z_us r 10 2 h17)
    (cut7_5_z_10s r 5 h7)
    (cut7_3_z_us r 5 7 h19)
    (cut7_2_z_us r 5 3 h20)
    (cut7_10_z_us r 5 2 h16)
    (cut3_5_7_10s r h6)
    (cut3_7_z_5s r 7 h10)
    (cut3_2_7_us r 3 h13)
    (cut3_10_7_us r 2 h9)
    (cut2_5_z_10s r 3 h12)
    (cut2_7_z_5s r 3 h15)
    (cut2_3_z_7s r 3 h14)
    (cut2_10_z_us r 3 2 h18)
    (cut10_5_z_up r 2 10)
    (cut10_7_z_up r 2 5)
    (cut10_3_z_up r 2 7)
    (cut10_2_z_up r 2 3)

theorem seed28686 (r : Model) : Yes (asgn r) (seeds 28686) :=
  moveClause r 28686 (sparseMask 0xcd013104c504d906af06c106f3079107b1084b08e308ef0b0b32353261334133453363336533eb33ed369b369d379b379d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7418 r) rfl
  let h6 := neg h (eq7417 r) rfl
  let h7 := neg h (eq7290 r) rfl
  let h8 := neg h (eq7289 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6878 r) rfl
  let h12 := neg h (eq6877 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6860 r) rfl
  let h15 := neg h (eq6748 r) rfl
  let h16 := neg h (eq6726 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq866 r) rfl
  let h22 := neg h (eq857 r) rfl
  let h23 := neg h (eq622 r) rfl
  let h24 := neg h (eq612 r) rfl
  fiveTestAlt r.q 5 7 3 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_6_us r 5 h14)
    (cut5_3_6_7s r h7)
    (cut5_8_6_us r 3 h13)
    (cut5_6_z_8s r 6 h12)
    (cut7_5_z_us r 5 6 h22)
    (cut7_3_z_us r 5 7 h24)
    (cut7_8_z_us r 5 3 h17)
    (cut7_6_z_8s r 5 h9)
    (cut3_5_7_6s r h8)
    (cut3_7_z_5s r 7 h16)
    (cut3_8_7_us r 3 h15)
    (cut3_6_7_8s r h6)
    (cut8_5_z_us r 3 6 h21)
    (cut8_7_z_us r 3 5 h19)
    (cut8_3_z_us r 3 7 h23)
    (cut8_6_z_us r 3 8 h20)
    (cut6_5_8_us r 6 h11)
    (cut6_7_8_us r 5 h10)
    (cut6_3_8_7s r h5)
    (cut6_8_z_us r 8 3 h18)

theorem seed28687 (r : Model) : Yes (asgn r) (seeds 28687) :=
  moveClause r 28687 (sparseMask 0xcd013104c504ea06af06d006f9079e07b10856096109690b1132353263334133493377337933f933fb369b369d37ab37ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1418 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7426 r) rfl
  let h6 := neg h (eq7425 r) rfl
  let h7 := neg h (eq7290 r) rfl
  let h8 := neg h (eq7289 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6888 r) rfl
  let h12 := neg h (eq6887 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := neg h (eq6860 r) rfl
  let h15 := neg h (eq6749 r) rfl
  let h16 := neg h (eq6726 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1202 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 5 7 3 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_6_us r 5 h14)
    (cut5_3_6_7s r h7)
    (cut5_9_6_us r 3 h13)
    (cut5_6_z_9s r 6 h12)
    (cut7_5_z_us r 5 6 h19)
    (cut7_3_z_us r 5 7 h20)
    (cut7_9_z_us r 5 3 h17)
    (cut7_6_z_9s r 5 h9)
    (cut3_5_7_6s r h8)
    (cut3_7_z_5s r 7 h16)
    (cut3_9_7_us r 3 h15)
    (cut3_6_7_9s r h6)
    (cut9_5_z_up r 3 6 h22)
    (cut9_7_z_up r 3 5 h24)
    (cut9_3_z_up r 3 7 h21)
    (cut9_6_z_up r 3 9 h23)
    (cut6_5_9_us r 6 h11)
    (cut6_7_9_us r 5 h10)
    (cut6_3_9_7s r h5)
    (cut6_9_z_us r 9 3 h18)

theorem seed28688 (r : Model) : Yes (asgn r) (seeds 28688) :=
  moveClause r 28688 (sparseMask 0xcd013104c506af06ff07b109c709cd0b15323532653341334d338b338d34073409369b369d37bb37bd) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7434 r) rfl
  let h6 := neg h (eq7433 r) rfl
  let h7 := neg h (eq7290 r) rfl
  let h8 := neg h (eq7289 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6898 r) rfl
  let h12 := neg h (eq6897 r) rfl
  let h13 := neg h (eq6866 r) rfl
  let h14 := neg h (eq6860 r) rfl
  let h15 := neg h (eq6750 r) rfl
  let h16 := neg h (eq6726 r) rfl
  let h17 := neg h (eq1256 r) rfl
  let h18 := neg h (eq1253 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq612 r) rfl
  fiveTestAlt r.q 5 7 3 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_6_us r 5 h14)
    (cut5_3_6_7s r h7)
    (cut5_10_6_us r 3 h13)
    (cut5_6_z_10s r 6 h12)
    (cut7_5_z_us r 5 6 h19)
    (cut7_3_z_us r 5 7 h20)
    (cut7_10_z_us r 5 3 h17)
    (cut7_6_z_10s r 5 h9)
    (cut3_5_7_6s r h8)
    (cut3_7_z_5s r 7 h16)
    (cut3_10_7_us r 3 h15)
    (cut3_6_7_10s r h6)
    (cut10_5_z_up r 3 6)
    (cut10_7_z_up r 3 5)
    (cut10_3_z_up r 3 7)
    (cut10_6_z_up r 3 10)
    (cut6_5_10_us r 6 h11)
    (cut6_7_10_us r 5 h10)
    (cut6_3_10_7s r h5)
    (cut6_10_z_us r 10 3 h18)

theorem seed28689 (r : Model) : Yes (asgn r) (seeds 28689) :=
  moveClause r 28689 (sparseMask 0xcd013904c504d606be07b10848087908ec09cd09d00b15323532653369336b337333973797379937bf) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq104 r) rfl
  let h3 := neg h (eq1420 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7435 r) rfl
  let h6 := neg h (eq7416 r) rfl
  let h7 := neg h (eq7415 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq6750 r) rfl
  let h13 := neg h (eq6726 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq612 r) rfl
  let h16 := pos h (eq620 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 7 3 10 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_8_us r 5 h11)
    (cut5_3_8_7s r h6)
    (cut5_10_8_us r 3 h9)
    (cut5_8_z_10s r 8 h8)
    (cut7_5_z_8s r 5 h10)
    (cut7_3_z_us r 5 7 h15)
    (cut7_10_z_us r 5 3 h14)
    (cut7_8_z_10p r 5 h19)
    (cut3_5_7_8s r h7)
    (cut3_7_z_5s r 7 h13)
    (cut3_10_7_us r 3 h12)
    (cut3_8_7_10s r h5)
    (cut10_5_z_up r 3 8)
    (cut10_7_z_up r 3 5)
    (cut10_3_z_up r 3 7)
    (cut10_8_z_up r 3 10)
    (cut8_5_10_up r 8 h17)
    (cut8_7_10_up r 5 h18)
    (cut8_3_10_up r 7 h16)
    (cut8_10_z_up r 10 3 h20)

theorem seed28690 (r : Model) : Yes (asgn r) (seeds 28690) :=
  moveClause r 28690 (sparseMask 0x1070131016d018f05c7069b06af0703076f078107b1083d09fd0bc730bf30c130df30e730eb32b132c932cb334136cf36d1) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq133 r) rfl
  let h3 := neg h (eq1280 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7316 r) rfl
  let h6 := neg h (eq7315 r) rfl
  let h7 := neg h (eq6860 r) rfl
  let h8 := neg h (eq6801 r) rfl
  let h9 := neg h (eq6800 r) rfl
  let h10 := neg h (eq6788 r) rfl
  let h11 := neg h (eq6561 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6540 r) rfl
  let h15 := neg h (eq6539 r) rfl
  let h16 := neg h (eq1056 r) rfl
  let h17 := neg h (eq962 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq741 r) rfl
  let h23 := neg h (eq201 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 5 7 4 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_6_us r 5 h7)
    (cut5_4_6_7s r h5)
    (cut5_0_6_us r 4 h12)
    (cut5_6_z_us r 6 0 h18)
    (cut7_5_z_us r 5 6 h20)
    (cut7_4_z_us r 5 7 h22)
    (cut7_0_z_us r 5 4 h23)
    (cut7_6_z_us r 5 0 h17)
    (cut4_5_7_6s r h6)
    (cut4_7_z_5s r 7 h10)
    (cut4_0_7_us r 4 h14)
    (cut4_6_7_us r 0 h9)
    (cut0_5_z_6s r 4 h13)
    (cut0_7_z_5s r 4 h11)
    (cut0_4_z_7s r 4 h15)
    (cut0_6_z_us r 4 0 h19)
    (cut6_5_z_us r 0 6 h21)
    (cut6_7_z_us r 0 5 h16)
    (cut6_4_z_7s r 0 h8)
    (cut6_0_z_us r 0 4 h24)

theorem seed28691 (r : Model) : Yes (asgn r) (seeds 28691) :=
  moveClause r 28691 (sparseMask 0x141015d01e502af078107b1083d09bf09cd0a4d314b3169316d3391339333e734eb3645364737f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq244 r) rfl
  let h4 := neg h (eq1320 r) rfl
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
  fiveTestAlt r.q 5 7 6 1 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_10_us r 5 h12)
    (cut5_6_10_7s r h6)
    (cut5_1_10_6s r h7)
    (cut5_10_z_us r 10 1 h17)
    (cut7_5_z_10s r 5 h11)
    (cut7_6_z_us r 5 7 h19)
    (cut7_1_z_us r 5 6 h20)
    (cut7_10_z_us r 5 1 h16)
    (cut6_5_7_10s r h5)
    (cut6_7_z_us r 7 5 h18)
    (cut6_1_7_us r 6 h13)
    (cut6_10_7_us r 1 h10)
    (cut1_5_6_10s r h8)
    (cut1_7_6_5s r h9)
    (cut1_6_z_7s r 6 h14)
    (cut1_10_6_us r 1 h15)
    (cut10_5_z_up r 1 10)
    (cut10_7_z_up r 1 5)
    (cut10_6_z_up r 1 7)
    (cut10_1_z_up r 1 6)

theorem seed28692 (r : Model) : Yes (asgn r) (seeds 28692) :=
  moveClause r 28692 (sparseMask 0x61b06c006d006ed07810791079e07b1083d084b0856086908ef08f6090909600968096e336f337d337f33df370537ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq7342 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6891 r) rfl
  let h10 := neg h (eq6890 r) rfl
  let h11 := neg h (eq6883 r) rfl
  let h12 := neg h (eq1145 r) rfl
  let h13 := neg h (eq1063 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := pos h (eq865 r) rfl
  let h18 := pos h (eq873 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1148 r) rfl
  let h22 := pos h (eq1201 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 7 6 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_9_us r 5 h10)
    (cut5_6_9_7s r h6)
    (cut5_8_9_6s r h7)
    (cut5_9_z_8s r 9 h11)
    (cut7_5_z_9s r 5 h9)
    (cut7_6_z_us r 5 7 h16)
    (cut7_8_z_us r 5 6 h12)
    (cut7_9_z_8p r 5 h23)
    (cut6_5_7_9s r h5)
    (cut6_7_z_us r 7 5 h14)
    (cut6_8_7_us r 6 h8)
    (cut6_9_7_8p r h22)
    (cut8_5_z_9p r 6 h17)
    (cut8_7_z_us r 6 5 h13)
    (cut8_6_z_us r 6 7 h15)
    (cut8_9_z_up r 6 8 h24)
    (cut9_5_z_up r 8 9 h18)
    (cut9_7_z_up r 8 5 h20)
    (cut9_6_z_up r 8 7 h19)
    (cut9_8_z_up r 8 6 h21)

theorem seed28693 (r : Model) : Yes (asgn r) (seeds 28693) :=
  moveClause r 28693 (sparseMask 0x141015d06be0781079107b1083d084b086908ef097d09c609cc09d033733391339333df370b37f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq176 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7345 r) rfl
  let h8 := neg h (eq6939 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6885 r) rfl
  let h12 := neg h (eq1145 r) rfl
  let h13 := neg h (eq1063 r) rfl
  let h14 := neg h (eq1056 r) rfl
  let h15 := neg h (eq970 r) rfl
  let h16 := neg h (eq962 r) rfl
  let h17 := pos h (eq864 r) rfl
  let h18 := pos h (eq1252 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 7 6 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_10_us r 5 h10)
    (cut5_6_10_7s r h6)
    (cut5_8_10_6s r h7)
    (cut5_10_z_8s r 10 h11)
    (cut7_5_z_10s r 5 h9)
    (cut7_6_z_us r 5 7 h16)
    (cut7_8_z_us r 5 6 h12)
    (cut7_10_z_8p r 5 h19)
    (cut6_5_7_10s r h5)
    (cut6_7_z_us r 7 5 h14)
    (cut6_8_7_us r 6 h8)
    (cut6_10_7_8p r h18)
    (cut8_5_z_10p r 6 h17)
    (cut8_7_z_us r 6 5 h13)
    (cut8_6_z_us r 6 7 h15)
    (cut8_10_z_up r 6 8 h20)
    (cut10_5_z_up r 8 10)
    (cut10_7_z_up r 8 5)
    (cut10_6_z_up r 8 7)
    (cut10_8_z_up r 8 6)

theorem seed28694 (r : Model) : Yes (asgn r) (seeds 28694) :=
  moveClause r 28694 (sparseMask 0x61506c006d006ed07810790079e07b1083d084a0856087308e208ee08f609010969096e3369336b338333e336ff37e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq7339 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6893 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq865 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1138 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 7 6 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_8_us r 5 h11)
    (cut5_6_8_7s r h6)
    (cut5_9_8_6s r h7)
    (cut5_8_z_9s r 8 h9)
    (cut7_5_z_8s r 5 h10)
    (cut7_6_z_us r 5 7 h14)
    (cut7_9_z_us r 5 6 h12)
    (cut7_8_z_9p r 5 h22)
    (cut6_5_7_8s r h5)
    (cut6_7_z_us r 7 5 h13)
    (cut6_9_7_us r 6 h8)
    (cut6_8_7_9p r h21)
    (cut9_5_z_up r 6 8 h16)
    (cut9_7_z_up r 6 5 h20)
    (cut9_6_z_up r 6 7 h18)
    (cut9_8_z_up r 6 9 h23)
    (cut8_5_9_up r 8 h15)
    (cut8_7_9_up r 5 h19)
    (cut8_6_9_up r 7 h17)
    (cut8_9_z_up r 9 6 h24)

theorem seed28695 (r : Model) : Yes (asgn r) (seeds 28695) :=
  moveClause r 28695 (sparseMask 0x62106ed0781079e07b1083d085609010969098109c409ca33873391339333e3370d37f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7346 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6895 r) rfl
  let h12 := neg h (eq1206 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq1251 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 5 7 6 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_10_us r 5 h10)
    (cut5_6_10_7s r h6)
    (cut5_9_10_6s r h7)
    (cut5_10_z_9s r 10 h11)
    (cut7_5_z_10s r 5 h9)
    (cut7_6_z_us r 5 7 h14)
    (cut7_9_z_us r 5 6 h12)
    (cut7_10_z_9p r 5 h18)
    (cut6_5_7_10s r h5)
    (cut6_7_z_us r 7 5 h13)
    (cut6_9_7_us r 6 h8)
    (cut6_10_7_9p r h17)
    (cut9_5_z_10p r 6)
    (cut9_7_z_up r 6 5 h16)
    (cut9_6_z_up r 6 7 h15)
    (cut9_10_z_up r 6 9)
    (cut10_5_z_up r 9 10)
    (cut10_7_z_up r 9 5)
    (cut10_6_z_up r 9 7)
    (cut10_9_z_up r 9 6)

theorem seed28696 (r : Model) : Yes (asgn r) (seeds 28696) :=
  moveClause r 28696 (sparseMask 0x61506be06ed0781078e07b1083d0848087908e008ec097509cd09d03369336b339733e7370137e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq7340 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6880 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1137 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 7 6 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_8_us r 5 h11)
    (cut5_6_8_7s r h6)
    (cut5_10_8_6s r h7)
    (cut5_8_z_10s r 8 h9)
    (cut7_5_z_8s r 5 h10)
    (cut7_6_z_us r 5 7 h14)
    (cut7_10_z_us r 5 6 h12)
    (cut7_8_z_10p r 5 h19)
    (cut6_5_7_8s r h5)
    (cut6_7_z_us r 7 5 h13)
    (cut6_10_7_us r 6 h8)
    (cut6_8_7_10p r h18)
    (cut10_5_z_up r 6 8)
    (cut10_7_z_up r 6 5)
    (cut10_6_z_up r 6 7)
    (cut10_8_z_up r 6 10)
    (cut8_5_10_up r 8 h15)
    (cut8_7_10_up r 5 h17)
    (cut8_6_10_up r 7 h16)
    (cut8_10_z_up r 10 6 h20)

theorem seed28697 (r : Model) : Yes (asgn r) (seeds 28697) :=
  moveClause r 28697 (sparseMask 0x61b06ed078107b1083d090f095e0966097509cd337d337f339b33e7370737ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq888 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq7343 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6891 r) rfl
  let h11 := neg h (eq6890 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1056 r) rfl
  let h14 := neg h (eq962 r) rfl
  let h15 := pos h (eq1200 r) rfl
  let h16 := pos h (eq1204 r) rfl
  fiveTest r.q 5 7 6 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_9_us r 5 h11)
    (cut5_6_9_7s r h6)
    (cut5_10_9_6s r h7)
    (cut5_9_z_10s r 9 h9)
    (cut7_5_z_9s r 5 h10)
    (cut7_6_z_us r 5 7 h14)
    (cut7_10_z_us r 5 6 h12)
    (cut7_9_z_10p r 5 h16)
    (cut6_5_7_9s r h5)
    (cut6_7_z_us r 7 5 h13)
    (cut6_10_7_us r 6 h8)
    (cut6_9_7_10p r h15)
    (cut10_5_z_up r 6 9)
    (cut10_7_z_up r 6 5)
    (cut10_6_z_up r 6 7)
    (cut10_9_z_up r 6 10)
    (cut9_5_10_up r 9)
    (cut9_7_10_up r 5)
    (cut9_6_10_up r 7)
    (cut9_10_z_up r 10 6)

theorem seed28698 (r : Model) : Yes (asgn r) (seeds 28698) :=
  moveClause r 28698 (sparseMask 0x61b06c006d006f30791079e07b1084b0856086d08ef08f609010969096e3349337d337f33df33eb33ed33f137f3388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7461 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6891 r) rfl
  let h13 := neg h (eq6890 r) rfl
  let h14 := neg h (eq6864 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := pos h (eq865 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq976 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 7 8 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_9_us r 5 h13)
    (cut5_8_9_7s r h7)
    (cut5_6_9_8s r h6)
    (cut5_9_z_6s r 9 h14)
    (cut7_5_z_9s r 5 h12)
    (cut7_8_z_us r 5 7 h16)
    (cut7_6_z_8s r 5 h9)
    (cut7_9_z_us r 5 6 h15)
    (cut8_5_z_9p r 7 h19)
    (cut8_7_z_us r 7 5 h17)
    (cut8_6_z_us r 7 8 h18)
    (cut8_9_z_up r 7 6 h24)
    (cut6_5_8_9s r h5)
    (cut6_7_8_us r 5 h10)
    (cut6_8_z_7s r 8 h11)
    (cut6_9_8_us r 6 h8)
    (cut9_5_z_up r 6 9 h20)
    (cut9_7_z_up r 6 5 h22)
    (cut9_8_z_up r 6 7 h23)
    (cut9_6_z_up r 6 8 h21)

theorem seed28699 (r : Model) : Yes (asgn r) (seeds 28699) :=
  moveClause r 28699 (sparseMask 0x62106be06f3079107b1084b086d08ef097509cd09d0334d3391339333df33eb33ed33f537fb38973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq891 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq7465 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6901 r) rfl
  let h13 := neg h (eq6900 r) rfl
  let h14 := neg h (eq6866 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq970 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 7 8 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_10_us r 5 h13)
    (cut5_8_10_7s r h7)
    (cut5_6_10_8s r h6)
    (cut5_10_z_6s r 10 h14)
    (cut7_5_z_10s r 5 h12)
    (cut7_8_z_us r 5 7 h16)
    (cut7_6_z_8s r 5 h9)
    (cut7_10_z_us r 5 6 h15)
    (cut8_5_z_10p r 7 h19)
    (cut8_7_z_us r 7 5 h17)
    (cut8_6_z_us r 7 8 h18)
    (cut8_10_z_up r 7 6 h20)
    (cut6_5_8_10s r h5)
    (cut6_7_8_us r 5 h10)
    (cut6_8_z_7s r 8 h11)
    (cut6_10_8_us r 6 h8)
    (cut10_5_z_up r 6 10)
    (cut10_7_z_up r 6 5)
    (cut10_8_z_up r 6 7)
    (cut10_6_z_up r 6 8)

theorem seed28700 (r : Model) : Yes (asgn r) (seeds 28700) :=
  moveClause r 28700 (sparseMask 0x60906af06c106d006f90790079e07b1084b0856086d08e208ef08f609090968096e33413377337933f133f933fb36f736ff) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7339 r) rfl
  let h6 := neg h (eq7335 r) rfl
  let h7 := neg h (eq6953 r) rfl
  let h8 := neg h (eq6952 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq857 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1138 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 7 8 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_6_us r 5 h12)
    (cut5_8_6_7s r h6)
    (cut5_9_6_8s r h5)
    (cut5_6_z_9s r 6 h11)
    (cut7_5_z_us r 5 6 h16)
    (cut7_8_z_us r 5 7 h13)
    (cut7_9_z_8p r 5 h23)
    (cut7_6_z_9s r 5 h7)
    (cut8_5_z_us r 7 6 h15)
    (cut8_7_z_us r 7 5 h14)
    (cut8_9_z_up r 7 8 h24)
    (cut8_6_z_9p r 7 h18)
    (cut9_5_z_up r 8 6 h17)
    (cut9_7_z_up r 8 5 h20)
    (cut9_8_z_up r 8 7 h22)
    (cut9_6_z_up r 8 9 h19)
    (cut6_5_9_us r 6 h10)
    (cut6_7_9_us r 5 h8)
    (cut6_8_9_7p r h21)
    (cut6_9_z_8s r 9 h9)

theorem seed28701 (r : Model) : Yes (asgn r) (seeds 28701) :=
  moveClause r 28701 (sparseMask 0x62106be07b1084b0856086d08ef08f609090968096e098109ca33873391339337fb389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1158 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7465 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq1145 r) rfl
  let h11 := neg h (eq1063 r) rfl
  let h12 := pos h (eq864 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  fiveTest r.q 5 7 8 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_10_us r 5 h8)
    (cut5_8_10_7s r h6)
    (cut5_9_10_8s r h5)
    (cut5_10_z_9s r 10 h9)
    (cut7_5_z_10s r 5 h7)
    (cut7_8_z_us r 5 7 h10)
    (cut7_9_z_8p r 5 h15)
    (cut7_10_z_9p r 5 h17)
    (cut8_5_z_10p r 7 h12)
    (cut8_7_z_us r 7 5 h11)
    (cut8_9_z_up r 7 8 h16)
    (cut8_10_z_9p r 7)
    (cut9_5_z_10p r 8)
    (cut9_7_z_up r 8 5 h13)
    (cut9_8_z_up r 8 7 h14)
    (cut9_10_z_up r 8 9)
    (cut10_5_z_up r 9 10)
    (cut10_7_z_up r 9 5)
    (cut10_8_z_up r 9 7)
    (cut10_9_z_up r 9 8)

theorem seed28702 (r : Model) : Yes (asgn r) (seeds 28702) :=
  moveClause r 28702 (sparseMask 0x60906af06c106ff078e07b1084b086d08e008ef097d09cc09d03341338b338d33f53407340936f73701) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7340 r) rfl
  let h6 := neg h (eq7335 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6950 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq857 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1137 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 7 8 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_6_us r 5 h12)
    (cut5_8_6_7s r h6)
    (cut5_10_6_8s r h5)
    (cut5_6_z_10s r 6 h11)
    (cut7_5_z_us r 5 6 h16)
    (cut7_8_z_us r 5 7 h13)
    (cut7_10_z_8p r 5 h19)
    (cut7_6_z_10s r 5 h7)
    (cut8_5_z_us r 7 6 h15)
    (cut8_7_z_us r 7 5 h14)
    (cut8_10_z_up r 7 8 h20)
    (cut8_6_z_10p r 7 h17)
    (cut10_5_z_up r 8 6)
    (cut10_7_z_up r 8 5)
    (cut10_8_z_up r 8 7)
    (cut10_6_z_up r 8 10)
    (cut6_5_10_us r 6 h10)
    (cut6_7_10_us r 5 h8)
    (cut6_8_10_7p r h18)
    (cut6_10_z_8s r 10 h9)

theorem seed28703 (r : Model) : Yes (asgn r) (seeds 28703) :=
  moveClause r 28703 (sparseMask 0x61b06c007b1084b086d08ef090f0966097d09cc09d0337d337f339b37f33895) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1080 r) rfl
  let h3 := neg h (eq1216 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7542 r) rfl
  let h6 := neg h (eq7461 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq1145 r) rfl
  let h11 := neg h (eq1063 r) rfl
  let h12 := pos h (eq865 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1255 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 5 7 8 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_9_us r 5 h9)
    (cut5_8_9_7s r h6)
    (cut5_10_9_8s r h5)
    (cut5_9_z_10s r 9 h7)
    (cut7_5_z_9s r 5 h8)
    (cut7_8_z_us r 5 7 h10)
    (cut7_10_z_8p r 5 h14)
    (cut7_9_z_10p r 5 h13)
    (cut8_5_z_9p r 7 h12)
    (cut8_7_z_us r 7 5 h11)
    (cut8_10_z_up r 7 8 h15)
    (cut8_9_z_10p r 7)
    (cut10_5_z_up r 8 9)
    (cut10_7_z_up r 8 5)
    (cut10_8_z_up r 8 7)
    (cut10_9_z_up r 8 10)
    (cut9_5_10_up r 9)
    (cut9_7_10_up r 5)
    (cut9_8_10_up r 7)
    (cut9_10_z_up r 10 8)

theorem seed28704 (r : Model) : Yes (asgn r) (seeds 28704) :=
  moveClause r 28704 (sparseMask 0x61506c106d006f90790079e07b1084b0856086908ef08f609050969096e33453369336b33e333f933fb33ff37eb388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7457 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6881 r) rfl
  let h13 := neg h (eq6880 r) rfl
  let h14 := neg h (eq6862 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq969 r) rfl
  let h21 := pos h (eq976 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 7 9 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_8_us r 5 h13)
    (cut5_9_8_7s r h7)
    (cut5_6_8_9s r h6)
    (cut5_8_z_6s r 8 h14)
    (cut7_5_z_8s r 5 h12)
    (cut7_9_z_us r 5 7 h15)
    (cut7_6_z_9s r 5 h9)
    (cut7_8_z_us r 5 6 h16)
    (cut9_5_z_up r 7 8 h19)
    (cut9_7_z_up r 7 5 h22)
    (cut9_6_z_up r 7 9 h21)
    (cut9_8_z_up r 7 6 h23)
    (cut6_5_9_8s r h5)
    (cut6_7_9_us r 5 h10)
    (cut6_9_z_7s r 9 h11)
    (cut6_8_9_us r 6 h8)
    (cut8_5_z_us r 6 8 h18)
    (cut8_7_z_us r 6 5 h17)
    (cut8_9_z_up r 6 7 h24)
    (cut8_6_z_9p r 6 h20)

theorem seed28705 (r : Model) : Yes (asgn r) (seeds 28705) :=
  moveClause r 28705 (sparseMask 0x62106f9079e07b1085609050969097509cd334d3391339333e333f933fb340337fd38e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7466 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6953 r) rfl
  let h10 := neg h (eq6952 r) rfl
  let h11 := neg h (eq6941 r) rfl
  let h12 := neg h (eq6901 r) rfl
  let h13 := neg h (eq6900 r) rfl
  let h14 := neg h (eq6866 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq976 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 5 7 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_10_us r 5 h13)
    (cut5_9_10_7s r h7)
    (cut5_6_10_9s r h6)
    (cut5_10_z_6s r 10 h14)
    (cut7_5_z_10s r 5 h12)
    (cut7_9_z_us r 5 7 h16)
    (cut7_6_z_9s r 5 h9)
    (cut7_10_z_us r 5 6 h15)
    (cut9_5_z_10p r 7)
    (cut9_7_z_up r 7 5 h18)
    (cut9_6_z_up r 7 9 h17)
    (cut9_10_z_up r 7 6)
    (cut6_5_9_10s r h5)
    (cut6_7_9_us r 5 h10)
    (cut6_9_z_7s r 9 h11)
    (cut6_10_9_us r 6 h8)
    (cut10_5_z_up r 6 10)
    (cut10_7_z_up r 6 5)
    (cut10_9_z_up r 6 7)
    (cut10_6_z_up r 6 9)

theorem seed28706 (r : Model) : Yes (asgn r) (seeds 28706) :=
  moveClause r 28706 (sparseMask 0x60906af06c006d006f30790079e07b1084a0856087308ee08f6090509600969096e33413363336533eb33ed33ff36f93705) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7342 r) rfl
  let h6 := neg h (eq7336 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq857 r) rfl
  let h15 := pos h (eq865 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq969 r) rfl
  let h18 := pos h (eq976 r) rfl
  let h19 := pos h (eq1062 r) rfl
  let h20 := pos h (eq1068 r) rfl
  let h21 := pos h (eq1144 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1201 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 7 9 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_6_us r 5 h12)
    (cut5_9_6_7s r h6)
    (cut5_8_6_9s r h5)
    (cut5_6_z_8s r 6 h11)
    (cut7_5_z_us r 5 6 h14)
    (cut7_9_z_us r 5 7 h13)
    (cut7_8_z_9p r 5 h21)
    (cut7_6_z_8s r 5 h8)
    (cut9_5_z_up r 7 6 h16)
    (cut9_7_z_up r 7 5 h20)
    (cut9_8_z_up r 7 9 h22)
    (cut9_6_z_up r 7 8 h18)
    (cut8_5_9_up r 6 h15)
    (cut8_7_9_up r 5 h19)
    (cut8_9_z_up r 9 7 h24)
    (cut8_6_9_up r 8 h17)
    (cut6_5_8_us r 6 h10)
    (cut6_7_8_us r 5 h9)
    (cut6_9_8_7p r h23)
    (cut6_8_z_9s r 8 h7)

theorem seed28707 (r : Model) : Yes (asgn r) (seeds 28707) :=
  moveClause r 28707 (sparseMask 0x62107b1084a0856087308ee08f609050969096e097d09cc33733391339337fd38ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1083 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7466 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6885 r) rfl
  let h10 := neg h (eq1206 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1255 r) rfl
  fiveTest r.q 5 7 9 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_10_us r 5 h8)
    (cut5_9_10_7s r h6)
    (cut5_8_10_9s r h5)
    (cut5_10_z_8s r 10 h9)
    (cut7_5_z_10s r 5 h7)
    (cut7_9_z_us r 5 7 h10)
    (cut7_8_z_9p r 5 h13)
    (cut7_10_z_8p r 5 h16)
    (cut9_5_z_10p r 7)
    (cut9_7_z_up r 7 5 h12)
    (cut9_8_z_up r 7 9 h14)
    (cut9_10_z_up r 7 8)
    (cut8_5_9_10p r )
    (cut8_7_9_up r 5 h11)
    (cut8_9_z_up r 9 7 h15)
    (cut8_10_9_up r 8)
    (cut10_5_z_up r 8 10)
    (cut10_7_z_up r 8 5)
    (cut10_9_z_up r 8 7)
    (cut10_8_z_up r 8 9)

theorem seed28708 (r : Model) : Yes (asgn r) (seeds 28708) :=
  moveClause r 28708 (sparseMask 0x60906af06d006ff07b108560905095e0969098109ca3341338b338d34033407340936f93707) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1156 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7343 r) rfl
  let h6 := neg h (eq7336 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6957 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq857 r) rfl
  let h15 := pos h (eq873 r) rfl
  let h16 := pos h (eq1068 r) rfl
  let h17 := pos h (eq1200 r) rfl
  let h18 := pos h (eq1254 r) rfl
  fiveTest r.q 5 7 9 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_6_us r 5 h12)
    (cut5_9_6_7s r h6)
    (cut5_10_6_9s r h5)
    (cut5_6_z_10s r 6 h11)
    (cut7_5_z_us r 5 6 h14)
    (cut7_9_z_us r 5 7 h13)
    (cut7_10_z_9p r 5 h18)
    (cut7_6_z_10s r 5 h7)
    (cut9_5_z_up r 7 6 h15)
    (cut9_7_z_up r 7 5 h16)
    (cut9_10_z_up r 7 9)
    (cut9_6_z_10p r 7)
    (cut10_5_z_up r 9 6)
    (cut10_7_z_up r 9 5)
    (cut10_9_z_up r 9 7)
    (cut10_6_z_up r 9 10)
    (cut6_5_10_us r 6 h10)
    (cut6_7_10_us r 5 h8)
    (cut6_9_10_7p r h17)
    (cut6_10_z_9s r 10 h9)

theorem seed28709 (r : Model) : Yes (asgn r) (seeds 28709) :=
  moveClause r 28709 (sparseMask 0x61506c106ff078e07b1084b086908ef097909cd09d033453369336b33e734073409340d37ed38973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq7458 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6943 r) rfl
  let h12 := neg h (eq6881 r) rfl
  let h13 := neg h (eq6880 r) rfl
  let h14 := neg h (eq6862 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 7 10 6 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_8_us r 5 h13)
    (cut5_10_8_7s r h7)
    (cut5_6_8_10s r h6)
    (cut5_8_z_6s r 8 h14)
    (cut7_5_z_8s r 5 h12)
    (cut7_10_z_us r 5 7 h15)
    (cut7_6_z_10s r 5 h9)
    (cut7_8_z_us r 5 6 h16)
    (cut10_5_z_up r 7 8)
    (cut10_7_z_up r 7 5)
    (cut10_6_z_up r 7 10)
    (cut10_8_z_up r 7 6)
    (cut6_5_10_8s r h5)
    (cut6_7_10_us r 5 h10)
    (cut6_10_z_7s r 10 h11)
    (cut6_8_10_us r 6 h8)
    (cut8_5_z_us r 6 8 h18)
    (cut8_7_z_us r 6 5 h17)
    (cut8_10_z_up r 6 7 h20)
    (cut8_6_z_10p r 6 h19)

theorem seed28710 (r : Model) : Yes (asgn r) (seeds 28710) :=
  moveClause r 28710 (sparseMask 0x61b06d006ff07b1085609010969097909cd3349337d337f33e734073409341137f538e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7462 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6943 r) rfl
  let h12 := neg h (eq6891 r) rfl
  let h13 := neg h (eq6890 r) rfl
  let h14 := neg h (eq6864 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTest r.q 5 7 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_9_us r 5 h13)
    (cut5_10_9_7s r h7)
    (cut5_6_9_10s r h6)
    (cut5_9_z_6s r 9 h14)
    (cut7_5_z_9s r 5 h12)
    (cut7_10_z_us r 5 7 h15)
    (cut7_6_z_10s r 5 h9)
    (cut7_9_z_us r 5 6 h16)
    (cut10_5_z_up r 7 9)
    (cut10_7_z_up r 7 5)
    (cut10_6_z_up r 7 10)
    (cut10_9_z_up r 7 6)
    (cut6_5_10_9s r h5)
    (cut6_7_10_us r 5 h10)
    (cut6_10_z_7s r 10 h11)
    (cut6_9_10_us r 6 h8)
    (cut9_5_z_up r 6 9 h17)
    (cut9_7_z_up r 6 5 h18)
    (cut9_10_z_up r 6 7)
    (cut9_6_z_10p r 6)

theorem seed28711 (r : Model) : Yes (asgn r) (seeds 28711) :=
  moveClause r 28711 (sparseMask 0x60906af06be06f3078e07b10848087908ec097909c609cd09d033413363336533eb33ed340d36fb370b) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7345 r) rfl
  let h6 := neg h (eq7337 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq857 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq968 r) rfl
  let h17 := pos h (eq1061 r) rfl
  let h18 := pos h (eq1143 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 7 10 8 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_6_us r 5 h12)
    (cut5_10_6_7s r h6)
    (cut5_8_6_10s r h5)
    (cut5_6_z_8s r 6 h11)
    (cut7_5_z_us r 5 6 h14)
    (cut7_10_z_us r 5 7 h13)
    (cut7_8_z_10p r 5 h18)
    (cut7_6_z_8s r 5 h8)
    (cut10_5_z_up r 7 6)
    (cut10_7_z_up r 7 5)
    (cut10_8_z_up r 7 10)
    (cut10_6_z_up r 7 8)
    (cut8_5_10_up r 6 h15)
    (cut8_7_10_up r 5 h17)
    (cut8_10_z_up r 10 7 h20)
    (cut8_6_10_up r 8 h16)
    (cut6_5_8_us r 6 h10)
    (cut6_7_8_us r 5 h9)
    (cut6_10_8_7p r h19)
    (cut6_8_z_10s r 8 h7)

theorem seed28712 (r : Model) : Yes (asgn r) (seeds 28712) :=
  moveClause r 28712 (sparseMask 0x61b06d007b108480856087908ec09090968097909cd09d0336f337d337f37f538ed) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1086 r) rfl
  let h4 := neg h (eq1158 r) rfl
  let h5 := neg h (eq7586 r) rfl
  let h6 := neg h (eq7462 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6883 r) rfl
  let h10 := neg h (eq1256 r) rfl
  let h11 := pos h (eq873 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1143 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 5 7 10 8 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_7_9_us r 5 h8)
    (cut5_10_9_7s r h6)
    (cut5_8_9_10s r h5)
    (cut5_9_z_8s r 9 h9)
    (cut7_5_z_9s r 5 h7)
    (cut7_10_z_us r 5 7 h10)
    (cut7_8_z_10p r 5 h14)
    (cut7_9_z_8p r 5 h15)
    (cut10_5_z_up r 7 9)
    (cut10_7_z_up r 7 5)
    (cut10_8_z_up r 7 10)
    (cut10_9_z_up r 7 8)
    (cut8_5_10_9p r )
    (cut8_7_10_up r 5 h12)
    (cut8_10_z_up r 10 7 h16)
    (cut8_9_10_up r 8)
    (cut9_5_z_up r 8 9 h11)
    (cut9_7_z_up r 8 5 h13)
    (cut9_10_z_up r 8 7)
    (cut9_8_z_10p r 8)

theorem seed28713 (r : Model) : Yes (asgn r) (seeds 28713) :=
  moveClause r 28713 (sparseMask 0x60906af06f907b1090f0966097909c409cd33413377337933f933fb341136fb370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7337 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6860 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq857 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1251 r) rfl
  fiveTest r.q 5 7 10 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_6_us r 5 h12)
    (cut5_10_6_7s r h6)
    (cut5_9_6_10s r h5)
    (cut5_6_z_9s r 6 h11)
    (cut7_5_z_us r 5 6 h14)
    (cut7_10_z_us r 5 7 h13)
    (cut7_9_z_10p r 5 h15)
    (cut7_6_z_9s r 5 h8)
    (cut10_5_z_up r 7 6)
    (cut10_7_z_up r 7 5)
    (cut10_9_z_up r 7 10)
    (cut10_6_z_up r 7 9)
    (cut9_5_10_up r 6)
    (cut9_7_10_up r 5)
    (cut9_10_z_up r 10 7)
    (cut9_6_10_up r 9)
    (cut6_5_9_us r 6 h10)
    (cut6_7_9_us r 5 h9)
    (cut6_10_9_7p r h16)
    (cut6_9_z_10s r 9 h7)

theorem seed28714 (r : Model) : Yes (asgn r) (seeds 28714) :=
  moveClause r 28714 (sparseMask 0x61506c007b1084a087308ee090f0966097909cd3369336b338337ed389d) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq986 r) rfl
  let h2 := neg h (eq1214 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq1083 r) rfl
  let h5 := neg h (eq7546 r) rfl
  let h6 := neg h (eq7458 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq1256 r) rfl
  let h11 := pos h (eq865 r) rfl
  let h12 := pos h (eq1062 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1204 r) rfl
  fiveTest r.q 5 7 10 9 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_7_8_us r 5 h9)
    (cut5_10_8_7s r h6)
    (cut5_9_8_10s r h5)
    (cut5_8_z_9s r 8 h7)
    (cut7_5_z_8s r 5 h8)
    (cut7_10_z_us r 5 7 h10)
    (cut7_9_z_10p r 5 h14)
    (cut7_8_z_9p r 5 h13)
    (cut10_5_z_up r 7 8)
    (cut10_7_z_up r 7 5)
    (cut10_9_z_up r 7 10)
    (cut10_8_z_up r 7 9)
    (cut9_5_10_up r 8)
    (cut9_7_10_up r 5)
    (cut9_10_z_up r 10 7)
    (cut9_8_10_up r 9)
    (cut8_5_9_up r 8 h11)
    (cut8_7_9_up r 5 h12)
    (cut8_10_9_up r 7)
    (cut8_9_z_10p r 9)

theorem seed28715 (r : Model) : Yes (asgn r) (seeds 28715) :=
  moveClause r 28715 (sparseMask 0x4b0131016d01ab02c3069b06c10703076f0791086508e30a4f0bc73093309930df30e730f530f731a731ab33453619361b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7225 r) rfl
  let h6 := neg h (eq7224 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6657 r) rfl
  let h9 := neg h (eq6655 r) rfl
  let h10 := neg h (eq6567 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6520 r) rfl
  let h15 := neg h (eq6517 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 5 8 1 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_6_us r 5 h7)
    (cut5_1_6_8s r h5)
    (cut5_0_6_us r 1 h12)
    (cut5_6_z_us r 6 0 h18)
    (cut8_5_z_us r 5 6 h20)
    (cut8_1_z_us r 5 8 h22)
    (cut8_0_z_us r 5 1 h23)
    (cut8_6_z_us r 5 0 h17)
    (cut1_5_8_6s r h6)
    (cut1_8_z_5s r 8 h10)
    (cut1_0_8_us r 1 h14)
    (cut1_6_8_us r 0 h9)
    (cut0_5_z_6s r 1 h13)
    (cut0_8_z_5s r 1 h11)
    (cut0_1_z_8s r 1 h15)
    (cut0_6_z_us r 1 0 h19)
    (cut6_5_z_us r 0 6 h21)
    (cut6_8_z_us r 0 5 h16)
    (cut6_1_z_8s r 0 h8)
    (cut6_0_z_us r 0 1 h24)

theorem seed28716 (r : Model) : Yes (asgn r) (seeds 28716) :=
  moveClause r 28716 (sparseMask 0x4b0135018f01ab02c306af06c107cb082d084b086508ef0a4f0c0b3093309930e930f130f530f731af31b33357371b371d) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7354 r) rfl
  let h6 := neg h (eq7353 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6661 r) rfl
  let h9 := neg h (eq6659 r) rfl
  let h10 := neg h (eq6567 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6520 r) rfl
  let h15 := neg h (eq6517 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq355 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 5 8 1 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_7_us r 5 h7)
    (cut5_1_7_8s r h5)
    (cut5_0_7_us r 1 h12)
    (cut5_7_z_us r 7 0 h18)
    (cut8_5_z_us r 5 7 h20)
    (cut8_1_z_us r 5 8 h22)
    (cut8_0_z_us r 5 1 h23)
    (cut8_7_z_us r 5 0 h17)
    (cut1_5_8_7s r h6)
    (cut1_8_z_5s r 8 h10)
    (cut1_0_8_us r 1 h14)
    (cut1_7_8_us r 0 h9)
    (cut0_5_z_7s r 1 h13)
    (cut0_8_z_5s r 1 h11)
    (cut0_1_z_8s r 1 h15)
    (cut0_7_z_us r 1 0 h19)
    (cut7_5_z_us r 0 7 h21)
    (cut7_8_z_us r 0 5 h16)
    (cut7_1_z_8s r 0 h8)
    (cut7_0_z_us r 0 1 h24)

theorem seed28717 (r : Model) : Yes (asgn r) (seeds 28717) :=
  moveClause r 28717 (sparseMask 0x4b013102c303a703d1069b06c1072f076f0791086508e309e30a9730f730f93123312731a731ab3267326933453619361b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7225 r) rfl
  let h6 := neg h (eq7224 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6657 r) rfl
  let h11 := neg h (eq6655 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq6567 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq921 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq469 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 5 8 1 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_6_us r 5 h7)
    (cut5_1_6_8s r h5)
    (cut5_2_6_us r 1 h12)
    (cut5_6_z_us r 6 2 h18)
    (cut8_5_z_us r 5 6 h20)
    (cut8_1_z_us r 5 8 h24)
    (cut8_2_z_us r 5 1 h22)
    (cut8_6_z_us r 5 2 h17)
    (cut1_5_8_6s r h6)
    (cut1_8_z_5s r 8 h15)
    (cut1_2_8_us r 1 h9)
    (cut1_6_8_us r 2 h11)
    (cut2_5_z_6s r 1 h13)
    (cut2_8_z_5s r 1 h14)
    (cut2_1_z_8s r 1 h8)
    (cut2_6_z_us r 1 2 h19)
    (cut6_5_z_us r 2 6 h21)
    (cut6_8_z_us r 2 5 h16)
    (cut6_1_z_8s r 2 h10)
    (cut6_2_z_us r 2 1 h23)

theorem seed28718 (r : Model) : Yes (asgn r) (seeds 28718) :=
  moveClause r 28718 (sparseMask 0x4b013d02c302d403d103e206c006d0086508f6092f0957096e09e30aaf30f730f931bb31d931dd326732693383380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1369 r) rfl
  let h5 := neg h (eq7474 r) rfl
  let h6 := neg h (eq7473 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6682 r) rfl
  let h11 := neg h (eq6680 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1177 r) rfl
  let h17 := neg h (eq490 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq363 r) rfl
  let h20 := pos h (eq498 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 8 1 2 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_9_us r 5 h7)
    (cut5_1_9_8s r h5)
    (cut5_2_9_us r 1 h10)
    (cut5_9_z_us r 9 2 h15)
    (cut8_5_z_9p r 5 h21)
    (cut8_1_z_us r 5 8 h18)
    (cut8_2_z_us r 5 1 h17)
    (cut8_9_z_up r 5 2 h24)
    (cut1_5_8_9s r h6)
    (cut1_8_z_5s r 8 h14)
    (cut1_2_8_us r 1 h9)
    (cut1_9_8_us r 2 h12)
    (cut2_5_z_9s r 1 h11)
    (cut2_8_z_5s r 1 h13)
    (cut2_1_z_8s r 1 h8)
    (cut2_9_z_us r 1 2 h16)
    (cut9_5_z_up r 2 9 h22)
    (cut9_8_z_up r 2 5 h23)
    (cut9_1_z_up r 2 8 h19)
    (cut9_2_z_up r 2 1 h20)

theorem seed28719 (r : Model) : Yes (asgn r) (seeds 28719) :=
  moveClause r 28719 (sparseMask 0x4b013102c304af04d9069b06c10745076f0791086508e309f90af930f7318f319331a731ab32373245324733453619361b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7225 r) rfl
  let h6 := neg h (eq7224 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6657 r) rfl
  let h12 := neg h (eq6655 r) rfl
  let h13 := neg h (eq6645 r) rfl
  let h14 := neg h (eq6643 r) rfl
  let h15 := neg h (eq6567 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 5 8 1 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_6_us r 5 h7)
    (cut5_1_6_8s r h5)
    (cut5_3_6_us r 1 h8)
    (cut5_6_z_us r 6 3 h18)
    (cut8_5_z_us r 5 6 h20)
    (cut8_1_z_us r 5 8 h24)
    (cut8_3_z_us r 5 1 h22)
    (cut8_6_z_us r 5 3 h17)
    (cut1_5_8_6s r h6)
    (cut1_8_z_5s r 8 h15)
    (cut1_3_8_us r 1 h14)
    (cut1_6_8_us r 3 h12)
    (cut3_5_z_6s r 1 h9)
    (cut3_8_z_5s r 1 h10)
    (cut3_1_z_8s r 1 h13)
    (cut3_6_z_us r 1 3 h19)
    (cut6_5_z_us r 3 6 h21)
    (cut6_8_z_us r 3 5 h16)
    (cut6_1_z_8s r 3 h11)
    (cut6_3_z_us r 3 1 h23)

theorem seed28720 (r : Model) : Yes (asgn r) (seeds 28720) :=
  moveClause r 28720 (sparseMask 0x4b014102c306be0791086508e3097509c709d00a2b30f731a731ab334d338b338d3397362138233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7228 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6657 r) rfl
  let h13 := neg h (eq6655 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 8 1 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_10_us r 5 h8)
    (cut5_1_10_8s r h5)
    (cut5_6_10_us r 1 h10)
    (cut5_10_z_6s r 10 h11)
    (cut8_5_z_10p r 5 h19)
    (cut8_1_z_us r 5 8 h18)
    (cut8_6_z_us r 5 1 h17)
    (cut8_10_z_up r 5 6 h20)
    (cut1_5_8_10s r h6)
    (cut1_8_z_5s r 8 h14)
    (cut1_6_8_us r 1 h13)
    (cut1_10_8_6s r h7)
    (cut6_5_z_10s r 1 h9)
    (cut6_8_z_us r 1 5 h16)
    (cut6_1_z_8s r 1 h12)
    (cut6_10_z_us r 1 6 h15)
    (cut10_5_z_up r 6 10)
    (cut10_8_z_up r 6 5)
    (cut10_1_z_up r 6 8)
    (cut10_6_z_up r 6 1)

theorem seed28721 (r : Model) : Yes (asgn r) (seeds 28721) :=
  moveClause r 28721 (sparseMask 0x4b013102c306af06c106ed07810791083d084b086508ef0a3730f731af31b3334133453351335333df3619361b371f3721) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7356 r) rfl
  let h6 := neg h (eq7355 r) rfl
  let h7 := neg h (eq7225 r) rfl
  let h8 := neg h (eq7224 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6869 r) rfl
  let h11 := neg h (eq6868 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6661 r) rfl
  let h15 := neg h (eq6659 r) rfl
  let h16 := neg h (eq6567 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1063 r) rfl
  let h19 := neg h (eq1056 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq962 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq857 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 5 8 1 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_6_us r 5 h12)
    (cut5_1_6_8s r h7)
    (cut5_7_6_us r 1 h13)
    (cut5_6_z_7s r 6 h11)
    (cut8_5_z_us r 5 6 h22)
    (cut8_1_z_us r 5 8 h24)
    (cut8_7_z_us r 5 1 h18)
    (cut8_6_z_us r 5 7 h20)
    (cut1_5_8_6s r h8)
    (cut1_8_z_5s r 8 h16)
    (cut1_7_8_us r 1 h15)
    (cut1_6_8_7s r h6)
    (cut7_5_z_us r 1 6 h23)
    (cut7_8_z_us r 1 5 h17)
    (cut7_1_z_8s r 1 h14)
    (cut7_6_z_us r 1 7 h21)
    (cut6_5_7_us r 6 h10)
    (cut6_8_7_us r 5 h9)
    (cut6_1_7_8s r h5)
    (cut6_7_z_us r 7 1 h19)

theorem seed28722 (r : Model) : Yes (asgn r) (seeds 28722) :=
  moveClause r 28722 (sparseMask 0x4b014102c306be084b086508ef097909cd09d00a3730f731af31b3335f339133933397372538233825) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7486 r) rfl
  let h6 := neg h (eq7485 r) rfl
  let h7 := neg h (eq7358 r) rfl
  let h8 := neg h (eq6903 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6875 r) rfl
  let h12 := neg h (eq6661 r) rfl
  let h13 := neg h (eq6659 r) rfl
  let h14 := neg h (eq6567 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq355 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 8 1 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_10_us r 5 h8)
    (cut5_1_10_8s r h5)
    (cut5_7_10_us r 1 h10)
    (cut5_10_z_7s r 10 h11)
    (cut8_5_z_10p r 5 h19)
    (cut8_1_z_us r 5 8 h18)
    (cut8_7_z_us r 5 1 h17)
    (cut8_10_z_up r 5 7 h20)
    (cut1_5_8_10s r h6)
    (cut1_8_z_5s r 8 h14)
    (cut1_7_8_us r 1 h13)
    (cut1_10_8_7s r h7)
    (cut7_5_z_10s r 1 h9)
    (cut7_8_z_us r 1 5 h16)
    (cut7_1_z_8s r 1 h12)
    (cut7_10_z_us r 1 7 h15)
    (cut10_5_z_up r 7 10)
    (cut10_8_z_up r 7 5)
    (cut10_1_z_up r 7 8)
    (cut10_7_z_up r 7 1)

theorem seed28723 (r : Model) : Yes (asgn r) (seeds 28723) :=
  moveClause r 28723 (sparseMask 0x4b013502ae02c302d406c106d007c1084a0856086508ee08f60969096e0a4930f731bb3357335b337d337f371b371d3813) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1318 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7477 r) rfl
  let h6 := neg h (eq7354 r) rfl
  let h7 := neg h (eq7353 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6873 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6665 r) rfl
  let h13 := neg h (eq6567 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq344 r) rfl
  let h18 := pos h (eq363 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 8 1 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_7_us r 5 h11)
    (cut5_1_7_8s r h6)
    (cut5_9_7_us r 1 h10)
    (cut5_7_z_9s r 7 h9)
    (cut8_5_z_us r 5 7 h15)
    (cut8_1_z_us r 5 8 h16)
    (cut8_9_z_up r 5 1 h24)
    (cut8_7_z_9p r 5 h20)
    (cut1_5_8_7s r h7)
    (cut1_8_z_5s r 8 h13)
    (cut1_9_8_us r 1 h12)
    (cut1_7_8_9s r h5)
    (cut9_5_z_up r 1 7 h19)
    (cut9_8_z_up r 1 5 h23)
    (cut9_1_z_up r 1 8 h18)
    (cut9_7_z_up r 1 9 h21)
    (cut7_5_9_us r 7 h8)
    (cut7_8_9_up r 5 h22)
    (cut7_1_9_8p r h17)
    (cut7_9_z_us r 9 1 h14)

theorem seed28724 (r : Model) : Yes (asgn r) (seeds 28724) :=
  moveClause r 28724 (sparseMask 0x4b013502ac02c306c107c70848086508ec09cd09d00a4d30f731c33357335f33913393371b371d382b) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7489 r) rfl
  let h6 := neg h (eq7354 r) rfl
  let h7 := neg h (eq7353 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6669 r) rfl
  let h13 := neg h (eq6567 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq355 r) rfl
  let h17 := pos h (eq343 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 8 1 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_7_us r 5 h11)
    (cut5_1_7_8s r h6)
    (cut5_10_7_us r 1 h10)
    (cut5_7_z_10s r 7 h9)
    (cut8_5_z_us r 5 7 h15)
    (cut8_1_z_us r 5 8 h16)
    (cut8_10_z_up r 5 1 h20)
    (cut8_7_z_10p r 5 h18)
    (cut1_5_8_7s r h7)
    (cut1_8_z_5s r 8 h13)
    (cut1_10_8_us r 1 h12)
    (cut1_7_8_10s r h5)
    (cut10_5_z_up r 1 7)
    (cut10_8_z_up r 1 5)
    (cut10_1_z_up r 1 8)
    (cut10_7_z_up r 1 10)
    (cut7_5_10_us r 7 h8)
    (cut7_8_10_up r 5 h19)
    (cut7_1_10_8p r h17)
    (cut7_10_z_us r 10 1 h14)

theorem seed28725 (r : Model) : Yes (asgn r) (seeds 28725) :=
  moveClause r 28725 (sparseMask 0x4b013d02c306c00865090f09d00a4d30f731c333833387339b380b380d382d) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq39 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7490 r) rfl
  let h6 := neg h (eq7474 r) rfl
  let h7 := neg h (eq7473 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6893 r) rfl
  let h11 := neg h (eq6669 r) rfl
  let h12 := neg h (eq6567 r) rfl
  let h13 := neg h (eq355 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 8 1 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_9_us r 5 h10)
    (cut5_1_9_8s r h6)
    (cut5_10_9_us r 1 h9)
    (cut5_9_z_10s r 9 h8)
    (cut8_5_z_9p r 5 h14)
    (cut8_1_z_us r 5 8 h13)
    (cut8_10_z_up r 5 1 h15)
    (cut8_9_z_10p r 5)
    (cut1_5_8_9s r h7)
    (cut1_8_z_5s r 8 h12)
    (cut1_10_8_us r 1 h11)
    (cut1_9_8_10s r h5)
    (cut10_5_z_up r 1 9)
    (cut10_8_z_up r 1 5)
    (cut10_1_z_up r 1 8)
    (cut10_9_z_up r 1 10)
    (cut9_5_10_up r 9)
    (cut9_8_10_up r 5)
    (cut9_1_10_up r 8)
    (cut9_10_z_up r 10 1)

theorem seed28726 (r : Model) : Yes (asgn r) (seeds 28726) :=
  moveClause r 28726 (sparseMask 0x970131016d01ab03d1069b06c10703076f0791086508e309d10bc73095309b30df30e730f530f931a931ad33453669366b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7265 r) rfl
  let h6 := neg h (eq7264 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6658 r) rfl
  let h9 := neg h (eq6656 r) rfl
  let h10 := neg h (eq6568 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6521 r) rfl
  let h15 := neg h (eq6518 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq899 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq184 r) rfl
  fiveTestAlt r.q 5 8 2 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_6_us r 5 h7)
    (cut5_2_6_8s r h5)
    (cut5_0_6_us r 2 h12)
    (cut5_6_z_us r 6 0 h18)
    (cut8_5_z_us r 5 6 h20)
    (cut8_2_z_us r 5 8 h22)
    (cut8_0_z_us r 5 2 h23)
    (cut8_6_z_us r 5 0 h17)
    (cut2_5_8_6s r h6)
    (cut2_8_z_5s r 8 h10)
    (cut2_0_8_us r 2 h14)
    (cut2_6_8_us r 0 h9)
    (cut0_5_z_6s r 2 h13)
    (cut0_8_z_5s r 2 h11)
    (cut0_2_z_8s r 2 h15)
    (cut0_6_z_us r 2 0 h19)
    (cut6_5_z_us r 0 6 h21)
    (cut6_8_z_us r 0 5 h16)
    (cut6_2_z_8s r 0 h8)
    (cut6_0_z_us r 0 2 h24)

theorem seed28727 (r : Model) : Yes (asgn r) (seeds 28727) :=
  moveClause r 28727 (sparseMask 0x970135018f01ab03d106af06c107cb082d084b086508ef09d10c0b3095309b30e930f130f530f931b131b53357375f3761) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7388 r) rfl
  let h6 := neg h (eq7387 r) rfl
  let h7 := neg h (eq6871 r) rfl
  let h8 := neg h (eq6662 r) rfl
  let h9 := neg h (eq6660 r) rfl
  let h10 := neg h (eq6568 r) rfl
  let h11 := neg h (eq6566 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6521 r) rfl
  let h15 := neg h (eq6518 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq1048 r) rfl
  let h19 := neg h (eq999 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq857 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq215 r) rfl
  let h24 := neg h (eq201 r) rfl
  fiveTestAlt r.q 5 8 2 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_7_us r 5 h7)
    (cut5_2_7_8s r h5)
    (cut5_0_7_us r 2 h12)
    (cut5_7_z_us r 7 0 h18)
    (cut8_5_z_us r 5 7 h20)
    (cut8_2_z_us r 5 8 h22)
    (cut8_0_z_us r 5 2 h23)
    (cut8_7_z_us r 5 0 h17)
    (cut2_5_8_7s r h6)
    (cut2_8_z_5s r 8 h10)
    (cut2_0_8_us r 2 h14)
    (cut2_7_8_us r 0 h9)
    (cut0_5_z_7s r 2 h13)
    (cut0_8_z_5s r 2 h11)
    (cut0_2_z_8s r 2 h15)
    (cut0_7_z_us r 2 0 h19)
    (cut7_5_z_us r 0 7 h21)
    (cut7_8_z_us r 0 5 h16)
    (cut7_2_z_8s r 0 h8)
    (cut7_0_z_us r 0 2 h24)

theorem seed28728 (r : Model) : Yes (asgn r) (seeds 28728) :=
  moveClause r 28728 (sparseMask 0x970131029902c303d1069b06c10719076f0791086508e30a2b0a5f30f730f93121312531a931ad3267326933453669366b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7265 r) rfl
  let h6 := neg h (eq7264 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6752 r) rfl
  let h9 := neg h (eq6751 r) rfl
  let h10 := neg h (eq6658 r) rfl
  let h11 := neg h (eq6656 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq6567 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq910 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq490 r) rfl
  let h23 := neg h (eq355 r) rfl
  let h24 := neg h (eq334 r) rfl
  fiveTestAlt r.q 5 8 2 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_6_us r 5 h7)
    (cut5_2_6_8s r h5)
    (cut5_1_6_us r 2 h12)
    (cut5_6_z_us r 6 1 h18)
    (cut8_5_z_us r 5 6 h20)
    (cut8_2_z_us r 5 8 h22)
    (cut8_1_z_us r 5 2 h23)
    (cut8_6_z_us r 5 1 h17)
    (cut2_5_8_6s r h6)
    (cut2_8_z_5s r 8 h14)
    (cut2_1_8_us r 2 h8)
    (cut2_6_8_us r 1 h11)
    (cut1_5_z_6s r 2 h13)
    (cut1_8_z_5s r 2 h15)
    (cut1_2_z_8s r 2 h9)
    (cut1_6_z_us r 2 1 h19)
    (cut6_5_z_us r 1 6 h21)
    (cut6_8_z_us r 1 5 h16)
    (cut6_2_z_8s r 1 h10)
    (cut6_1_z_us r 1 2 h24)

theorem seed28729 (r : Model) : Yes (asgn r) (seeds 28729) :=
  moveClause r 28729 (sparseMask 0x97013103d104af04d9069b06c10745076f0791086508e30a6d0af930f93191319531a931ad32373245324733453669366b) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7265 r) rfl
  let h6 := neg h (eq7264 r) rfl
  let h7 := neg h (eq6862 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6658 r) rfl
  let h12 := neg h (eq6656 r) rfl
  let h13 := neg h (eq6646 r) rfl
  let h14 := neg h (eq6644 r) rfl
  let h15 := neg h (eq6568 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq953 r) rfl
  let h19 := neg h (eq932 r) rfl
  let h20 := neg h (eq866 r) rfl
  let h21 := neg h (eq847 r) rfl
  let h22 := neg h (eq622 r) rfl
  let h23 := neg h (eq601 r) rfl
  let h24 := neg h (eq490 r) rfl
  fiveTestAlt r.q 5 8 2 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_6_us r 5 h7)
    (cut5_2_6_8s r h5)
    (cut5_3_6_us r 2 h8)
    (cut5_6_z_us r 6 3 h18)
    (cut8_5_z_us r 5 6 h20)
    (cut8_2_z_us r 5 8 h24)
    (cut8_3_z_us r 5 2 h22)
    (cut8_6_z_us r 5 3 h17)
    (cut2_5_8_6s r h6)
    (cut2_8_z_5s r 8 h15)
    (cut2_3_8_us r 2 h14)
    (cut2_6_8_us r 3 h12)
    (cut3_5_z_6s r 2 h9)
    (cut3_8_z_5s r 2 h10)
    (cut3_2_z_8s r 2 h13)
    (cut3_6_z_us r 2 3 h19)
    (cut6_5_z_us r 3 6 h21)
    (cut6_8_z_us r 3 5 h16)
    (cut6_2_z_8s r 3 h11)
    (cut6_3_z_us r 3 2 h23)

theorem seed28730 (r : Model) : Yes (asgn r) (seeds 28730) :=
  moveClause r 28730 (sparseMask 0x97013d03d103e204d904ea06c006d0086508f6093d0957096e0a6d0b1130f93191319531bd323732873289338338373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1418 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6768 r) rfl
  let h9 := neg h (eq6767 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6646 r) rfl
  let h13 := neg h (eq6644 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1197 r) rfl
  let h16 := neg h (eq1184 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq865 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 8 2 3 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_9_us r 5 h7)
    (cut5_2_9_8s r h5)
    (cut5_3_9_us r 2 h8)
    (cut5_9_z_us r 9 3 h15)
    (cut8_5_z_9p r 5 h21)
    (cut8_2_z_us r 5 8 h18)
    (cut8_3_z_us r 5 2 h17)
    (cut8_9_z_up r 5 3 h24)
    (cut2_5_8_9s r h6)
    (cut2_8_z_5s r 8 h14)
    (cut2_3_8_us r 2 h13)
    (cut2_9_8_us r 3 h11)
    (cut3_5_z_9s r 2 h9)
    (cut3_8_z_5s r 2 h10)
    (cut3_2_z_8s r 2 h12)
    (cut3_9_z_us r 2 3 h16)
    (cut9_5_z_up r 3 9 h22)
    (cut9_8_z_up r 3 5 h23)
    (cut9_2_z_up r 3 8 h19)
    (cut9_3_z_up r 3 2 h20)

theorem seed28731 (r : Model) : Yes (asgn r) (seeds 28731) :=
  moveClause r 28731 (sparseMask 0x97014103d104d906be086509a909bf09d00a6d0b1530f93191319531c53237329f32a13397384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6727 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6646 r) rfl
  let h13 := neg h (eq6644 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 8 2 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_10_us r 5 h7)
    (cut5_2_10_8s r h5)
    (cut5_3_10_us r 2 h8)
    (cut5_10_z_us r 10 3 h15)
    (cut8_5_z_10p r 5 h19)
    (cut8_2_z_us r 5 8 h18)
    (cut8_3_z_us r 5 2 h17)
    (cut8_10_z_up r 5 3 h20)
    (cut2_5_8_10s r h6)
    (cut2_8_z_5s r 8 h14)
    (cut2_3_8_us r 2 h13)
    (cut2_10_8_us r 3 h11)
    (cut3_5_z_10s r 2 h9)
    (cut3_8_z_5s r 2 h10)
    (cut3_2_z_8s r 2 h12)
    (cut3_10_z_us r 2 3 h16)
    (cut10_5_z_up r 3 10)
    (cut10_8_z_up r 3 5)
    (cut10_2_z_up r 3 8)
    (cut10_3_z_up r 3 2)

theorem seed28732 (r : Model) : Yes (asgn r) (seeds 28732) :=
  moveClause r 28732 (sparseMask 0x97013d03d103e206c006d00791079e086508e308f609010961096e0a9730f931a931ad3349337733793383366f38373839) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7496 r) rfl
  let h6 := neg h (eq7495 r) rfl
  let h7 := neg h (eq7267 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6864 r) rfl
  let h12 := neg h (eq6658 r) rfl
  let h13 := neg h (eq6656 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq865 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 8 2 6 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_9_us r 5 h8)
    (cut5_2_9_8s r h5)
    (cut5_6_9_us r 2 h10)
    (cut5_9_z_6s r 9 h11)
    (cut8_5_z_9p r 5 h20)
    (cut8_2_z_us r 5 8 h18)
    (cut8_6_z_us r 5 2 h17)
    (cut8_9_z_up r 5 6 h24)
    (cut2_5_8_9s r h6)
    (cut2_8_z_5s r 8 h14)
    (cut2_6_8_us r 2 h13)
    (cut2_9_8_6s r h7)
    (cut6_5_z_9s r 2 h9)
    (cut6_8_z_us r 2 5 h16)
    (cut6_2_z_8s r 2 h12)
    (cut6_9_z_us r 2 6 h15)
    (cut9_5_z_up r 6 9 h21)
    (cut9_8_z_up r 6 5 h23)
    (cut9_2_z_up r 6 8 h19)
    (cut9_6_z_up r 6 2 h22)

theorem seed28733 (r : Model) : Yes (asgn r) (seeds 28733) :=
  moveClause r 28733 (sparseMask 0x97013103d103e206c106d006f90790079e086508f60961096e0aaf30f931bd334533493377337933ff3669366b383b383d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7498 r) rfl
  let h6 := neg h (eq7497 r) rfl
  let h7 := neg h (eq7265 r) rfl
  let h8 := neg h (eq7264 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6888 r) rfl
  let h11 := neg h (eq6887 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6666 r) rfl
  let h15 := neg h (eq6568 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq498 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq969 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 8 2 9 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_6_us r 5 h13)
    (cut5_2_6_8s r h7)
    (cut5_9_6_us r 2 h12)
    (cut5_6_z_9s r 6 h11)
    (cut8_5_z_us r 5 6 h17)
    (cut8_2_z_us r 5 8 h18)
    (cut8_9_z_up r 5 2 h24)
    (cut8_6_z_9p r 5 h21)
    (cut2_5_8_6s r h8)
    (cut2_8_z_5s r 8 h15)
    (cut2_9_8_us r 2 h14)
    (cut2_6_8_9s r h6)
    (cut9_5_z_up r 2 6 h20)
    (cut9_8_z_up r 2 5 h23)
    (cut9_2_z_up r 2 8 h19)
    (cut9_6_z_up r 2 9 h22)
    (cut6_5_9_us r 6 h10)
    (cut6_8_9_us r 5 h9)
    (cut6_2_9_8s r h5)
    (cut6_9_z_us r 9 2 h16)

theorem seed28734 (r : Model) : Yes (asgn r) (seeds 28734) :=
  moveClause r 28734 (sparseMask 0x97013503bc03d103e206c106d007c1084a0856086508ee08f60969096e0aaf30f931bd3357335b337d337f375f3761383f) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7499 r) rfl
  let h6 := neg h (eq7388 r) rfl
  let h7 := neg h (eq7387 r) rfl
  let h8 := neg h (eq6891 r) rfl
  let h9 := neg h (eq6890 r) rfl
  let h10 := neg h (eq6873 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6666 r) rfl
  let h13 := neg h (eq6568 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := neg h (eq490 r) rfl
  let h17 := pos h (eq479 r) rfl
  let h18 := pos h (eq498 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq1062 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1144 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 8 2 9 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_7_us r 5 h11)
    (cut5_2_7_8s r h6)
    (cut5_9_7_us r 2 h10)
    (cut5_7_z_9s r 7 h9)
    (cut8_5_z_us r 5 7 h15)
    (cut8_2_z_us r 5 8 h16)
    (cut8_9_z_up r 5 2 h24)
    (cut8_7_z_9p r 5 h20)
    (cut2_5_8_7s r h7)
    (cut2_8_z_5s r 8 h13)
    (cut2_9_8_us r 2 h12)
    (cut2_7_8_9s r h5)
    (cut9_5_z_up r 2 7 h19)
    (cut9_8_z_up r 2 5 h23)
    (cut9_2_z_up r 2 8 h18)
    (cut9_7_z_up r 2 9 h21)
    (cut7_5_9_us r 7 h8)
    (cut7_8_9_up r 5 h22)
    (cut7_2_9_8p r h17)
    (cut7_9_z_us r 9 2 h14)

theorem seed28735 (r : Model) : Yes (asgn r) (seeds 28735) :=
  moveClause r 28735 (sparseMask 0x97014103d103e206be086508f6096e09810aaf30f931bd33873397339b3841384b384d) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1369 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7506 r) rfl
  let h6 := neg h (eq7505 r) rfl
  let h7 := neg h (eq7500 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq6666 r) rfl
  let h12 := neg h (eq6568 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq498 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 8 2 9 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_10_us r 5 h9)
    (cut5_2_10_8s r h5)
    (cut5_9_10_us r 2 h8)
    (cut5_10_z_9s r 10 h10)
    (cut8_5_z_10p r 5 h15)
    (cut8_2_z_us r 5 8 h13)
    (cut8_9_z_up r 5 2 h17)
    (cut8_10_z_9p r 5)
    (cut2_5_8_10s r h6)
    (cut2_8_z_5s r 8 h12)
    (cut2_9_8_us r 2 h11)
    (cut2_10_8_9s r h7)
    (cut9_5_z_10p r 2)
    (cut9_8_z_up r 2 5 h16)
    (cut9_2_z_up r 2 8 h14)
    (cut9_10_z_up r 2 9)
    (cut10_5_z_up r 9 10)
    (cut10_8_z_up r 9 5)
    (cut10_2_z_up r 9 8)
    (cut10_9_z_up r 9 2)

theorem seed28736 (r : Model) : Yes (asgn r) (seeds 28736) :=
  moveClause r 28736 (sparseMask 0x97013103d106c106ff078e086509c709d00ab330f931c53345334d338b338d340d3669366b384f3851) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7508 r) rfl
  let h6 := neg h (eq7507 r) rfl
  let h7 := neg h (eq7265 r) rfl
  let h8 := neg h (eq7264 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6670 r) rfl
  let h15 := neg h (eq6568 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq968 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 8 2 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_6_us r 5 h13)
    (cut5_2_6_8s r h7)
    (cut5_10_6_us r 2 h12)
    (cut5_6_z_10s r 6 h11)
    (cut8_5_z_us r 5 6 h17)
    (cut8_2_z_us r 5 8 h18)
    (cut8_10_z_up r 5 2 h20)
    (cut8_6_z_10p r 5 h19)
    (cut2_5_8_6s r h8)
    (cut2_8_z_5s r 8 h15)
    (cut2_10_8_us r 2 h14)
    (cut2_6_8_10s r h6)
    (cut10_5_z_up r 2 6)
    (cut10_8_z_up r 2 5)
    (cut10_2_z_up r 2 8)
    (cut10_6_z_up r 2 10)
    (cut6_5_10_us r 6 h10)
    (cut6_8_10_us r 5 h9)
    (cut6_2_10_8s r h5)
    (cut6_10_z_us r 10 2 h16)

theorem seed28737 (r : Model) : Yes (asgn r) (seeds 28737) :=
  moveClause r 28737 (sparseMask 0x97013d03d106c00865090f09d00ab330f931c533833387339b383738393855) (by decide +kernel) fun h =>
  let h0 := neg h (eq160 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq77 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7510 r) rfl
  let h6 := neg h (eq7496 r) rfl
  let h7 := neg h (eq7495 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6895 r) rfl
  let h10 := neg h (eq6893 r) rfl
  let h11 := neg h (eq6670 r) rfl
  let h12 := neg h (eq6568 r) rfl
  let h13 := neg h (eq490 r) rfl
  let h14 := pos h (eq865 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 8 2 10 9 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_9_us r 5 h10)
    (cut5_2_9_8s r h6)
    (cut5_10_9_us r 2 h9)
    (cut5_9_z_10s r 9 h8)
    (cut8_5_z_9p r 5 h14)
    (cut8_2_z_us r 5 8 h13)
    (cut8_10_z_up r 5 2 h15)
    (cut8_9_z_10p r 5)
    (cut2_5_8_9s r h7)
    (cut2_8_z_5s r 8 h12)
    (cut2_10_8_us r 2 h11)
    (cut2_9_8_10s r h5)
    (cut10_5_z_up r 2 9)
    (cut10_8_z_up r 2 5)
    (cut10_2_z_up r 2 8)
    (cut10_9_z_up r 2 10)
    (cut9_5_10_up r 9)
    (cut9_8_10_up r 5)
    (cut9_2_10_up r 8)
    (cut9_10_z_up r 10 2)

theorem seed28738 (r : Model) : Yes (asgn r) (seeds 28738) :=
  moveClause r 28738 (sparseMask 0xd1014103d104d906be0865099d09bf09d00ab30ad130f931913195320d32113237327d3397386b386d) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq106 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7522 r) rfl
  let h6 := neg h (eq7521 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6762 r) rfl
  let h9 := neg h (eq6727 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6646 r) rfl
  let h13 := neg h (eq6644 r) rfl
  let h14 := neg h (eq6568 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := neg h (eq622 r) rfl
  let h18 := neg h (eq490 r) rfl
  let h19 := pos h (eq864 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 8 3 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_10_us r 5 h7)
    (cut5_3_10_8s r h5)
    (cut5_2_10_us r 3 h10)
    (cut5_10_z_us r 10 2 h15)
    (cut8_5_z_10p r 5 h19)
    (cut8_3_z_us r 5 8 h17)
    (cut8_2_z_us r 5 3 h18)
    (cut8_10_z_up r 5 2 h20)
    (cut3_5_8_10s r h6)
    (cut3_8_z_5s r 8 h9)
    (cut3_2_8_us r 3 h12)
    (cut3_10_8_us r 2 h8)
    (cut2_5_z_10s r 3 h11)
    (cut2_8_z_5s r 3 h14)
    (cut2_3_z_8s r 3 h13)
    (cut2_10_z_us r 3 2 h16)
    (cut10_5_z_up r 2 10)
    (cut10_8_z_up r 2 5)
    (cut10_3_z_up r 2 8)
    (cut10_2_z_up r 2 3)

theorem seed28739 (r : Model) : Yes (asgn r) (seeds 28739) :=
  moveClause r 28739 (sparseMask 0x61b06c006d006f30791079e07b5084b0856086508e308ef08f6090509600969096e335b337f338333eb33ed3703388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7341 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6893 r) rfl
  let h11 := neg h (eq6891 r) rfl
  let h12 := neg h (eq6873 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := pos h (eq865 r) rfl
  let h19 := pos h (eq873 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1201 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 8 6 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_9_us r 5 h10)
    (cut5_6_9_8s r h6)
    (cut5_7_9_6s r h7)
    (cut5_9_z_7s r 9 h12)
    (cut8_5_z_9p r 5 h18)
    (cut8_6_z_us r 5 8 h17)
    (cut8_7_z_us r 5 6 h16)
    (cut8_9_z_up r 5 7 h24)
    (cut6_5_8_9s r h5)
    (cut6_8_z_us r 8 5 h15)
    (cut6_7_8_us r 6 h9)
    (cut6_9_8_7p r h23)
    (cut7_5_z_9s r 6 h11)
    (cut7_8_z_us r 6 5 h14)
    (cut7_6_z_8s r 6 h8)
    (cut7_9_z_us r 6 7 h13)
    (cut9_5_z_up r 7 9 h19)
    (cut9_8_z_up r 7 5 h22)
    (cut9_6_z_up r 7 8 h20)
    (cut9_7_z_up r 7 6 h21)

theorem seed28740 (r : Model) : Yes (asgn r) (seeds 28740) :=
  moveClause r 28740 (sparseMask 0x62106be06f3079107b5084b086508e308ef097909c609cd09d0335f3393339733eb33ed370938973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq7344 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6903 r) rfl
  let h11 := neg h (eq6901 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1139 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq1252 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 8 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_10_us r 5 h10)
    (cut5_6_10_8s r h6)
    (cut5_7_10_6s r h7)
    (cut5_10_z_7s r 10 h12)
    (cut8_5_z_10p r 5 h18)
    (cut8_6_z_us r 5 8 h17)
    (cut8_7_z_us r 5 6 h16)
    (cut8_10_z_up r 5 7 h20)
    (cut6_5_8_10s r h5)
    (cut6_8_z_us r 8 5 h15)
    (cut6_7_8_us r 6 h9)
    (cut6_10_8_7p r h19)
    (cut7_5_z_10s r 6 h11)
    (cut7_8_z_us r 6 5 h14)
    (cut7_6_z_8s r 6 h8)
    (cut7_10_z_us r 6 7 h13)
    (cut10_5_z_up r 7 10)
    (cut10_8_z_up r 7 5)
    (cut10_6_z_up r 7 8)
    (cut10_7_z_up r 7 6)

theorem seed28741 (r : Model) : Yes (asgn r) (seeds 28741) :=
  moveClause r 28741 (sparseMask 0x62106be06f30791079e086508e308f60901096e098109c23387339733f1370d38973899) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1154 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7544 r) rfl
  let h6 := neg h (eq7543 r) rfl
  let h7 := neg h (eq7346 r) rfl
  let h8 := neg h (eq6948 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6895 r) rfl
  let h11 := neg h (eq1139 r) rfl
  let h12 := neg h (eq970 r) rfl
  let h13 := pos h (eq864 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1250 r) rfl
  fiveTest r.q 5 8 6 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_10_us r 5 h9)
    (cut5_6_10_8s r h6)
    (cut5_9_10_6s r h7)
    (cut5_10_z_9s r 10 h10)
    (cut8_5_z_10p r 5 h13)
    (cut8_6_z_us r 5 8 h12)
    (cut8_9_z_up r 5 6 h16)
    (cut8_10_z_9p r 5)
    (cut6_5_8_10s r h5)
    (cut6_8_z_us r 8 5 h11)
    (cut6_9_8_us r 6 h8)
    (cut6_10_8_9p r h17)
    (cut9_5_z_10p r 6)
    (cut9_8_z_up r 6 5 h15)
    (cut9_6_z_up r 6 8 h14)
    (cut9_10_z_up r 6 9)
    (cut10_5_z_up r 9 10)
    (cut10_8_z_up r 9 5)
    (cut10_6_z_up r 9 8)
    (cut10_9_z_up r 9 6)

theorem seed28742 (r : Model) : Yes (asgn r) (seeds 28742) :=
  moveClause r 28742 (sparseMask 0x60f06c106f3077e079107c7083a0848086508e308ec097509cd09d033573391339333f536fb37e737e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7456 r) rfl
  let h6 := neg h (eq7455 r) rfl
  let h7 := neg h (eq7337 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1139 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq1054 r) rfl
  let h18 := pos h (eq1061 r) rfl
  let h19 := pos h (eq1143 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 8 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_7_us r 5 h11)
    (cut5_6_7_8s r h6)
    (cut5_10_7_6s r h7)
    (cut5_7_z_10s r 7 h10)
    (cut8_5_z_us r 5 7 h15)
    (cut8_6_z_us r 5 8 h14)
    (cut8_10_z_up r 5 6 h20)
    (cut8_7_z_10p r 5 h18)
    (cut6_5_8_7s r h5)
    (cut6_8_z_us r 8 5 h13)
    (cut6_10_8_us r 6 h8)
    (cut6_7_8_10p r h17)
    (cut10_5_z_up r 6 7)
    (cut10_8_z_up r 6 5)
    (cut10_6_z_up r 6 8)
    (cut10_7_z_up r 6 10)
    (cut7_5_10_us r 7 h9)
    (cut7_8_10_up r 5 h19)
    (cut7_6_10_8p r h16)
    (cut7_10_z_us r 10 6 h12)

theorem seed28743 (r : Model) : Yes (asgn r) (seeds 28743) :=
  moveClause r 28743 (sparseMask 0x61b06c006f30791086508e3090f095c097509d03383339b33f53707388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq891 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7343 r) rfl
  let h8 := neg h (eq6950 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6893 r) rfl
  let h11 := neg h (eq1139 r) rfl
  let h12 := neg h (eq970 r) rfl
  let h13 := pos h (eq865 r) rfl
  let h14 := pos h (eq1199 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 5 8 6 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_9_us r 5 h10)
    (cut5_6_9_8s r h6)
    (cut5_10_9_6s r h7)
    (cut5_9_z_10s r 9 h9)
    (cut8_5_z_9p r 5 h13)
    (cut8_6_z_us r 5 8 h12)
    (cut8_10_z_up r 5 6 h15)
    (cut8_9_z_10p r 5)
    (cut6_5_8_9s r h5)
    (cut6_8_z_us r 8 5 h11)
    (cut6_10_8_us r 6 h8)
    (cut6_9_8_10p r h14)
    (cut10_5_z_up r 6 9)
    (cut10_8_z_up r 6 5)
    (cut10_6_z_up r 6 8)
    (cut10_9_z_up r 6 10)
    (cut9_5_10_up r 9)
    (cut9_8_10_up r 5)
    (cut9_6_10_up r 8)
    (cut9_10_z_up r 10 6)

theorem seed28744 (r : Model) : Yes (asgn r) (seeds 28744) :=
  moveClause r 28744 (sparseMask 0x470131018301ab069b06c1076f0791084b086508e308ef0bc7312931313171317933453367336b33cd33cf33eb33ed36fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq37 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq6946 r) rfl
  let h7 := neg h (eq6945 r) rfl
  let h8 := neg h (eq6931 r) rfl
  let h9 := neg h (eq6930 r) rfl
  let h10 := neg h (eq6881 r) rfl
  let h11 := neg h (eq6879 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6632 r) rfl
  let h14 := neg h (eq6628 r) rfl
  let h15 := neg h (eq6596 r) rfl
  let h16 := neg h (eq6592 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq953 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq847 r) rfl
  let h24 := neg h (eq215 r) rfl
  fiveTestAlt r.q 5 8 7 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_6_us r 5 h12)
    (cut5_7_6_8s r h5)
    (cut5_0_6_7s r h8)
    (cut5_6_z_us r 6 0 h21)
    (cut8_5_z_us r 5 6 h22)
    (cut8_7_z_us r 5 8 h19)
    (cut8_0_z_us r 5 7 h24)
    (cut8_6_z_us r 5 0 h20)
    (cut7_5_8_us r 6 h10)
    (cut7_8_z_us r 8 5 h17)
    (cut7_0_8_us r 7 h13)
    (cut7_6_8_us r 0 h6)
    (cut0_5_7_6s r h9)
    (cut0_8_7_5s r h11)
    (cut0_7_z_8s r 7 h14)
    (cut0_6_7_us r 0 h16)
    (cut6_5_z_us r 0 6 h23)
    (cut6_8_z_us r 0 5 h18)
    (cut6_7_z_8s r 0 h7)
    (cut6_0_z_7s r 0 h15)

theorem seed28745 (r : Model) : Yes (asgn r) (seeds 28745) :=
  moveClause r 28745 (sparseMask 0x131018301eb02c3069b06c1076f0791084b086508e308ef0a2b3169316d31af31b33345336b33eb33ed35013603360536fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq195 r) rfl
  let h3 := neg h (eq247 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq7214 r) rfl
  let h7 := neg h (eq7213 r) rfl
  let h8 := neg h (eq7084 r) rfl
  let h9 := neg h (eq6946 r) rfl
  let h10 := neg h (eq6945 r) rfl
  let h11 := neg h (eq6881 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq6661 r) rfl
  let h14 := neg h (eq6659 r) rfl
  let h15 := neg h (eq6626 r) rfl
  let h16 := neg h (eq6624 r) rfl
  let h17 := neg h (eq1145 r) rfl
  let h18 := neg h (eq1139 r) rfl
  let h19 := neg h (eq1063 r) rfl
  let h20 := neg h (eq970 r) rfl
  let h21 := neg h (eq953 r) rfl
  let h22 := neg h (eq866 r) rfl
  let h23 := neg h (eq847 r) rfl
  let h24 := neg h (eq355 r) rfl
  fiveTestAlt r.q 5 8 7 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_6_us r 5 h12)
    (cut5_7_6_8s r h5)
    (cut5_1_6_7s r h6)
    (cut5_6_z_us r 6 1 h21)
    (cut8_5_z_us r 5 6 h22)
    (cut8_7_z_us r 5 8 h19)
    (cut8_1_z_us r 5 7 h24)
    (cut8_6_z_us r 5 1 h20)
    (cut7_5_8_us r 6 h11)
    (cut7_8_z_us r 8 5 h17)
    (cut7_1_8_us r 7 h13)
    (cut7_6_8_us r 1 h9)
    (cut1_5_7_6s r h7)
    (cut1_8_7_5s r h8)
    (cut1_7_z_8s r 7 h14)
    (cut1_6_7_us r 1 h16)
    (cut6_5_z_us r 1 6 h23)
    (cut6_8_z_us r 1 5 h18)
    (cut6_7_z_8s r 1 h10)
    (cut6_1_z_7s r 1 h15)

theorem seed28746 (r : Model) : Yes (asgn r) (seeds 28746) :=
  moveClause r 28746 (sparseMask 0x62106ac06be06ed079107bb084b086508ef097509cc09d0334d339733df33e733eb33ed37f737f9389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq888 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq7464 r) rfl
  let h7 := neg h (eq7463 r) rfl
  let h8 := neg h (eq6946 r) rfl
  let h9 := neg h (eq6945 r) rfl
  let h10 := neg h (eq6943 r) rfl
  let h11 := neg h (eq6939 r) rfl
  let h12 := neg h (eq6903 r) rfl
  let h13 := neg h (eq6866 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq970 r) rfl
  let h17 := pos h (eq855 r) rfl
  let h18 := pos h (eq864 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 8 7 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_10_us r 5 h12)
    (cut5_7_10_8s r h5)
    (cut5_6_10_7s r h7)
    (cut5_10_z_6s r 10 h13)
    (cut8_5_z_10p r 5 h18)
    (cut8_7_z_us r 5 8 h15)
    (cut8_6_z_us r 5 7 h16)
    (cut8_10_z_up r 5 6 h20)
    (cut7_5_8_10p r h17)
    (cut7_8_z_us r 8 5 h14)
    (cut7_6_8_us r 7 h8)
    (cut7_10_8_up r 6 h19)
    (cut6_5_7_10s r h6)
    (cut6_8_7_us r 5 h11)
    (cut6_7_z_8s r 7 h9)
    (cut6_10_7_us r 6 h10)
    (cut10_5_z_up r 6 10)
    (cut10_8_z_up r 6 5)
    (cut10_7_z_up r 6 8)
    (cut10_6_z_up r 6 7)

theorem seed28747 (r : Model) : Yes (asgn r) (seeds 28747) :=
  moveClause r 28747 (sparseMask 0x60906c106d006f907800790079e07bb083c084b0856086508ef08f609050968096e3345336b3377337933e333ff36f936fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq7336 r) rfl
  let h7 := neg h (eq6955 r) rfl
  let h8 := neg h (eq6941 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6881 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 8 7 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_6_us r 5 h12)
    (cut5_7_6_8s r h5)
    (cut5_9_6_7s r h6)
    (cut5_6_z_9s r 6 h10)
    (cut8_5_z_us r 5 6 h15)
    (cut8_7_z_us r 5 8 h14)
    (cut8_9_z_up r 5 7 h24)
    (cut8_6_z_9p r 5 h18)
    (cut7_5_8_us r 6 h11)
    (cut7_8_z_us r 8 5 h13)
    (cut7_9_8_up r 7 h23)
    (cut7_6_8_9p r h17)
    (cut9_5_z_up r 7 6 h16)
    (cut9_8_z_up r 7 5 h22)
    (cut9_7_z_up r 7 8 h21)
    (cut9_6_z_up r 7 9 h19)
    (cut6_5_9_us r 6 h9)
    (cut6_8_9_us r 5 h7)
    (cut6_7_9_8p r h20)
    (cut6_9_z_7s r 9 h8)

theorem seed28748 (r : Model) : Yes (asgn r) (seeds 28748) :=
  moveClause r 28748 (sparseMask 0x62106ac06be07bb084b0856086508ef08f609050968096e09813387339737fd389b) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1156 r) rfl
  let h4 := neg h (eq1218 r) rfl
  let h5 := neg h (eq7545 r) rfl
  let h6 := neg h (eq7466 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6895 r) rfl
  let h9 := neg h (eq1145 r) rfl
  let h10 := neg h (eq1063 r) rfl
  let h11 := pos h (eq855 r) rfl
  let h12 := pos h (eq864 r) rfl
  let h13 := pos h (eq1068 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  fiveTest r.q 5 8 7 9 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_10_us r 5 h7)
    (cut5_7_10_8s r h5)
    (cut5_9_10_7s r h6)
    (cut5_10_z_9s r 10 h8)
    (cut8_5_z_10p r 5 h12)
    (cut8_7_z_us r 5 8 h10)
    (cut8_9_z_up r 5 7 h16)
    (cut8_10_z_9p r 5)
    (cut7_5_8_10p r h11)
    (cut7_8_z_us r 8 5 h9)
    (cut7_9_8_up r 7 h15)
    (cut7_10_8_9p r )
    (cut9_5_z_10p r 7)
    (cut9_8_z_up r 7 5 h14)
    (cut9_7_z_up r 7 8 h13)
    (cut9_10_z_up r 7 9)
    (cut10_5_z_up r 9 10)
    (cut10_8_z_up r 9 5)
    (cut10_7_z_up r 9 8)
    (cut10_9_z_up r 9 7)

theorem seed28749 (r : Model) : Yes (asgn r) (seeds 28749) :=
  moveClause r 28749 (sparseMask 0x60906c106ff077e078e07bb083a084b086508ef097909cc09d03345336b338b338d33e7340d36fb36fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7338 r) rfl
  let h6 := neg h (eq7337 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6943 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6881 r) rfl
  let h12 := neg h (eq6862 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := pos h (eq960 r) rfl
  let h17 := pos h (eq968 r) rfl
  let h18 := pos h (eq1054 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 8 7 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_6_us r 5 h12)
    (cut5_7_6_8s r h5)
    (cut5_10_6_7s r h6)
    (cut5_6_z_10s r 6 h10)
    (cut8_5_z_us r 5 6 h15)
    (cut8_7_z_us r 5 8 h14)
    (cut8_10_z_up r 5 7 h20)
    (cut8_6_z_10p r 5 h17)
    (cut7_5_8_us r 6 h11)
    (cut7_8_z_us r 8 5 h13)
    (cut7_10_8_up r 7 h19)
    (cut7_6_8_10p r h16)
    (cut10_5_z_up r 7 6)
    (cut10_8_z_up r 7 5)
    (cut10_7_z_up r 7 8)
    (cut10_6_z_up r 7 10)
    (cut6_5_10_us r 6 h9)
    (cut6_8_10_us r 5 h7)
    (cut6_7_10_8p r h18)
    (cut6_10_z_7s r 10 h8)

theorem seed28750 (r : Model) : Yes (asgn r) (seeds 28750) :=
  moveClause r 28750 (sparseMask 0x61b06ae06c007bb084b086508ef090f097909cc09d03383339b37f53893) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq991 r) rfl
  let h3 := neg h (eq1214 r) rfl
  let h4 := neg h (eq1161 r) rfl
  let h5 := neg h (eq7541 r) rfl
  let h6 := neg h (eq7462 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6893 r) rfl
  let h9 := neg h (eq1145 r) rfl
  let h10 := neg h (eq1063 r) rfl
  let h11 := pos h (eq856 r) rfl
  let h12 := pos h (eq865 r) rfl
  let h13 := pos h (eq1255 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTest r.q 5 8 7 10 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_9_us r 5 h8)
    (cut5_7_9_8s r h5)
    (cut5_10_9_7s r h6)
    (cut5_9_z_10s r 9 h7)
    (cut8_5_z_9p r 5 h12)
    (cut8_7_z_us r 5 8 h10)
    (cut8_10_z_up r 5 7 h14)
    (cut8_9_z_10p r 5)
    (cut7_5_8_9p r h11)
    (cut7_8_z_us r 8 5 h9)
    (cut7_10_8_up r 7 h13)
    (cut7_9_8_10p r )
    (cut10_5_z_up r 7 9)
    (cut10_8_z_up r 7 5)
    (cut10_7_z_up r 7 8)
    (cut10_9_z_up r 7 10)
    (cut9_5_10_up r 9)
    (cut9_8_10_up r 5)
    (cut9_7_10_up r 8)
    (cut9_10_z_up r 10 7)

theorem seed28751 (r : Model) : Yes (asgn r) (seeds 28751) :=
  moveClause r 28751 (sparseMask 0x62106be06f90790079e086508f60909096e097509d0334d339733f133ff3403389d38e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq894 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7546 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6955 r) rfl
  let h10 := neg h (eq6948 r) rfl
  let h11 := neg h (eq6903 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := pos h (eq864 r) rfl
  let h14 := pos h (eq969 r) rfl
  let h15 := pos h (eq976 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 5 8 9 6 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_10_us r 5 h11)
    (cut5_9_10_8s r h7)
    (cut5_6_10_9s r h6)
    (cut5_10_z_6s r 10 h12)
    (cut8_5_z_10p r 5 h13)
    (cut8_9_z_up r 5 8 h17)
    (cut8_6_z_9p r 5 h14)
    (cut8_10_z_up r 5 6 h18)
    (cut9_5_z_10p r 8)
    (cut9_8_z_up r 8 5 h16)
    (cut9_6_z_up r 8 9 h15)
    (cut9_10_z_up r 8 6)
    (cut6_5_9_10s r h5)
    (cut6_8_9_us r 5 h9)
    (cut6_9_z_8s r 9 h10)
    (cut6_10_9_us r 6 h8)
    (cut10_5_z_up r 6 10)
    (cut10_8_z_up r 6 5)
    (cut10_9_z_up r 6 8)
    (cut10_6_z_up r 6 9)

theorem seed28752 (r : Model) : Yes (asgn r) (seeds 28752) :=
  moveClause r 28752 (sparseMask 0x62106aa06be07c1084a0856086508ee08f609090968096e097909ca09d0335f3397389d38eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq994 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7546 r) rfl
  let h7 := neg h (eq6903 r) rfl
  let h8 := neg h (eq6875 r) rfl
  let h9 := pos h (eq854 r) rfl
  let h10 := pos h (eq864 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1068 r) rfl
  let h13 := pos h (eq1144 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1205 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1254 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 5 8 9 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_10_us r 5 h7)
    (cut5_9_10_8s r h6)
    (cut5_7_10_9s r h5)
    (cut5_10_z_7s r 10 h8)
    (cut8_5_z_10p r 5 h10)
    (cut8_9_z_up r 5 8 h16)
    (cut8_7_z_9p r 5 h11)
    (cut8_10_z_up r 5 7 h18)
    (cut9_5_z_10p r 8)
    (cut9_8_z_up r 8 5 h14)
    (cut9_7_z_up r 8 9 h12)
    (cut9_10_z_up r 8 7)
    (cut7_5_9_10p r h9)
    (cut7_8_9_up r 5 h13)
    (cut7_9_z_8p r 9 h15)
    (cut7_10_9_up r 7 h17)
    (cut10_5_z_up r 7 10)
    (cut10_8_z_up r 7 5)
    (cut10_9_z_up r 7 8)
    (cut10_7_z_up r 7 9)

theorem seed28753 (r : Model) : Yes (asgn r) (seeds 28753) :=
  moveClause r 28753 (sparseMask 0x60906c106d006ff078e086508f60909095c096e09813345338b338d3403340d36ff3707) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7343 r) rfl
  let h6 := neg h (eq7339 r) rfl
  let h7 := neg h (eq6962 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq866 r) rfl
  let h13 := pos h (eq873 r) rfl
  let h14 := pos h (eq968 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1199 r) rfl
  let h17 := pos h (eq1208 r) rfl
  fiveTest r.q 5 8 9 10 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_6_us r 5 h11)
    (cut5_9_6_8s r h6)
    (cut5_10_6_9s r h5)
    (cut5_6_z_10s r 6 h10)
    (cut8_5_z_us r 5 6 h12)
    (cut8_9_z_up r 5 8 h17)
    (cut8_10_z_9p r 5)
    (cut8_6_z_10p r 5 h14)
    (cut9_5_z_up r 8 6 h13)
    (cut9_8_z_up r 8 5 h15)
    (cut9_10_z_up r 8 9)
    (cut9_6_z_10p r 8)
    (cut10_5_z_up r 9 6)
    (cut10_8_z_up r 9 5)
    (cut10_9_z_up r 9 8)
    (cut10_6_z_up r 9 10)
    (cut6_5_10_us r 6 h9)
    (cut6_8_10_us r 5 h7)
    (cut6_9_10_8p r h16)
    (cut6_10_z_9s r 10 h8)

theorem seed28754 (r : Model) : Yes (asgn r) (seeds 28754) :=
  moveClause r 28754 (sparseMask 0x60f06c106d007c70848086508ec08f60909096e098109ca33573391339337eb37f5) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq1158 r) rfl
  let h3 := neg h (eq1218 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7462 r) rfl
  let h6 := neg h (eq7457 r) rfl
  let h7 := neg h (eq6901 r) rfl
  let h8 := neg h (eq6900 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq866 r) rfl
  let h11 := pos h (eq873 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1208 r) rfl
  let h16 := pos h (eq1254 r) rfl
  fiveTest r.q 5 8 9 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_7_us r 5 h9)
    (cut5_9_7_8s r h6)
    (cut5_10_7_9s r h5)
    (cut5_7_z_10s r 7 h8)
    (cut8_5_z_us r 5 7 h10)
    (cut8_9_z_up r 5 8 h15)
    (cut8_10_z_9p r 5)
    (cut8_7_z_10p r 5 h12)
    (cut9_5_z_up r 8 7 h11)
    (cut9_8_z_up r 8 5 h14)
    (cut9_10_z_up r 8 9)
    (cut9_7_z_10p r 8)
    (cut10_5_z_up r 9 7)
    (cut10_8_z_up r 9 5)
    (cut10_9_z_up r 9 8)
    (cut10_7_z_up r 9 10)
    (cut7_5_10_us r 7 h7)
    (cut7_8_10_up r 5 h13)
    (cut7_9_10_8p r )
    (cut7_10_z_9p r 10 h16)

theorem seed28755 (r : Model) : Yes (asgn r) (seeds 28755) :=
  moveClause r 28755 (sparseMask 0x60f06af06c106ff078e07b5084b086508ef097d09cc09d03341335733f534073409340d37ed37f737f9) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq988 r) rfl
  let h5 := neg h (eq7464 r) rfl
  let h6 := neg h (eq7463 r) rfl
  let h7 := neg h (eq7458 r) rfl
  let h8 := neg h (eq6962 r) rfl
  let h9 := neg h (eq6960 r) rfl
  let h10 := neg h (eq6959 r) rfl
  let h11 := neg h (eq6950 r) rfl
  let h12 := neg h (eq6871 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := neg h (eq857 r) rfl
  let h18 := pos h (eq968 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 8 10 6 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_7_us r 5 h12)
    (cut5_10_7_8s r h7)
    (cut5_6_7_10s r h6)
    (cut5_7_z_6s r 7 h13)
    (cut8_5_z_us r 5 7 h16)
    (cut8_10_z_up r 5 8 h20)
    (cut8_6_z_10p r 5 h18)
    (cut8_7_z_us r 5 6 h15)
    (cut10_5_z_up r 8 7)
    (cut10_8_z_up r 8 5)
    (cut10_6_z_up r 8 10)
    (cut10_7_z_up r 8 6)
    (cut6_5_10_7s r h5)
    (cut6_8_10_us r 5 h8)
    (cut6_10_z_8s r 10 h11)
    (cut6_7_10_us r 6 h10)
    (cut7_5_z_us r 6 7 h17)
    (cut7_8_z_us r 6 5 h14)
    (cut7_10_z_8p r 6 h19)
    (cut7_6_z_10s r 6 h9)

theorem seed28756 (r : Model) : Yes (asgn r) (seeds 28756) :=
  moveClause r 28756 (sparseMask 0x61b06c006d006ff078e086508f60901096e097d09d03349338333f5340d3411389538e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq897 r) rfl
  let h4 := neg h (eq1154 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7542 r) rfl
  let h8 := neg h (eq6964 r) rfl
  let h9 := neg h (eq6962 r) rfl
  let h10 := neg h (eq6950 r) rfl
  let h11 := neg h (eq6893 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := pos h (eq865 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq968 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 5 8 10 6 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_9_us r 5 h11)
    (cut5_10_9_8s r h7)
    (cut5_6_9_10s r h6)
    (cut5_9_z_6s r 9 h12)
    (cut8_5_z_9p r 5 h13)
    (cut8_10_z_up r 5 8 h18)
    (cut8_6_z_10p r 5 h15)
    (cut8_9_z_up r 5 6 h17)
    (cut10_5_z_up r 8 9)
    (cut10_8_z_up r 8 5)
    (cut10_6_z_up r 8 10)
    (cut10_9_z_up r 8 6)
    (cut6_5_10_9s r h5)
    (cut6_8_10_us r 5 h9)
    (cut6_10_z_8s r 10 h10)
    (cut6_9_10_us r 6 h8)
    (cut9_5_z_up r 6 9 h14)
    (cut9_8_z_up r 6 5 h16)
    (cut9_10_z_up r 6 8)
    (cut9_6_z_10p r 6)

theorem seed28757 (r : Model) : Yes (asgn r) (seeds 28757) :=
  moveClause r 28757 (sparseMask 0x60906c106ed079107c70848086508ec097d09c609cc09d0334533513353339333df3407340937013709) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7344 r) rfl
  let h6 := neg h (eq7340 r) rfl
  let h7 := neg h (eq6960 r) rfl
  let h8 := neg h (eq6959 r) rfl
  let h9 := neg h (eq6939 r) rfl
  let h10 := neg h (eq6901 r) rfl
  let h11 := neg h (eq6869 r) rfl
  let h12 := neg h (eq6868 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq970 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := pos h (eq1061 r) rfl
  let h17 := pos h (eq1143 r) rfl
  let h18 := pos h (eq1252 r) rfl
  let h19 := pos h (eq1255 r) rfl
  let h20 := pos h (eq1257 r) rfl
  fiveTest r.q 5 8 10 7 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_6_us r 5 h13)
    (cut5_10_6_8s r h6)
    (cut5_7_6_10s r h5)
    (cut5_6_z_7s r 6 h12)
    (cut8_5_z_us r 5 6 h15)
    (cut8_10_z_up r 5 8 h20)
    (cut8_7_z_10p r 5 h16)
    (cut8_6_z_us r 5 7 h14)
    (cut10_5_z_up r 8 6)
    (cut10_8_z_up r 8 5)
    (cut10_7_z_up r 8 10)
    (cut10_6_z_up r 8 7)
    (cut7_5_10_us r 6 h10)
    (cut7_8_10_up r 5 h17)
    (cut7_10_z_8p r 10 h19)
    (cut7_6_10_us r 7 h7)
    (cut6_5_7_us r 6 h11)
    (cut6_8_7_us r 5 h9)
    (cut6_10_7_8p r h18)
    (cut6_7_z_10s r 7 h8)

theorem seed28758 (r : Model) : Yes (asgn r) (seeds 28758) :=
  moveClause r 28758 (sparseMask 0x61b06aa06c006d007c70848086508ec08f609050966096e097d09cc09d0335b3383389538eb) (by decide +kernel) fun h =>
  let h0 := neg h (eq783 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq997 r) rfl
  let h4 := neg h (eq1156 r) rfl
  let h5 := neg h (eq7585 r) rfl
  let h6 := neg h (eq7542 r) rfl
  let h7 := neg h (eq6893 r) rfl
  let h8 := neg h (eq6873 r) rfl
  let h9 := pos h (eq854 r) rfl
  let h10 := pos h (eq865 r) rfl
  let h11 := pos h (eq873 r) rfl
  let h12 := pos h (eq1061 r) rfl
  let h13 := pos h (eq1143 r) rfl
  let h14 := pos h (eq1148 r) rfl
  let h15 := pos h (eq1204 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1255 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 5 8 10 7 9 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_8_9_us r 5 h7)
    (cut5_10_9_8s r h6)
    (cut5_7_9_10s r h5)
    (cut5_9_z_7s r 9 h8)
    (cut8_5_z_9p r 5 h10)
    (cut8_10_z_up r 5 8 h18)
    (cut8_7_z_10p r 5 h12)
    (cut8_9_z_up r 5 7 h16)
    (cut10_5_z_up r 8 9)
    (cut10_8_z_up r 8 5)
    (cut10_7_z_up r 8 10)
    (cut10_9_z_up r 8 7)
    (cut7_5_10_9p r h9)
    (cut7_8_10_up r 5 h13)
    (cut7_10_z_8p r 10 h17)
    (cut7_9_10_up r 7 h15)
    (cut9_5_z_up r 7 9 h11)
    (cut9_8_z_up r 7 5 h14)
    (cut9_10_z_up r 7 8)
    (cut9_7_z_10p r 7)

theorem seed28759 (r : Model) : Yes (asgn r) (seeds 28759) :=
  moveClause r 28759 (sparseMask 0x60906c106f907900865090f097d09c209d033453377337933ff34113701370d) (by decide +kernel) fun h =>
  let h0 := neg h (eq774 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq894 r) rfl
  let h5 := neg h (eq7346 r) rfl
  let h6 := neg h (eq7340 r) rfl
  let h7 := neg h (eq6964 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6888 r) rfl
  let h10 := neg h (eq6887 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq866 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq1250 r) rfl
  let h15 := pos h (eq1257 r) rfl
  fiveTest r.q 5 8 10 9 6 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_6_us r 5 h11)
    (cut5_10_6_8s r h6)
    (cut5_9_6_10s r h5)
    (cut5_6_z_9s r 6 h10)
    (cut8_5_z_us r 5 6 h12)
    (cut8_10_z_up r 5 8 h15)
    (cut8_9_z_10p r 5)
    (cut8_6_z_9p r 5 h13)
    (cut10_5_z_up r 8 6)
    (cut10_8_z_up r 8 5)
    (cut10_9_z_up r 8 10)
    (cut10_6_z_up r 8 9)
    (cut9_5_10_up r 6)
    (cut9_8_10_up r 5)
    (cut9_10_z_up r 10 8)
    (cut9_6_10_up r 9)
    (cut6_5_9_us r 6 h9)
    (cut6_8_9_us r 5 h8)
    (cut6_10_9_8p r h14)
    (cut6_9_z_10s r 9 h7)

theorem seed28760 (r : Model) : Yes (asgn r) (seeds 28760) :=
  moveClause r 28760 (sparseMask 0x60f06c107c1084a086508ee090f0966097d09d03357337d337f37ed37fd) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1076 r) rfl
  let h2 := neg h (eq1216 r) rfl
  let h3 := neg h (eq1161 r) rfl
  let h4 := neg h (eq994 r) rfl
  let h5 := neg h (eq7466 r) rfl
  let h6 := neg h (eq7458 r) rfl
  let h7 := neg h (eq6891 r) rfl
  let h8 := neg h (eq6890 r) rfl
  let h9 := neg h (eq6871 r) rfl
  let h10 := neg h (eq866 r) rfl
  let h11 := pos h (eq1062 r) rfl
  let h12 := pos h (eq1144 r) rfl
  let h13 := pos h (eq1204 r) rfl
  let h14 := pos h (eq1257 r) rfl
  fiveTest r.q 5 8 10 9 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨h2.2,h2.1⟩ ⟨(swap r _ _ h3.2),h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_8_7_us r 5 h9)
    (cut5_10_7_8s r h6)
    (cut5_9_7_10s r h5)
    (cut5_7_z_9s r 7 h8)
    (cut8_5_z_us r 5 7 h10)
    (cut8_10_z_up r 5 8 h14)
    (cut8_9_z_10p r 5)
    (cut8_7_z_9p r 5 h11)
    (cut10_5_z_up r 8 7)
    (cut10_8_z_up r 8 5)
    (cut10_9_z_up r 8 10)
    (cut10_7_z_up r 8 9)
    (cut9_5_10_up r 7)
    (cut9_8_10_up r 5)
    (cut9_10_z_up r 10 8)
    (cut9_7_10_up r 9)
    (cut7_5_9_us r 7 h7)
    (cut7_8_9_up r 5 h12)
    (cut7_10_9_8p r )
    (cut7_9_z_10p r 9 h13)

theorem seed28761 (r : Model) : Yes (asgn r) (seeds 28761) :=
  moveClause r 28761 (sparseMask 0x1f013101c0029902d4069b06d00719076f079e08fd096109e10a2b309f30a530ff310131213125313d3145334933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1266 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq6935 r) rfl
  let h6 := neg h (eq6934 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6606 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6590 r) rfl
  let h11 := neg h (eq6588 r) rfl
  let h12 := neg h (eq6572 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6526 r) rfl
  let h15 := neg h (eq6523 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 9 0 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_6_us r 5 h7)
    (cut5_0_6_9s r h5)
    (cut5_1_6_us r 0 h10)
    (cut5_6_z_us r 6 1 h17)
    (cut9_5_z_up r 5 6 h23)
    (cut9_0_z_up r 5 9 h21)
    (cut9_1_z_up r 5 0 h22)
    (cut9_6_z_up r 5 1 h24)
    (cut0_5_9_6s r h6)
    (cut0_9_z_5s r 9 h13)
    (cut0_1_9_us r 0 h15)
    (cut0_6_9_us r 1 h9)
    (cut1_5_z_6s r 0 h11)
    (cut1_9_z_5s r 0 h12)
    (cut1_0_z_9s r 0 h14)
    (cut1_6_z_us r 0 1 h18)
    (cut6_5_z_us r 1 6 h19)
    (cut6_9_z_us r 1 5 h16)
    (cut6_0_z_9s r 1 h8)
    (cut6_1_z_us r 1 0 h20)

theorem seed28762 (r : Model) : Yes (asgn r) (seeds 28762) :=
  moveClause r 28762 (sparseMask 0x1f013101c003a703e2069b06d0072f076f079e08fd09610a5d0a9730a130a730ff310331233127313d3145334933d533d7) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1328 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq6935 r) rfl
  let h6 := neg h (eq6934 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6606 r) rfl
  let h9 := neg h (eq6602 r) rfl
  let h10 := neg h (eq6591 r) rfl
  let h11 := neg h (eq6589 r) rfl
  let h12 := neg h (eq6573 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq6527 r) rfl
  let h15 := neg h (eq6524 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 9 0 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_6_us r 5 h7)
    (cut5_0_6_9s r h5)
    (cut5_2_6_us r 0 h10)
    (cut5_6_z_us r 6 2 h17)
    (cut9_5_z_up r 5 6 h23)
    (cut9_0_z_up r 5 9 h21)
    (cut9_2_z_up r 5 0 h22)
    (cut9_6_z_up r 5 2 h24)
    (cut0_5_9_6s r h6)
    (cut0_9_z_5s r 9 h13)
    (cut0_2_9_us r 0 h15)
    (cut0_6_9_us r 2 h9)
    (cut2_5_z_6s r 0 h11)
    (cut2_9_z_5s r 0 h12)
    (cut2_0_z_9s r 0 h14)
    (cut2_6_z_us r 0 2 h18)
    (cut6_5_z_us r 2 6 h19)
    (cut6_9_z_us r 2 5 h16)
    (cut6_0_z_9s r 2 h8)
    (cut6_2_z_us r 2 0 h20)

theorem seed28763 (r : Model) : Yes (asgn r) (seeds 28763) :=
  moveClause r 28763 (sparseMask 0x1f013901aa01c004d904ea06c106d008b308d508f608fd096e0ac10b0b30a330a930ff31b73239326f3271336f34733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1378 r) rfl
  let h4 := neg h (eq1415 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6883 r) rfl
  let h8 := neg h (eq6756 r) rfl
  let h9 := neg h (eq6755 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6663 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6528 r) rfl
  let h14 := neg h (eq6525 r) rfl
  let h15 := neg h (eq1132 r) rfl
  let h16 := neg h (eq1115 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := neg h (eq622 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq630 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 9 0 3 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_8_us r 5 h7)
    (cut5_0_8_9s r h5)
    (cut5_3_8_us r 0 h8)
    (cut5_8_z_us r 8 3 h15)
    (cut9_5_z_up r 5 8 h22)
    (cut9_0_z_up r 5 9 h20)
    (cut9_3_z_up r 5 0 h21)
    (cut9_8_z_up r 5 3 h23)
    (cut0_5_9_8s r h6)
    (cut0_9_z_5s r 9 h12)
    (cut0_3_9_us r 0 h14)
    (cut0_8_9_us r 3 h11)
    (cut3_5_z_8s r 0 h9)
    (cut3_9_z_5s r 0 h10)
    (cut3_0_z_9s r 0 h13)
    (cut3_8_z_us r 0 3 h16)
    (cut8_5_z_us r 3 8 h17)
    (cut8_9_z_up r 3 5 h24)
    (cut8_0_z_9p r 3 h19)
    (cut8_3_z_us r 3 0 h18)

theorem seed28764 (r : Model) : Yes (asgn r) (seeds 28764) :=
  moveClause r 28764 (sparseMask 0x1f013901aa01c006c106d00791079e086908e308f608fd0961096e0bc730ff313d3145334533633365336f33ef34733475) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1509 r) rfl
  let h4 := neg h (eq1078 r) rfl
  let h5 := neg h (eq7014 r) rfl
  let h6 := neg h (eq7013 r) rfl
  let h7 := neg h (eq6947 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6878 r) rfl
  let h10 := neg h (eq6877 r) rfl
  let h11 := neg h (eq6862 r) rfl
  let h12 := neg h (eq6606 r) rfl
  let h13 := neg h (eq6602 r) rfl
  let h14 := neg h (eq6571 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 9 0 6 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_8_us r 5 h8)
    (cut5_0_8_9s r h5)
    (cut5_6_8_us r 0 h10)
    (cut5_8_z_6s r 8 h11)
    (cut9_5_z_up r 5 8 h21)
    (cut9_0_z_up r 5 9 h20)
    (cut9_6_z_up r 5 0 h22)
    (cut9_8_z_up r 5 6 h23)
    (cut0_5_9_8s r h6)
    (cut0_9_z_5s r 9 h14)
    (cut0_6_9_us r 0 h13)
    (cut0_8_9_6s r h7)
    (cut6_5_z_8s r 0 h9)
    (cut6_9_z_us r 0 5 h15)
    (cut6_0_z_9s r 0 h12)
    (cut6_8_z_us r 0 6 h16)
    (cut8_5_z_us r 6 8 h18)
    (cut8_9_z_up r 6 5 h24)
    (cut8_0_z_9p r 6 h19)
    (cut8_6_z_us r 6 0 h17)

theorem seed28765 (r : Model) : Yes (asgn r) (seeds 28765) :=
  moveClause r 28765 (sparseMask 0x1f013101aa01c006c106d006f30791079e08e308f608fd096e0c4d30ff31b7334533493363336533d533d733f1347b347d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7018 r) rfl
  let h6 := neg h (eq7017 r) rfl
  let h7 := neg h (eq6948 r) rfl
  let h8 := neg h (eq6935 r) rfl
  let h9 := neg h (eq6934 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6663 r) rfl
  let h15 := neg h (eq6571 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq214 r) rfl
  let h20 := pos h (eq225 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 9 0 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_6_us r 5 h12)
    (cut5_0_6_9s r h8)
    (cut5_8_6_us r 0 h13)
    (cut5_6_z_8s r 6 h11)
    (cut9_5_z_up r 5 6 h21)
    (cut9_0_z_up r 5 9 h20)
    (cut9_8_z_up r 5 0 h23)
    (cut9_6_z_up r 5 8 h22)
    (cut0_5_9_6s r h9)
    (cut0_9_z_5s r 9 h15)
    (cut0_8_9_us r 0 h14)
    (cut0_6_9_8s r h6)
    (cut8_5_z_us r 0 6 h18)
    (cut8_9_z_up r 0 5 h24)
    (cut8_0_z_9p r 0 h19)
    (cut8_6_z_us r 0 8 h17)
    (cut6_5_8_us r 6 h10)
    (cut6_9_8_us r 5 h7)
    (cut6_0_8_9s r h5)
    (cut6_8_z_us r 8 0 h16)

theorem seed28766 (r : Model) : Yes (asgn r) (seeds 28766) :=
  moveClause r 28766 (sparseMask 0x1f0135018e01aa01c006c106d007bb084b085608ef08f608fd0968096e0c4d30ff31b73357335b3369336b343b343d3483) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq17 r) rfl
  let h3 := neg h (eq1576 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7021 r) rfl
  let h6 := neg h (eq6986 r) rfl
  let h7 := neg h (eq6985 r) rfl
  let h8 := neg h (eq6881 r) rfl
  let h9 := neg h (eq6880 r) rfl
  let h10 := neg h (eq6873 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6663 r) rfl
  let h13 := neg h (eq6571 r) rfl
  let h14 := neg h (eq1145 r) rfl
  let h15 := neg h (eq1063 r) rfl
  let h16 := neg h (eq866 r) rfl
  let h17 := pos h (eq200 r) rfl
  let h18 := pos h (eq214 r) rfl
  let h19 := pos h (eq225 r) rfl
  let h20 := pos h (eq873 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 9 0 8 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_7_us r 5 h10)
    (cut5_0_7_9s r h6)
    (cut5_8_7_us r 0 h11)
    (cut5_7_z_8s r 7 h9)
    (cut9_5_z_up r 5 7 h20)
    (cut9_0_z_up r 5 9 h19)
    (cut9_8_z_up r 5 0 h22)
    (cut9_7_z_up r 5 8 h21)
    (cut0_5_9_7s r h7)
    (cut0_9_z_5s r 9 h13)
    (cut0_8_9_us r 0 h12)
    (cut0_7_9_8s r h5)
    (cut8_5_z_us r 0 7 h16)
    (cut8_9_z_up r 0 5 h24)
    (cut8_0_z_9p r 0 h18)
    (cut8_7_z_us r 0 8 h15)
    (cut7_5_8_us r 7 h8)
    (cut7_9_8_up r 5 h23)
    (cut7_0_8_9p r h17)
    (cut7_8_z_us r 8 0 h14)

theorem seed28767 (r : Model) : Yes (asgn r) (seeds 28767) :=
  moveClause r 28767 (sparseMask 0x550131016d01c002d4069b06d00703076f079e08fd09610a4f0bc7309f30a530df30e730ff310131df31e33349362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7236 r) rfl
  let h6 := neg h (eq7235 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6685 r) rfl
  let h9 := neg h (eq6683 r) rfl
  let h10 := neg h (eq6572 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6526 r) rfl
  let h15 := neg h (eq6523 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 9 1 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_6_us r 5 h7)
    (cut5_1_6_9s r h5)
    (cut5_0_6_us r 1 h12)
    (cut5_6_z_us r 6 0 h17)
    (cut9_5_z_up r 5 6 h23)
    (cut9_1_z_up r 5 9 h22)
    (cut9_0_z_up r 5 1 h21)
    (cut9_6_z_up r 5 0 h24)
    (cut1_5_9_6s r h6)
    (cut1_9_z_5s r 9 h10)
    (cut1_0_9_us r 1 h14)
    (cut1_6_9_us r 0 h9)
    (cut0_5_z_6s r 1 h13)
    (cut0_9_z_5s r 1 h11)
    (cut0_1_z_9s r 1 h15)
    (cut0_6_z_us r 1 0 h18)
    (cut6_5_z_us r 0 6 h19)
    (cut6_9_z_us r 0 5 h16)
    (cut6_1_z_9s r 0 h8)
    (cut6_0_z_us r 0 1 h20)

theorem seed28768 (r : Model) : Yes (asgn r) (seeds 28768) :=
  moveClause r 28768 (sparseMask 0x550135018f01c002d406af06d007cb082d085608fd09690a4f0c0b309f30a530e930f130ff310131e731eb335b37333735) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1321 r) rfl
  let h4 := neg h (eq1543 r) rfl
  let h5 := neg h (eq7366 r) rfl
  let h6 := neg h (eq7365 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6689 r) rfl
  let h9 := neg h (eq6687 r) rfl
  let h10 := neg h (eq6572 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6564 r) rfl
  let h13 := neg h (eq6560 r) rfl
  let h14 := neg h (eq6526 r) rfl
  let h15 := neg h (eq6523 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq999 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq201 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq363 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 5 9 1 0 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_7_us r 5 h7)
    (cut5_1_7_9s r h5)
    (cut5_0_7_us r 1 h12)
    (cut5_7_z_us r 7 0 h17)
    (cut9_5_z_up r 5 7 h23)
    (cut9_1_z_up r 5 9 h22)
    (cut9_0_z_up r 5 1 h21)
    (cut9_7_z_up r 5 0 h24)
    (cut1_5_9_7s r h6)
    (cut1_9_z_5s r 9 h10)
    (cut1_0_9_us r 1 h14)
    (cut1_7_9_us r 0 h9)
    (cut0_5_z_7s r 1 h13)
    (cut0_9_z_5s r 1 h11)
    (cut0_1_z_9s r 1 h15)
    (cut0_7_z_us r 1 0 h18)
    (cut7_5_z_us r 0 7 h19)
    (cut7_9_z_us r 0 5 h16)
    (cut7_1_z_9s r 0 h8)
    (cut7_0_z_us r 0 1 h20)

theorem seed28769 (r : Model) : Yes (asgn r) (seeds 28769) :=
  moveClause r 28769 (sparseMask 0x55013102d403a703e2069b06d0072f076f079e08fd096109e30a97310131033123312731df31e3327f32813349362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7236 r) rfl
  let h6 := neg h (eq7235 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6685 r) rfl
  let h11 := neg h (eq6683 r) rfl
  let h12 := neg h (eq6591 r) rfl
  let h13 := neg h (eq6589 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 9 1 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_6_us r 5 h7)
    (cut5_1_6_9s r h5)
    (cut5_2_6_us r 1 h12)
    (cut5_6_z_us r 6 2 h17)
    (cut9_5_z_up r 5 6 h23)
    (cut9_1_z_up r 5 9 h21)
    (cut9_2_z_up r 5 1 h22)
    (cut9_6_z_up r 5 2 h24)
    (cut1_5_9_6s r h6)
    (cut1_9_z_5s r 9 h15)
    (cut1_2_9_us r 1 h9)
    (cut1_6_9_us r 2 h11)
    (cut2_5_z_6s r 1 h13)
    (cut2_9_z_5s r 1 h14)
    (cut2_1_z_9s r 1 h8)
    (cut2_6_z_us r 1 2 h18)
    (cut6_5_z_us r 2 6 h19)
    (cut6_9_z_us r 2 5 h16)
    (cut6_1_z_9s r 2 h10)
    (cut6_2_z_us r 2 1 h20)

theorem seed28770 (r : Model) : Yes (asgn r) (seeds 28770) :=
  moveClause r 28770 (sparseMask 0x55013502d403bd03e206af06d007f3082d085608fd096909e30aa1310131033163316731e731eb327f3281335b37333735) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1362 r) rfl
  let h5 := neg h (eq7366 r) rfl
  let h6 := neg h (eq7365 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6689 r) rfl
  let h11 := neg h (eq6687 r) rfl
  let h12 := neg h (eq6623 r) rfl
  let h13 := neg h (eq6621 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1019 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq480 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 5 9 1 2 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_7_us r 5 h7)
    (cut5_1_7_9s r h5)
    (cut5_2_7_us r 1 h12)
    (cut5_7_z_us r 7 2 h17)
    (cut9_5_z_up r 5 7 h23)
    (cut9_1_z_up r 5 9 h21)
    (cut9_2_z_up r 5 1 h22)
    (cut9_7_z_up r 5 2 h24)
    (cut1_5_9_7s r h6)
    (cut1_9_z_5s r 9 h15)
    (cut1_2_9_us r 1 h9)
    (cut1_7_9_us r 2 h11)
    (cut2_5_z_7s r 1 h13)
    (cut2_9_z_5s r 1 h14)
    (cut2_1_z_9s r 1 h8)
    (cut2_7_z_us r 1 2 h18)
    (cut7_5_z_us r 2 7 h19)
    (cut7_9_z_us r 2 5 h16)
    (cut7_1_z_9s r 2 h10)
    (cut7_2_z_us r 2 1 h20)

theorem seed28771 (r : Model) : Yes (asgn r) (seeds 28771) :=
  moveClause r 28771 (sparseMask 0x55014102d403e208fd099d09bf09e30ab33101310331f7320d3211327f3281339b38ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1267 r) rfl
  let h4 := neg h (eq1371 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6708 r) rfl
  let h11 := neg h (eq6706 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1232 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTestAlt r.q 5 9 1 2 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_10_us r 5 h7)
    (cut5_1_10_9s r h5)
    (cut5_2_10_us r 1 h10)
    (cut5_10_z_us r 10 2 h15)
    (cut9_5_z_10p r 5)
    (cut9_1_z_up r 5 9 h17)
    (cut9_2_z_up r 5 1 h18)
    (cut9_10_z_up r 5 2)
    (cut1_5_9_10s r h6)
    (cut1_9_z_5s r 9 h14)
    (cut1_2_9_us r 1 h9)
    (cut1_10_9_us r 2 h12)
    (cut2_5_z_10s r 1 h11)
    (cut2_9_z_5s r 1 h13)
    (cut2_1_z_9s r 1 h8)
    (cut2_10_z_us r 1 2 h16)
    (cut10_5_z_up r 2 10)
    (cut10_9_z_up r 2 5)
    (cut10_1_z_up r 2 9)
    (cut10_2_z_up r 2 1)

theorem seed28772 (r : Model) : Yes (asgn r) (seeds 28772) :=
  moveClause r 28772 (sparseMask 0x55013102d404af04ea069b06d00745076f079e08fd096109f90af9310131c731cb31df31e33239324532473349362f3631) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7236 r) rfl
  let h6 := neg h (eq7235 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6685 r) rfl
  let h12 := neg h (eq6683 r) rfl
  let h13 := neg h (eq6673 r) rfl
  let h14 := neg h (eq6671 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 9 1 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_6_us r 5 h7)
    (cut5_1_6_9s r h5)
    (cut5_3_6_us r 1 h8)
    (cut5_6_z_us r 6 3 h17)
    (cut9_5_z_up r 5 6 h23)
    (cut9_1_z_up r 5 9 h21)
    (cut9_3_z_up r 5 1 h22)
    (cut9_6_z_up r 5 3 h24)
    (cut1_5_9_6s r h6)
    (cut1_9_z_5s r 9 h15)
    (cut1_3_9_us r 1 h14)
    (cut1_6_9_us r 3 h12)
    (cut3_5_z_6s r 1 h9)
    (cut3_9_z_5s r 1 h10)
    (cut3_1_z_9s r 1 h13)
    (cut3_6_z_us r 1 3 h18)
    (cut6_5_z_us r 3 6 h19)
    (cut6_9_z_us r 3 5 h16)
    (cut6_1_z_9s r 3 h11)
    (cut6_3_z_us r 3 1 h20)

theorem seed28773 (r : Model) : Yes (asgn r) (seeds 28773) :=
  moveClause r 28773 (sparseMask 0x55014102d404ea08fd09a909bf09f90b15310131c731cb31f73239329f32a1339b38ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1278 r) rfl
  let h4 := neg h (eq1420 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6780 r) rfl
  let h9 := neg h (eq6779 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6695 r) rfl
  let h12 := neg h (eq6673 r) rfl
  let h13 := neg h (eq6671 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1238 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq630 r) rfl
  fiveTestAlt r.q 5 9 1 3 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_10_us r 5 h7)
    (cut5_1_10_9s r h5)
    (cut5_3_10_us r 1 h8)
    (cut5_10_z_us r 10 3 h15)
    (cut9_5_z_10p r 5)
    (cut9_1_z_up r 5 9 h17)
    (cut9_3_z_up r 5 1 h18)
    (cut9_10_z_up r 5 3)
    (cut1_5_9_10s r h6)
    (cut1_9_z_5s r 9 h14)
    (cut1_3_9_us r 1 h13)
    (cut1_10_9_us r 3 h11)
    (cut3_5_z_10s r 1 h9)
    (cut3_9_z_5s r 1 h10)
    (cut3_1_z_9s r 1 h12)
    (cut3_10_z_us r 1 3 h16)
    (cut10_5_z_up r 3 10)
    (cut10_9_z_up r 3 5)
    (cut10_1_z_up r 3 9)
    (cut10_3_z_up r 3 1)

theorem seed28774 (r : Model) : Yes (asgn r) (seeds 28774) :=
  moveClause r 28774 (sparseMask 0x55014102d4079e08fd0961097509c70a2b310131df31e3334d338b338d339b363738ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1303 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq7239 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6685 r) rfl
  let h13 := neg h (eq6683 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 9 1 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_10_us r 5 h8)
    (cut5_1_10_9s r h5)
    (cut5_6_10_us r 1 h10)
    (cut5_10_z_6s r 10 h11)
    (cut9_5_z_10p r 5)
    (cut9_1_z_up r 5 9 h17)
    (cut9_6_z_up r 5 1 h18)
    (cut9_10_z_up r 5 6)
    (cut1_5_9_10s r h6)
    (cut1_9_z_5s r 9 h14)
    (cut1_6_9_us r 1 h13)
    (cut1_10_9_6s r h7)
    (cut6_5_z_10s r 1 h9)
    (cut6_9_z_us r 1 5 h16)
    (cut6_1_z_9s r 1 h12)
    (cut6_10_z_us r 1 6 h15)
    (cut10_5_z_up r 6 10)
    (cut10_9_z_up r 6 5)
    (cut10_1_z_up r 6 9)
    (cut10_6_z_up r 6 1)

theorem seed28775 (r : Model) : Yes (asgn r) (seeds 28775) :=
  moveClause r 28775 (sparseMask 0x55013102d406af06d006ed0781079e083d085608fd09690a37310131e731eb334133493351335333e3362f363137373739) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq888 r) rfl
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
  fiveTestAlt r.q 5 9 1 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_6_us r 5 h12)
    (cut5_1_6_9s r h7)
    (cut5_7_6_us r 1 h13)
    (cut5_6_z_7s r 6 h11)
    (cut9_5_z_up r 5 6 h22)
    (cut9_1_z_up r 5 9 h21)
    (cut9_7_z_up r 5 1 h24)
    (cut9_6_z_up r 5 7 h23)
    (cut1_5_9_6s r h8)
    (cut1_9_z_5s r 9 h16)
    (cut1_7_9_us r 1 h15)
    (cut1_6_9_7s r h6)
    (cut7_5_z_us r 1 6 h20)
    (cut7_9_z_us r 1 5 h17)
    (cut7_1_z_9s r 1 h14)
    (cut7_6_z_us r 1 7 h19)
    (cut6_5_7_us r 6 h10)
    (cut6_9_7_us r 5 h9)
    (cut6_1_7_9s r h5)
    (cut6_7_z_us r 7 1 h18)

theorem seed28776 (r : Model) : Yes (asgn r) (seeds 28776) :=
  moveClause r 28776 (sparseMask 0x55013902c202d406c106d0084b0856086d08ef08f608fd0969096e0a37310131e731eb33573369336b336f373b380b380d) (by decide +kernel) fun h =>
  let h0 := neg h (eq158 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7474 r) rfl
  let h6 := neg h (eq7473 r) rfl
  let h7 := neg h (eq7369 r) rfl
  let h8 := neg h (eq6883 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6871 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1206 r) rfl
  let h16 := neg h (eq1145 r) rfl
  let h17 := neg h (eq1063 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq1068 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 9 1 7 8 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_8_us r 5 h8)
    (cut5_1_8_9s r h5)
    (cut5_7_8_us r 1 h10)
    (cut5_8_z_7s r 8 h11)
    (cut9_5_z_up r 5 8 h21)
    (cut9_1_z_up r 5 9 h20)
    (cut9_7_z_up r 5 1 h22)
    (cut9_8_z_up r 5 7 h23)
    (cut1_5_9_8s r h6)
    (cut1_9_z_5s r 9 h14)
    (cut1_7_9_us r 1 h13)
    (cut1_8_9_7s r h7)
    (cut7_5_z_8s r 1 h9)
    (cut7_9_z_us r 1 5 h15)
    (cut7_1_z_9s r 1 h12)
    (cut7_8_z_us r 1 7 h16)
    (cut8_5_z_us r 7 8 h18)
    (cut8_9_z_up r 7 5 h24)
    (cut8_1_z_9p r 7 h19)
    (cut8_7_z_us r 7 1 h17)

theorem seed28777 (r : Model) : Yes (asgn r) (seeds 28777) :=
  moveClause r 28777 (sparseMask 0x55014102d4085608fd0969097909cd0a37310131e731eb335f33913393339b373d38ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1309 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq7370 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6875 r) rfl
  let h12 := neg h (eq6689 r) rfl
  let h13 := neg h (eq6687 r) rfl
  let h14 := neg h (eq6572 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 5 9 1 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_10_us r 5 h8)
    (cut5_1_10_9s r h5)
    (cut5_7_10_us r 1 h10)
    (cut5_10_z_7s r 10 h11)
    (cut9_5_z_10p r 5)
    (cut9_1_z_up r 5 9 h17)
    (cut9_7_z_up r 5 1 h18)
    (cut9_10_z_up r 5 7)
    (cut1_5_9_10s r h6)
    (cut1_9_z_5s r 9 h14)
    (cut1_7_9_us r 1 h13)
    (cut1_10_9_7s r h7)
    (cut7_5_z_10s r 1 h9)
    (cut7_9_z_us r 1 5 h16)
    (cut7_1_z_9s r 1 h12)
    (cut7_10_z_us r 1 7 h15)
    (cut10_5_z_up r 7 10)
    (cut10_9_z_up r 7 5)
    (cut10_1_z_up r 7 9)
    (cut10_7_z_up r 7 1)

theorem seed28778 (r : Model) : Yes (asgn r) (seeds 28778) :=
  moveClause r 28778 (sparseMask 0x55013102c202d406c106d006f30791079e08e308f608fd096e0a41310131ef334533493363336533f1362f3631380f3811) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7476 r) rfl
  let h6 := neg h (eq7475 r) rfl
  let h7 := neg h (eq7236 r) rfl
  let h8 := neg h (eq7235 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6691 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq354 r) rfl
  let h20 := pos h (eq363 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 9 1 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_6_us r 5 h12)
    (cut5_1_6_9s r h7)
    (cut5_8_6_us r 1 h13)
    (cut5_6_z_8s r 6 h11)
    (cut9_5_z_up r 5 6 h21)
    (cut9_1_z_up r 5 9 h20)
    (cut9_8_z_up r 5 1 h23)
    (cut9_6_z_up r 5 8 h22)
    (cut1_5_9_6s r h8)
    (cut1_9_z_5s r 9 h15)
    (cut1_8_9_us r 1 h14)
    (cut1_6_9_8s r h6)
    (cut8_5_z_us r 1 6 h18)
    (cut8_9_z_up r 1 5 h24)
    (cut8_1_z_9p r 1 h19)
    (cut8_6_z_us r 1 8 h17)
    (cut6_5_8_us r 6 h10)
    (cut6_9_8_us r 5 h9)
    (cut6_1_8_9s r h5)
    (cut6_8_z_us r 8 1 h16)

theorem seed28779 (r : Model) : Yes (asgn r) (seeds 28779) :=
  moveClause r 28779 (sparseMask 0x55014102c202d406be08f608fd096e097d09d00a41310131ef33733397339b381538ab38ad) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1314 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7554 r) rfl
  let h6 := neg h (eq7553 r) rfl
  let h7 := neg h (eq7478 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq6691 r) rfl
  let h12 := neg h (eq6572 r) rfl
  let h13 := pos h (eq354 r) rfl
  let h14 := pos h (eq363 r) rfl
  let h15 := pos h (eq864 r) rfl
  let h16 := pos h (eq1148 r) rfl
  let h17 := pos h (eq1208 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTestAlt r.q 5 9 1 8 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_10_us r 5 h8)
    (cut5_1_10_9s r h5)
    (cut5_8_10_us r 1 h9)
    (cut5_10_z_8s r 10 h10)
    (cut9_5_z_10p r 5)
    (cut9_1_z_up r 5 9 h14)
    (cut9_8_z_up r 5 1 h16)
    (cut9_10_z_up r 5 8)
    (cut1_5_9_10s r h6)
    (cut1_9_z_5s r 9 h12)
    (cut1_8_9_us r 1 h11)
    (cut1_10_9_8s r h7)
    (cut8_5_z_10p r 1 h15)
    (cut8_9_z_up r 1 5 h17)
    (cut8_1_z_9p r 1 h13)
    (cut8_10_z_up r 1 8 h18)
    (cut10_5_z_up r 8 10)
    (cut10_9_z_up r 8 5)
    (cut10_1_z_up r 8 9)
    (cut10_8_z_up r 8 1)

theorem seed28780 (r : Model) : Yes (asgn r) (seeds 28780) :=
  moveClause r 28780 (sparseMask 0x55013102d406d006ff08fd09c70a4d310131f73349334d338b338d3411362f363138af38b1) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7556 r) rfl
  let h6 := neg h (eq7555 r) rfl
  let h7 := neg h (eq7236 r) rfl
  let h8 := neg h (eq7235 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := neg h (eq6695 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := pos h (eq363 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 5 9 1 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_6_us r 5 h13)
    (cut5_1_6_9s r h7)
    (cut5_10_6_us r 1 h12)
    (cut5_6_z_10s r 6 h11)
    (cut9_5_z_up r 5 6 h18)
    (cut9_1_z_up r 5 9 h17)
    (cut9_10_z_up r 5 1)
    (cut9_6_z_10p r 5)
    (cut1_5_9_6s r h8)
    (cut1_9_z_5s r 9 h15)
    (cut1_10_9_us r 1 h14)
    (cut1_6_9_10s r h6)
    (cut10_5_z_up r 1 6)
    (cut10_9_z_up r 1 5)
    (cut10_1_z_up r 1 9)
    (cut10_6_z_up r 1 10)
    (cut6_5_10_us r 6 h10)
    (cut6_9_10_us r 5 h9)
    (cut6_1_10_9s r h5)
    (cut6_10_z_us r 10 1 h16)

theorem seed28781 (r : Model) : Yes (asgn r) (seeds 28781) :=
  moveClause r 28781 (sparseMask 0x55013502aa02d406d007c708fd096609cd0a4d310131f7335b335f339133933733373538b3) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq44 r) rfl
  let h3 := neg h (eq1320 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7557 r) rfl
  let h6 := neg h (eq7366 r) rfl
  let h7 := neg h (eq7365 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6695 r) rfl
  let h13 := neg h (eq6572 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := pos h (eq342 r) rfl
  let h16 := pos h (eq363 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 5 9 1 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_7_us r 5 h11)
    (cut5_1_7_9s r h6)
    (cut5_10_7_us r 1 h10)
    (cut5_7_z_10s r 7 h9)
    (cut9_5_z_up r 5 7 h17)
    (cut9_1_z_up r 5 9 h16)
    (cut9_10_z_up r 5 1)
    (cut9_7_z_10p r 5)
    (cut1_5_9_7s r h7)
    (cut1_9_z_5s r 9 h13)
    (cut1_10_9_us r 1 h12)
    (cut1_7_9_10s r h5)
    (cut10_5_z_up r 1 7)
    (cut10_9_z_up r 1 5)
    (cut10_1_z_up r 1 9)
    (cut10_7_z_up r 1 10)
    (cut7_5_10_us r 7 h8)
    (cut7_9_10_up r 5 h18)
    (cut7_1_10_9p r h15)
    (cut7_10_z_us r 10 1 h14)

theorem seed28782 (r : Model) : Yes (asgn r) (seeds 28782) :=
  moveClause r 28782 (sparseMask 0x9b0131016d01c003e2069b06d00703076f079e08fd096109d10bc730a130a730df30e730ff310331e131e53349367b367d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1509 r) rfl
  let h5 := neg h (eq7274 r) rfl
  let h6 := neg h (eq7273 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6686 r) rfl
  let h9 := neg h (eq6684 r) rfl
  let h10 := neg h (eq6573 r) rfl
  let h11 := neg h (eq6571 r) rfl
  let h12 := neg h (eq6559 r) rfl
  let h13 := neg h (eq6555 r) rfl
  let h14 := neg h (eq6527 r) rfl
  let h15 := neg h (eq6524 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq899 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq184 r) rfl
  let h21 := pos h (eq225 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 9 2 0 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_6_us r 5 h7)
    (cut5_2_6_9s r h5)
    (cut5_0_6_us r 2 h12)
    (cut5_6_z_us r 6 0 h17)
    (cut9_5_z_up r 5 6 h23)
    (cut9_2_z_up r 5 9 h22)
    (cut9_0_z_up r 5 2 h21)
    (cut9_6_z_up r 5 0 h24)
    (cut2_5_9_6s r h6)
    (cut2_9_z_5s r 9 h10)
    (cut2_0_9_us r 2 h14)
    (cut2_6_9_us r 0 h9)
    (cut0_5_z_6s r 2 h13)
    (cut0_9_z_5s r 2 h11)
    (cut0_2_z_9s r 2 h15)
    (cut0_6_z_us r 2 0 h18)
    (cut6_5_z_us r 0 6 h19)
    (cut6_9_z_us r 0 5 h16)
    (cut6_2_z_9s r 0 h8)
    (cut6_0_z_us r 0 2 h20)

theorem seed28783 (r : Model) : Yes (asgn r) (seeds 28783) :=
  moveClause r 28783 (sparseMask 0x9b014101c003e208fd098509bf09d10ccb30a130a730ff31033107310f31f9339b38bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1258 r) rfl
  let h4 := neg h (eq1639 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq6905 r) rfl
  let h8 := neg h (eq6696 r) rfl
  let h9 := neg h (eq6579 r) rfl
  let h10 := neg h (eq6575 r) rfl
  let h11 := neg h (eq6573 r) rfl
  let h12 := neg h (eq6571 r) rfl
  let h13 := neg h (eq6527 r) rfl
  let h14 := neg h (eq6524 r) rfl
  let h15 := neg h (eq1249 r) rfl
  let h16 := neg h (eq1220 r) rfl
  let h17 := pos h (eq225 r) rfl
  let h18 := pos h (eq498 r) rfl
  fiveTestAlt r.q 5 9 2 0 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_10_us r 5 h7)
    (cut5_2_10_9s r h5)
    (cut5_0_10_us r 2 h9)
    (cut5_10_z_us r 10 0 h15)
    (cut9_5_z_10p r 5)
    (cut9_2_z_up r 5 9 h18)
    (cut9_0_z_up r 5 2 h17)
    (cut9_10_z_up r 5 0)
    (cut2_5_9_10s r h6)
    (cut2_9_z_5s r 9 h11)
    (cut2_0_9_us r 2 h13)
    (cut2_10_9_us r 0 h8)
    (cut0_5_z_10s r 2 h10)
    (cut0_9_z_5s r 2 h12)
    (cut0_2_z_9s r 2 h14)
    (cut0_10_z_us r 2 0 h16)
    (cut10_5_z_up r 0 10)
    (cut10_9_z_up r 0 5)
    (cut10_2_z_up r 0 9)
    (cut10_0_z_up r 0 2)

theorem seed28784 (r : Model) : Yes (asgn r) (seeds 28784) :=
  moveClause r 28784 (sparseMask 0x9b0131029902d403e2069b06d00719076f079e08fd09610a2b0a5f310131033121312531e131e5327f32813349367b367d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1303 r) rfl
  let h5 := neg h (eq7274 r) rfl
  let h6 := neg h (eq7273 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6686 r) rfl
  let h11 := neg h (eq6684 r) rfl
  let h12 := neg h (eq6590 r) rfl
  let h13 := neg h (eq6588 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq910 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq334 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 9 2 1 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_6_us r 5 h7)
    (cut5_2_6_9s r h5)
    (cut5_1_6_us r 2 h12)
    (cut5_6_z_us r 6 1 h17)
    (cut9_5_z_up r 5 6 h23)
    (cut9_2_z_up r 5 9 h22)
    (cut9_1_z_up r 5 2 h21)
    (cut9_6_z_up r 5 1 h24)
    (cut2_5_9_6s r h6)
    (cut2_9_z_5s r 9 h14)
    (cut2_1_9_us r 2 h8)
    (cut2_6_9_us r 1 h11)
    (cut1_5_z_6s r 2 h13)
    (cut1_9_z_5s r 2 h15)
    (cut1_2_z_9s r 2 h9)
    (cut1_6_z_us r 2 1 h18)
    (cut6_5_z_us r 1 6 h19)
    (cut6_9_z_us r 1 5 h16)
    (cut6_2_z_9s r 1 h10)
    (cut6_1_z_us r 1 2 h20)

theorem seed28785 (r : Model) : Yes (asgn r) (seeds 28785) :=
  moveClause r 28785 (sparseMask 0x9b013502af02d403e206af06d007df082d085608fd09690a370a5f310131033161316531e931ed327f3281335b37733775) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1329 r) rfl
  let h4 := neg h (eq1309 r) rfl
  let h5 := neg h (eq7398 r) rfl
  let h6 := neg h (eq7397 r) rfl
  let h7 := neg h (eq6873 r) rfl
  let h8 := neg h (eq6764 r) rfl
  let h9 := neg h (eq6763 r) rfl
  let h10 := neg h (eq6690 r) rfl
  let h11 := neg h (eq6688 r) rfl
  let h12 := neg h (eq6622 r) rfl
  let h13 := neg h (eq6620 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq6572 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := neg h (eq1048 r) rfl
  let h18 := neg h (eq1009 r) rfl
  let h19 := neg h (eq857 r) rfl
  let h20 := neg h (eq345 r) rfl
  let h21 := pos h (eq363 r) rfl
  let h22 := pos h (eq498 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 5 9 2 1 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_7_us r 5 h7)
    (cut5_2_7_9s r h5)
    (cut5_1_7_us r 2 h12)
    (cut5_7_z_us r 7 1 h17)
    (cut9_5_z_up r 5 7 h23)
    (cut9_2_z_up r 5 9 h22)
    (cut9_1_z_up r 5 2 h21)
    (cut9_7_z_up r 5 1 h24)
    (cut2_5_9_7s r h6)
    (cut2_9_z_5s r 9 h14)
    (cut2_1_9_us r 2 h8)
    (cut2_7_9_us r 1 h11)
    (cut1_5_z_7s r 2 h13)
    (cut1_9_z_5s r 2 h15)
    (cut1_2_z_9s r 2 h9)
    (cut1_7_z_us r 2 1 h18)
    (cut7_5_z_us r 1 7 h19)
    (cut7_9_z_us r 1 5 h16)
    (cut7_2_z_9s r 1 h10)
    (cut7_1_z_us r 1 2 h20)

theorem seed28786 (r : Model) : Yes (asgn r) (seeds 28786) :=
  moveClause r 28786 (sparseMask 0x9b013103e204af04ea069b06d00745076f079e08fd09610a6d0af9310331c931cd31e131e53239324532473349367b367d) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1336 r) rfl
  let h4 := neg h (eq1406 r) rfl
  let h5 := neg h (eq7274 r) rfl
  let h6 := neg h (eq7273 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6735 r) rfl
  let h9 := neg h (eq6734 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6686 r) rfl
  let h12 := neg h (eq6684 r) rfl
  let h13 := neg h (eq6674 r) rfl
  let h14 := neg h (eq6672 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq932 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq601 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 9 2 3 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_6_us r 5 h7)
    (cut5_2_6_9s r h5)
    (cut5_3_6_us r 2 h8)
    (cut5_6_z_us r 6 3 h17)
    (cut9_5_z_up r 5 6 h23)
    (cut9_2_z_up r 5 9 h21)
    (cut9_3_z_up r 5 2 h22)
    (cut9_6_z_up r 5 3 h24)
    (cut2_5_9_6s r h6)
    (cut2_9_z_5s r 9 h15)
    (cut2_3_9_us r 2 h14)
    (cut2_6_9_us r 3 h12)
    (cut3_5_z_6s r 2 h9)
    (cut3_9_z_5s r 2 h10)
    (cut3_2_z_9s r 2 h13)
    (cut3_6_z_us r 2 3 h18)
    (cut6_5_z_us r 3 6 h19)
    (cut6_9_z_us r 3 5 h16)
    (cut6_2_z_9s r 3 h11)
    (cut6_3_z_us r 3 2 h20)

theorem seed28787 (r : Model) : Yes (asgn r) (seeds 28787) :=
  moveClause r 28787 (sparseMask 0x9b014103e2079e08fd0961097509c70a97310331e131e5334d338b338d339b368338bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1357 r) rfl
  let h4 := neg h (eq1212 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq7277 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6898 r) rfl
  let h10 := neg h (eq6897 r) rfl
  let h11 := neg h (eq6866 r) rfl
  let h12 := neg h (eq6686 r) rfl
  let h13 := neg h (eq6684 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1253 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 9 2 6 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_10_us r 5 h8)
    (cut5_2_10_9s r h5)
    (cut5_6_10_us r 2 h10)
    (cut5_10_z_6s r 10 h11)
    (cut9_5_z_10p r 5)
    (cut9_2_z_up r 5 9 h17)
    (cut9_6_z_up r 5 2 h18)
    (cut9_10_z_up r 5 6)
    (cut2_5_9_10s r h6)
    (cut2_9_z_5s r 9 h14)
    (cut2_6_9_us r 2 h13)
    (cut2_10_9_6s r h7)
    (cut6_5_z_10s r 2 h9)
    (cut6_9_z_us r 2 5 h16)
    (cut6_2_z_9s r 2 h12)
    (cut6_10_z_us r 2 6 h15)
    (cut10_5_z_up r 6 10)
    (cut10_9_z_up r 6 5)
    (cut10_2_z_up r 6 9)
    (cut10_6_z_up r 6 2)

theorem seed28788 (r : Model) : Yes (asgn r) (seeds 28788) :=
  moveClause r 28788 (sparseMask 0x9b013103e206af06d006ed0781079e083d085608fd09690aa1310331e931ed334133493351335333e3367b367d37773779) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq888 r) rfl
  let h5 := neg h (eq7400 r) rfl
  let h6 := neg h (eq7399 r) rfl
  let h7 := neg h (eq7274 r) rfl
  let h8 := neg h (eq7273 r) rfl
  let h9 := neg h (eq6941 r) rfl
  let h10 := neg h (eq6869 r) rfl
  let h11 := neg h (eq6868 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6860 r) rfl
  let h14 := neg h (eq6690 r) rfl
  let h15 := neg h (eq6688 r) rfl
  let h16 := neg h (eq6573 r) rfl
  let h17 := neg h (eq1206 r) rfl
  let h18 := neg h (eq1056 r) rfl
  let h19 := neg h (eq962 r) rfl
  let h20 := neg h (eq857 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq873 r) rfl
  let h23 := pos h (eq976 r) rfl
  let h24 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 5 9 2 7 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_6_us r 5 h12)
    (cut5_2_6_9s r h7)
    (cut5_7_6_us r 2 h13)
    (cut5_6_z_7s r 6 h11)
    (cut9_5_z_up r 5 6 h22)
    (cut9_2_z_up r 5 9 h21)
    (cut9_7_z_up r 5 2 h24)
    (cut9_6_z_up r 5 7 h23)
    (cut2_5_9_6s r h8)
    (cut2_9_z_5s r 9 h16)
    (cut2_7_9_us r 2 h15)
    (cut2_6_9_7s r h6)
    (cut7_5_z_us r 2 6 h20)
    (cut7_9_z_us r 2 5 h17)
    (cut7_2_z_9s r 2 h14)
    (cut7_6_z_us r 2 7 h19)
    (cut6_5_7_us r 6 h10)
    (cut6_9_7_us r 5 h9)
    (cut6_2_7_9s r h5)
    (cut6_7_z_us r 7 2 h18)

theorem seed28789 (r : Model) : Yes (asgn r) (seeds 28789) :=
  moveClause r 28789 (sparseMask 0x9b014103e2085608fd0969097909cd0aa1310331e931ed335f33913393339b377d38bf38c1) (by decide +kernel) fun h =>
  let h0 := neg h (eq162 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1362 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7564 r) rfl
  let h6 := neg h (eq7563 r) rfl
  let h7 := neg h (eq7402 r) rfl
  let h8 := neg h (eq6905 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6875 r) rfl
  let h12 := neg h (eq6690 r) rfl
  let h13 := neg h (eq6688 r) rfl
  let h14 := neg h (eq6573 r) rfl
  let h15 := neg h (eq1256 r) rfl
  let h16 := neg h (eq1206 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq1068 r) rfl
  fiveTestAlt r.q 5 9 2 7 10 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_10_us r 5 h8)
    (cut5_2_10_9s r h5)
    (cut5_7_10_us r 2 h10)
    (cut5_10_z_7s r 10 h11)
    (cut9_5_z_10p r 5)
    (cut9_2_z_up r 5 9 h17)
    (cut9_7_z_up r 5 2 h18)
    (cut9_10_z_up r 5 7)
    (cut2_5_9_10s r h6)
    (cut2_9_z_5s r 9 h14)
    (cut2_7_9_us r 2 h13)
    (cut2_10_9_7s r h7)
    (cut7_5_z_10s r 2 h9)
    (cut7_9_z_us r 2 5 h16)
    (cut7_2_z_9s r 2 h12)
    (cut7_10_z_us r 2 7 h15)
    (cut10_5_z_up r 7 10)
    (cut10_9_z_up r 7 5)
    (cut10_2_z_up r 7 9)
    (cut10_7_z_up r 7 2)

theorem seed28790 (r : Model) : Yes (asgn r) (seeds 28790) :=
  moveClause r 28790 (sparseMask 0x9b013103e206d006ff08fd09c70ab3310331f93349334d338b338d3411367b367d38c338c5) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq897 r) rfl
  let h5 := neg h (eq7566 r) rfl
  let h6 := neg h (eq7565 r) rfl
  let h7 := neg h (eq7274 r) rfl
  let h8 := neg h (eq7273 r) rfl
  let h9 := neg h (eq6964 r) rfl
  let h10 := neg h (eq6898 r) rfl
  let h11 := neg h (eq6897 r) rfl
  let h12 := neg h (eq6866 r) rfl
  let h13 := neg h (eq6864 r) rfl
  let h14 := neg h (eq6696 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq1253 r) rfl
  let h17 := pos h (eq498 r) rfl
  let h18 := pos h (eq873 r) rfl
  fiveTestAlt r.q 5 9 2 10 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_6_us r 5 h13)
    (cut5_2_6_9s r h7)
    (cut5_10_6_us r 2 h12)
    (cut5_6_z_10s r 6 h11)
    (cut9_5_z_up r 5 6 h18)
    (cut9_2_z_up r 5 9 h17)
    (cut9_10_z_up r 5 2)
    (cut9_6_z_10p r 5)
    (cut2_5_9_6s r h8)
    (cut2_9_z_5s r 9 h15)
    (cut2_10_9_us r 2 h14)
    (cut2_6_9_10s r h6)
    (cut10_5_z_up r 2 6)
    (cut10_9_z_up r 2 5)
    (cut10_2_z_up r 2 9)
    (cut10_6_z_up r 2 10)
    (cut6_5_10_us r 6 h10)
    (cut6_9_10_us r 5 h9)
    (cut6_2_10_9s r h5)
    (cut6_10_z_us r 10 2 h16)

theorem seed28791 (r : Model) : Yes (asgn r) (seeds 28791) :=
  moveClause r 28791 (sparseMask 0x9b013503b803e206d007c708fd096609cd0ab3310331f9335b335f339133933773377538c7) (by decide +kernel) fun h =>
  let h0 := neg h (eq156 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq79 r) rfl
  let h3 := neg h (eq1371 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7567 r) rfl
  let h6 := neg h (eq7398 r) rfl
  let h7 := neg h (eq7397 r) rfl
  let h8 := neg h (eq6901 r) rfl
  let h9 := neg h (eq6900 r) rfl
  let h10 := neg h (eq6875 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq6696 r) rfl
  let h13 := neg h (eq6573 r) rfl
  let h14 := neg h (eq1256 r) rfl
  let h15 := pos h (eq477 r) rfl
  let h16 := pos h (eq498 r) rfl
  let h17 := pos h (eq873 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTestAlt r.q 5 9 2 10 7 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_7_us r 5 h11)
    (cut5_2_7_9s r h6)
    (cut5_10_7_us r 2 h10)
    (cut5_7_z_10s r 7 h9)
    (cut9_5_z_up r 5 7 h17)
    (cut9_2_z_up r 5 9 h16)
    (cut9_10_z_up r 5 2)
    (cut9_7_z_10p r 5)
    (cut2_5_9_7s r h7)
    (cut2_9_z_5s r 9 h13)
    (cut2_10_9_us r 2 h12)
    (cut2_7_9_10s r h5)
    (cut10_5_z_up r 2 7)
    (cut10_9_z_up r 2 5)
    (cut10_2_z_up r 2 9)
    (cut10_7_z_up r 2 10)
    (cut7_5_10_us r 7 h8)
    (cut7_9_10_up r 5 h18)
    (cut7_2_10_9p r h15)
    (cut7_10_z_us r 10 2 h14)

theorem seed28792 (r : Model) : Yes (asgn r) (seeds 28792) :=
  moveClause r 28792 (sparseMask 0xd5013103a703e204ea069b06d0072f076f079e08fd09610a970ad131033123312731c931cd3239328b328d334936b736b9) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq108 r) rfl
  let h3 := neg h (eq1386 r) rfl
  let h4 := neg h (eq1357 r) rfl
  let h5 := neg h (eq7304 r) rfl
  let h6 := neg h (eq7303 r) rfl
  let h7 := neg h (eq6864 r) rfl
  let h8 := neg h (eq6770 r) rfl
  let h9 := neg h (eq6769 r) rfl
  let h10 := neg h (eq6728 r) rfl
  let h11 := neg h (eq6674 r) rfl
  let h12 := neg h (eq6672 r) rfl
  let h13 := neg h (eq6591 r) rfl
  let h14 := neg h (eq6589 r) rfl
  let h15 := neg h (eq6573 r) rfl
  let h16 := neg h (eq1202 r) rfl
  let h17 := neg h (eq953 r) rfl
  let h18 := neg h (eq921 r) rfl
  let h19 := neg h (eq847 r) rfl
  let h20 := neg h (eq469 r) rfl
  let h21 := pos h (eq498 r) rfl
  let h22 := pos h (eq630 r) rfl
  let h23 := pos h (eq873 r) rfl
  let h24 := pos h (eq976 r) rfl
  fiveTestAlt r.q 5 9 3 2 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨(swap r _ _ h3.2),h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_6_us r 5 h7)
    (cut5_3_6_9s r h5)
    (cut5_2_6_us r 3 h13)
    (cut5_6_z_us r 6 2 h17)
    (cut9_5_z_up r 5 6 h23)
    (cut9_3_z_up r 5 9 h22)
    (cut9_2_z_up r 5 3 h21)
    (cut9_6_z_up r 5 2 h24)
    (cut3_5_9_6s r h6)
    (cut3_9_z_5s r 9 h10)
    (cut3_2_9_us r 3 h11)
    (cut3_6_9_us r 2 h9)
    (cut2_5_z_6s r 3 h14)
    (cut2_9_z_5s r 3 h15)
    (cut2_3_z_9s r 3 h12)
    (cut2_6_z_us r 3 2 h18)
    (cut6_5_z_us r 2 6 h19)
    (cut6_9_z_us r 2 5 h16)
    (cut6_3_z_9s r 2 h8)
    (cut6_2_z_us r 2 3 h20)

theorem seed28793 (r : Model) : Yes (asgn r) (seeds 28793) :=
  moveClause r 28793 (sparseMask 0xd5013104d804ea06c106d006f30791079e08e308f608fd096e0b0b32393293334533493363336533f136b736b9385f3861) (by decide +kernel) fun h =>
  let h0 := neg h (eq154 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq108 r) rfl
  let h3 := neg h (eq1415 r) rfl
  let h4 := neg h (eq891 r) rfl
  let h5 := neg h (eq7516 r) rfl
  let h6 := neg h (eq7515 r) rfl
  let h7 := neg h (eq7304 r) rfl
  let h8 := neg h (eq7303 r) rfl
  let h9 := neg h (eq6948 r) rfl
  let h10 := neg h (eq6878 r) rfl
  let h11 := neg h (eq6877 r) rfl
  let h12 := neg h (eq6864 r) rfl
  let h13 := neg h (eq6862 r) rfl
  let h14 := neg h (eq6773 r) rfl
  let h15 := neg h (eq6728 r) rfl
  let h16 := neg h (eq1139 r) rfl
  let h17 := neg h (eq970 r) rfl
  let h18 := neg h (eq866 r) rfl
  let h19 := pos h (eq621 r) rfl
  let h20 := pos h (eq630 r) rfl
  let h21 := pos h (eq873 r) rfl
  let h22 := pos h (eq976 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTestAlt r.q 5 9 3 8 6 h0 ⟨h1.2,h1.1⟩ h2 ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_6_us r 5 h12)
    (cut5_3_6_9s r h7)
    (cut5_8_6_us r 3 h13)
    (cut5_6_z_8s r 6 h11)
    (cut9_5_z_up r 5 6 h21)
    (cut9_3_z_up r 5 9 h20)
    (cut9_8_z_up r 5 3 h23)
    (cut9_6_z_up r 5 8 h22)
    (cut3_5_9_6s r h8)
    (cut3_9_z_5s r 9 h15)
    (cut3_8_9_us r 3 h14)
    (cut3_6_9_8s r h6)
    (cut8_5_z_us r 3 6 h18)
    (cut8_9_z_up r 3 5 h24)
    (cut8_3_z_9p r 3 h19)
    (cut8_6_z_us r 3 8 h17)
    (cut6_5_8_us r 6 h10)
    (cut6_9_8_us r 5 h9)
    (cut6_3_8_9s r h5)
    (cut6_8_z_us r 8 3 h16)

theorem seed28794 (r : Model) : Yes (asgn r) (seeds 28794) :=
  moveClause r 28794 (sparseMask 0x61506c106d006f90790079e07b5084b0856086d08e208ef08f608fd09610969096e3357336b336f33f933fb36fd388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1080 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7338 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq6881 r) rfl
  let h12 := neg h (eq6871 r) rfl
  let h13 := neg h (eq1206 r) rfl
  let h14 := neg h (eq1202 r) rfl
  let h15 := neg h (eq1145 r) rfl
  let h16 := neg h (eq1063 r) rfl
  let h17 := neg h (eq866 r) rfl
  let h18 := pos h (eq873 r) rfl
  let h19 := pos h (eq969 r) rfl
  let h20 := pos h (eq976 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1138 r) rfl
  let h23 := pos h (eq1148 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 9 6 7 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_8_us r 5 h10)
    (cut5_6_8_9s r h6)
    (cut5_7_8_6s r h7)
    (cut5_8_z_7s r 8 h12)
    (cut9_5_z_up r 5 8 h18)
    (cut9_6_z_up r 5 9 h20)
    (cut9_7_z_up r 5 6 h21)
    (cut9_8_z_up r 5 7 h23)
    (cut6_5_9_8s r h5)
    (cut6_9_z_us r 9 5 h14)
    (cut6_7_9_us r 6 h9)
    (cut6_8_9_7p r h22)
    (cut7_5_z_8s r 6 h11)
    (cut7_9_z_us r 6 5 h13)
    (cut7_6_z_9s r 6 h8)
    (cut7_8_z_us r 6 7 h15)
    (cut8_5_z_us r 7 8 h17)
    (cut8_9_z_up r 7 5 h24)
    (cut8_6_z_9p r 7 h19)
    (cut8_7_z_us r 7 6 h16)

theorem seed28795 (r : Model) : Yes (asgn r) (seeds 28795) :=
  moveClause r 28795 (sparseMask 0x62106f9079e07b5085608fd09610969097909c409cd335f3393339b33f933fb370938e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq988 r) rfl
  let h4 := neg h (eq1214 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7344 r) rfl
  let h8 := neg h (eq6953 r) rfl
  let h9 := neg h (eq6952 r) rfl
  let h10 := neg h (eq6905 r) rfl
  let h11 := neg h (eq6901 r) rfl
  let h12 := neg h (eq6875 r) rfl
  let h13 := neg h (eq1256 r) rfl
  let h14 := neg h (eq1206 r) rfl
  let h15 := neg h (eq1202 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1068 r) rfl
  let h18 := pos h (eq1251 r) rfl
  fiveTest r.q 5 9 6 7 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_10_us r 5 h10)
    (cut5_6_10_9s r h6)
    (cut5_7_10_6s r h7)
    (cut5_10_z_7s r 10 h12)
    (cut9_5_z_10p r 5)
    (cut9_6_z_up r 5 9 h16)
    (cut9_7_z_up r 5 6 h17)
    (cut9_10_z_up r 5 7)
    (cut6_5_9_10s r h5)
    (cut6_9_z_us r 9 5 h15)
    (cut6_7_9_us r 6 h9)
    (cut6_10_9_7p r h18)
    (cut7_5_z_10s r 6 h11)
    (cut7_9_z_us r 6 5 h14)
    (cut7_6_z_9s r 6 h8)
    (cut7_10_z_us r 6 7 h13)
    (cut10_5_z_up r 7 10)
    (cut10_9_z_up r 7 5)
    (cut10_6_z_up r 7 9)
    (cut10_7_z_up r 7 6)

theorem seed28796 (r : Model) : Yes (asgn r) (seeds 28796) :=
  moveClause r 28796 (sparseMask 0x60f06c106d006f907800790079e07bb083c084b0856086908ef08f608fd09610968096e335b3369336b33ff36f737ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq991 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq7335 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6881 r) rfl
  let h10 := neg h (eq6880 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq1202 r) rfl
  let h13 := neg h (eq1145 r) rfl
  let h14 := neg h (eq1063 r) rfl
  let h15 := neg h (eq866 r) rfl
  let h16 := pos h (eq873 r) rfl
  let h17 := pos h (eq961 r) rfl
  let h18 := pos h (eq969 r) rfl
  let h19 := pos h (eq976 r) rfl
  let h20 := pos h (eq1055 r) rfl
  let h21 := pos h (eq1068 r) rfl
  let h22 := pos h (eq1148 r) rfl
  let h23 := pos h (eq1205 r) rfl
  let h24 := pos h (eq1208 r) rfl
  fiveTest r.q 5 9 6 8 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_7_us r 5 h11)
    (cut5_6_7_9s r h6)
    (cut5_8_7_6s r h7)
    (cut5_7_z_8s r 7 h10)
    (cut9_5_z_up r 5 7 h16)
    (cut9_6_z_up r 5 9 h19)
    (cut9_8_z_up r 5 6 h22)
    (cut9_7_z_up r 5 8 h21)
    (cut6_5_9_7s r h5)
    (cut6_9_z_us r 9 5 h12)
    (cut6_8_9_us r 6 h8)
    (cut6_7_9_8p r h20)
    (cut8_5_z_us r 6 7 h15)
    (cut8_9_z_up r 6 5 h24)
    (cut8_6_z_9p r 6 h18)
    (cut8_7_z_us r 6 8 h14)
    (cut7_5_8_us r 7 h9)
    (cut7_9_8_up r 5 h23)
    (cut7_6_8_9p r h17)
    (cut7_8_z_us r 8 6 h13)

theorem seed28797 (r : Model) : Yes (asgn r) (seeds 28797) :=
  moveClause r 28797 (sparseMask 0x62106be06f90790079e086908f608fd0961096e097d09c209d03373339b33ff370b38e738e9) (by decide +kernel) fun h =>
  let h0 := neg h (eq786 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1078 r) rfl
  let h4 := neg h (eq1216 r) rfl
  let h5 := neg h (eq7584 r) rfl
  let h6 := neg h (eq7583 r) rfl
  let h7 := neg h (eq7345 r) rfl
  let h8 := neg h (eq6955 r) rfl
  let h9 := neg h (eq6905 r) rfl
  let h10 := neg h (eq6885 r) rfl
  let h11 := neg h (eq1202 r) rfl
  let h12 := pos h (eq864 r) rfl
  let h13 := pos h (eq969 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1148 r) rfl
  let h16 := pos h (eq1208 r) rfl
  let h17 := pos h (eq1250 r) rfl
  let h18 := pos h (eq1257 r) rfl
  fiveTest r.q 5 9 6 8 10 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨h4.2,h4.1⟩
    (cut5_9_10_us r 5 h9)
    (cut5_6_10_9s r h6)
    (cut5_8_10_6s r h7)
    (cut5_10_z_8s r 10 h10)
    (cut9_5_z_10p r 5)
    (cut9_6_z_up r 5 9 h14)
    (cut9_8_z_up r 5 6 h15)
    (cut9_10_z_up r 5 8)
    (cut6_5_9_10s r h5)
    (cut6_9_z_us r 9 5 h11)
    (cut6_8_9_us r 6 h8)
    (cut6_10_9_8p r h17)
    (cut8_5_z_10p r 6 h12)
    (cut8_9_z_up r 6 5 h16)
    (cut8_6_z_9p r 6 h13)
    (cut8_10_z_up r 6 8 h18)
    (cut10_5_z_up r 8 10)
    (cut10_9_z_up r 8 5)
    (cut10_6_z_up r 8 9)
    (cut10_8_z_up r 8 6)

theorem seed28798 (r : Model) : Yes (asgn r) (seeds 28798) :=
  moveClause r 28798 (sparseMask 0x60f06d006f9077c079e07c7083808fd09610966097509cd335b33913393340336fb37ef37f1) (by decide +kernel) fun h =>
  let h0 := neg h (eq777 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq997 r) rfl
  let h5 := neg h (eq7460 r) rfl
  let h6 := neg h (eq7459 r) rfl
  let h7 := neg h (eq7337 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6901 r) rfl
  let h10 := neg h (eq6900 r) rfl
  let h11 := neg h (eq6873 r) rfl
  let h12 := neg h (eq1256 r) rfl
  let h13 := neg h (eq1202 r) rfl
  let h14 := pos h (eq873 r) rfl
  let h15 := pos h (eq959 r) rfl
  let h16 := pos h (eq976 r) rfl
  let h17 := pos h (eq1053 r) rfl
  let h18 := pos h (eq1204 r) rfl
  fiveTest r.q 5 9 6 10 7 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_7_us r 5 h11)
    (cut5_6_7_9s r h6)
    (cut5_10_7_6s r h7)
    (cut5_7_z_10s r 7 h10)
    (cut9_5_z_up r 5 7 h14)
    (cut9_6_z_up r 5 9 h16)
    (cut9_10_z_up r 5 6)
    (cut9_7_z_10p r 5)
    (cut6_5_9_7s r h5)
    (cut6_9_z_us r 9 5 h13)
    (cut6_10_9_us r 6 h8)
    (cut6_7_9_10p r h17)
    (cut10_5_z_up r 6 7)
    (cut10_9_z_up r 6 5)
    (cut10_6_z_up r 6 9)
    (cut10_7_z_up r 6 10)
    (cut7_5_10_us r 7 h9)
    (cut7_9_10_up r 5 h18)
    (cut7_6_10_9p r h15)
    (cut7_10_z_us r 10 6 h12)

theorem seed28799 (r : Model) : Yes (asgn r) (seeds 28799) :=
  moveClause r 28799 (sparseMask 0x61506be06d006f9079e087908de08fd0961097509d0336f339734033701388f3891) (by decide +kernel) fun h =>
  let h0 := neg h (eq780 r) rfl
  let h1 := neg h (eq1152 r) rfl
  let h2 := neg h (eq894 r) rfl
  let h3 := neg h (eq1212 r) rfl
  let h4 := neg h (eq1086 r) rfl
  let h5 := neg h (eq7540 r) rfl
  let h6 := neg h (eq7539 r) rfl
  let h7 := neg h (eq7340 r) rfl
  let h8 := neg h (eq6957 r) rfl
  let h9 := neg h (eq6903 r) rfl
  let h10 := neg h (eq6883 r) rfl
  let h11 := neg h (eq1202 r) rfl
  let h12 := pos h (eq864 r) rfl
  let h13 := pos h (eq873 r) rfl
  let h14 := pos h (eq976 r) rfl
  let h15 := pos h (eq1136 r) rfl
  let h16 := pos h (eq1257 r) rfl
  fiveTest r.q 5 9 6 10 8 ⟨(swap r _ _ h0.2),h0.1⟩ ⟨h1.2,h1.1⟩ ⟨(swap r _ _ h2.2),h2.1⟩ ⟨h3.2,h3.1⟩ ⟨(swap r _ _ h4.2),h4.1⟩
    (cut5_9_8_us r 5 h10)
    (cut5_6_8_9s r h6)
    (cut5_10_8_6s r h7)
    (cut5_8_z_10s r 8 h9)
    (cut9_5_z_up r 5 8 h13)
    (cut9_6_z_up r 5 9 h14)
    (cut9_10_z_up r 5 6)
    (cut9_8_z_10p r 5)
    (cut6_5_9_8s r h5)
    (cut6_9_z_us r 9 5 h11)
    (cut6_10_9_us r 6 h8)
    (cut6_8_9_10p r h15)
    (cut10_5_z_up r 6 8)
    (cut10_9_z_up r 6 5)
    (cut10_6_z_up r 6 9)
    (cut10_8_z_up r 6 10)
    (cut8_5_10_up r 8 h12)
    (cut8_9_10_up r 5)
    (cut8_6_10_9p r )
    (cut8_10_z_up r 10 6 h16)

end ElevenFiveSAT
